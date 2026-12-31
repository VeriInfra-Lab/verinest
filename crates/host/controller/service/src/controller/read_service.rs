//! Lock-free `CommittedProjection` snapshot reads and a bounded read-only WAL
//! connection pool (`SQLITE_OPEN_READ_ONLY | SQLITE_OPEN_NO_MUTEX`).
//!
//! - `!Running` lifecycle/workflow reads are served straight from the immutable
//!   `Arc<CommittedProjection>` with **0 SQL queries** and **0 writer lock wait**.
//! - `Running` SQL detail reads (`observe_lifecycle_execution_using`,
//!   `preview_ready_stutter_action`, `prepare_execution`, `lifecycle_destroy_cleaned`)
//!   use the read-only WAL pool, hit cached `CommittedProjection.inbox` in `O(1)`
//!   via `(input_high_water, inbox_sha256)`, preserve `PRAGMA data_version`
//!   external-tamper detection (`CorruptStore`), and close read transactions
//!   strictly before returning so WAL frames are never pinned across host I/O.

use super::lifecycle_inbox::{
    Inbox, LifecycleCreateObservation, LifecycleWorkState, ReadyCandidate,
    audit::{LifecycleCapacitySlots, decide_lifecycle_capacity_slots},
    pending::unload_execution_committed_locally,
};
use super::transaction::StaticStoreConfig;
use super::{
    ControllerJournal, HostEvidence, HostSlotContext, admission, admission_usage, allocators,
    bounded, data_credentials, identity, lifecycle_inbox, workflow_tx,
    workflow_tx::TransactionInputBudget,
};
use crate::{AdmissionError, BoundedHostConfig, CreateOptions, JournalError, Lifetime};
use rusqlite::{Connection, OpenFlags, OptionalExtension, Transaction};
use sandbox_controller_core as core;
use sandproof_protocol::{
    WorkReceipt,
    internal::{NodeIdentity, lifecycle::Resources},
    lifecycle::{
        AcceptedLifecycleIntent, AuthenticatedCenterContext, LifecycleOperation, SessionId,
    },
};
use serde::de::DeserializeOwned;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

const INITIAL_READ_POOL_SIZE: usize = 4;
const MAX_READ_POOL_SIZE: usize = 16;
const PROJECTION_HISTORY_CAP: usize = 128;
const MAX_READER_RETRIES: usize = 256;
const READER_RETRY_TIMEOUT: Duration = Duration::from_secs(5);

pub(crate) enum CapacityUsageReadError {
    Journal(JournalError),
    Admission(AdmissionError),
    ConfigChanged,
}

pub(crate) type PrepareExecutionDetails = (
    CreateOptions,
    Option<(core::Generation, [u8; 32])>,
    crate::application::LifecycleLaunchTarget,
);

/// Immutable snapshot atomically published by `GroupCommitJournal` strictly
/// after every confirmed physical `SQLite` `COMMIT`.
#[derive(Clone)]
pub(crate) struct CommittedProjection {
    pub(crate) world: Arc<core::World>,
    pub(in crate::controller) inbox: Option<Arc<Inbox>>,
    pub(crate) inbox_sha256: Option<[u8; 32]>,
    pub(crate) static_config: StaticStoreConfig,
    pub(crate) active_host_epoch: Option<crate::capture::HostEpochObservation>,
    pub(crate) host_slots: Arc<Vec<(HostSlotContext, core::maintenance::slots::HostSlotPhase)>>,
    pub(crate) lifetimes: Arc<BTreeMap<core::SandboxId, Lifetime>>,
    pub(crate) has_source_work: bool,
    pub(crate) input_high_water: u64,
    pub(crate) writer_commit_gen: u64,
}

impl CommittedProjection {
    pub(crate) fn namespace(&self) -> &str {
        &self.static_config.namespace
    }

    pub(crate) fn transaction_input_budget(&self) -> TransactionInputBudget {
        let cfg = &self.static_config.maintenance;
        match &cfg.capacity {
            Some(cap) => TransactionInputBudget {
                max_inputs: cap.max_transaction_inputs,
                max_bytes: cap.max_transaction_bytes,
                max_single_input_bytes: cfg.max_input_bytes,
            },
            None => TransactionInputBudget {
                max_inputs: u64::MAX,
                max_bytes: u64::MAX,
                max_single_input_bytes: 0,
            },
        }
    }

    pub(crate) fn startup_epoch_ready(&self) -> bool {
        self.inbox.as_ref().is_none_or(|inbox| {
            self.active_host_epoch.is_some()
                && self.active_host_epoch.as_ref() == inbox.host_epoch_observation.as_ref()
        })
    }
}

pub(super) fn read_inbox_sha256(connection: &Connection) -> Result<Option<[u8; 32]>, JournalError> {
    let exists: bool = connection.query_row(
        "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type='table' AND name='controller_lifecycle_inbox')",
        [],
        |row| row.get(0),
    )?;
    if !exists {
        return Ok(None);
    }
    let sha: Option<Vec<u8>> = connection
        .query_row(
            "SELECT sha256 FROM controller_lifecycle_inbox WHERE id=1",
            [],
            |row| row.get(0),
        )
        .optional()?;
    match sha {
        Some(bytes) => {
            let arr: [u8; 32] = bytes.try_into().map_err(|_| JournalError::CorruptStore)?;
            Ok(Some(arr))
        }
        None => Err(JournalError::CorruptStore),
    }
}

fn read_has_source_work(connection: &Connection) -> Result<bool, JournalError> {
    let exists: bool = connection.query_row(
        "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type='table' AND name='controller_source_work_records')",
        [],
        |row| row.get(0),
    )?;
    if !exists {
        return Ok(false);
    }
    Ok(connection.query_row(
        "SELECT EXISTS(SELECT 1 FROM controller_source_work_records WHERE work_key IS NOT NULL)",
        [],
        |row| row.get(0),
    )?)
}

type LifetimeSqlRow = (String, i64, i64, Option<i64>, i64, i64);

fn read_all_lifetimes(
    connection: &Connection,
    namespace: &str,
    world: &core::World,
) -> Result<BTreeMap<core::SandboxId, Lifetime>, JournalError> {
    if world.sandbox_records().is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut rows: HashMap<String, LifetimeSqlRow> = HashMap::new();
    let mut stmt = connection.prepare(
        "SELECT sandbox_id, owner_id, deadline_ms, disk_bytes, started_at_ms, max_deadline_ms, startup_deadline_ms FROM sandbox_lifetimes",
    )?;
    let mut query = stmt.query([])?;
    while let Some(row) = query.next()? {
        rows.insert(
            row.get(0)?,
            (
                row.get(1)?,
                row.get(2)?,
                row.get(3)?,
                row.get(4)?,
                row.get(5)?,
                row.get(6)?,
            ),
        );
    }
    let mut map = BTreeMap::new();
    for (sandbox, record) in world.sandbox_records() {
        let id = identity::sandbox_id(namespace, *sandbox)?;
        if let Some(stored) = rows.remove(id.as_str()) {
            let expected_owner = identity::owner_id(record.owner)?;
            let lifetime = admission::lifetime_from_row(expected_owner.as_str(), stored)
                .map_err(|_| JournalError::CorruptStore)?;
            map.insert(*sandbox, lifetime);
        }
    }
    Ok(map)
}

impl ControllerJournal {
    pub(crate) fn build_projection(
        &self,
        writer_commit_gen: u64,
    ) -> Result<Arc<CommittedProjection>, JournalError> {
        let world = self.committed_world.world_arc(&self.journal.connection)?;
        let static_config = self
            .committed_world
            .static_config(&self.journal.connection)?;
        let inbox = self
            .committed_world
            .verified_inbox_arc(&self.journal.connection, &world)?;
        let inbox_sha256 = if inbox.is_some() {
            read_inbox_sha256(&self.journal.connection)?
        } else {
            None
        };
        let contexts =
            bounded::validate_contexts(&self.journal.connection, &world, &static_config.host)?;
        let host_slots = Arc::new(
            contexts
                .into_iter()
                .map(|context| {
                    let phase = world
                        .maintenance_state()
                        .and_then(|state| state.host_slot(context.position))
                        .ok_or(JournalError::CorruptStore)?
                        .phase;
                    Ok((context, phase))
                })
                .collect::<Result<Vec<_>, JournalError>>()?,
        );
        let lifetimes = Arc::new(read_all_lifetimes(
            &self.journal.connection,
            &self.namespace,
            &world,
        )?);
        let has_source_work = read_has_source_work(&self.journal.connection)?;
        let input_high_water = allocators::input_high_water(&self.journal.connection)?;
        self.committed_world
            .check_identity(&self.journal.connection)?;
        Ok(Arc::new(CommittedProjection {
            world,
            inbox,
            inbox_sha256,
            static_config,
            active_host_epoch: self.active_host_epoch.clone(),
            host_slots,
            lifetimes,
            has_source_work,
            input_high_water,
            writer_commit_gen,
        }))
    }
}

struct ProjectionState {
    latest: Option<Arc<CommittedProjection>>,
    history: VecDeque<Arc<CommittedProjection>>,
    in_flight_commit_gen: u64,
    in_flight_may_preserve_hw_sha: bool,
    published_commit_gen: u64,
    poisoned: bool,
}

struct PooledReader {
    conn: Connection,
    last_data_version: i64,
    last_writer_gen: Option<u64>,
}

struct ReadPoolState {
    idle: Vec<PooledReader>,
    total_open: usize,
}

struct CheckedOutReader<'a> {
    pool: &'a WalReadService,
    reader: Option<PooledReader>,
    healthy: bool,
}

impl Drop for CheckedOutReader<'_> {
    fn drop(&mut self) {
        if let Some(reader) = self.reader.take() {
            if self.healthy {
                self.pool.checkin(reader);
            } else {
                drop(reader);
                self.pool.release_slot();
            }
        }
    }
}

fn open_read_only_connection(
    db_path: &std::path::Path,
    writer_gen: Option<u64>,
) -> Result<PooledReader, JournalError> {
    let conn = Connection::open_with_flags(
        db_path,
        OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
    )?;
    conn.busy_timeout(Duration::from_secs(5))?;
    conn.execute_batch("PRAGMA trusted_schema=OFF; PRAGMA query_only=ON;")?;
    // Acquire an initial read lock so SQLite populates the connection's baseline
    // `PRAGMA data_version` from the WAL-index header before any read checks it.
    let _ = conn.query_row("SELECT 1 FROM controller_meta LIMIT 1", (), |row| {
        row.get::<_, i64>(0)
    });
    let last_data_version: i64 = conn.query_row("PRAGMA data_version", (), |row| row.get(0))?;
    Ok(PooledReader {
        conn,
        last_data_version,
        last_writer_gen: writer_gen,
    })
}

/// Lock-free `CommittedProjection` reader + bounded 4–8 connection WAL read pool.
pub(crate) struct WalReadService {
    db_path: PathBuf,
    projection_state: Mutex<ProjectionState>,
    projection_cv: Condvar,
    pool_state: Mutex<ReadPoolState>,
    pool_cv: Condvar,
}

impl WalReadService {
    pub(crate) fn new(
        db_path: PathBuf,
        initial: Result<Arc<CommittedProjection>, JournalError>,
    ) -> Self {
        let (state, initial_gen, ok) = match initial {
            Ok(proj) => {
                let commit_gen = proj.writer_commit_gen;
                let mut history = VecDeque::with_capacity(PROJECTION_HISTORY_CAP);
                history.push_back(Arc::clone(&proj));
                (
                    ProjectionState {
                        latest: Some(proj),
                        history,
                        in_flight_commit_gen: commit_gen,
                        in_flight_may_preserve_hw_sha: false,
                        published_commit_gen: commit_gen,
                        poisoned: false,
                    },
                    commit_gen,
                    true,
                )
            }
            Err(_) => (
                ProjectionState {
                    latest: None,
                    history: VecDeque::new(),
                    in_flight_commit_gen: 0,
                    in_flight_may_preserve_hw_sha: false,
                    published_commit_gen: 0,
                    poisoned: true,
                },
                0,
                false,
            ),
        };
        let mut idle = Vec::with_capacity(INITIAL_READ_POOL_SIZE);
        if ok {
            for _ in 0..INITIAL_READ_POOL_SIZE {
                match open_read_only_connection(&db_path, Some(initial_gen)) {
                    Ok(reader) => idle.push(reader),
                    Err(_) => break,
                }
            }
        }
        let total_open = idle.len();
        Self {
            db_path,
            projection_state: Mutex::new(state),
            projection_cv: Condvar::new(),
            pool_state: Mutex::new(ReadPoolState { idle, total_open }),
            pool_cv: Condvar::new(),
        }
    }

    /// Called by `ExclusiveJournalGuard` before holding the writer exclusively
    /// (conservatively assumes the exclusive write may preserve `(hw, sha)`).
    pub(crate) fn begin_commit(&self, next_gen: u64) {
        if let Ok(mut guard) = self.projection_state.lock() {
            if next_gen > guard.in_flight_commit_gen {
                guard.in_flight_commit_gen = next_gen;
            }
            guard.in_flight_may_preserve_hw_sha = true;
        }
    }

    /// Called by `GroupCommitJournal` immediately before `tx.commit()`, once
    /// the transaction's post-mutation `(next_hw, next_inbox_sha)` is known.
    /// When `(next_hw, next_inbox_sha)` does not match any entry in `history`,
    /// concurrent WAL readers can safely match earlier `history` snapshots in
    /// parallel with `fdatasync` without ambiguity or false `CorruptStore`.
    pub(crate) fn begin_commit_with_key(
        &self,
        next_gen: u64,
        next_hw: u64,
        next_inbox_sha: Option<[u8; 32]>,
    ) {
        if let Ok(mut guard) = self.projection_state.lock() {
            if next_gen > guard.in_flight_commit_gen {
                guard.in_flight_commit_gen = next_gen;
            }
            guard.in_flight_may_preserve_hw_sha = guard
                .history
                .iter()
                .any(|p| p.input_high_water == next_hw && p.inbox_sha256 == next_inbox_sha);
        }
    }

    /// Atomically publish a new immutable `CommittedProjection` strictly after
    /// physical `SQLite` `COMMIT` succeeds.
    pub(crate) fn publish_projection(&self, proj: Arc<CommittedProjection>) {
        if let Ok(mut guard) = self.projection_state.lock() {
            let commit_gen = proj.writer_commit_gen;
            guard.latest = Some(Arc::clone(&proj));
            if guard.history.len() >= PROJECTION_HISTORY_CAP {
                guard.history.pop_front();
            }
            guard.history.push_back(proj);
            if commit_gen > guard.in_flight_commit_gen {
                guard.in_flight_commit_gen = commit_gen;
            }
            if commit_gen > guard.published_commit_gen {
                guard.published_commit_gen = commit_gen;
            }
            if guard.in_flight_commit_gen == guard.published_commit_gen {
                guard.in_flight_may_preserve_hw_sha = false;
            }
            self.projection_cv.notify_all();
        }
    }

    /// Called when a commit rolled back cleanly BEFORE physical commit.
    pub(crate) fn abort_commit_clean(&self) {
        if let Ok(mut guard) = self.projection_state.lock() {
            guard.in_flight_commit_gen = guard.published_commit_gen;
            guard.in_flight_may_preserve_hw_sha = false;
            self.projection_cv.notify_all();
        }
    }

    /// Called on `CommitUncertain` or `CorruptStore` external tamper so no
    /// stale projection can ever mask uncertain or corrupted durable state.
    pub(crate) fn mark_poisoned(&self) {
        if let Ok(mut guard) = self.projection_state.lock() {
            guard.poisoned = true;
            guard.latest = None;
            guard.history.clear();
            guard.in_flight_commit_gen = guard.published_commit_gen;
            guard.in_flight_may_preserve_hw_sha = false;
            self.projection_cv.notify_all();
        }
    }

    /// Current `-wal` file length in bytes (0 if absent), read without writer locks.
    pub(crate) fn wal_file_len(&self) -> u64 {
        let Some(path) = self.db_path.to_str().filter(|p| !p.is_empty()) else {
            return 0;
        };
        std::fs::metadata(format!("{path}-wal")).map_or(0, |meta| meta.len())
    }

    /// Return the latest immutable `Arc<CommittedProjection>` with **0 SQL
    /// queries** and **0 writer lock wait**.
    pub(crate) fn projection(&self) -> Result<Arc<CommittedProjection>, JournalError> {
        let guard = self
            .projection_state
            .lock()
            .map_err(|_| JournalError::ControllerBusy)?;
        if guard.poisoned {
            return Err(JournalError::CorruptStore);
        }
        guard
            .latest
            .as_ref()
            .map(Arc::clone)
            .ok_or(JournalError::CorruptStore)
    }

    fn checkout(&self) -> Result<CheckedOutReader<'_>, JournalError> {
        let mut guard = self
            .pool_state
            .lock()
            .map_err(|_| JournalError::ControllerBusy)?;
        loop {
            if let Some(reader) = guard.idle.pop() {
                return Ok(CheckedOutReader {
                    pool: self,
                    reader: Some(reader),
                    healthy: true,
                });
            }
            if guard.total_open < MAX_READ_POOL_SIZE {
                guard.total_open += 1;
                drop(guard);
                // Dynamic pool growth runs without holding `projection_state`
                // across `open_read_only_connection`; leave `last_writer_gen`
                // unset until its first verified `with_reader` snapshot binds
                // `(writer_commit_gen, data_version)` atomically.
                match open_read_only_connection(&self.db_path, None) {
                    Ok(reader) => {
                        return Ok(CheckedOutReader {
                            pool: self,
                            reader: Some(reader),
                            healthy: true,
                        });
                    }
                    Err(err) => {
                        self.release_slot();
                        return Err(err);
                    }
                }
            }
            guard = self
                .pool_cv
                .wait(guard)
                .map_err(|_| JournalError::ControllerBusy)?;
        }
    }

    fn checkin(&self, reader: PooledReader) {
        if let Ok(mut guard) = self.pool_state.lock() {
            guard.idle.push(reader);
            self.pool_cv.notify_one();
        }
    }

    fn release_slot(&self) {
        if let Ok(mut guard) = self.pool_state.lock() {
            guard.total_open = guard.total_open.saturating_sub(1);
            self.pool_cv.notify_one();
        }
    }

    /// Execute a short read-only `SQLite` WAL snapshot on a pooled read-only
    /// connection, verify `PRAGMA data_version` against external tampering,
    /// hit cached `CommittedProjection` (`world`, `inbox`) in `O(1)` via
    /// `(input_high_water, inbox_sha256)`, and close the read transaction
    /// strictly before returning.
    pub(crate) fn with_reader<R>(
        &self,
        mut f: impl FnMut(&Transaction<'_>, &CommittedProjection) -> Result<R, JournalError>,
    ) -> Result<R, JournalError> {
        let mut checked = self.checkout()?;
        let reader = checked.reader.as_mut().expect("checked out reader");
        let (result, close_ok) = self.with_reader_inner(reader, &mut f);
        if matches!(result, Err(JournalError::Sqlite(_))) || !close_ok {
            // A SQLite error (such as transient `SQLITE_BUSY` inside
            // `sqlite3WalBeginReadTransaction`) can trigger `pager_reset()`,
            // incrementing `iDataVersion` without updating `last_data_version`.
            // Drop the connection instead of returning a desynchronized handle.
            checked.healthy = false;
        }
        result
    }

    #[allow(clippy::too_many_lines)]
    fn with_reader_inner<R>(
        &self,
        reader: &mut PooledReader,
        f: &mut impl FnMut(&Transaction<'_>, &CommittedProjection) -> Result<R, JournalError>,
    ) -> (Result<R, JournalError>, bool) {
        let retry_deadline = Instant::now() + READER_RETRY_TIMEOUT;
        for attempt in 0..MAX_READER_RETRIES {
            let (start_in_flight, start_pub) = {
                let Ok(mut guard) = self.projection_state.lock() else {
                    return (Err(JournalError::ControllerBusy), true);
                };
                // Avoid opening a WAL read transaction (and pinning WAL frames)
                // while an in-flight commit that may preserve `(hw, inbox_sha)`
                // would force a miss anyway.
                while guard.in_flight_commit_gen > guard.published_commit_gen
                    && guard.in_flight_may_preserve_hw_sha
                    && !guard.poisoned
                {
                    let now = Instant::now();
                    if now >= retry_deadline {
                        return (Err(JournalError::ControllerBusy), true);
                    }
                    let Ok((next, _)) = self
                        .projection_cv
                        .wait_timeout(guard, retry_deadline.saturating_duration_since(now))
                    else {
                        return (Err(JournalError::ControllerBusy), true);
                    };
                    guard = next;
                }
                if guard.poisoned {
                    return (Err(JournalError::CorruptStore), true);
                }
                (guard.in_flight_commit_gen, guard.published_commit_gen)
            };

            let tx = match reader.conn.unchecked_transaction() {
                Ok(tx) => tx,
                Err(err) => return (Err(err.into()), false),
            };
            // Perform table reads BEFORE querying `PRAGMA data_version` so
            // SQLite's `BEGIN DEFERRED` transaction acquires its WAL read
            // snapshot and refreshes `data_version` from the WAL-index header.
            let hw = match allocators::input_high_water(&tx) {
                Ok(v) => v,
                Err(err) => return (Err(err), true),
            };
            let observed_inbox_sha = match read_inbox_sha256(&tx) {
                Ok(v) => v,
                Err(err) => return (Err(err), true),
            };
            let dv: i64 = match tx.query_row("PRAGMA data_version", (), |row| row.get(0)) {
                Ok(v) => v,
                Err(err) => return (Err(err.into()), false),
            };

            let matched_proj: Option<Arc<CommittedProjection>> = {
                let Ok(mut guard) = self.projection_state.lock() else {
                    drop(tx);
                    return (Err(JournalError::ControllerBusy), true);
                };
                if guard.poisoned {
                    drop(tx);
                    return (Err(JournalError::CorruptStore), true);
                }

                let quiescent = start_in_flight == start_pub
                    && guard.in_flight_commit_gen == start_in_flight
                    && guard.published_commit_gen == start_pub;

                if quiescent {
                    // Writer was completely idle before AND after snapshot
                    // acquisition, so `tx` is provably reading at `guard.latest`
                    // (`start_pub`). Any `data_version` advance on a connection
                    // already at `start_pub` proves an external writer modified
                    // the SQLite store.
                    if reader.last_writer_gen == Some(start_pub) && dv != reader.last_data_version {
                        guard.poisoned = true;
                        guard.latest = None;
                        guard.history.clear();
                        self.projection_cv.notify_all();
                        drop(tx);
                        return (Err(JournalError::CorruptStore), true);
                    }
                    let Some(latest) = guard.latest.as_ref() else {
                        guard.poisoned = true;
                        guard.history.clear();
                        self.projection_cv.notify_all();
                        drop(tx);
                        return (Err(JournalError::CorruptStore), true);
                    };
                    if latest.writer_commit_gen == start_pub
                        && latest.input_high_water == hw
                        && latest.inbox_sha256 == observed_inbox_sha
                    {
                        Some(Arc::clone(latest))
                    } else {
                        // Writer was quiescent yet `(hw, inbox_sha256)` does not
                        // match `latest` -> external store tampering.
                        guard.poisoned = true;
                        guard.latest = None;
                        guard.history.clear();
                        self.projection_cv.notify_all();
                        drop(tx);
                        return (Err(JournalError::CorruptStore), true);
                    }
                } else {
                    // A writer commit overlapped snapshot acquisition. Only bind
                    // directly to a history projection if:
                    //   (a) either no writer commit is in flight, OR the in-flight
                    //       commit is provably changing `(hw, inbox_sha256)` to a
                    //       key absent from `history` (`!in_flight_may_preserve_hw_sha`),
                    //   (b) `start_pub` has not been evicted from `history`, AND
                    //   (c) `(hw, observed_inbox_sha)` uniquely matches a single
                    //       projection in `history` with `writer_commit_gen >= start_pub`
                    //       (because `tx` began strictly after `start_pub` committed,
                    //       SQLite WAL snapshot isolation guarantees `tx` cannot
                    //       observe any snapshot older than `start_pub`, while
                    //       same-`(hw, sha)` commits at `>= start_pub` still refuse
                    //       ambiguity cleanly).
                    let can_match_history = (guard.in_flight_commit_gen
                        == guard.published_commit_gen
                        || !guard.in_flight_may_preserve_hw_sha)
                        && guard
                            .history
                            .front()
                            .is_some_and(|oldest| oldest.writer_commit_gen <= start_pub);
                    let mut unique_match: Option<Arc<CommittedProjection>> = None;
                    if can_match_history {
                        let mut matching_since_start = guard.history.iter().filter(|p| {
                            p.writer_commit_gen >= start_pub
                                && p.input_high_water == hw
                                && p.inbox_sha256 == observed_inbox_sha
                        });
                        if let Some(first) = matching_since_start.next()
                            && matching_since_start.next().is_none()
                        {
                            // When `reader.last_writer_gen == Some(first.writer_commit_gen)`
                            // and `dv != reader.last_data_version` during an overlapping
                            // writer commit, SQLite's `sqlite3WalFrames -> walRestartLog
                            // -> walRestartHdr` can update the shared-memory WAL-index
                            // header (bumping peer `PRAGMA data_version`) BEFORE writing
                            // the new commit's frames while table contents are still
                            // `first`. Leave `unique_match = None` without poisoning or
                            // updating `reader`'s baseline so we drop `tx`, wait for the
                            // overlapping commit to settle, and re-verify cleanly.
                            if reader.last_writer_gen != Some(first.writer_commit_gen)
                                || dv == reader.last_data_version
                            {
                                unique_match = Some(Arc::clone(first));
                            }
                        }
                    }

                    if unique_match.is_some() {
                        unique_match
                    } else {
                        // Drop `tx` BEFORE waiting on `projection_cv` so WAL frames
                        // are never pinned while waiting for an in-flight commit.
                        drop(tx);
                        while guard.in_flight_commit_gen > guard.published_commit_gen
                            && !guard.poisoned
                        {
                            let now = Instant::now();
                            if now >= retry_deadline {
                                return (Err(JournalError::ControllerBusy), true);
                            }
                            let Ok((next, _)) = self
                                .projection_cv
                                .wait_timeout(guard, retry_deadline.saturating_duration_since(now))
                            else {
                                return (Err(JournalError::ControllerBusy), true);
                            };
                            guard = next;
                        }
                        if guard.poisoned {
                            return (Err(JournalError::CorruptStore), true);
                        }
                        if attempt + 1 < MAX_READER_RETRIES && Instant::now() < retry_deadline {
                            continue;
                        }
                        return (Err(JournalError::ControllerBusy), true);
                    }
                }
            };

            let Some(proj) = matched_proj else {
                drop(tx);
                continue;
            };

            reader.last_data_version = dv;
            reader.last_writer_gen = Some(proj.writer_commit_gen);

            let result = f(&tx, &proj);
            // Explicitly close the read transaction BEFORE returning so WAL
            // frames are never pinned across host I/O.
            let close_ok = tx.commit().is_ok();
            return (result, close_ok);
        }
        (Err(JournalError::ControllerBusy), true)
    }

    // -------------------------------------------------------------------------
    // Lock-free / Zero-SQL reads served straight from `Arc<CommittedProjection>`
    // -------------------------------------------------------------------------

    pub(crate) fn lifecycle_work_state(
        &self,
        intent: &AcceptedLifecycleIntent,
        context: &AuthenticatedCenterContext,
    ) -> Result<LifecycleWorkState, JournalError> {
        #[cfg(test)]
        if lifecycle_inbox::take_fail_next_work_state_read() {
            return Err(JournalError::Sqlite(rusqlite::Error::SqliteFailure(
                rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_BUSY),
                None,
            )));
        }
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        lifecycle_inbox::authenticated(inbox, intent, context)?;
        let (s, e) = inbox.find(intent)?.ok_or(JournalError::Conflict)?;
        Ok(inbox.state(s, e))
    }

    pub(crate) fn recorded_lifecycle_context(
        &self,
        intent: &AcceptedLifecycleIntent,
        node: &NodeIdentity,
    ) -> Result<AuthenticatedCenterContext, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node || inbox.find(intent)?.is_none() {
            return Err(JournalError::Conflict);
        }
        Ok(inbox.config.context())
    }

    pub(crate) fn lifecycle_pending_creates(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let mut pending = Vec::new();
        for session in &inbox.sessions {
            if session.terminal || session.refusal.is_some() {
                continue;
            }
            let entry = session
                .entries
                .iter()
                .find(|entry| entry.intent.accepted_version == session.current_version)
                .ok_or(JournalError::CorruptStore)?;
            if !matches!(
                entry.intent.request.operation,
                LifecycleOperation::Create { .. }
            ) {
                continue;
            }
            let needs_advance = if let Some(local) = session.local {
                let record = proj
                    .world
                    .sandbox_record(local.sandbox)
                    .ok_or(JournalError::CorruptStore)?;
                if record.owner != local.owner {
                    return Err(JournalError::CorruptStore);
                }
                !record.terminal
                    && record.phase == core::Phase::Starting
                    && matches!(record.current_operation, Some(operation)
                        if operation.id == local.operation
                            && operation.kind == core::OperationKind::Create)
            } else {
                true
            };
            if needs_advance {
                pending.push(entry.intent.clone());
            }
        }
        Ok(pending)
    }

    pub(crate) fn lifecycle_pending_renewals(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        Ok(inbox
            .sessions
            .iter()
            .filter(|session| !session.terminal)
            .filter_map(|session| {
                session.entries.iter().find(|entry| {
                    entry.intent.accepted_version == session.current_version
                        && entry.applied_deadline.is_none()
                        && matches!(
                            entry.intent.request.operation,
                            LifecycleOperation::Renew { .. }
                        )
                })
            })
            .map(|entry| entry.intent.clone())
            .collect())
    }

    pub(crate) fn lifecycle_session_for_sandbox(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<Option<String>, JournalError> {
        let proj = self.projection()?;
        let Some(inbox) = proj.inbox.as_ref() else {
            return Ok(None);
        };
        Ok(inbox.sessions.iter().find_map(|session| {
            (session.local.is_some_and(|local| local.sandbox == sandbox))
                .then(|| session.id.as_protocol_id().as_str().to_owned())
        }))
    }

    pub(crate) fn lifecycle_session_local_sandbox(
        &self,
        session_id: &SessionId,
    ) -> Result<Option<core::SandboxId>, JournalError> {
        let proj = self.projection()?;
        let Some(inbox) = proj.inbox.as_ref() else {
            return Ok(None);
        };
        Ok(inbox.sessions.iter().find_map(|session| {
            (&session.id == session_id && !session.terminal)
                .then(|| session.local.map(|local| local.sandbox))
                .flatten()
        }))
    }

    pub(crate) fn is_recently_retired_terminal(
        &self,
        result: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        context: &AuthenticatedCenterContext,
    ) -> Result<bool, JournalError> {
        if result.status != sandproof_protocol::lifecycle::TerminalStatus::Cleaned
            || !result.matches_request(&result.request)
            || serde_json::to_vec(result)?.len() > 8192
        {
            return Err(JournalError::Conflict);
        }
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        lifecycle_inbox::authenticated(inbox, &result.request, context)?;
        Ok(inbox
            .lanes
            .iter()
            .any(|lane| lane.last_retired.as_ref() == Some(result)))
    }

    pub(crate) fn try_observe_non_running(
        &self,
        intent: &AcceptedLifecycleIntent,
        context: &AuthenticatedCenterContext,
    ) -> Result<Option<LifecycleCreateObservation>, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        lifecycle_inbox::try_observe_non_running_from_projection(
            &proj.world,
            inbox,
            &proj.lifetimes,
            proj.input_high_water,
            intent,
            context,
        )
    }

    // -------------------------------------------------------------------------
    // WAL Read-Pool detail queries (0 writer lock wait, O(1) cached inbox hit)
    // -------------------------------------------------------------------------

    pub(crate) fn lifecycle_destroy_cleaned(
        &self,
        intent: &AcceptedLifecycleIntent,
        context: &AuthenticatedCenterContext,
    ) -> Result<bool, JournalError> {
        // Fast check on `CommittedProjection` when retired in `last_retired`.
        {
            let proj = self.projection()?;
            let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
            lifecycle_inbox::authenticated(inbox, intent, context)?;
            if !matches!(intent.request.operation, LifecycleOperation::Destroy {}) {
                return Err(JournalError::Conflict);
            }
            if inbox.lanes.iter().any(|lane| {
                lane.last_retired.as_ref().is_some_and(|last| {
                    last.request == *intent
                        && last.status == sandproof_protocol::lifecycle::TerminalStatus::Cleaned
                })
            }) {
                return Ok(true);
            }
        }
        self.with_reader(|tx, proj| {
            let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
            lifecycle_inbox::destroy_cleaned(tx, &proj.world, inbox, intent, context)
        })
    }

    pub(crate) fn lifecycle_ready_candidate<E: HostEvidence + DeserializeOwned>(
        &self,
        intent: &AcceptedLifecycleIntent,
        context: &AuthenticatedCenterContext,
        now_ms: i64,
    ) -> Result<ReadyCandidate, JournalError> {
        self.with_reader(|tx, proj| {
            let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
            lifecycle_inbox::lifecycle_ready_candidate_in_conn::<E>(
                tx,
                proj.namespace(),
                &proj.world,
                inbox,
                intent,
                context,
                now_ms,
            )
        })
    }

    pub(crate) fn finish_lifecycle_ready<E: HostEvidence + DeserializeOwned>(
        &self,
        before: &ReadyCandidate,
        context: &AuthenticatedCenterContext,
        probes: &[Option<WorkReceipt<E>>],
        credential_matches: bool,
        now_ms: i64,
    ) -> Result<LifecycleCreateObservation, JournalError> {
        self.with_reader(|tx, proj| {
            let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
            lifecycle_inbox::finish_lifecycle_ready_in_conn::<E>(
                tx,
                proj.namespace(),
                &proj.world,
                inbox,
                before,
                context,
                probes,
                credential_matches,
                now_ms,
            )
        })
    }

    pub(crate) fn preview_ready_stutter_action(
        &self,
        sandbox: core::SandboxId,
        simulated_world: &core::World,
        excluded_outbox_ids: &[i64],
        excluded_commands: &[core::EffectId],
    ) -> Result<Option<workflow_tx::PreviewStutterAction>, JournalError> {
        self.with_reader(|tx, proj| {
            let has_branch_freeze = lifecycle_inbox::source_work::full::capture_record_in_conn(
                tx,
                &proj.world,
                sandbox,
            )?
            .is_some_and(|record| record.branch_freeze().is_some());
            workflow_tx::preview_ready_stutter_action_in_conn(
                tx,
                proj.namespace(),
                proj.active_host_epoch.as_ref(),
                sandbox,
                simulated_world,
                excluded_outbox_ids,
                excluded_commands,
                has_branch_freeze,
            )
        })
    }

    pub(crate) fn prepare_execution_details(
        &self,
        sandbox: core::SandboxId,
        key: core::OperationKey,
    ) -> Result<PrepareExecutionDetails, crate::AdmissionError> {
        let mut out = None;
        self.with_reader(|tx, proj| {
            let options = admission::read_create_options(tx, proj.namespace(), sandbox).map_err(
                |e| match e {
                    crate::AdmissionError::Journal(j) => j,
                    _ => JournalError::CorruptStore,
                },
            )?;
            let registered =
                data_credentials::snapshot(tx, &proj.world, proj.namespace(), sandbox, true)?;
            let target = lifecycle_inbox::lifecycle_launch_target_in_conn(
                tx,
                &proj.world,
                proj.namespace(),
                proj.inbox.as_deref(),
                key,
            )?;
            out = Some((options, registered, target));
            Ok(())
        })?;
        out.ok_or(crate::AdmissionError::Journal(JournalError::CorruptStore))
    }

    pub(crate) fn check_original_observation_credential(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        original_create: bool,
    ) -> Result<Option<[u8; 32]>, JournalError> {
        self.with_reader(|tx, proj| {
            #[cfg(unix)]
            if original_create
                && super::checkpoint_material::checkpoint_restore_ingress_closed_in_conn(
                    tx, sandbox, generation,
                )?
            {
                return Err(JournalError::Conflict);
            }
            let _ = original_create;
            let cred =
                data_credentials::snapshot(tx, &proj.world, proj.namespace(), sandbox, true)?;
            match cred {
                Some((stored_gen, digest)) if stored_gen == generation => Ok(Some(digest)),
                _ => Ok(None),
            }
        })
    }

    pub(crate) fn lifecycle_restore_observation_work(
        &self,
        intent: &AcceptedLifecycleIntent,
        context: &AuthenticatedCenterContext,
        require_branch_readback: bool,
    ) -> Result<crate::capture::RestoreWorkRequest, JournalError> {
        self.with_reader(|tx, proj| {
            let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
            lifecycle_inbox::source_work::restore::restore_observation_work_in_conn(
                tx,
                &proj.world,
                inbox,
                intent,
                context,
                require_branch_readback,
            )
        })
    }

    pub(crate) fn has_due_startup(&self, now_ms: i64) -> Result<bool, JournalError> {
        if now_ms < 0 {
            return Err(JournalError::UnsupportedInput);
        }
        let proj = self.projection()?;
        for (sandbox, record) in proj.world.sandbox_records() {
            if !record.terminal
                && record.phase == core::Phase::Starting
                && let Some(lifetime) = proj.lifetimes.get(sandbox)
                && lifetime.startup_deadline_ms <= now_ms
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(crate) fn lifecycle_pending_unloads(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let mut pending = Vec::new();
        for s in &inbox.sessions {
            if s.terminal {
                continue;
            }
            let Some(e) = s.entries.iter().find(|e| {
                e.intent.accepted_version == s.current_version
                    && matches!(
                        e.intent.request.operation,
                        LifecycleOperation::Unload { .. }
                    )
                    && e.unload_resolution
                        .as_ref()
                        .is_none_or(|r| r.result().is_none())
            }) else {
                continue;
            };
            if let Some(local) = s.local {
                let row = proj
                    .world
                    .sandbox_record(local.sandbox)
                    .ok_or(JournalError::CorruptStore)?;
                if row.owner != local.owner {
                    return Err(JournalError::CorruptStore);
                }
                if unload_execution_committed_locally(
                    row.terminal,
                    row.phase,
                    row.current_vm.is_some(),
                    row.durable_snapshot.is_some(),
                ) {
                    continue;
                }
            }
            pending.push(e.intent.clone());
        }
        Ok(pending)
    }

    pub(crate) fn lifecycle_pending_resumes(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let mut pending = Vec::new();
        for session in &inbox.sessions {
            if session.terminal || session.refusal.is_some() {
                continue;
            }
            let entry = session
                .entries
                .iter()
                .find(|entry| entry.intent.accepted_version == session.current_version)
                .ok_or(JournalError::CorruptStore)?;
            if !matches!(
                entry.intent.request.operation,
                LifecycleOperation::Resume { .. }
            ) {
                continue;
            }
            let local = session.local.ok_or(JournalError::CorruptStore)?;
            let row = proj
                .world
                .sandbox_record(local.sandbox)
                .ok_or(JournalError::CorruptStore)?;
            if row.owner != local.owner {
                return Err(JournalError::CorruptStore);
            }
            if !row.terminal
                && (entry.local_operation.is_none()
                    || (row.phase == core::Phase::Starting
                        && row.current_operation.is_some_and(|operation| {
                            operation.kind == core::OperationKind::Resume
                                && Some(operation.id) == entry.local_operation
                        })))
            {
                pending.push(entry.intent.clone());
            }
        }
        Ok(pending)
    }

    pub(crate) fn lifecycle_running_idle_policies(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<crate::RunningIdlePolicy>, JournalError> {
        let proj = self.projection()?;
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if inbox.config.node != *node {
            return Err(JournalError::Conflict);
        }
        let mut results = Vec::new();
        for session in &inbox.sessions {
            if session.terminal || session.refusal.is_some() {
                continue;
            }
            let Some(local) = session.local else {
                continue;
            };
            let Some(record) = proj.world.sandbox_record(local.sandbox) else {
                continue;
            };
            if record.phase != core::Phase::Running || record.terminal {
                continue;
            }
            let Some(first) = session.entries.first() else {
                continue;
            };
            let LifecycleOperation::Create { create, .. } = &first.intent.request.operation else {
                continue;
            };
            let Ok(options) = serde_json::from_slice::<CreateOptions>(&create.options) else {
                continue;
            };
            let Some(policy) = options.idle_policy else {
                continue;
            };
            if policy.idle_timeout_ms == 0 {
                continue;
            }
            let has_pending_intent = record.current_operation.is_some_and(|op| {
                matches!(
                    op.status,
                    core::OperationStatus::Pending
                        | core::OperationStatus::OutcomeUnknown
                        | core::OperationStatus::Compensating(_)
                )
            }) || session.entries.iter().any(|entry| {
                entry.intent.accepted_version == session.current_version
                    && match entry.intent.request.operation {
                        LifecycleOperation::Create { .. } | LifecycleOperation::Resume { .. } => {
                            entry.local_operation.is_none()
                        }
                        LifecycleOperation::Unload { .. } => entry
                            .unload_resolution
                            .as_ref()
                            .is_none_or(|r| r.result().is_none()),
                        LifecycleOperation::Destroy {} => true,
                        LifecycleOperation::Renew { .. } => entry.applied_deadline.is_none(),
                    }
            });
            results.push(crate::RunningIdlePolicy {
                session: session.id.clone(),
                policy,
                has_pending_intent,
                generation: record.generation,
                phase_is_running: record.phase == core::Phase::Running,
            });
        }
        Ok(results)
    }

    fn capacity_slots_from_projection(
        proj: &CommittedProjection,
        node: &NodeIdentity,
    ) -> Result<LifecycleCapacitySlots, JournalError> {
        let inbox = proj.inbox.as_ref().ok_or(JournalError::UnsupportedStore)?;
        if inbox.config.node != *node {
            return Err(JournalError::Conflict);
        }
        let physical = bounded::available_positions(&proj.world, &proj.static_config.host)?;
        let unused = inbox
            .lanes
            .iter()
            .filter(|lane| {
                lane.current_window.is_some()
                    && !inbox
                        .sessions
                        .iter()
                        .any(|session| session.retention.slot == lane.slot)
            })
            .count();
        let pending_unmapped_exec = inbox
            .sessions
            .iter()
            .filter(|session| !session.terminal && session.refusal.is_none())
            .filter(|session| {
                session.entries.iter().any(|entry| {
                    entry.intent.accepted_version == session.current_version
                        && match entry.intent.request.operation {
                            LifecycleOperation::Create { .. } => session.local.is_none(),
                            LifecycleOperation::Resume { .. } => entry.local_operation.is_none(),
                            _ => false,
                        }
                })
            })
            .count();
        let unused_u64 = u64::try_from(unused).map_err(|_| JournalError::CorruptStore)?;
        let pending_u64 =
            u64::try_from(pending_unmapped_exec).map_err(|_| JournalError::CorruptStore)?;
        Ok(decide_lifecycle_capacity_slots(
            physical,
            unused_u64,
            pending_u64,
        ))
    }

    pub(crate) fn lifecycle_capacity_slots(
        &self,
        node: &NodeIdentity,
    ) -> Result<(LifecycleCapacitySlots, BoundedHostConfig, String), JournalError> {
        let proj = self.projection()?;
        let slots = Self::capacity_slots_from_projection(&proj, node)?;
        Ok((
            slots,
            proj.static_config.host.clone(),
            proj.static_config.namespace.clone(),
        ))
    }

    pub(crate) fn has_due_work(&self, now_ms: i64) -> Result<bool, AdmissionError> {
        if now_ms < 0 {
            return Err(AdmissionError::InvalidClock);
        }
        let proj = self.projection()?;
        for (sandbox, record) in proj.world.sandbox_records() {
            if let Some(operation) = record.current_operation
                && record.phase == core::Phase::Starting
                && matches!(
                    operation.kind,
                    core::OperationKind::Create | core::OperationKind::Resume
                )
                && matches!(
                    operation.status,
                    core::OperationStatus::Pending | core::OperationStatus::OutcomeUnknown
                )
            {
                let Some(lifetime) = proj.lifetimes.get(sandbox) else {
                    return Ok(true);
                };
                let deadline = if operation.kind == core::OperationKind::Resume {
                    lifetime.deadline_ms.min(lifetime.max_deadline_ms)
                } else {
                    lifetime.startup_deadline_ms
                };
                if deadline <= now_ms {
                    return Ok(true);
                }
            }
            if record.phase != core::Phase::Destroyed {
                let Some(lifetime) = proj.lifetimes.get(sandbox) else {
                    return Ok(true);
                };
                if record.phase == core::Phase::Running && lifetime.deadline_ms <= now_ms {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn lifecycle_capacity_and_usage(
        &self,
        node: &NodeIdentity,
        expected_host: &BoundedHostConfig,
        expected_namespace: &str,
    ) -> Result<(LifecycleCapacitySlots, Resources), CapacityUsageReadError> {
        let mut outcome: Option<
            Result<(LifecycleCapacitySlots, Resources), CapacityUsageReadError>,
        > = None;
        let reader_res = self.with_reader(|tx, proj| {
            let slots = match Self::capacity_slots_from_projection(proj, node) {
                Ok(v) => v,
                Err(err) => {
                    outcome = Some(Err(CapacityUsageReadError::Journal(err)));
                    return Ok(());
                }
            };
            if &proj.static_config.host != expected_host
                || proj.static_config.namespace != expected_namespace
            {
                outcome = Some(Err(CapacityUsageReadError::ConfigChanged));
                return Ok(());
            }
            match admission_usage::usage(tx, proj.namespace(), &proj.world, core::TenantId(0), true)
            {
                Ok((global, _)) => outcome = Some(Ok((slots, global))),
                Err(err) => outcome = Some(Err(CapacityUsageReadError::Admission(err))),
            }
            Ok(())
        });
        if let Err(err) = reader_res {
            return Err(CapacityUsageReadError::Journal(err));
        }
        outcome.unwrap_or(Err(CapacityUsageReadError::Journal(
            JournalError::CorruptStore,
        )))
    }

    pub(crate) fn pending_lifecycle_material_sandboxes(
        &self,
    ) -> Result<Vec<core::SandboxId>, JournalError> {
        {
            let proj = self.projection()?;
            if proj.inbox.is_none() || !proj.has_source_work {
                return Ok(Vec::new());
            }
        }
        self.with_reader(|tx, proj| {
            if proj.inbox.is_none() {
                return Ok(Vec::new());
            }
            lifecycle_inbox::source_work::pending_material_sandboxes_in_conn(tx, &proj.world)
        })
    }

    pub(crate) fn host_slot_release_pinned(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<bool, JournalError> {
        self.with_reader(|tx, proj| {
            bounded::host_slot_release_pinned_in_conn(tx, &proj.world, proj.namespace(), sandbox)
        })
    }
}
