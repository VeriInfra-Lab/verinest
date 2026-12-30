//! Volatile replay memo under the controller's single-writer lease. Only a
//! confirmed commit publishes a candidate; the durable recovery image stays the oracle.
use super::storage;
use crate::JournalError;
use rusqlite::{Connection, Transaction, TransactionBehavior};
use sandbox_controller_core::World;
use std::{cell::RefCell, ops::Deref};

mod memo;
mod sqlite_io;

#[derive(Clone)]
pub(super) struct StaticStoreConfig {
    pub(super) maintenance: super::checkpoint::MaintenanceConfig,
    pub(super) host: super::BoundedHostConfig,
    pub(super) namespace: String,
}

pub(super) struct CommittedWorld {
    value: RefCell<Option<World>>,
    // Cached immutable store config/namespace, invalidated on `invalidate()`
    // and whenever `PRAGMA data_version` changes.
    static_config: RefCell<Option<StaticStoreConfig>>,
    // Cached validated lifecycle inbox keyed by connection `total_changes()`.
    // Invalidated on every local transaction boundary and whenever
    // `PRAGMA data_version` or `CommittedWorld::invalidate` detects a change.
    verified_inbox: RefCell<Option<(u64, Option<super::lifecycle_inbox::Inbox>)>>,
    // Cached verified immutable `sandbox_create_options` sandbox IDs paired
    // with `verified_inbox`'s `total_changes()`.
    verified_options: RefCell<Option<(u64, std::collections::BTreeSet<u64>)>>,
    // Cached incremental SQLite row/byte usage keyed by connection `total_changes()`.
    // Full-table scans remain on cold boot, `audit`, and cache misses/misses after rollback.
    sql_usage_memo: RefCell<Option<super::capacity::SqlUsageSnapshot>>,
    // Cached conservative checkpoint encoded size memo keyed by `total_changes()`.
    candidate_memo: RefCell<Option<super::checkpoint::CandidateSizeMemo>>,
    // Cached `controller_inputs` tail summary keyed by `total_changes()`.
    tail_summary: RefCell<Option<super::checkpoint::TailSummary>>,
    // SQLite changes this connection-local value on another connection's
    // commit, including edits to old rows or SQL-only projections. It is not
    // a lease or an adversarial database-integrity/security mechanism.
    data_version: i64,
}

fn data_version(connection: &Connection) -> Result<i64, JournalError> {
    Ok(connection.query_row("PRAGMA data_version", (), |row| row.get(0))?)
}

impl CommittedWorld {
    pub(super) fn new(connection: &Connection, world: World) -> Result<Self, JournalError> {
        Ok(Self {
            value: RefCell::new(Some(world)),
            static_config: RefCell::new(None),
            verified_inbox: RefCell::new(None),
            verified_options: RefCell::new(None),
            sql_usage_memo: RefCell::new(None),
            candidate_memo: RefCell::new(None),
            tail_summary: RefCell::new(None),
            data_version: data_version(connection)?,
        })
    }

    pub(super) fn static_config(
        &self,
        connection: &Connection,
    ) -> Result<StaticStoreConfig, JournalError> {
        if let Some(cached) = self.static_config.borrow().as_ref() {
            return Ok(cached.clone());
        }
        let maintenance =
            super::checkpoint::config(connection)?.ok_or(JournalError::UnsupportedStore)?;
        let host = super::bounded::config(connection)?.ok_or(JournalError::CorruptStore)?;
        let namespace = super::checkpoint::namespace(connection)?;
        let loaded = StaticStoreConfig {
            maintenance,
            host,
            namespace,
        };
        *self.static_config.borrow_mut() = Some(loaded.clone());
        Ok(loaded)
    }

    pub(super) fn tail_summary(
        &self,
        total_changes: u64,
    ) -> Option<super::checkpoint::TailSummary> {
        self.tail_summary
            .borrow()
            .filter(|tail| tail.total_changes == total_changes)
    }

    pub(super) fn set_tail_summary(&self, tail: super::checkpoint::TailSummary) {
        *self.tail_summary.borrow_mut() = Some(tail);
    }

    pub(super) fn check_identity(&self, connection: &Connection) -> Result<(), JournalError> {
        match data_version(connection) {
            Ok(version) if version == self.data_version => Ok(()),
            result => {
                self.invalidate();
                result.and(Err(JournalError::CorruptStore))
            }
        }
    }

    pub(super) fn ensure_ready(&self, connection: &Connection) -> Result<(), JournalError> {
        if !connection.is_autocommit() {
            self.invalidate();
            return Err(JournalError::CorruptStore);
        }
        self.check_identity(connection)?;
        if self.value.borrow().is_none() {
            let world = storage::load_world(connection)?;
            self.check_identity(connection)?;
            *self.value.borrow_mut() = Some(world);
        }
        Ok(())
    }

    pub(super) fn world(&self, connection: &Connection) -> Result<World, JournalError> {
        self.ensure_ready(connection)?;
        self.value
            .borrow()
            .clone()
            .ok_or(JournalError::CorruptStore)
    }

    pub(super) fn with_world<R>(
        &self,
        connection: &Connection,
        f: impl FnOnce(&World) -> R,
    ) -> Result<R, JournalError> {
        self.ensure_ready(connection)?;
        let guard = self.value.borrow();
        let world = guard.as_ref().ok_or(JournalError::CorruptStore)?;
        Ok(f(world))
    }

    pub(super) fn invalidate_inbox(&self) {
        *self.verified_inbox.borrow_mut() = None;
        *self.verified_options.borrow_mut() = None;
    }

    pub(super) fn invalidate_sql_usage(&self) {
        *self.sql_usage_memo.borrow_mut() = None;
    }

    pub(super) fn invalidate(&self) {
        *self.value.borrow_mut() = None;
        *self.static_config.borrow_mut() = None;
        *self.verified_inbox.borrow_mut() = None;
        *self.verified_options.borrow_mut() = None;
        *self.sql_usage_memo.borrow_mut() = None;
        *self.candidate_memo.borrow_mut() = None;
        *self.tail_summary.borrow_mut() = None;
    }

    pub(super) fn verified_inbox(
        &self,
        connection: &Connection,
        world: &World,
    ) -> Result<Option<super::lifecycle_inbox::Inbox>, JournalError> {
        if !connection.is_autocommit() {
            self.invalidate();
            return Err(JournalError::CorruptStore);
        }
        self.check_identity(connection)?;
        let changes = connection.total_changes();
        {
            let guard = self.verified_inbox.borrow();
            if let Some((cached_changes, inbox)) = guard.as_ref()
                && *cached_changes == changes
            {
                return Ok(inbox.clone());
            }
        }
        let tx = connection.unchecked_transaction()?;
        self.check_identity(&tx)?;
        let inbox = super::lifecycle_inbox::validate_and_load(&tx, world)?;
        self.check_identity(&tx)?;
        tx.commit()?;
        let after_changes = connection.total_changes();
        if after_changes == changes {
            *self.verified_inbox.borrow_mut() = Some((after_changes, inbox.clone()));
        } else {
            self.invalidate_inbox();
        }
        Ok(inbox)
    }

    #[cfg(test)]
    pub(super) fn has_verified_inbox(&self) -> bool {
        self.verified_inbox.borrow().is_some()
    }
}

#[derive(Clone)]
enum PendingInbox {
    Unverified,
    Verified(Option<Box<super::lifecycle_inbox::Inbox>>),
}

pub(super) struct WorldTransaction<'a> {
    transaction: Option<Transaction<'a>>,
    committed: &'a CommittedWorld,
    candidate: RefCell<Option<World>>,
    commit_timing: Option<CommitTiming>,
    pub(super) input_start: u64,
    start_changes: u64,
    non_inbox_changes: std::cell::Cell<u64>,
    static_config: Option<StaticStoreConfig>,
    pending_sql_usage: Option<super::capacity::SqlUsageSnapshot>,
    pending_candidate_memo: Option<super::checkpoint::CandidateSizeMemo>,
    pending_tail_summary: Option<super::checkpoint::TailSummary>,
    pending_verified_inbox: PendingInbox,
    pending_verified_options: std::collections::BTreeSet<u64>,
}

#[derive(Default)]
struct CommitTiming {
    started: Option<std::time::Instant>,
    candidate: std::time::Duration,
    inbox: std::time::Duration,
    capacity: std::time::Duration,
    tx: std::time::Duration,
}

fn timing_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("SANDPROOF_TIMING_LOG").is_some_and(|v| v == "1"))
}

fn log_commit_timing(timing: Option<CommitTiming>, commit_started: Option<std::time::Instant>) {
    let Some(timing) = timing else {
        return;
    };
    let Some(started) = timing.started else {
        return;
    };
    let commit = commit_started.map_or(std::time::Duration::ZERO, |s| s.elapsed());
    let total_ms = started.elapsed().as_secs_f64() * 1000.0;
    if total_ms >= 5.0 {
        eprintln!(
            "[sandproof-timing] stage=sqlite_commit candidate_ms={:.2} inbox_ms={:.2} capacity_ms={:.2} tx_ms={:.2} commit_ms={:.2} total_ms={total_ms:.2}",
            timing.candidate.as_secs_f64() * 1000.0,
            timing.inbox.as_secs_f64() * 1000.0,
            timing.capacity.as_secs_f64() * 1000.0,
            timing.tx.as_secs_f64() * 1000.0,
            commit.as_secs_f64() * 1000.0,
        );
    }
}

struct RestoreCandidate<'a> {
    slot: &'a RefCell<Option<World>>,
    value: Option<World>,
}

impl Drop for RestoreCandidate<'_> {
    fn drop(&mut self) {
        if let Some(value) = self.value.take() {
            *self.slot.borrow_mut() = Some(value);
        }
    }
}

// Only value transfer lives here. The memo core selects None versus the
// original candidate and decides when each operation occurs. No RefCell guard
// survives a database callback; the original reentrant read behavior is kept.
struct TransactionCells<'a> {
    committed: &'a RefCell<Option<World>>,
    candidate: &'a RefCell<Option<World>>,
}

impl memo::Cells<World> for TransactionCells<'_> {
    fn set_committed(&mut self, value: Option<World>) {
        *self.committed.borrow_mut() = value;
    }

    fn take_candidate(&mut self) -> Option<World> {
        self.candidate.borrow_mut().take()
    }
}

// The owner stays the same across the existing read-only validations. This
// interface exposes their first-error order, not a replacement validator model.
pub(super) trait CommitEffects {
    fn validate_candidate(&mut self) -> Result<(), JournalError>;
    fn validate_inbox(&mut self) -> Result<(), JournalError>;
    fn validate_capacity(&mut self) -> Result<(), JournalError>;
    fn validate_transaction(&mut self) -> Result<(), JournalError>;
    fn finish_commit(self) -> Result<(), JournalError>;
}

pub(super) fn validate_then_commit_using<E: CommitEffects>(
    mut transaction: E,
) -> Result<(), JournalError> {
    transaction.validate_candidate()?;
    transaction.validate_inbox()?;
    transaction.validate_capacity()?;
    transaction.validate_transaction()?;
    transaction.finish_commit()
}

impl<'a> WorldTransaction<'a> {
    pub(super) fn begin(
        connection: &'a mut Connection,
        committed: &'a CommittedWorld,
    ) -> Result<Self, JournalError> {
        let world = committed.world(connection)?;
        let pre_changes = connection.total_changes();
        let saved_usage = committed
            .sql_usage_memo
            .borrow()
            .as_ref()
            .filter(|snap| snap.total_changes == pre_changes)
            .cloned();
        let saved_candidate = committed
            .candidate_memo
            .borrow()
            .filter(|memo| memo.total_changes == pre_changes);
        let saved_tail = committed.tail_summary(pre_changes);
        let saved_inbox = committed
            .verified_inbox
            .borrow()
            .as_ref()
            .filter(|(c, _)| *c == pre_changes)
            .map(|(_, inbox)| inbox.clone());
        let saved_options = committed
            .verified_options
            .borrow()
            .as_ref()
            .filter(|(c, _)| *c == pre_changes)
            .map(|(_, opts)| opts.clone());
        committed.invalidate_inbox();
        super::checkpoint::prepare_write(connection, &world, committed)?;
        let transaction = connection.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let after_prepare_changes = transaction.total_changes();
        if after_prepare_changes == pre_changes {
            if let Some(usage) = saved_usage {
                *committed.sql_usage_memo.borrow_mut() = Some(usage);
            }
            if let Some(memo) = saved_candidate {
                *committed.candidate_memo.borrow_mut() = Some(memo);
            }
            if let Some(tail) = saved_tail {
                *committed.tail_summary.borrow_mut() = Some(tail);
            }
            if let Some(inbox) = saved_inbox {
                *committed.verified_inbox.borrow_mut() = Some((pre_changes, inbox));
            }
            if let Some(opts) = saved_options {
                *committed.verified_options.borrow_mut() = Some((pre_changes, opts));
            }
        } else {
            committed.invalidate_sql_usage();
            *committed.candidate_memo.borrow_mut() = None;
            *committed.tail_summary.borrow_mut() = None;
        }
        let input_start = super::allocators::input_high_water(&transaction)?;
        Self::from_started_transaction(transaction, committed, input_start, world)
    }

    pub(super) fn from_started_transaction(
        transaction: Transaction<'a>,
        committed: &'a CommittedWorld,
        input_start: u64,
        world: World,
    ) -> Result<Self, JournalError> {
        let start_changes = transaction.total_changes();
        let static_config = committed.static_config.borrow().clone();
        let pending_sql_usage = committed
            .sql_usage_memo
            .borrow()
            .as_ref()
            .filter(|snap| snap.total_changes == start_changes)
            .cloned();
        let pending_candidate_memo = committed
            .candidate_memo
            .borrow()
            .filter(|memo| memo.total_changes == start_changes);
        let pending_tail_summary = committed.tail_summary(start_changes);
        let pending_verified_inbox = committed
            .verified_inbox
            .borrow()
            .as_ref()
            .filter(|(c, _)| *c == start_changes)
            .map_or(PendingInbox::Unverified, |(_, inbox)| {
                PendingInbox::Verified(inbox.clone().map(Box::new))
            });
        let pending_verified_options = committed
            .verified_options
            .borrow()
            .as_ref()
            .filter(|(c, _)| *c == start_changes)
            .map(|(_, opts)| opts.clone())
            .unwrap_or_default();
        committed.invalidate_inbox();
        let guard = Self {
            input_start,
            start_changes,
            non_inbox_changes: std::cell::Cell::new(0),
            transaction: Some(transaction),
            committed,
            candidate: RefCell::new(Some(world)),
            commit_timing: None,
            static_config,
            pending_sql_usage,
            pending_candidate_memo,
            pending_tail_summary,
            pending_verified_inbox,
            pending_verified_options,
        };
        // Check again under BEGIN IMMEDIATE to close the external-writer gap.
        committed.check_identity(&guard)?;
        Ok(guard)
    }

    pub(super) fn cached_static_config(&self) -> Option<&StaticStoreConfig> {
        self.static_config.as_ref()
    }

    pub(super) fn note_checkpoint_written(&mut self) {
        self.pending_tail_summary = None;
    }

    pub(super) fn world(&self) -> World {
        self.candidate
            .borrow()
            .as_ref()
            .expect("live candidate")
            .clone()
    }

    /// Record SQL row changes known to touch only non-inbox/non-source-work
    /// tables so `validate_inbox()` can skip re-reading and re-SHA256ing
    /// unchanged `controller_lifecycle_inbox` and `controller_source_work*` rows.
    pub(super) fn note_non_inbox_changes(&self, delta: u64) {
        self.non_inbox_changes
            .set(self.non_inbox_changes.get().saturating_add(delta));
    }

    // Called only after storage::apply appended the accepted input and all
    // projections/actions. Every input in a multi-input transaction advances.
    pub(super) fn advance(&self, world: World) {
        *self.candidate.borrow_mut() = Some(world);
    }

    pub(super) fn execute_inbox_update(
        &mut self,
        statement: &str,
        bytes: &[u8],
        digest: &[u8],
    ) -> Result<usize, JournalError> {
        let Some(transaction) = &mut self.transaction else {
            panic!("live transaction");
        };
        Ok(sqlite_io::execute_blobs(
            transaction,
            statement,
            bytes,
            digest,
        )?)
    }

    fn with_candidate_world<R>(
        &mut self,
        f: impl FnOnce(&Connection, &World) -> Result<R, JournalError>,
    ) -> Result<R, JournalError> {
        let transaction = self.transaction.as_ref().expect("live transaction");
        let world = self.candidate.borrow_mut().take().expect("live candidate");
        let guard = RestoreCandidate {
            slot: &self.candidate,
            value: Some(world),
        };
        f(transaction, guard.value.as_ref().expect("live candidate"))
    }

    pub(super) fn commit(mut self) -> Result<(), JournalError> {
        if timing_enabled() {
            self.commit_timing = Some(CommitTiming {
                started: Some(std::time::Instant::now()),
                ..CommitTiming::default()
            });
        }
        validate_then_commit_using(self)
    }

    fn commit_with(
        mut self,
        commit: impl FnOnce(Transaction<'a>) -> rusqlite::Result<()>,
    ) -> Result<(), JournalError> {
        self.committed.invalidate_inbox();
        self.committed.invalidate_sql_usage();
        *self.committed.candidate_memo.borrow_mut() = None;
        *self.committed.tail_summary.borrow_mut() = None;
        let next_usage = self.pending_sql_usage.take();
        let next_candidate = self.pending_candidate_memo.take();
        let next_tail = self.pending_tail_summary.take();
        let next_inbox =
            std::mem::replace(&mut self.pending_verified_inbox, PendingInbox::Unverified);
        let next_options = std::mem::take(&mut self.pending_verified_options);
        let mut cells = TransactionCells {
            committed: &self.committed.value,
            candidate: &self.candidate,
        };
        let result = memo::commit_with(&mut self.transaction, &mut cells, commit);
        if result.is_ok() {
            if let Some(usage) = next_usage {
                let changes = usage.total_changes;
                *self.committed.sql_usage_memo.borrow_mut() = Some(usage);
                if let PendingInbox::Verified(inbox) = next_inbox {
                    *self.committed.verified_inbox.borrow_mut() =
                        Some((changes, inbox.map(|b| *b)));
                    *self.committed.verified_options.borrow_mut() = Some((changes, next_options));
                }
            }
            if let Some(memo) = next_candidate {
                *self.committed.candidate_memo.borrow_mut() = Some(memo);
            }
            if let Some(tail) = next_tail {
                *self.committed.tail_summary.borrow_mut() = Some(tail);
            }
        } else {
            self.committed.invalidate_inbox();
            self.committed.invalidate_sql_usage();
            *self.committed.candidate_memo.borrow_mut() = None;
            *self.committed.tail_summary.borrow_mut() = None;
        }
        result
    }
}

impl<'a> CommitEffects for WorldTransaction<'a> {
    fn validate_candidate(&mut self) -> Result<(), JournalError> {
        let started = self
            .commit_timing
            .as_ref()
            .map(|_| std::time::Instant::now());
        let delta_changes = self
            .transaction
            .as_ref()
            .expect("live transaction")
            .total_changes()
            .saturating_sub(self.start_changes);
        let prior = self.pending_candidate_memo.take();
        let static_config = self.static_config.clone();
        let result = self.with_candidate_world(|tx, world| {
            let cached = static_config
                .as_ref()
                .map(|c| (&c.maintenance, &c.host, c.namespace.as_str()));
            super::checkpoint::validate_candidate_commit(tx, world, prior, delta_changes, cached)
        });
        let result = match result {
            Ok(next_memo) => {
                self.pending_candidate_memo = Some(next_memo);
                Ok(())
            }
            Err(error) => {
                self.pending_candidate_memo = None;
                Err(error)
            }
        };
        if let (Some(timing), Some(started)) = (&mut self.commit_timing, started) {
            timing.candidate = started.elapsed();
        }
        result
    }

    fn validate_inbox(&mut self) -> Result<(), JournalError> {
        let started = self
            .commit_timing
            .as_ref()
            .map(|_| std::time::Instant::now());
        let current_changes = self
            .transaction
            .as_ref()
            .expect("live transaction")
            .total_changes();
        let delta = current_changes.saturating_sub(self.start_changes);
        let untracked = delta.saturating_sub(self.non_inbox_changes.get());
        let mut verified_options = std::mem::take(&mut self.pending_verified_options);
        let cached_ns = self.static_config.as_ref().map(|c| c.namespace.clone());
        let result = if untracked == 0
            && let PendingInbox::Verified(ref cached) = self.pending_verified_inbox.clone()
        {
            match cached {
                Some(inbox) => self.with_candidate_world(|tx, world| {
                    super::lifecycle_inbox::validate_cached_with_options(
                        tx,
                        world,
                        inbox,
                        cached_ns.as_deref(),
                        Some(&mut verified_options),
                    )
                }),
                None => Ok(()),
            }
        } else {
            verified_options.clear();
            let loaded = self.with_candidate_world(|tx, world| {
                super::lifecycle_inbox::validate_and_load_with_options(
                    tx,
                    world,
                    cached_ns.as_deref(),
                    &mut verified_options,
                )
            });
            match loaded {
                Ok(inbox) => {
                    self.pending_verified_inbox = PendingInbox::Verified(inbox.map(Box::new));
                    Ok(())
                }
                Err(error) => {
                    self.pending_verified_inbox = PendingInbox::Unverified;
                    verified_options.clear();
                    Err(error)
                }
            }
        };
        self.pending_verified_options = verified_options;
        if let (Some(timing), Some(started)) = (&mut self.commit_timing, started) {
            timing.inbox = started.elapsed();
        }
        result
    }

    fn validate_capacity(&mut self) -> Result<(), JournalError> {
        let started = self
            .commit_timing
            .as_ref()
            .map(|_| std::time::Instant::now());
        let delta_changes = self
            .transaction
            .as_ref()
            .expect("live transaction")
            .total_changes()
            .saturating_sub(self.start_changes);
        let prior_snapshot = self.pending_sql_usage.take();
        let static_config = self.static_config.clone();
        let result = self.with_candidate_world(|tx, world| {
            let cached = static_config
                .as_ref()
                .map(|c| (&c.maintenance, &c.host, c.namespace.as_str()));
            super::capacity::validate_commit(tx, world, prior_snapshot, delta_changes, cached)
        });
        let result = match result {
            Ok(next_snapshot) => {
                self.pending_sql_usage = Some(next_snapshot);
                Ok(())
            }
            Err(error) => {
                self.pending_sql_usage = None;
                Err(error)
            }
        };
        if let (Some(timing), Some(started)) = (&mut self.commit_timing, started) {
            timing.capacity = started.elapsed();
        }
        result
    }

    fn validate_transaction(&mut self) -> Result<(), JournalError> {
        let started = self
            .commit_timing
            .as_ref()
            .map(|_| std::time::Instant::now());
        let result = super::checkpoint::validate_transaction(self);
        if let Ok((tx_count, tx_bytes)) = result
            && let Some(prior) = self.pending_tail_summary.take()
            && let Some(tx_ref) = self.transaction.as_ref()
        {
            self.pending_tail_summary = Some(super::checkpoint::TailSummary {
                total_changes: tx_ref.total_changes(),
                deleted_through: prior.deleted_through,
                input_cut: prior.input_cut,
                input_high_water: prior.input_high_water.saturating_add(tx_count),
                count: prior.count.saturating_add(tx_count),
                bytes: prior.bytes.saturating_add(tx_bytes),
            });
        } else {
            self.pending_tail_summary = None;
        }
        if let (Some(timing), Some(started)) = (&mut self.commit_timing, started) {
            timing.tx = started.elapsed();
        }
        result.map(|_| ())
    }

    fn finish_commit(mut self) -> Result<(), JournalError> {
        let timing = self.commit_timing.take();
        let commit_started = timing.as_ref().map(|_| std::time::Instant::now());
        #[cfg(test)]
        if let Some(durable) = COMMIT_FAILURE.with(std::cell::Cell::take) {
            let result = self.commit_with(|transaction| {
                if durable {
                    transaction.commit()?;
                } else {
                    transaction.rollback()?;
                }
                Err(rusqlite::Error::InvalidQuery)
            });
            log_commit_timing(timing, commit_started);
            return result;
        }
        let result = self.commit_with(|transaction: Transaction<'a>| transaction.commit());
        log_commit_timing(timing, commit_started);
        result
    }
}

impl<'a> Deref for WorldTransaction<'a> {
    type Target = Transaction<'a>;

    fn deref(&self) -> &Self::Target {
        self.transaction.as_ref().expect("live transaction")
    }
}

impl Drop for WorldTransaction<'_> {
    fn drop(&mut self) {
        if self.transaction.is_some() {
            self.committed.invalidate_inbox();
            self.committed.invalidate_sql_usage();
            *self.committed.candidate_memo.borrow_mut() = None;
            *self.committed.tail_summary.borrow_mut() = None;
        }
        let mut cells = TransactionCells {
            committed: &self.committed.value,
            candidate: &self.candidate,
        };
        memo::rollback_if_live(&mut self.transaction, &mut cells, |transaction| {
            transaction.rollback()
        });
    }
}

// A test-only lost commit reply, with both durable outcomes. Production has
// no injectable branch and does not reinterpret post-commit crash hooks.
#[cfg(test)]
thread_local! {
    static COMMIT_FAILURE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(super) fn fail_next_commit(durable: bool) {
    COMMIT_FAILURE.with(|slot| {
        assert!(slot.replace(Some(durable)).is_none());
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn with_candidate_world_restores_candidate_on_error_and_panic() {
        let dir = tempfile::TempDir::new().unwrap();
        let path = dir.path().join("controller.db");
        let mut journal =
            crate::controller::tests_support::open(&path, "0123456789abcdef").unwrap();
        let expected_world = journal.world().unwrap();
        let mut tx =
            WorldTransaction::begin(&mut journal.journal.connection, &journal.committed_world)
                .unwrap();
        let err = tx.with_candidate_world(|_, world| -> Result<(), JournalError> {
            assert_eq!(world, &expected_world);
            Err(JournalError::MaintenanceCapacity)
        });
        assert!(matches!(err, Err(JournalError::MaintenanceCapacity)));
        assert_eq!(tx.world(), expected_world);

        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = tx.with_candidate_world(|_, _| -> Result<(), JournalError> {
                panic!("simulated callback panic")
            });
        }));
        assert!(panicked.is_err());
        assert_eq!(tx.world(), expected_world);
    }

    #[test]
    fn foreign_commit_between_sql_commit_and_publication_cannot_be_absorbed() {
        let dir = tempfile::TempDir::new().unwrap();
        let path = dir.path().join("controller.db");
        let mut journal =
            crate::controller::tests_support::open(&path, "0123456789abcdef").unwrap();
        let external = Connection::open(&path).unwrap();
        let tx = WorldTransaction::begin(&mut journal.journal.connection, &journal.committed_world)
            .unwrap();
        tx.execute("CREATE TABLE test_own_write(id INTEGER)", [])
            .unwrap();
        tx.commit_with(|tx| {
            tx.commit()?;
            external.execute(
                "UPDATE controller_meta SET namespace='fedcba9876543210'",
                [],
            )?;
            Ok(())
        })
        .unwrap();
        assert!(matches!(journal.world(), Err(JournalError::CorruptStore)));
        assert!(matches!(
            journal.has_template_registry(),
            Err(JournalError::CorruptStore)
        ));
    }
}
