//! Admission-owned lifetime leases for a bounded retained lifecycle graph.
//! Unknown work keeps its lease. No identity is allocated until an input is
//! actually appended; reservations are counters, not holes in the replay log.
use super::{allocators, bounded, checkpoint, identity};
use crate::JournalError;
use rusqlite::{Connection, Transaction, params};
use sandbox_controller_core as core;
use serde::{Deserialize, Serialize};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

// V1 has one create and at most one terminal kill. The command union is opening
// fence, prepare, network, file-policy, activate, terminal fence, abort-prepare, stop, VM
// cleanup and slot cleanup. Every logical effect has DEFAULT_RETRY_LIMIT retries.
const LOGICAL: u64 = 10;
const ATTEMPTS: u64 = LOGICAL * (core::DEFAULT_RETRY_LIMIT + 1);
const RECEIPTS: u64 = ATTEMPTS * 2; // first unknown + one conclusive observation
const RECORDS: u64 = 11 + LOGICAL + ATTEMPTS;
const REFERENCES: u64 = 2 * ATTEMPTS + 4 + 2;
const POLICY_COPIES: u64 = 3 + 1 + 1 + 1 + 3 * (core::DEFAULT_RETRY_LIMIT + 1);
// Per attempt: dispatch, timeout, worker observation and acknowledgement.
// Per logical: retries and final failure. Four possible stopped activations;
// six scheduler inputs; create/kill/compensate; three publications; Bind,
// BeginRelease, ConfirmRelease, Retire and retirement's expiry input.
const INPUTS: u64 = 4 * ATTEMPTS
    + LOGICAL * core::DEFAULT_RETRY_LIMIT
    + LOGICAL
    + (core::DEFAULT_RETRY_LIMIT + 1)
    + 6
    + 3
    + 3
    + 5
    + 2 // one RpcTimeout per operation
    + 2; // transferable expiry input credit for each possible retained result
// One sandbox, two operations, attempts, receipts, logical keys, lifetime,
// options, release witness, operation cursor, reservation, private anchor,
// data credential digest, and fork snapshot pin. Each accepted object reserves
// its future digest row.
const SQL_ROWS: u64 = 1 + 2 + ATTEMPTS + RECEIPTS + LOGICAL + 7 + 1;
// Scalar schema envelope: no V1 row/reference has more than 64 scalar fields,
// a field name longer than 32 bytes, or an integer wider than 20 digits. Allow
// 6 punctuation bytes per field: 64*(32+20+6) < 4096. Policies are counted apart.
const SCALAR_BYTES: u64 = 4096;
const OPTIONS_BYTES: u64 = crate::CreateOptions::MAX_ENCODED_BYTES as u64;

struct Graph {
    logical: u64,
    attempts: u64,
    receipts: u64,
    records: u64,
    references: u64,
    policy_copies: u64,
    inputs: u64,
    sql_rows: u64,
    operations: u64,
}
fn single_pause_graph() -> Graph {
    // The one-pause profile adds fence/freeze/seal/register/stop and the
    // original-VM continuation Activate (the final kill has a later epoch).
    // Reserve all retries, including a stopped activation, before create.
    let logical = LOGICAL + 6;
    let attempts = logical * (core::DEFAULT_RETRY_LIMIT + 1);
    let receipts = attempts * 2;
    Graph {
        logical,
        attempts,
        receipts,
        records: RECORDS + (logical - LOGICAL) + (attempts - ATTEMPTS) + 3,
        references: REFERENCES + 2 * (attempts - ATTEMPTS) + 8,
        policy_copies: POLICY_COPIES,
        inputs: INPUTS
            + 4 * (attempts - ATTEMPTS)
            + (logical - LOGICAL) * (core::DEFAULT_RETRY_LIMIT + 1)
            + 16
            + (core::DEFAULT_RETRY_LIMIT + 1) // continuation activation retirement
            + 2, // exact original-continue prepare and publish inputs
        sql_rows: SQL_ROWS
            + (attempts - ATTEMPTS)
            + (receipts - RECEIPTS)
            + (logical - LOGICAL)
            + 1,
        operations: 3,
    }
}

// A three-operation deployment retains the original graph plus continuation.
// For N >= 4, each additional native operation receives a whole baseline
// graph. Its 16 logical actions dominate the <=8 new actions per operation:
// 16*(N-2) >= 8*N. Attempts/receipts/inputs and row/scalar/policy copies scale
// together; no unused retry credit is silently reclaimed from old operations.
// Each of N plans can retain N VM and N slot references, so those two arrays
// get a separate quadratic charge rather than an assumed linear bound.
fn graph(policy: &checkpoint::MaintenanceConfig) -> Result<Graph, JournalError> {
    let n = policy.max_operations_per_sandbox;
    if !(3..=128).contains(&n) {
        return Err(JournalError::UnsupportedStore);
    }
    let base = single_pause_graph();
    let factor = n - 2;
    let plan_refs = if n == 3 { 0 } else { mul(2, mul(n, n)?)? };
    Ok(Graph {
        logical: mul(base.logical, factor)?,
        attempts: mul(base.attempts, factor)?,
        receipts: mul(base.receipts, factor)?,
        records: mul(base.records, factor)?,
        references: add(mul(base.references, factor)?, plan_refs)?,
        policy_copies: mul(base.policy_copies, factor)?,
        inputs: mul(base.inputs, factor)?,
        sql_rows: mul(base.sql_rows, factor)?,
        operations: n,
    })
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapacityConfig {
    pub max_live_sandboxes: u64,
    pub max_sql_rows: u64,
    pub max_sql_bytes: u64,
    pub max_sql_value_bytes: u64,
    pub max_receipt_bytes: u64,
    pub max_transaction_inputs: u64,
    /// Encoded input bytes in one atomic reducer transaction. SQL mutation
    /// pages separately fit the database-page/WAL bound with spilling disabled.
    pub max_transaction_bytes: u64,
    pub max_database_bytes: u64,
    pub max_wal_bytes: u64,
    pub max_shm_bytes: u64,
    pub checkpoint_scratch_bytes: u64,
    /// Controller DB, WAL, SHM and checkpoint scratch only. Deployment VM/
    /// template/artifact quotas compose separately; this allocates no disk.
    pub max_online_storage_bytes: u64,
}

fn read(row: &rusqlite::Row<'_>, index: usize) -> rusqlite::Result<u64> {
    let value: i64 = row.get(index)?;
    u64::try_from(value).map_err(|_| rusqlite::Error::IntegralValueOutOfRange(index, value))
}
fn sql(value: u64) -> Result<i64, JournalError> {
    i64::try_from(value).map_err(|_| JournalError::MaintenanceCapacity)
}
fn add(a: u64, b: u64) -> Result<u64, JournalError> {
    a.checked_add(b).ok_or(JournalError::MaintenanceCapacity)
}
fn mul(a: u64, b: u64) -> Result<u64, JournalError> {
    a.checked_mul(b).ok_or(JournalError::MaintenanceCapacity)
}

impl CapacityConfig {
    pub(super) fn validate(
        &self,
        policy: &checkpoint::MaintenanceConfig,
    ) -> Result<(), JournalError> {
        let values = [
            self.max_live_sandboxes,
            self.max_sql_rows,
            self.max_sql_bytes,
            self.max_sql_value_bytes,
            self.max_receipt_bytes,
            self.max_transaction_inputs,
            self.max_transaction_bytes,
            self.max_database_bytes,
            self.max_wal_bytes,
            self.max_shm_bytes,
            self.checkpoint_scratch_bytes,
            self.max_online_storage_bytes,
        ];
        if invalid_capacity_values(values)
            || self.max_transaction_inputs < 4
            || self.max_transaction_inputs > policy.max_tail_inputs
            || self.max_transaction_bytes
                < mul(self.max_transaction_inputs, policy.max_input_bytes)?
            || self.max_transaction_bytes > policy.max_tail_bytes
            || policy.max_input_bytes < SCALAR_BYTES + 9
            || self.max_sql_value_bytes < {
                let computed = add(mul(3, policy.max_input_bytes)?, SCALAR_BYTES)?;
                let options = 2 * OPTIONS_BYTES + SCALAR_BYTES;
                if computed > options {
                    computed
                } else {
                    options
                }
            }
            || self.max_receipt_bytes < add(policy.max_input_bytes, SCALAR_BYTES)?
            || self.max_receipt_bytes > self.max_sql_value_bytes
            || self.checkpoint_scratch_bytes < mul(2, policy.max_checkpoint_bytes)?
            || add(
                add(
                    add(self.max_database_bytes, self.max_wal_bytes)?,
                    self.max_shm_bytes,
                )?,
                self.checkpoint_scratch_bytes,
            )? > self.max_online_storage_bytes
        {
            return Err(JournalError::UnsupportedStore);
        }
        Ok(())
    }
}

pub(super) fn config(connection: &Connection) -> Result<Option<CapacityConfig>, JournalError> {
    config_using(&mut checkpoint::StandardConfigRead { connection })
}

pub(super) fn config_using<E: checkpoint::ReadConfigEffects>(
    effects: &mut E,
) -> Result<Option<CapacityConfig>, JournalError> {
    let policy = checkpoint::config_using(effects)?.ok_or(JournalError::UnsupportedStore)?;
    Ok(Some(policy.capacity.ok_or(JournalError::UnsupportedStore)?))
}

pub(super) fn configure(
    tx: &Transaction<'_>,
    world: &core::World,
    policy: &checkpoint::MaintenanceConfig,
) -> Result<(), JournalError> {
    let cap = policy
        .capacity
        .as_ref()
        .ok_or(JournalError::UnsupportedStore)?;
    cap.validate(policy)?;
    validate_host(
        &bounded::config(tx)?.ok_or(JournalError::UnsupportedStore)?,
        policy,
    )?;
    if !world.sandbox_records().is_empty() {
        return Err(JournalError::UnsupportedStore);
    }
    tx.execute_batch("CREATE TABLE controller_capacity_reservations(sandbox_id TEXT PRIMARY KEY REFERENCES sandboxes(sandbox_id) DEFERRABLE INITIALLY DEFERRED, policy_entries INTEGER NOT NULL, policy_bytes INTEGER NOT NULL, input_left INTEGER NOT NULL, effect_left INTEGER NOT NULL, outbox_left INTEGER NOT NULL, receipt_left INTEGER NOT NULL);")?;
    let (initial, _) = sql_usage(tx, cap, policy)?;
    if add(initial.rows, graph(policy)?.sql_rows)? > cap.max_sql_rows
        || add(initial.bytes, sql_lease(policy, cap)?)? > cap.max_sql_bytes
    {
        return Err(JournalError::UnsupportedStore);
    }
    Ok(())
}

pub(super) fn validate_host(
    host: &super::BoundedHostConfig,
    policy: &checkpoint::MaintenanceConfig,
) -> Result<(), JournalError> {
    let cap = policy
        .capacity
        .as_ref()
        .ok_or(JournalError::UnsupportedStore)?;
    let base = add(
        add(1, host.maintenance.max_host_slots)?,
        host.maintenance.windows.max_open_windows(),
    )?;
    // Fresh SQL: five full-width global cursors (31 kind bytes + 100 decimal
    // bytes), controller meta (32), two config row IDs (16), GC row (16), and
    // the singleton data-credential fence (16).
    let fixed_sql = add(
        add(211, serde_json::to_vec(host)?.len() as u64)?,
        add(
            serde_json::to_vec(policy)?.len() as u64,
            mul(host.maintenance.max_host_slots, SCALAR_BYTES)?,
        )?,
    )?;
    if host.console_policy != Some(super::ConsolePolicy::Discard)
        || host.maintenance.max_retained_results < graph(policy)?.operations
        || policy.max_records < add(base, graph(policy)?.records)?
        || policy.max_references < graph(policy)?.references
        || policy.max_checkpoint_bytes
            < mul(
                base + 6 + graph(policy)?.records + graph(policy)?.references + 2,
                SCALAR_BYTES,
            )? + graph(policy)?.policy_copies * 9
        || cap.max_sql_rows
            < add(
                graph(policy)?.sql_rows + 10,
                host.maintenance.max_host_slots,
            )?
        || cap.max_sql_bytes < add(fixed_sql, sql_lease(policy, cap)?)?
    {
        return Err(JournalError::UnsupportedStore);
    }
    Ok(())
}

/// No external writer is permitted. External readers must release snapshots
/// before the next write. A busy checkpoint fails before BEGIN/host dispatch.
/// `cache_spill=OFF` bounds one transaction to one WAL frame per database page.
pub(super) fn prepare_connection(
    connection: &Connection,
    policy: &checkpoint::MaintenanceConfig,
) -> Result<(), JournalError> {
    let cap = policy
        .capacity
        .as_ref()
        .ok_or(JournalError::UnsupportedStore)?;
    let size: u64 = connection.query_row("PRAGMA page_size", [], |row| read(row, 0))?;
    let pages = cap.max_database_bytes / size;
    let current: u64 = connection.query_row("PRAGMA page_count", [], |row| read(row, 0))?;
    // The current controller schema has <=4 B-trees per table (table plus
    // <=3 indexes). Per row/tree allow a leaf and an internal page, and allow
    // overflow bytes twice (SQLite overflow has a four-byte next-page link).
    // Two checkpoint images and a covered prefix plus tail are separate.
    let logical = add(
        cap.max_sql_bytes,
        add(
            mul(2, policy.max_checkpoint_bytes)?,
            mul(2, policy.max_tail_bytes)?,
        )?,
    )?;
    let rows = add(cap.max_sql_rows, add(mul(2, policy.max_tail_inputs)?, 2)?)?;
    let minimum_database = add(mul(8, logical)?, mul(add(mul(8, rows)?, 64)?, size)?)?;
    // FULL synchronous may pad with copies of the final frame up to the VFS
    // sector boundary when POWERSAFE_OVERWRITE is unavailable. SQLite caps
    // xSectorSize at 65536; reserve one additional frame for rounding.
    let frame = add(size, 24)?;
    let wal = add(add(32, mul(pages, frame)?)?, add(65536, frame)?)?;
    // The first wal-index region holds 4062 frames, later ones 4096. Charging
    // every region at the smaller occupancy conservatively bounds -shm too.
    let frames = wal.div_ceil(frame);
    let shm = mul(frames.div_ceil(4062).max(1), 32768)?;
    if mul(pages, size)? < minimum_database
        || pages == 0
        || current > pages
        || wal > cap.max_wal_bytes
        || shm > cap.max_shm_bytes
    {
        return Err(JournalError::UnsupportedStore);
    }
    connection.pragma_update(None, "max_page_count", sql(pages)?)?;
    connection.execute_batch(
        "PRAGMA temp_store=MEMORY; PRAGMA cache_spill=OFF; PRAGMA wal_autocheckpoint=0;",
    )?;
    connection.pragma_update(None, "journal_size_limit", sql(cap.max_wal_bytes)?)?;
    let effective: u64 = connection.query_row("PRAGMA max_page_count", [], |row| read(row, 0))?;
    let temp: i64 = connection.query_row("PRAGMA temp_store", [], |row| row.get(0))?;
    let spill: i64 = connection.query_row("PRAGMA cache_spill", [], |row| row.get(0))?;
    let auto: i64 = connection.query_row("PRAGMA wal_autocheckpoint", [], |row| row.get(0))?;
    if effective != pages || temp != 2 || spill != 0 || auto != 0 {
        return Err(JournalError::UnsupportedStore);
    }

    truncate_wal(connection)
}

pub(super) fn truncate_wal(connection: &Connection) -> Result<(), JournalError> {
    let (busy, frames, done): (i64, i64, i64) =
        connection.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |row| {
            Ok((row.get(0)?, row.get(1)?, row.get(2)?))
        })?;
    if busy != 0 || frames != done {
        return Err(JournalError::MaintenanceCapacity);
    }
    Ok(())
}

/// WAL checkpoint tracking state so `PASSIVE` checkpoints trigger on new bytes
/// written since the last completed checkpoint instead of a sticky `-wal` `st_size`,
/// and `wal_hdr_restarts` tracks writer-initiated operations that rewrite the
/// shared-memory `WalIndexHdr` (e.g., `PRAGMA wal_checkpoint(TRUNCATE)` or
/// `finish_commit`) without necessarily changing `connection.total_changes()`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct WalCheckpointState {
    pub(super) bytes_since_checkpoint: u64,
    pub(super) last_wal_size: u64,
    pub(super) wal_hdr_restarts: u64,
}

pub(super) fn note_wal_hdr_restart(state: &Cell<WalCheckpointState>) {
    let mut cur = state.get();
    cur.wal_hdr_restarts = cur.wal_hdr_restarts.wrapping_add(1);
    state.set(cur);
}

fn wal_file_len(path: Option<&str>) -> u64 {
    path.filter(|p| !p.is_empty())
        .and_then(|p| std::fs::metadata(format!("{p}-wal")).ok())
        .map_or(0, |meta| meta.len())
}

pub(super) fn record_wal_commit(
    state: &Cell<WalCheckpointState>,
    db_path: Option<&str>,
    effective_delta_changes: u64,
) {
    let wal_size = wal_file_len(db_path);
    let mut cur = state.get();
    let growth = wal_size.saturating_sub(cur.last_wal_size);
    // Even when SQLite reuses preallocated WAL extents in place without growing
    // `st_size`, account for at least one page per changed row so `PASSIVE`
    // checkpointing runs periodically on sustained workloads.
    let floor = effective_delta_changes.saturating_mul(4096);
    cur.bytes_since_checkpoint = cur.bytes_since_checkpoint.saturating_add(growth.max(floor));
    cur.last_wal_size = wal_size;
    state.set(cur);
}

/// Non-blocking `PRAGMA wal_checkpoint(PASSIVE)` invoked only when new bytes
/// written since the last completed checkpoint reach a fraction of `max_wal_bytes`
/// (or when `-wal` approaches `max_wal_bytes`). Avoids sticky per-commit
/// checkpoints once `-wal` has grown past threshold, and returns
/// `Err(JournalError::MaintenanceCapacity)` if pinned readers let `-wal`
/// approach `cap.max_wal_bytes`.
pub(super) fn passive_checkpoint_if_needed(
    connection: &Connection,
    cap: &CapacityConfig,
    state: &Cell<WalCheckpointState>,
) -> Result<(), JournalError> {
    let wal_size = wal_file_len(connection.path());
    if wal_size == 0 {
        return Ok(());
    }
    let threshold = (cap.max_wal_bytes / 4).clamp(1024 * 1024, 64 * 1024 * 1024);
    let reserve_margin = (cap.max_wal_bytes / 8).clamp(65_536 + 4120, 32 * 1024 * 1024);
    let hard_guard = cap.max_wal_bytes.saturating_sub(reserve_margin);
    let mut cur = state.get();
    let growth = wal_size.saturating_sub(cur.last_wal_size);
    if growth > 0 {
        cur.bytes_since_checkpoint = cur.bytes_since_checkpoint.saturating_add(growth);
        cur.last_wal_size = wal_size;
        state.set(cur);
    }
    if cur.bytes_since_checkpoint < threshold && wal_size < hard_guard {
        return Ok(());
    }
    let (busy, log_frames, done_frames): (i64, i64, i64) =
        connection.query_row("PRAGMA wal_checkpoint(PASSIVE)", [], |row| {
            Ok((row.get(0)?, row.get(1)?, row.get(2)?))
        })?;
    let after_wal_size = wal_file_len(connection.path());
    if busy == 0 && log_frames == done_frames {
        state.set(WalCheckpointState {
            bytes_since_checkpoint: 0,
            last_wal_size: after_wal_size,
            wal_hdr_restarts: cur.wal_hdr_restarts,
        });
        return Ok(());
    }
    let page_size: u64 = connection.query_row("PRAGMA page_size", [], |row| read(row, 0))?;
    let frame = add(page_size, 24)?;
    let log_u64 = u64::try_from(log_frames.max(0)).unwrap_or(0);
    let uncheckpointed_bytes = 32_u64.saturating_add(log_u64.saturating_mul(frame));
    if after_wal_size >= hard_guard || uncheckpointed_bytes >= hard_guard {
        return Err(JournalError::MaintenanceCapacity);
    }
    // Pinned reader with ample WAL headroom: back off to half-threshold so we
    // don't re-enter PASSIVE on every subsequent commit while the reader exits.
    state.set(WalCheckpointState {
        bytes_since_checkpoint: threshold / 2,
        last_wal_size: after_wal_size,
        wal_hdr_restarts: cur.wal_hdr_restarts,
    });
    Ok(())
}

/// Best-effort idle WAL checkpoint for background `Maintenance`. Runs
/// `RESTART` to fold frames back into the main DB and reset the WAL offset
/// without shrinking the file on every idle tick (keeping extents preallocated
/// avoids repeated filesystem `i_size` metadata `fdatasync`s on direct-I/O
/// filesystems); runs `TRUNCATE` only when the WAL file exceeds half of
/// `max_wal_bytes`. Concurrent readers (`busy != 0`) are tolerated instead of
/// failing with `MaintenanceCapacity`.
pub(super) fn checkpoint_wal_idle(
    connection: &Connection,
    state: &Cell<WalCheckpointState>,
) -> Result<(), JournalError> {
    let restart: (i64, i64, i64) =
        connection.query_row("PRAGMA wal_checkpoint(RESTART)", [], |row| {
            Ok((row.get(0)?, row.get(1)?, row.get(2)?))
        })?;
    if restart.0 == 0 && restart.1 > 0 {
        let should_truncate = config(connection)?
            .map(|cap| cap.max_wal_bytes / 2)
            .and_then(|limit| {
                connection
                    .path()
                    .filter(|path| !path.is_empty())
                    .and_then(|path| std::fs::metadata(format!("{path}-wal")).ok())
                    .map(|meta| meta.len() >= limit)
            })
            .unwrap_or(false);
        if should_truncate {
            // `PRAGMA wal_checkpoint(TRUNCATE)` invokes SQLite `walRestartHdr`,
            // which updates `WalIndexHdr` in SHM and bumps peer `PRAGMA data_version`
            // without changing `connection.total_changes()`. Record the restart so
            // `ExclusiveJournalGuard` advances `published_commit_gen` cleanly.
            note_wal_hdr_restart(state);
            let _ = connection.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, i64>(1)?,
                    row.get::<_, i64>(2)?,
                ))
            });
        }
        let wal_hdr_restarts = state.get().wal_hdr_restarts;
        state.set(WalCheckpointState {
            bytes_since_checkpoint: 0,
            last_wal_size: wal_file_len(connection.path()),
            wal_hdr_restarts,
        });
    } else if restart.0 == 0 {
        let wal_hdr_restarts = state.get().wal_hdr_restarts;
        state.set(WalCheckpointState {
            bytes_since_checkpoint: 0,
            last_wal_size: wal_file_len(connection.path()),
            wal_hdr_restarts,
        });
    }
    Ok(())
}

fn policy_size(policy: &core::NetworkPolicy) -> Result<(u64, u64), JournalError> {
    let entries = match policy {
        core::NetworkPolicy::DenyAll => 0,
        core::NetworkPolicy::StaticAllowlist(values) => values.len(),
        core::NetworkPolicy::Ipv4 {
            allow_out,
            deny_out,
            ..
        } => allow_out.len() + deny_out.len(),
    };
    Ok((entries as u64, serde_json::to_vec(policy)?.len() as u64))
}

pub(super) fn admit(
    tx: &Transaction<'_>,
    request: &core::CreateRequest,
) -> Result<(), JournalError> {
    let cap = config(tx)?.ok_or(JournalError::UnsupportedStore)?;
    if request.operation.0 == u64::MAX {
        return Err(JournalError::IdentifierExhausted);
    }
    let count: u64 = tx.query_row(
        "SELECT count(*) FROM controller_capacity_reservations",
        [],
        |row| read(row, 0),
    )?;
    if count >= cap.max_live_sandboxes {
        return Err(JournalError::MaintenanceCapacity);
    }
    let (entries, bytes) = policy_size(&request.policy)?;
    let policy = checkpoint::config(tx)?.ok_or(JournalError::CorruptStore)?;
    if add(bytes, SCALAR_BYTES)? > policy.max_input_bytes {
        return Err(JournalError::MaintenanceCapacity);
    }
    let namespace: String = tx.query_row(
        "SELECT namespace FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    tx.execute(
        "INSERT INTO controller_capacity_reservations VALUES(?1,?2,?3,?4,?5,?6,?7)",
        params![
            identity::sandbox_id(&namespace, request.sandbox)?.as_str(),
            sql(entries)?,
            sql(bytes)?,
            sql(graph(&policy)?.inputs)?,
            sql(graph(&policy)?.logical)?,
            sql(graph(&policy)?.attempts)?,
            sql(graph(&policy)?.receipts)?
        ],
    )?;
    Ok(())
}

pub(super) fn cursors(tx: &Connection) -> Result<[u64; 4], JournalError> {
    Ok([
        allocators::read(tx, "input", "")?,
        allocators::read(tx, "effect", "")?,
        allocators::read(tx, "outbox", "")?,
        allocators::read(tx, "receipt", "")?,
    ])
}

/// Only new native operations consume history positions. Replays, retries,
/// compensation and scheduler progress keep the already reserved graph.
pub(super) fn require_operation_room(
    connection: &Connection,
    world: &core::World,
    key: core::OperationKey,
    kind: core::OperationKind,
) -> Result<(), JournalError> {
    if world.operation_record(key).is_some() {
        return Ok(());
    }
    let policy = checkpoint::config(connection)?.ok_or(JournalError::UnsupportedStore)?;
    let used = world
        .operation_records()
        .iter()
        .filter(|(k, _)| k.sandbox == key.sandbox)
        .count() as u64;
    let next = add(used, 1)?;
    if next > policy.max_operations_per_sandbox
        || kind != core::OperationKind::Kill && next == policy.max_operations_per_sandbox
    {
        return Err(JournalError::MaintenanceCapacity);
    }
    Ok(())
}

pub(super) fn spend(
    tx: &Transaction<'_>,
    sandbox: core::SandboxId,
    before: [u64; 4],
) -> Result<(), JournalError> {
    config(tx)?.ok_or(JournalError::UnsupportedStore)?;
    let now = cursors(tx)?;
    let namespace: String = tx.query_row(
        "SELECT namespace FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    let delta: Vec<u64> = now
        .into_iter()
        .zip(before)
        .map(|(n, b)| n.checked_sub(b).ok_or(JournalError::CorruptStore))
        .collect::<Result<_, _>>()?;
    let changed = tx.execute("UPDATE controller_capacity_reservations SET input_left=input_left-?2,effect_left=effect_left-?3,outbox_left=outbox_left-?4,receipt_left=receipt_left-?5 WHERE sandbox_id=?1 AND input_left>=?2 AND effect_left>=?3 AND outbox_left>=?4 AND receipt_left>=?5",params![identity::sandbox_id(&namespace,sandbox)?.as_str(),sql(delta[0])?,sql(delta[1])?,sql(delta[2])?,sql(delta[3])?])?;
    if changed != 1 {
        return Err(JournalError::MaintenanceCapacity);
    }
    Ok(())
}

pub(super) fn retire(
    tx: &Transaction<'_>,
    namespace: &str,
    sandbox: core::SandboxId,
) -> Result<(), JournalError> {
    config(tx)?.ok_or(JournalError::UnsupportedStore)?;
    if tx.execute(
        "DELETE FROM controller_capacity_reservations WHERE sandbox_id=?1",
        [identity::sandbox_id(namespace, sandbox)?.as_str()],
    )? != 1
    {
        return Err(JournalError::CorruptStore);
    }
    Ok(())
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
struct SqlUsage {
    rows: u64,
    bytes: u64,
}
impl SqlUsage {
    fn push(&mut self, bytes: u64) -> Result<(), JournalError> {
        self.rows = add(self.rows, 1)?;
        self.bytes = add(self.bytes, bytes)?;
        Ok(())
    }

    fn checked_add(self, other: Self) -> Result<Self, JournalError> {
        Ok(Self {
            rows: add(self.rows, other.rows)?,
            bytes: add(self.bytes, other.bytes)?,
        })
    }

    fn checked_sub(self, other: Self) -> Result<Self, JournalError> {
        Ok(Self {
            rows: self
                .rows
                .checked_sub(other.rows)
                .ok_or(JournalError::CorruptStore)?,
            bytes: self
                .bytes
                .checked_sub(other.bytes)
                .ok_or(JournalError::CorruptStore)?,
        })
    }
}

/// Exact tracked mutation summary passed from `WorldTransaction` into
/// `validate_commit` so incremental capacity accounting stays byte-for-byte
/// identical to a full-DB `sql_usage()` scan with zero heuristics or drift.
pub(super) struct CommitUsageDelta<'a> {
    pub(super) effective_delta_changes: u64,
    pub(super) tracked_sql_changes: u64,
    pub(super) needs_full_rescan: bool,
    pub(super) touched_sandboxes: &'a BTreeSet<String>,
    pub(super) touched_unowned_tables: &'a BTreeSet<&'static str>,
}

/// Cached exact `SQLite` usage baseline keyed by `connection.total_changes()`
/// and `PRAGMA schema_version`. Invalidated whenever `PRAGMA data_version`
/// changes, DDL executes, or a rollback/error occurs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SqlUsageSnapshot {
    pub(super) total_changes: u64,
    schema_version: i64,
    total: SqlUsage,
    owned: BTreeMap<String, SqlUsage>,
    owned_effect_keys: BTreeMap<String, SqlUsage>,
    effect_keys_count: u64,
    effect_hwm: i64,
    owned_receipt_history: BTreeMap<String, SqlUsage>,
    receipt_history_count: u64,
    receipt_hwm: i64,
    unowned: BTreeMap<String, SqlUsage>,
    sandbox_id_tables: Vec<String>,
}

fn quote_ident(name: &str) -> String {
    name.replace('"', "\"\"")
}

fn table_columns(connection: &Connection, quoted_table: &str) -> Result<Vec<String>, JournalError> {
    let statement = connection.prepare(&format!("SELECT * FROM \"{quoted_table}\" LIMIT 0"))?;
    Ok(statement
        .column_names()
        .into_iter()
        .map(str::to_owned)
        .collect())
}

fn column_size_expr(column: &str) -> String {
    let quoted = quote_ident(column);
    format!(
        "CASE typeof(\"{quoted}\") WHEN 'null' THEN 0 WHEN 'integer' THEN 8 WHEN 'real' THEN 8 WHEN 'blob' THEN length(\"{quoted}\") ELSE length(CAST(\"{quoted}\" AS BLOB)) END"
    )
}

fn column_payload_size_expr(column: &str) -> String {
    let quoted = quote_ident(column);
    format!(
        "CASE typeof(\"{quoted}\") WHEN 'text' THEN length(CAST(\"{quoted}\" AS BLOB)) WHEN 'blob' THEN length(\"{quoted}\") ELSE 0 END"
    )
}

fn is_inbox_table(table: &str) -> bool {
    matches!(
        table,
        "controller_lifecycle_inbox" | "controller_source_work" | "controller_source_work_records"
    )
}

struct SqlUsageAcc<'a> {
    namespace: &'a str,
    outbox: &'a BTreeMap<i64, String>,
    cap: &'a CapacityConfig,
    policy: &'a checkpoint::MaintenanceConfig,
    total: SqlUsage,
    owned: BTreeMap<String, SqlUsage>,
    owned_effect_keys: BTreeMap<String, SqlUsage>,
    effect_keys_count: u64,
    effect_hwm: i64,
    owned_receipt_history: BTreeMap<String, SqlUsage>,
    receipt_history_count: u64,
    receipt_hwm: i64,
    unowned: BTreeMap<String, SqlUsage>,
    sandbox_id_tables: Vec<String>,
}

fn sql_usage_legacy_table(
    connection: &Connection,
    table: &str,
    quoted: &str,
    acc: &mut SqlUsageAcc<'_>,
) -> Result<(), JournalError> {
    let mut statement = connection.prepare(&format!("SELECT * FROM \"{quoted}\""))?;
    let columns = statement
        .column_names()
        .into_iter()
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let sandbox_col = columns.iter().position(|name| name == "sandbox_id");
    if sandbox_col.is_some() {
        acc.sandbox_id_tables.push(table.to_owned());
    }
    let mut rows = statement.query([])?;
    while let Some(row) = rows.next()? {
        let mut bytes = row_bytes(row, columns.len(), acc.cap)?;
        if table == "template_publications" {
            let index = columns
                .iter()
                .position(|name| name == "record_json")
                .ok_or(JournalError::CorruptStore)?;
            let encoded = row
                .get_ref(index)?
                .as_blob()
                .map_err(|_| JournalError::CorruptStore)?;
            let future = publication_bytes(acc.policy, acc.cap, encoded)?;
            bytes = add(bytes - encoded.len() as u64, future)?;
        }
        if table == "controller_id_highwaters" {
            let length = row.get::<_, String>(2)?.len() as u64;
            if length > 20 {
                return Err(JournalError::CorruptStore);
            }
            bytes = add(bytes - length, 20)?;
        }
        if table == "controller_host_slots" {
            continue; // value sizes enforced above; fixed global lease added below
        }
        acc.total.push(bytes)?;
        let identity_key = if let Some(index) = sandbox_col {
            Some(row.get::<_, String>(index)?)
        } else if table == "controller_effect_keys" {
            let id: i64 = row.get(0)?;
            acc.effect_hwm = acc.effect_hwm.max(id);
            acc.effect_keys_count = add(acc.effect_keys_count, 1)?;
            let value: core::LogicalEffectId = serde_json::from_slice(
                row.get_ref(1)?
                    .as_blob()
                    .map_err(|_| JournalError::CorruptStore)?,
            )?;
            let sb = identity::sandbox_id(acc.namespace, value.command.sandbox())?
                .as_str()
                .to_owned();
            acc.owned_effect_keys
                .entry(sb.clone())
                .or_default()
                .push(bytes)?;
            Some(sb)
        } else if table == "controller_id_highwaters" && row.get::<_, String>(0)? == "operation" {
            Some(
                identity::sandbox_id(
                    acc.namespace,
                    core::SandboxId(allocators::decode(&row.get::<_, String>(1)?)?),
                )?
                .as_str()
                .to_owned(),
            )
        } else {
            None
        };
        if let Some(identity_key) = identity_key {
            acc.owned.entry(identity_key).or_default().push(bytes)?;
        } else {
            acc.unowned
                .entry(table.to_owned())
                .or_default()
                .push(bytes)?;
        }
    }
    Ok(())
}

struct SizedTablePlan {
    col_count: usize,
    receipt_col_idx: Option<usize>,
    sql_query: String,
    sandbox_idx: Option<usize>,
    receipt_outbox_idx: Option<usize>,
    receipt_seq_idx: Option<usize>,
    inbox_cols: Option<(usize, usize, Option<usize>)>,
}

fn build_sized_table_plan(
    table: &str,
    quoted: &str,
    columns: &[String],
) -> Result<SizedTablePlan, JournalError> {
    let col_count = columns.len();
    let receipt_col_idx = columns.iter().position(|name| name == "receipt_json");
    let mut projection: Vec<String> = columns.iter().map(|c| column_size_expr(c)).collect();
    let sandbox_idx = columns
        .iter()
        .position(|name| name == "sandbox_id")
        .map(|_| {
            let idx = projection.len();
            projection.push("\"sandbox_id\"".to_owned());
            idx
        });
    let (receipt_outbox_idx, receipt_seq_idx) = if table == "controller_receipt_history" {
        let col0 = quote_ident(columns.first().ok_or(JournalError::CorruptStore)?);
        let col1 = quote_ident(columns.get(1).ok_or(JournalError::CorruptStore)?);
        let outbox_idx = projection.len();
        projection.push(format!("\"{col1}\""));
        let seq_idx = projection.len();
        projection.push(format!("\"{col0}\""));
        (Some(outbox_idx), Some(seq_idx))
    } else {
        (None, None)
    };
    let inbox_cols = if is_inbox_table(table) {
        let col1 = quote_ident(columns.get(1).ok_or(JournalError::CorruptStore)?);
        let col3 = quote_ident(columns.get(3).ok_or(JournalError::CorruptStore)?);
        let is_blob_idx = projection.len();
        projection.push(format!(
            "CASE WHEN typeof(\"{col1}\")='blob' THEN 1 ELSE 0 END"
        ));
        let reserve_idx = projection.len();
        projection.push(format!("\"{col3}\""));
        let null_work_key_idx = if matches!(
            table,
            "controller_source_work" | "controller_source_work_records"
        ) && col_count == 5
        {
            let col4 = quote_ident(&columns[4]);
            let idx = projection.len();
            projection.push(format!("CASE WHEN \"{col4}\" IS NULL THEN 1 ELSE 0 END"));
            Some(idx)
        } else {
            None
        };
        Some((is_blob_idx, reserve_idx, null_work_key_idx))
    } else {
        None
    };
    Ok(SizedTablePlan {
        col_count,
        receipt_col_idx,
        sql_query: format!("SELECT {} FROM \"{quoted}\"", projection.join(",")),
        sandbox_idx,
        receipt_outbox_idx,
        receipt_seq_idx,
        inbox_cols,
    })
}

fn eval_sized_row(
    table: &str,
    row: &rusqlite::Row<'_>,
    plan: &SizedTablePlan,
    cap: &CapacityConfig,
) -> Result<u64, JournalError> {
    let mut bytes = 0_u64;
    let mut col1_len = 0_u64;
    for index in 0..plan.col_count {
        let size_i64: i64 = row.get(index)?;
        let size = u64::try_from(size_i64).map_err(|_| JournalError::CorruptStore)?;
        let limit = if plan.receipt_col_idx == Some(index) {
            cap.max_receipt_bytes
        } else {
            cap.max_sql_value_bytes
        };
        if size > limit {
            return Err(JournalError::MaintenanceCapacity);
        }
        if index == 1 {
            col1_len = size;
        }
        bytes = add(bytes, size)?;
    }
    if let Some((is_blob_idx, reserve_idx, null_work_key_idx)) = plan.inbox_cols {
        let is_blob: i64 = row.get(is_blob_idx)?;
        if is_blob != 1 {
            return Err(JournalError::CorruptStore);
        }
        let reserve: i64 = row.get(reserve_idx)?;
        bytes = match table {
            "controller_lifecycle_inbox" => super::lifecycle_inbox::charged_bytes_from_sizes(
                bytes, col1_len, true, reserve, cap,
            )?,
            "controller_source_work" | "controller_source_work_records" => {
                let has_null_work_key = match null_work_key_idx {
                    Some(idx) => row.get::<_, i64>(idx)? == 1,
                    None => false,
                };
                super::lifecycle_inbox::source_work::charged_bytes_from_sizes(
                    bytes,
                    col1_len,
                    true,
                    reserve,
                    has_null_work_key,
                    cap,
                )?
            }
            _ => bytes,
        };
    }
    Ok(bytes)
}

fn sql_usage_sized_table(
    connection: &Connection,
    table: &str,
    quoted: &str,
    acc: &mut SqlUsageAcc<'_>,
) -> Result<(), JournalError> {
    let columns = table_columns(connection, quoted)?;
    let plan = build_sized_table_plan(table, quoted, &columns)?;
    if plan.sandbox_idx.is_some() {
        acc.sandbox_id_tables.push(table.to_owned());
    }
    let mut statement = connection.prepare(&plan.sql_query)?;
    let mut rows = statement.query([])?;
    while let Some(row) = rows.next()? {
        let bytes = eval_sized_row(table, row, &plan, acc.cap)?;
        if table == "controller_host_slots" {
            continue; // value sizes enforced above; fixed global lease added below
        }
        acc.total.push(bytes)?;
        let identity_key = if let Some(index) = plan.sandbox_idx {
            Some(row.get::<_, String>(index)?)
        } else if let Some(index) = plan.receipt_outbox_idx {
            if let Some(seq_idx) = plan.receipt_seq_idx {
                let seq: i64 = row.get(seq_idx)?;
                acc.receipt_hwm = acc.receipt_hwm.max(seq);
            }
            acc.receipt_history_count = add(acc.receipt_history_count, 1)?;
            let sb = acc.outbox.get(&row.get::<_, i64>(index)?).cloned();
            if let Some(sb_ref) = &sb {
                acc.owned_receipt_history
                    .entry(sb_ref.clone())
                    .or_default()
                    .push(bytes)?;
            }
            sb
        } else {
            None
        };
        if let Some(identity_key) = identity_key {
            acc.owned.entry(identity_key).or_default().push(bytes)?;
        } else {
            acc.unowned
                .entry(table.to_owned())
                .or_default()
                .push(bytes)?;
        }
    }
    Ok(())
}

// Borrow SQLite values only after checking their lengths. No ORDER BY/temp
// sorting is needed. All tables are bounded, including SQL-only registry rows.
fn sql_usage_detailed(
    connection: &Connection,
    cap: &CapacityConfig,
    policy: &checkpoint::MaintenanceConfig,
) -> Result<SqlUsageSnapshot, JournalError> {
    let schema_version: i64 =
        connection.query_row("PRAGMA schema_version", [], |row| row.get(0))?;
    let mut tables = connection.prepare("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' AND name NOT IN ('controller_inputs','controller_checkpoint')")?;
    let names = tables
        .query_map([], |row| row.get::<_, String>(0))?
        .collect::<Result<Vec<_>, _>>()?;
    let mut outbox = BTreeMap::<i64, String>::new();
    {
        let mut q = connection.prepare("SELECT id,sandbox_id FROM outbox")?;
        for row in q.query_map([], |row| {
            Ok((row.get::<_, i64>(0)?, row.get::<_, String>(1)?))
        })? {
            let (id, sandbox) = row?;
            outbox.insert(id, sandbox);
        }
    }
    let namespace: String = connection.query_row(
        "SELECT namespace FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    let mut acc = SqlUsageAcc {
        namespace: &namespace,
        outbox: &outbox,
        cap,
        policy,
        total: SqlUsage::default(),
        owned: BTreeMap::new(),
        owned_effect_keys: BTreeMap::new(),
        effect_keys_count: 0,
        effect_hwm: 0,
        owned_receipt_history: BTreeMap::new(),
        receipt_history_count: 0,
        receipt_hwm: 0,
        unowned: BTreeMap::new(),
        sandbox_id_tables: Vec::new(),
    };
    for table in names {
        let quoted = quote_ident(&table);
        if matches!(
            table.as_str(),
            "template_publications" | "controller_effect_keys" | "controller_id_highwaters"
        ) {
            sql_usage_legacy_table(connection, &table, &quoted, &mut acc)?;
        } else {
            sql_usage_sized_table(connection, &table, &quoted, &mut acc)?;
        }
    }
    let host = bounded::config(connection)?.ok_or(JournalError::CorruptStore)?;
    acc.total.rows = add(acc.total.rows, host.maintenance.max_host_slots)?;
    acc.total.bytes = add(
        acc.total.bytes,
        mul(host.maintenance.max_host_slots, SCALAR_BYTES)?,
    )?;
    Ok(SqlUsageSnapshot {
        total_changes: connection.total_changes(),
        schema_version,
        total: acc.total,
        owned: acc.owned,
        owned_effect_keys: acc.owned_effect_keys,
        effect_keys_count: acc.effect_keys_count,
        effect_hwm: acc.effect_hwm,
        owned_receipt_history: acc.owned_receipt_history,
        receipt_history_count: acc.receipt_history_count,
        receipt_hwm: acc.receipt_hwm,
        unowned: acc.unowned,
        sandbox_id_tables: acc.sandbox_id_tables,
    })
}

fn sql_usage(
    connection: &Connection,
    cap: &CapacityConfig,
    policy: &checkpoint::MaintenanceConfig,
) -> Result<(SqlUsage, BTreeMap<String, SqlUsage>), JournalError> {
    let snap = sql_usage_detailed(connection, cap, policy)?;
    Ok((snap.total, snap.owned))
}

fn row_bytes(
    row: &rusqlite::Row<'_>,
    columns: usize,
    cap: &CapacityConfig,
) -> Result<u64, JournalError> {
    let mut bytes = 0;
    for index in 0..columns {
        let size = match row.get_ref(index)? {
            rusqlite::types::ValueRef::Null => 0,
            rusqlite::types::ValueRef::Integer(_) | rusqlite::types::ValueRef::Real(_) => 8,
            rusqlite::types::ValueRef::Text(value) | rusqlite::types::ValueRef::Blob(value) => {
                value.len() as u64
            }
        };
        if size > cap.max_sql_value_bytes {
            return Err(JournalError::MaintenanceCapacity);
        }
        bytes = add(bytes, size)?;
    }
    Ok(bytes)
}

fn publication_bytes(
    policy: &checkpoint::MaintenanceConfig,
    cap: &CapacityConfig,
    encoded: &[u8],
) -> Result<u64, JournalError> {
    let mut value: crate::template_registry::Publication = serde_json::from_slice(encoded)?;
    value.validation_certificate = None;
    value.state = crate::template_registry::PublicationState::Checking;
    value.checked = false;
    value.validation_sandbox = Some(u64::MAX);
    value.failure = Some(crate::template_registry::PublicationFailure::ValidationRejected);
    value.free_bytes = u64::MAX;
    let baseline = serde_json::to_vec(&value)?.len() as u64;
    // Certificate: wrapper, terminal, ledger, activation, <=5 cleanup effects,
    // one VM and one slot. Twelve scalar envelopes plus three policy copies;
    // its immutable binding/string payload is bounded by the original row.
    let future = add(
        mul(2, baseline)?,
        add(mul(12, SCALAR_BYTES)?, mul(3, policy.max_input_bytes)?)?,
    )?;
    if encoded.len() as u64 > future || future > cap.max_sql_value_bytes {
        return Err(JournalError::MaintenanceCapacity);
    }
    Ok(future)
}

fn sql_lease(
    policy: &checkpoint::MaintenanceConfig,
    cap: &CapacityConfig,
) -> Result<u64, JournalError> {
    // Actions contain a policy-sized command plus fixed identities; each
    // outbox row has its final receipt and receipt history keeps <=2 copies.
    let g = graph(policy)?;
    let actions = mul(g.attempts, add(policy.max_input_bytes, SCALAR_BYTES)?)?;
    let receipts = mul(g.attempts + g.receipts, cap.max_receipt_bytes)?;
    let keys = mul(g.logical, add(policy.max_input_bytes, SCALAR_BYTES)?)?;
    // Sandbox contains up to 3 policy copies and the create ledger one.
    add(
        add(add(actions, receipts)?, keys)?,
        add(
            add(mul(4, policy.max_input_bytes)?, 3 * OPTIONS_BYTES)?,
            mul(g.sql_rows, SCALAR_BYTES)?,
        )?,
    )
}

type SandboxIndexMaps<'a> = (
    BTreeMap<String, (core::SandboxId, &'a core::SandboxRecord)>,
    BTreeMap<core::SandboxId, u64>,
    BTreeMap<core::SandboxId, u64>,
);

fn sandbox_index_maps<'a>(world: &'a core::World, namespace: &str) -> SandboxIndexMaps<'a> {
    let mut sandbox_by_id = BTreeMap::new();
    for (sandbox, record) in world.sandbox_records() {
        if let Ok(value) = identity::sandbox_id(namespace, *sandbox) {
            sandbox_by_id.insert(value.as_str().to_owned(), (*sandbox, record));
        }
    }
    let mut ops_per_sandbox = BTreeMap::new();
    for (key, _) in world.operation_records() {
        *ops_per_sandbox.entry(key.sandbox).or_default() += 1;
    }
    let mut effects_per_sandbox = BTreeMap::new();
    for effect_id in world.effect_ids() {
        *effects_per_sandbox
            .entry(effect_id.command().sandbox())
            .or_default() += 1;
    }
    (sandbox_by_id, ops_per_sandbox, effects_per_sandbox)
}

pub(super) fn validate(connection: &Connection, world: &core::World) -> Result<(), JournalError> {
    let _ = validate_and_snapshot(connection, world)?;
    Ok(())
}

/// Full-table scan validation used strictly on cold boot, `audit`, DDL changes,
/// and untracked cold-path writes.
pub(super) fn validate_and_snapshot(
    connection: &Connection,
    world: &core::World,
) -> Result<SqlUsageSnapshot, JournalError> {
    let policy = checkpoint::config(connection)?.ok_or(JournalError::UnsupportedStore)?;
    let cap = policy
        .capacity
        .as_ref()
        .ok_or(JournalError::UnsupportedStore)?;
    let host = bounded::config(connection)?.ok_or(JournalError::CorruptStore)?;
    let page_size: u64 = connection.query_row("PRAGMA page_size", [], |row| read(row, 0))?;
    let page_count: u64 = connection.query_row("PRAGMA page_count", [], |row| read(row, 0))?;
    let max_pages = cap.max_database_bytes / page_size;
    if page_count > max_pages || mul(page_count, page_size)? > cap.max_database_bytes {
        return Err(JournalError::MaintenanceCapacity);
    }
    let snap = sql_usage_detailed(connection, cap, &policy)?;
    validate_with_usage(
        connection,
        world,
        &policy,
        cap,
        &host,
        snap.total,
        &snap.owned,
    )?;
    Ok(snap)
}

fn recompute_sandbox_direct_usage(
    connection: &Connection,
    sandbox_id_tables: &[String],
    sandbox_id: &str,
    cap: &CapacityConfig,
) -> Result<SqlUsage, JournalError> {
    let mut usage = SqlUsage::default();
    for table in sandbox_id_tables {
        let quoted = quote_ident(table);
        let columns = table_columns(connection, &quoted)?;
        let plan = build_sized_table_plan(table, &quoted, &columns)?;
        let query = format!("{} WHERE \"sandbox_id\"=?1", plan.sql_query);
        let mut stmt = connection.prepare(&query)?;
        let mut rows = stmt.query([sandbox_id])?;
        while let Some(row) = rows.next()? {
            let bytes = eval_sized_row(table, row, &plan, cap)?;
            usage.push(bytes)?;
        }
    }
    Ok(usage)
}

fn recompute_sandbox_op_highwater_usage(
    connection: &Connection,
    namespace: &str,
    sandbox_id: &str,
    cap: &CapacityConfig,
) -> Result<SqlUsage, JournalError> {
    let prefix = format!("sb-{namespace}-");
    let Some(scope) = sandbox_id.strip_prefix(&prefix) else {
        return Ok(SqlUsage::default());
    };
    let mut stmt = connection.prepare(
        "SELECT kind, scope, high_water FROM controller_id_highwaters WHERE kind='operation' AND scope=?1",
    )?;
    let mut rows = stmt.query([scope])?;
    let mut usage = SqlUsage::default();
    while let Some(row) = rows.next()? {
        let mut bytes = row_bytes(row, 3, cap)?;
        let length = row.get::<_, String>(2)?.len() as u64;
        if length > 20 {
            return Err(JournalError::CorruptStore);
        }
        bytes = add(bytes - length, 20)?;
        usage.push(bytes)?;
    }
    Ok(usage)
}

fn recompute_unowned_table_usage(
    connection: &Connection,
    table: &str,
    cap: &CapacityConfig,
    policy: &checkpoint::MaintenanceConfig,
) -> Result<Option<SqlUsage>, JournalError> {
    if table == "controller_host_slots" {
        let quoted = quote_ident(table);
        let columns = table_columns(connection, &quoted)?;
        let plan = build_sized_table_plan(table, &quoted, &columns)?;
        let mut stmt = connection.prepare(&plan.sql_query)?;
        let mut rows = stmt.query([])?;
        while let Some(row) = rows.next()? {
            let _ = eval_sized_row(table, row, &plan, cap)?;
        }
        return Ok(None);
    }
    if table == "controller_id_highwaters" {
        let mut stmt = connection.prepare(
            "SELECT kind, scope, high_water FROM controller_id_highwaters WHERE kind != 'operation'",
        )?;
        let mut rows = stmt.query([])?;
        let mut usage = SqlUsage::default();
        while let Some(row) = rows.next()? {
            let mut bytes = row_bytes(row, 3, cap)?;
            let length = row.get::<_, String>(2)?.len() as u64;
            if length > 20 {
                return Err(JournalError::CorruptStore);
            }
            bytes = add(bytes - length, 20)?;
            usage.push(bytes)?;
        }
        return Ok(Some(usage));
    }
    if table == "template_publications" {
        let mut stmt = connection.prepare("SELECT * FROM \"template_publications\"")?;
        let columns = stmt
            .column_names()
            .into_iter()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let record_idx = columns
            .iter()
            .position(|name| name == "record_json")
            .ok_or(JournalError::CorruptStore)?;
        let mut rows = stmt.query([])?;
        let mut usage = SqlUsage::default();
        while let Some(row) = rows.next()? {
            let mut bytes = row_bytes(row, columns.len(), cap)?;
            let encoded = row
                .get_ref(record_idx)?
                .as_blob()
                .map_err(|_| JournalError::CorruptStore)?;
            let future = publication_bytes(policy, cap, encoded)?;
            bytes = add(bytes - encoded.len() as u64, future)?;
            usage.push(bytes)?;
        }
        return Ok(Some(usage));
    }
    let quoted = quote_ident(table);
    let columns = table_columns(connection, &quoted)?;
    let plan = build_sized_table_plan(table, &quoted, &columns)?;
    let mut stmt = connection.prepare(&plan.sql_query)?;
    let mut rows = stmt.query([])?;
    let mut usage = SqlUsage::default();
    while let Some(row) = rows.next()? {
        let bytes = eval_sized_row(table, row, &plan, cap)?;
        usage.push(bytes)?;
    }
    Ok(Some(usage))
}

/// Byte-exact `O(1)` commit-time capacity validation: recomputes exact usage
/// only for `delta.touched_sandboxes`, `delta.touched_unowned_tables`, and new
/// `effect_hwm` / `receipt_hwm` deltas — zero `64 B` / `page_count` heuristics.
/// Falls back to full `validate_and_snapshot` only when no baseline exists, DDL
/// changed `schema_version`, or an untracked cold-path write occurred.
#[expect(
    clippy::too_many_lines,
    reason = "keeps exact incremental recomputation and count verification localized"
)]
pub(super) fn validate_commit(
    connection: &Connection,
    world: &core::World,
    snapshot: Option<SqlUsageSnapshot>,
    delta: &CommitUsageDelta<'_>,
    cached_policy: Option<(
        &checkpoint::MaintenanceConfig,
        &super::BoundedHostConfig,
        &str,
    )>,
) -> Result<SqlUsageSnapshot, JournalError> {
    let Some(mut base) = snapshot else {
        return validate_and_snapshot(connection, world);
    };
    let schema_version: i64 =
        connection.query_row("PRAGMA schema_version", [], |row| row.get(0))?;
    if schema_version != base.schema_version
        || delta.needs_full_rescan
        || delta.effective_delta_changes != delta.tracked_sql_changes
    {
        return validate_and_snapshot(connection, world);
    }
    let owned_policy;
    let owned_host;
    let owned_ns;
    let (policy, host, namespace) = if let Some((p, h, ns)) = cached_policy {
        (p, h, ns)
    } else {
        owned_policy = checkpoint::config(connection)?.ok_or(JournalError::UnsupportedStore)?;
        owned_host = bounded::config(connection)?.ok_or(JournalError::CorruptStore)?;
        owned_ns = connection.query_row(
            "SELECT namespace FROM controller_meta WHERE id=1",
            [],
            |row| row.get::<_, String>(0),
        )?;
        (&owned_policy, &owned_host, owned_ns.as_str())
    };
    let cap = policy
        .capacity
        .as_ref()
        .ok_or(JournalError::UnsupportedStore)?;
    let page_size: u64 = connection.query_row("PRAGMA page_size", [], |row| read(row, 0))?;
    let page_count: u64 = connection.query_row("PRAGMA page_count", [], |row| read(row, 0))?;
    let max_pages = cap.max_database_bytes / page_size;
    if page_count > max_pages || mul(page_count, page_size)? > cap.max_database_bytes {
        return Err(JournalError::MaintenanceCapacity);
    }

    if delta.effective_delta_changes > 0 {
        let mut sandboxes_to_recompute: BTreeSet<String> =
            delta.touched_sandboxes.iter().cloned().collect();

        // 1. Scan only newly appended `controller_effect_keys` rows (`id > effect_hwm`).
        {
            let mut stmt = connection
                .prepare("SELECT id, logical_json FROM controller_effect_keys WHERE id > ?1")?;
            let mut rows = stmt.query([base.effect_hwm])?;
            while let Some(row) = rows.next()? {
                let bytes = row_bytes(row, 2, cap)?;
                let id: i64 = row.get(0)?;
                base.effect_hwm = base.effect_hwm.max(id);
                base.effect_keys_count = add(base.effect_keys_count, 1)?;
                let value: core::LogicalEffectId = serde_json::from_slice(
                    row.get_ref(1)?
                        .as_blob()
                        .map_err(|_| JournalError::CorruptStore)?,
                )?;
                let sb = identity::sandbox_id(namespace, value.command.sandbox())?
                    .as_str()
                    .to_owned();
                base.owned_effect_keys
                    .entry(sb.clone())
                    .or_default()
                    .push(bytes)?;
                sandboxes_to_recompute.insert(sb);
            }
        }

        // 2. Scan only newly appended `controller_receipt_history` rows (`sequence > receipt_hwm`).
        {
            let mut stmt = connection.prepare(
                "SELECT h.sequence,
                        CASE typeof(h.sequence) WHEN 'null' THEN 0 WHEN 'integer' THEN 8 WHEN 'real' THEN 8 WHEN 'blob' THEN length(h.sequence) ELSE length(CAST(h.sequence AS BLOB)) END,
                        CASE typeof(h.outbox_id) WHEN 'null' THEN 0 WHEN 'integer' THEN 8 WHEN 'real' THEN 8 WHEN 'blob' THEN length(h.outbox_id) ELSE length(CAST(h.outbox_id AS BLOB)) END,
                        CASE typeof(h.receipt_json) WHEN 'null' THEN 0 WHEN 'integer' THEN 8 WHEN 'real' THEN 8 WHEN 'blob' THEN length(h.receipt_json) ELSE length(CAST(h.receipt_json AS BLOB)) END,
                        o.sandbox_id
                 FROM controller_receipt_history h
                 LEFT JOIN outbox o ON h.outbox_id = o.id
                 WHERE h.sequence > ?1",
            )?;
            let mut rows = stmt.query([base.receipt_hwm])?;
            while let Some(row) = rows.next()? {
                let seq: i64 = row.get(0)?;
                let s0 =
                    u64::try_from(row.get::<_, i64>(1)?).map_err(|_| JournalError::CorruptStore)?;
                let s1 =
                    u64::try_from(row.get::<_, i64>(2)?).map_err(|_| JournalError::CorruptStore)?;
                let s2 =
                    u64::try_from(row.get::<_, i64>(3)?).map_err(|_| JournalError::CorruptStore)?;
                if s0 > cap.max_sql_value_bytes
                    || s1 > cap.max_sql_value_bytes
                    || s2 > cap.max_receipt_bytes
                {
                    return Err(JournalError::MaintenanceCapacity);
                }
                let bytes = add(add(s0, s1)?, s2)?;
                base.receipt_hwm = base.receipt_hwm.max(seq);
                base.receipt_history_count = add(base.receipt_history_count, 1)?;
                let sb: Option<String> = row.get(4)?;
                let Some(sb) = sb else {
                    return validate_and_snapshot(connection, world);
                };
                base.owned_receipt_history
                    .entry(sb.clone())
                    .or_default()
                    .push(bytes)?;
                sandboxes_to_recompute.insert(sb);
            }
        }

        // 3. Recompute exact usage for every touched sandbox (incl. retired deletion).
        for sb in &sandboxes_to_recompute {
            let direct =
                recompute_sandbox_direct_usage(connection, &base.sandbox_id_tables, sb, cap)?;
            let op_hwm = recompute_sandbox_op_highwater_usage(connection, namespace, sb, cap)?;
            if direct.rows == 0 {
                if let Some(removed) = base.owned_effect_keys.remove(sb) {
                    base.effect_keys_count = base
                        .effect_keys_count
                        .checked_sub(removed.rows)
                        .ok_or(JournalError::CorruptStore)?;
                }
                if let Some(removed) = base.owned_receipt_history.remove(sb) {
                    base.receipt_history_count = base
                        .receipt_history_count
                        .checked_sub(removed.rows)
                        .ok_or(JournalError::CorruptStore)?;
                }
            }
            let ek = base.owned_effect_keys.get(sb).copied().unwrap_or_default();
            let rh = base
                .owned_receipt_history
                .get(sb)
                .copied()
                .unwrap_or_default();
            let new_sb = direct
                .checked_add(op_hwm)?
                .checked_add(ek)?
                .checked_add(rh)?;
            let old_sb = base.owned.get(sb).copied().unwrap_or_default();
            base.total = base.total.checked_sub(old_sb)?.checked_add(new_sb)?;
            if new_sb.rows == 0 && new_sb.bytes == 0 {
                base.owned.remove(sb);
            } else {
                base.owned.insert(sb.clone(), new_sb);
            }
        }

        // 4. Verify `controller_effect_keys` and `controller_receipt_history` row counts
        // in O(1); any unexpected deletion falls back to exact full rescan.
        let actual_ek_count: u64 =
            connection.query_row("SELECT count(*) FROM controller_effect_keys", [], |r| {
                read(r, 0)
            })?;
        let actual_rh_count: u64 =
            connection.query_row("SELECT count(*) FROM controller_receipt_history", [], |r| {
                read(r, 0)
            })?;
        if actual_ek_count != base.effect_keys_count
            || actual_rh_count != base.receipt_history_count
        {
            return validate_and_snapshot(connection, world);
        }

        // 5. Recompute exact usage for every touched unowned table.
        for &table in delta.touched_unowned_tables {
            if let Some(new_usage) = recompute_unowned_table_usage(connection, table, cap, policy)?
            {
                let old_usage = base.unowned.get(table).copied().unwrap_or_default();
                base.total = base.total.checked_sub(old_usage)?.checked_add(new_usage)?;
                if new_usage.rows == 0 && new_usage.bytes == 0 {
                    base.unowned.remove(table);
                } else {
                    base.unowned.insert(table.to_owned(), new_usage);
                }
            }
        }
    }

    validate_with_usage_ns(
        connection,
        world,
        policy,
        cap,
        host,
        base.total,
        &base.owned,
        Some(namespace),
    )?;
    base.total_changes = connection.total_changes();
    Ok(base)
}

fn validate_with_usage(
    connection: &Connection,
    world: &core::World,
    policy: &checkpoint::MaintenanceConfig,
    cap: &CapacityConfig,
    host: &super::BoundedHostConfig,
    sql: SqlUsage,
    owned: &BTreeMap<String, SqlUsage>,
) -> Result<(), JournalError> {
    validate_with_usage_ns(connection, world, policy, cap, host, sql, owned, None)
}

#[allow(
    clippy::too_many_arguments,
    reason = "internal helper forwards cached immutable policy/host/namespace to avoid repeated SQL JSON decodes"
)]
fn validate_with_usage_ns(
    connection: &Connection,
    world: &core::World,
    policy: &checkpoint::MaintenanceConfig,
    cap: &CapacityConfig,
    host: &super::BoundedHostConfig,
    mut sql: SqlUsage,
    owned: &BTreeMap<String, SqlUsage>,
    cached_namespace: Option<&str>,
) -> Result<(), JournalError> {
    let sql_bytes = sql_lease(policy, cap)?;
    let g = graph(policy)?;
    let mut q=connection.prepare("SELECT sandbox_id,policy_entries,policy_bytes,input_left,effect_left,outbox_left,receipt_left FROM controller_capacity_reservations")?;
    let mut count = 0_u64;
    let mut refs = 0_u64;
    let mut bytes = 0_u64;
    let mut reserved = [0_u64; 4];
    let owned_namespace: String;
    let namespace = if let Some(ns) = cached_namespace {
        ns
    } else {
        owned_namespace = connection.query_row(
            "SELECT namespace FROM controller_meta WHERE id=1",
            [],
            |row| row.get(0),
        )?;
        owned_namespace.as_str()
    };
    let (sandbox_by_id, ops_per_sandbox, effects_per_sandbox) =
        sandbox_index_maps(world, namespace);
    for row in q.query_map([], |row| {
        Ok((
            row.get::<_, String>(0)?,
            read(row, 1)?,
            read(row, 2)?,
            [read(row, 3)?, read(row, 4)?, read(row, 5)?, read(row, 6)?],
        ))
    })? {
        let (id, entries, policy_bytes, left) = row?;
        let Some(&(sandbox, record)) = sandbox_by_id.get(&id) else {
            return Err(JournalError::CorruptStore);
        };
        if policy_size(&record.policy)? != (entries, policy_bytes)
            || ops_per_sandbox.get(&sandbox).copied().unwrap_or(0) > g.operations
            || effects_per_sandbox.get(&sandbox).copied().unwrap_or(0) > g.attempts
        {
            return Err(JournalError::CorruptStore);
        }
        for (index, value) in left.into_iter().enumerate() {
            if value > [g.inputs, g.logical, g.attempts, g.receipts][index] {
                return Err(JournalError::CorruptStore);
            }
            reserved[index] = add(reserved[index], value)?;
        }
        count = add(count, 1)?;
        refs = add(refs, add(g.references, mul(g.policy_copies, entries)?)?)?;
        // Rows plus reference arrays, release witness and operation cursor.
        bytes = add(
            bytes,
            add(
                mul(g.records + g.references + 2, SCALAR_BYTES)?,
                mul(g.policy_copies, policy_bytes)?,
            )?,
        )?;
        let usage = owned.get(&id).copied().unwrap_or_default();
        if usage.rows > g.sql_rows || usage.bytes > sql_bytes {
            return Err(JournalError::MaintenanceCapacity);
        }
        sql.rows = add(sql.rows, g.sql_rows - usage.rows)?;
        sql.bytes = add(sql.bytes, sql_bytes - usage.bytes)?;
    }
    if count != world.sandbox_records().len() as u64 || count > cap.max_live_sandboxes {
        return Err(JournalError::CorruptStore);
    }
    let state = world
        .maintenance_state()
        .ok_or(JournalError::CorruptStore)?;
    let retained = state.retained_count() as u64;
    let base = add(
        add(1, host.maintenance.max_host_slots)?,
        host.maintenance.windows.max_open_windows(),
    )?;
    let result_slots = add(mul(g.operations, count)?, retained)?;
    // A retained create has at most max_input_bytes of policy; every result's
    // scalar shape is bounded separately. These are never evicted early.
    let records = add(add(base, mul(count, g.records)?)?, retained)?;
    let (retained_refs, retained_bytes) = retained_usage(state)?;
    refs = add(refs, retained_refs)?;
    bytes = add(bytes, add(mul(base + 6, SCALAR_BYTES)?, retained_bytes)?)?;
    if result_slots > host.maintenance.max_retained_results
        || records > policy.max_records
        || refs > policy.max_references
        || bytes > policy.max_checkpoint_bytes
        || sql.rows > cap.max_sql_rows
        || sql.bytes > cap.max_sql_bytes
    {
        return Err(JournalError::MaintenanceCapacity);
    }
    validate_ids(connection, reserved, state)
}

struct ByteCounter(u64);
impl std::io::Write for ByteCounter {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0 = self
            .0
            .checked_add(buf.len() as u64)
            .ok_or_else(|| std::io::Error::other("retained size overflow"))?;
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn retained_usage(state: &core::maintenance::MaintenanceState) -> Result<(u64, u64), JournalError> {
    let mut references = 0;
    let mut bytes = 0;
    for (_, result) in state.retained_results() {
        if let core::OperationInput::Create { network, .. } = &result.ledger.input {
            references = add(references, policy_size(network)?.0)?;
        }
        let mut counter = ByteCounter(0);
        serde_json::to_writer(&mut counter, result)?;
        bytes = add(bytes, add(counter.0, 64)?)?;
    }
    Ok((references, bytes))
}

fn validate_ids(
    connection: &Connection,
    mut reserved: [u64; 4],
    state: &core::maintenance::MaintenanceState,
) -> Result<(), JournalError> {
    let cursor = cursors(connection)?;
    // One closing input per open window and one expiry input per retained
    // result. Each closing/expiry transition consumes and discharges at least
    // one credit; retirement transfers its reserved future expiry credits.
    reserved[0] = add(
        reserved[0],
        add(
            state.windows().open_windows().len() as u64,
            state.retained_count() as u64,
        )?,
    )?;
    for (i, (high, left)) in cursor.into_iter().zip(reserved).enumerate() {
        let max = i64::MAX as u64 - u64::from(i == 0);
        if high.checked_add(left).is_none_or(|sum| sum > max) {
            return Err(JournalError::IdentifierExhausted);
        }
    }
    Ok(())
}

// Recovery calls this before allocating/parsing any SQL-only payloads.
pub(super) fn validate_sql_values(connection: &Connection) -> Result<(), JournalError> {
    let cap = config(connection)?.ok_or(JournalError::UnsupportedStore)?;
    let mut query=connection.prepare("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' AND name NOT IN ('controller_inputs','controller_checkpoint')")?;
    let names = query
        .query_map([], |row| row.get::<_, String>(0))?
        .collect::<Result<Vec<_>, _>>()?;
    let mut count = 0_u64;
    for name in names {
        let quoted = quote_ident(&name);
        let columns = table_columns(connection, &quoted)?;
        let col_count = columns.len();
        let receipt_column = columns.iter().position(|column| column == "receipt_json");
        let projection = columns
            .iter()
            .map(|c| column_payload_size_expr(c))
            .collect::<Vec<_>>()
            .join(",");
        let mut query = connection.prepare(&format!("SELECT {projection} FROM \"{quoted}\""))?;
        let mut rows = query.query([])?;
        while let Some(row) = rows.next()? {
            count = add(count, 1)?;
            if count > cap.max_sql_rows {
                return Err(JournalError::MaintenanceCapacity);
            }
            for index in 0..col_count {
                let limit = if receipt_column == Some(index) {
                    cap.max_receipt_bytes
                } else {
                    cap.max_sql_value_bytes
                };
                let size_i64: i64 = row.get(index)?;
                let size = u64::try_from(size_i64).map_err(|_| JournalError::CorruptStore)?;
                if size > limit {
                    return Err(JournalError::MaintenanceCapacity);
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn fixture_sql_budget(
    connection: &Connection,
    world: &core::World,
) -> Result<(u64, u64, u64, u64), JournalError> {
    let policy = checkpoint::config(connection)?.ok_or(JournalError::UnsupportedStore)?;
    let cap = policy
        .capacity
        .as_ref()
        .ok_or(JournalError::UnsupportedStore)?;
    let (mut total, owned) = sql_usage(connection, cap, &policy)?;
    let namespace: String = connection.query_row(
        "SELECT namespace FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    for (sandbox, _) in world.sandbox_records() {
        let id = identity::sandbox_id(&namespace, *sandbox)?;
        let usage = owned.get(id.as_str()).copied().unwrap_or_default();
        total.rows = add(total.rows, graph(&policy)?.sql_rows - usage.rows)?;
        total.bytes = add(total.bytes, sql_lease(&policy, cap)? - usage.bytes)?;
    }
    Ok((
        total.rows,
        total.bytes,
        graph(&policy)?.sql_rows,
        sql_lease(&policy, cap)?,
    ))
}

fn invalid_capacity_values(values: [u64; 12]) -> bool {
    let mut index = 0;
    while index < values.len() {
        let value = values[index];
        if value == 0 || value > i64::MAX as u64 || value > usize::MAX as u64 {
            return true;
        }
        index += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::tests_support::lifecycle_application as v3;
    use crate::{
        ControllerJournal, NeverCrash, application::WorkEvidence, capture::HostEpochObservation,
    };
    use sandproof_protocol::lifecycle::{
        CaptureId, ExpectedSession, IncarnationId, LifecycleOperation,
    };
    use sha2::Digest;
    use std::sync::{Arc, Mutex};
    use v3::fixture::{State, TestEpoch, TestHost};

    type Evidence = <TestHost as WorkEvidence>::Evidence;

    fn legacy_charged_inbox_bytes(
        table: &str,
        row: &rusqlite::Row<'_>,
        bytes: u64,
        cap: &CapacityConfig,
    ) -> Result<u64, JournalError> {
        match table {
            "controller_lifecycle_inbox" => {
                super::super::lifecycle_inbox::charged_bytes(row, bytes, cap)
            }
            "controller_source_work" | "controller_source_work_records" => {
                super::super::lifecycle_inbox::source_work::charged_bytes(row, bytes, cap)
            }
            _ => Ok(bytes),
        }
    }

    fn legacy_sql_usage(
        connection: &Connection,
        cap: &CapacityConfig,
        policy: &checkpoint::MaintenanceConfig,
    ) -> Result<(SqlUsage, BTreeMap<String, SqlUsage>), JournalError> {
        let mut tables = connection.prepare("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' AND name NOT IN ('controller_inputs','controller_checkpoint')")?;
        let names = tables
            .query_map([], |row| row.get::<_, String>(0))?
            .collect::<Result<Vec<_>, _>>()?;
        let mut total = SqlUsage::default();
        let mut owned = BTreeMap::<String, SqlUsage>::new();
        let mut outbox = BTreeMap::<i64, String>::new();
        {
            let mut q = connection.prepare("SELECT id,sandbox_id FROM outbox")?;
            for row in q.query_map([], |row| {
                Ok((row.get::<_, i64>(0)?, row.get::<_, String>(1)?))
            })? {
                let (id, sandbox) = row?;
                outbox.insert(id, sandbox);
            }
        }
        let namespace: String = connection.query_row(
            "SELECT namespace FROM controller_meta WHERE id=1",
            [],
            |row| row.get(0),
        )?;
        for table in names {
            let quoted = table.replace('"', "\"\"");
            let mut statement = connection.prepare(&format!("SELECT * FROM \"{quoted}\""))?;
            let columns = statement
                .column_names()
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>();
            let sandbox_col = columns.iter().position(|name| name == "sandbox_id");
            let mut rows = statement.query([])?;
            while let Some(row) = rows.next()? {
                let mut bytes = row_bytes(row, columns.len(), cap)?;
                if table == "template_publications" {
                    let index = columns
                        .iter()
                        .position(|name| name == "record_json")
                        .ok_or(JournalError::CorruptStore)?;
                    let encoded = row
                        .get_ref(index)?
                        .as_blob()
                        .map_err(|_| JournalError::CorruptStore)?;
                    let future = publication_bytes(policy, cap, encoded)?;
                    bytes = add(bytes - encoded.len() as u64, future)?;
                }
                if table == "controller_id_highwaters" {
                    let length = row.get::<_, String>(2)?.len() as u64;
                    if length > 20 {
                        return Err(JournalError::CorruptStore);
                    }
                    bytes = add(bytes - length, 20)?;
                }
                bytes = legacy_charged_inbox_bytes(&table, row, bytes, cap)?;
                if table == "controller_host_slots" {
                    continue;
                }
                total.push(bytes)?;
                let identity_key = if let Some(index) = sandbox_col {
                    Some(row.get::<_, String>(index)?)
                } else if table == "controller_receipt_history" {
                    outbox.get(&row.get::<_, i64>(1)?).cloned()
                } else if table == "controller_effect_keys" {
                    let value: core::LogicalEffectId = serde_json::from_slice(
                        row.get_ref(1)?
                            .as_blob()
                            .map_err(|_| JournalError::CorruptStore)?,
                    )?;
                    Some(
                        identity::sandbox_id(&namespace, value.command.sandbox())?
                            .as_str()
                            .to_owned(),
                    )
                } else if table == "controller_id_highwaters"
                    && row.get::<_, String>(0)? == "operation"
                {
                    Some(
                        identity::sandbox_id(
                            &namespace,
                            core::SandboxId(allocators::decode(&row.get::<_, String>(1)?)?),
                        )?
                        .as_str()
                        .to_owned(),
                    )
                } else {
                    None
                };
                if let Some(identity_key) = identity_key {
                    owned.entry(identity_key).or_default().push(bytes)?;
                }
            }
        }
        let host = bounded::config(connection)?.ok_or(JournalError::CorruptStore)?;
        total.rows = add(total.rows, host.maintenance.max_host_slots)?;
        total.bytes = add(
            total.bytes,
            mul(host.maintenance.max_host_slots, SCALAR_BYTES)?,
        )?;
        Ok((total, owned))
    }

    fn populated_store(path: &std::path::Path) -> ControllerJournal {
        let state = Arc::new(Mutex::new(State {
            epoch: TestEpoch::Matching,
            source: Some(crate::capture::SourceProcessIdentity {
                pid: 1234,
                start_time_ticks: 5678,
                boot_id: "fixture-boot".into(),
            }),
            ..State::default()
        }));
        let app = v3::application(path, state, true);
        app.record_lifecycle_intent(&v3::request(), &v3::context())
            .unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        v3::advance(&app).unwrap();
        drop(app);
        let mut journal = v3::open(path);
        journal
            .establish_host_epoch(
                &mut |r| {
                    Ok(HostEpochObservation {
                        node: r.node().clone(),
                        registration: r.registration().clone(),
                    })
                },
                &mut NeverCrash,
            )
            .unwrap();
        let mut unload = v3::request();
        unload.accepted_version = 2;
        unload.request.binding.expected = ExpectedSession::Version(1);
        unload.request.binding.key.sequence = 2.try_into().unwrap();
        unload.request.operation = LifecycleOperation::Unload {
            source_incarnation: IncarnationId::try_from(101).unwrap(),
            capture: CaptureId::try_from(1).unwrap(),
        };
        journal
            .record_lifecycle_intent(&unload, &v3::context(), &mut NeverCrash)
            .unwrap();
        journal
            .prepare_lifecycle_source_work::<Evidence>(&unload, &v3::context(), 10, &mut NeverCrash)
            .unwrap();
        journal
    }

    fn assert_expected_tables_populated(conn: &Connection) {
        for table in [
            "outbox",
            "controller_receipt_history",
            "controller_effect_keys",
        ] {
            let count: i64 = conn
                .query_row(&format!("SELECT count(*) FROM {table}"), [], |r| r.get(0))
                .unwrap();
            assert!(count > 0, "expected rows in {table}");
        }
        let populated: i64 = conn
            .query_row(
                "SELECT count(*) FROM controller_source_work_records WHERE work_key IS NOT NULL",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert!(populated > 0);
    }

    fn seed_legacy_empty_source_work_row(conn: &Connection) {
        use sha2::Digest as _;
        let reserve: i64 = conn
            .query_row(
                "SELECT reserve_bytes FROM controller_source_work_records LIMIT 1",
                [],
                |r| r.get(0),
            )
            .unwrap();
        let next_id: i64 = conn
            .query_row(
                "SELECT max(id) + 1 FROM controller_source_work_records",
                [],
                |r| r.get(0),
            )
            .unwrap();
        let empty_sha = sha2::Sha256::digest(b"null");
        conn.execute(
            "INSERT INTO controller_source_work_records(id,state_json,sha256,reserve_bytes,work_key) VALUES(?1,?2,?3,?4,NULL)",
            params![next_id, b"null".as_slice(), empty_sha.as_slice(), reserve],
        )
        .unwrap();
    }

    #[test]
    fn size_only_sql_usage_matches_legacy_select_star_and_enforces_limits() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("db");
        let journal = populated_store(&path);
        let conn = &journal.journal.connection;
        let policy = checkpoint::config(conn).unwrap().unwrap();
        let cap = policy.capacity.as_ref().unwrap();
        // Seed one legacy empty `b"null"` row so `has_null_work_key` size
        // accounting is exercised alongside lazy populated rows.
        seed_legacy_empty_source_work_row(conn);

        conn.execute_batch(
            "CREATE TABLE \"mixed\"\"types\" (
                sandbox_id TEXT,
                \"utf8\"\"text\" TEXT,
                raw_blob BLOB,
                empty_col TEXT,
                int_col INTEGER,
                real_col REAL
            );",
        )
        .unwrap();
        let first_sandbox: String = conn
            .query_row("SELECT sandbox_id FROM outbox LIMIT 1", [], |r| r.get(0))
            .unwrap();
        let multibyte = "héllo 🌍 世界";
        let raw_blob: Vec<u8> = vec![0, 1, 2, 0, 254, 255, b'a', 0, b'z'];
        conn.execute(
            "INSERT INTO \"mixed\"\"types\" VALUES (?1, ?2, ?3, NULL, 42, 3.5)",
            params![first_sandbox, multibyte, raw_blob],
        )
        .unwrap();

        let (new_total, new_owned) = sql_usage(conn, cap, &policy).unwrap();
        let (legacy_total, legacy_owned) = legacy_sql_usage(conn, cap, &policy).unwrap();
        assert_eq!(new_total, legacy_total);
        assert_eq!(new_owned, legacy_owned);
        assert_expected_tables_populated(conn);
        validate_sql_values(conn).unwrap();

        {
            let tx = conn.unchecked_transaction().unwrap();
            let empty_id: i64 = tx
                .query_row(
                    "SELECT min(id) FROM controller_source_work_records WHERE work_key IS NULL",
                    [],
                    |r| r.get(0),
                )
                .unwrap();
            tx.execute(
                "UPDATE controller_source_work_records SET state_json = 'not-a-blob' WHERE id = ?1",
                [empty_id],
            )
            .unwrap();
            assert!(matches!(
                sql_usage(&tx, cap, &policy),
                Err(JournalError::CorruptStore)
            ));
            assert!(matches!(
                legacy_sql_usage(&tx, cap, &policy),
                Err(JournalError::CorruptStore)
            ));
        }

        let mut small_cap = cap.clone();
        small_cap.max_sql_value_bytes = (multibyte.len() - 1) as u64;
        assert!(matches!(
            sql_usage(conn, &small_cap, &policy),
            Err(JournalError::MaintenanceCapacity)
        ));
        assert!(matches!(
            legacy_sql_usage(conn, &small_cap, &policy),
            Err(JournalError::MaintenanceCapacity)
        ));

        let tx = conn.unchecked_transaction().unwrap();
        let oversized = vec![0x5Au8; usize::try_from(cap.max_sql_value_bytes).unwrap() + 1];
        tx.execute(
            "INSERT INTO \"mixed\"\"types\" VALUES (?1, NULL, ?2, NULL, 1, 1.0)",
            params![first_sandbox, oversized],
        )
        .unwrap();
        assert!(matches!(
            sql_usage(&tx, cap, &policy),
            Err(JournalError::MaintenanceCapacity)
        ));
        assert!(matches!(
            validate_sql_values(&tx),
            Err(JournalError::MaintenanceCapacity)
        ));
    }

    #[test]
    fn validate_commit_propagates_corrupt_store_instead_of_swallowing() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("db");
        let journal = populated_store(&path);
        let conn = &journal.journal.connection;
        let world = journal.world().unwrap();
        let baseline = validate_and_snapshot(conn, &world).unwrap();

        // Corrupt a reservation row so its sandbox_id does not exist in `world`.
        // `validate_commit` MUST return Err(CorruptStore) and never swallow it.
        let tx = conn.unchecked_transaction().unwrap();
        tx.execute(
            "INSERT INTO controller_capacity_reservations VALUES('missing-sandbox',0,0,0,0,0,0)",
            [],
        )
        .unwrap();
        let err = validate_commit(
            &tx,
            &world,
            Some(baseline),
            &CommitUsageDelta {
                effective_delta_changes: 1,
                tracked_sql_changes: 1,
                needs_full_rescan: false,
                touched_sandboxes: &BTreeSet::from(["missing-sandbox".to_owned()]),
                touched_unowned_tables: &BTreeSet::new(),
            },
            None,
        );
        assert!(
            matches!(err, Err(JournalError::CorruptStore)),
            "expected CorruptStore, got {err:?}"
        );
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn incremental_validate_commit_matches_full_sql_usage_byte_for_byte_under_random_mutations_and_savepoints()
     {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("db");
        let journal = populated_store(&path);
        let conn = &journal.journal.connection;
        let world = journal.world().unwrap();
        let policy = checkpoint::config(conn).unwrap().unwrap();
        let cap = policy.capacity.as_ref().unwrap();
        let host = bounded::config(conn).unwrap().unwrap();
        let namespace: String = conn
            .query_row(
                "SELECT namespace FROM controller_meta WHERE id=1",
                [],
                |r| r.get(0),
            )
            .unwrap();
        let sb_id: String = conn
            .query_row("SELECT sandbox_id FROM sandboxes LIMIT 1", [], |r| r.get(0))
            .unwrap();
        let owner_id: String = conn
            .query_row(
                "SELECT owner_id FROM sandboxes WHERE sandbox_id=?1",
                [sb_id.as_str()],
                |r| r.get(0),
            )
            .unwrap();
        let op_id: String = conn
            .query_row(
                "SELECT operation_id FROM operations WHERE sandbox_id=?1 LIMIT 1",
                [sb_id.as_str()],
                |r| r.get(0),
            )
            .unwrap();
        let first_outbox_id: i64 = conn
            .query_row(
                "SELECT id FROM outbox WHERE sandbox_id=?1 ORDER BY id LIMIT 1",
                [sb_id.as_str()],
                |r| r.get(0),
            )
            .unwrap();
        let sw_reserve: i64 = conn
            .query_row(
                "SELECT reserve_bytes FROM controller_source_work_records LIMIT 1",
                [],
                |r| r.get(0),
            )
            .unwrap();

        let mut snap = validate_and_snapshot(conn, &world).unwrap();
        let (full_total, full_owned) = sql_usage(conn, cap, &policy).unwrap();
        assert_eq!(snap.total, full_total);
        assert_eq!(snap.owned, full_owned);

        let mut rng: u64 = 0x5A17_C300_BEEF_CAFE;
        let mut next_rand = || {
            rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            rng
        };

        let tx = conn.unchecked_transaction().unwrap();
        let mut next_outbox_id: i64 = tx
            .query_row("SELECT COALESCE(max(id), 0) + 100 FROM outbox", [], |r| {
                r.get(0)
            })
            .unwrap();
        let mut next_receipt_seq: i64 = tx
            .query_row(
                "SELECT COALESCE(max(sequence), 0) + 100 FROM controller_receipt_history",
                [],
                |r| r.get(0),
            )
            .unwrap();
        let mut next_sw_id: i64 = tx
            .query_row(
                "SELECT COALESCE(max(id), 0) + 1 FROM controller_source_work_records",
                [],
                |r| r.get(0),
            )
            .unwrap();
        let mut inserted_outbox_ids: Vec<i64> = Vec::new();
        let mut inserted_sw_ids: Vec<i64> = Vec::new();

        for step in 0..80_u64 {
            let roll_back_this_step = next_rand().is_multiple_of(3);
            let before_changes = tx.total_changes();
            let mut touched_sandboxes = BTreeSet::new();
            let mut touched_unowned = BTreeSet::new();
            let mut tracked_changes = 0_u64;

            if roll_back_this_step {
                tx.execute_batch("SAVEPOINT sp_prop;").unwrap();
            }

            let op_kind = next_rand() % 6;
            let mut temp_outbox = None;
            let mut temp_sw = None;
            match op_kind {
                0 => {
                    // Insert a new outbox row owned by `sb_id`.
                    let oid = next_outbox_id;
                    next_outbox_id += 1;
                    let payload = vec![b'a'; usize::try_from(next_rand() % 256 + 16).unwrap()];
                    tx.execute(
                        "INSERT INTO outbox(id,sandbox_id,owner_id,operation_id,logical_action_id,attempt,action_json,dispatch_state) VALUES(?1,?2,?3,?4,?5,?6,?7,'ready')",
                        params![oid, sb_id.as_str(), owner_id.as_str(), op_id.as_str(), format!("prop-{step}"), 0_i64, payload],
                    )
                    .unwrap();
                    temp_outbox = Some(oid);
                    touched_sandboxes.insert(sb_id.clone());
                    tracked_changes += 1;
                }
                1 => {
                    // Update an existing outbox row's receipt_json (variable size, including freelist reuse).
                    let target = inserted_outbox_ids
                        .last()
                        .copied()
                        .unwrap_or(first_outbox_id);
                    let receipt = vec![b'r'; usize::try_from(next_rand() % 512 + 8).unwrap()];
                    tx.execute(
                        "UPDATE outbox SET dispatch_state='receipted', receipt_json=?1 WHERE id=?2",
                        params![receipt, target],
                    )
                    .unwrap();
                    touched_sandboxes.insert(sb_id.clone());
                    tracked_changes += 1;
                }
                2 => {
                    // Append a receipt history row (> receipt_hwm).
                    let seq = next_receipt_seq;
                    next_receipt_seq += 1;
                    let receipt = vec![b'h'; usize::try_from(next_rand() % 300 + 12).unwrap()];
                    tx.execute(
                        "INSERT INTO controller_receipt_history(sequence,outbox_id,receipt_json) VALUES(?1,?2,?3)",
                        params![seq, first_outbox_id, receipt],
                    )
                    .unwrap();
                    touched_sandboxes.insert(sb_id.clone());
                    tracked_changes += 1;
                }
                3 => {
                    // Update sandbox_lifetimes + global input cursor (`controller_id_highwaters`).
                    tx.execute(
                        "UPDATE sandbox_lifetimes SET deadline_ms = deadline_ms + 1 WHERE sandbox_id=?1",
                        [sb_id.as_str()],
                    )
                    .unwrap();
                    let next_hw = format!("{}", 1000 + step);
                    tx.execute(
                        "UPDATE controller_id_highwaters SET high_water=?1 WHERE kind='input' AND scope=''",
                        [next_hw.as_str()],
                    )
                    .unwrap();
                    touched_sandboxes.insert(sb_id.clone());
                    touched_unowned.insert("controller_id_highwaters");
                    tracked_changes += 2;
                }
                4 => {
                    // Insert or update an unowned `controller_source_work_records` row (tests full `reserve_bytes` + null work_key +32).
                    let sid = next_sw_id;
                    next_sw_id += 1;
                    let null_sha = sha2::Sha256::digest(b"null");
                    tx.execute(
                        "INSERT INTO controller_source_work_records(id,state_json,sha256,reserve_bytes,work_key) VALUES(?1,?2,?3,?4,NULL)",
                        params![sid, b"null".as_slice(), null_sha.as_slice(), sw_reserve],
                    )
                    .unwrap();
                    temp_sw = Some(sid);
                    touched_unowned.insert("controller_source_work_records");
                    tracked_changes += 1;
                }
                _ => {
                    // Delete a previously inserted outbox or source_work row, or update `controller_host_slots`.
                    if let Some(oid) = inserted_outbox_ids.pop() {
                        if roll_back_this_step {
                            inserted_outbox_ids.push(oid);
                        }
                        tx.execute("DELETE FROM outbox WHERE id=?1", [oid]).unwrap();
                        touched_sandboxes.insert(sb_id.clone());
                        tracked_changes += 1;
                    } else if let Some(sid) = inserted_sw_ids.pop() {
                        if roll_back_this_step {
                            inserted_sw_ids.push(sid);
                        }
                        tx.execute(
                            "DELETE FROM controller_source_work_records WHERE id=?1",
                            [sid],
                        )
                        .unwrap();
                        touched_unowned.insert("controller_source_work_records");
                        tracked_changes += 1;
                    } else {
                        tx.execute(
                            "UPDATE controller_host_slots SET context_json = context_json WHERE position = (SELECT min(position) FROM controller_host_slots)",
                            [],
                        )
                        .unwrap();
                        let actual = tx.total_changes().saturating_sub(before_changes);
                        touched_unowned.insert("controller_host_slots");
                        tracked_changes += actual;
                    }
                }
            }

            let effective_delta = if roll_back_this_step {
                tx.execute_batch("ROLLBACK TO SAVEPOINT sp_prop; RELEASE SAVEPOINT sp_prop;")
                    .unwrap();
                touched_sandboxes.clear();
                touched_unowned.clear();
                tracked_changes = 0;
                0
            } else {
                if let Some(oid) = temp_outbox {
                    inserted_outbox_ids.push(oid);
                }
                if let Some(sid) = temp_sw {
                    inserted_sw_ids.push(sid);
                }
                tx.total_changes().saturating_sub(before_changes)
            };

            let delta = CommitUsageDelta {
                effective_delta_changes: effective_delta,
                tracked_sql_changes: tracked_changes,
                needs_full_rescan: false,
                touched_sandboxes: &touched_sandboxes,
                touched_unowned_tables: &touched_unowned,
            };
            snap = validate_commit(
                &tx,
                &world,
                Some(snap),
                &delta,
                Some((&policy, &host, namespace.as_str())),
            )
            .unwrap();
            let (expected_total, expected_owned) = sql_usage(&tx, cap, &policy).unwrap();
            assert_eq!(
                snap.total, expected_total,
                "step={step} op={op_kind} rollback={roll_back_this_step}: total drifted"
            );
            assert_eq!(
                snap.owned, expected_owned,
                "step={step} op={op_kind} rollback={roll_back_this_step}: owned drifted"
            );
        }
    }

    #[test]
    fn passive_checkpoint_is_not_sticky_and_enforces_wal_cap_under_pinned_reader() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("wal_test.db");
        let conn = Connection::open(&path).unwrap();
        conn.execute_batch(
            "PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA wal_autocheckpoint=0;
             CREATE TABLE kv(k INTEGER PRIMARY KEY, v BLOB NOT NULL);",
        )
        .unwrap();
        let mut cap = crate::controller::tests_support::fixture::capacity();
        // Set a small WAL cap so we can deterministically exercise threshold and hard_guard.
        cap.max_wal_bytes = 512 * 1024;
        let state = Cell::new(WalCheckpointState::default());

        // Write enough frames to grow `-wal` past threshold (1 MiB clamp won't fire on 512 KiB;
        // threshold is clamped to 1 MiB, hard_guard is ~442 KiB). Test both reset and pinned reader.
        let blob = vec![0xAB_u8; 4000];
        for i in 1..=60_i64 {
            conn.execute("INSERT INTO kv VALUES(?1, ?2)", params![i, &blob])
                .unwrap();
            record_wal_commit(&state, conn.path(), 1);
        }
        // With no pinned reader, PASSIVE checkpoint succeeds and resets bytes_since_checkpoint to 0.
        state.set(WalCheckpointState {
            bytes_since_checkpoint: 2 * 1024 * 1024,
            last_wal_size: wal_file_len(conn.path()),
            wal_hdr_restarts: 0,
        });
        passive_checkpoint_if_needed(&conn, &cap, &state).unwrap();
        assert_eq!(
            state.get().bytes_since_checkpoint,
            0,
            "completed PASSIVE checkpoint must reset bytes_since_checkpoint instead of staying sticky"
        );

        // Pin a read snapshot so PASSIVE cannot fold new WAL frames.
        let reader = Connection::open_with_flags(
            &path,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY | rusqlite::OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .unwrap();
        reader.execute_batch("BEGIN DEFERRED;").unwrap();
        let _pinned_count: i64 = reader
            .query_row("SELECT count(*) FROM kv", [], |r| r.get(0))
            .unwrap();

        // Write enough new frames to push `-wal` past hard_guard while the reader pins frame 1.
        for i in 61..=220_i64 {
            conn.execute("INSERT INTO kv VALUES(?1, ?2)", params![i, &blob])
                .unwrap();
            record_wal_commit(&state, conn.path(), 1);
        }
        let err = passive_checkpoint_if_needed(&conn, &cap, &state);
        assert!(
            matches!(err, Err(JournalError::MaintenanceCapacity)),
            "pinned reader letting WAL approach max_wal_bytes must return MaintenanceCapacity, got {err:?}"
        );

        // Releasing the reader lets PASSIVE finish cleanly.
        reader.execute_batch("COMMIT;").unwrap();
        passive_checkpoint_if_needed(&conn, &cap, &state).unwrap();
        assert_eq!(state.get().bytes_since_checkpoint, 0);
    }
}
