//! The original `SQLite` configuration and pre-reserved per-work rows. `Sources`
//! is only their in-memory projection, never a second lifecycle authority.
use super::{SourceObservationConfig, SourceWorkRecord};
use crate::JournalError;
use rusqlite::{Connection, OptionalExtension, params};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

static NULL_JSON_SHA256: std::sync::LazyLock<[u8; 32]> =
    std::sync::LazyLock::new(|| Sha256::digest(b"null").into());

const TABLE: &str = "CREATE TABLE controller_source_work(id INTEGER PRIMARY KEY CHECK(id=1),state_json BLOB NOT NULL,sha256 BLOB NOT NULL CHECK(length(sha256)=32),reserve_bytes INTEGER NOT NULL CHECK(reserve_bytes>0))";
const RECORDS_TABLE: &str = "CREATE TABLE controller_source_work_records(id INTEGER PRIMARY KEY CHECK(id>=1),state_json BLOB NOT NULL,sha256 BLOB NOT NULL CHECK(length(sha256)=32),reserve_bytes INTEGER NOT NULL CHECK(reserve_bytes>0),work_key BLOB UNIQUE CHECK(work_key IS NULL OR length(work_key)=32))";
const METADATA_BYTES: u64 = 8192;
const VALUE_LIMIT: u64 = 64 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Sources {
    pub config: SourceObservationConfig,
    pub node: sandproof_protocol::internal::NodeIdentity,
    pub max_sessions: u16,
    pub records: Vec<SourceWorkRecord>,
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Configuration {
    config: SourceObservationConfig,
    node: sandproof_protocol::internal::NodeIdentity,
    max_sessions: u16,
}
impl From<&Sources> for Configuration {
    fn from(sources: &Sources) -> Self {
        Self {
            config: sources.config.clone(),
            node: sources.node.clone(),
            max_sessions: sources.max_sessions,
        }
    }
}

pub(super) fn records_per_session(connection: &Connection) -> Result<u64, JournalError> {
    let policy =
        super::super::super::checkpoint::config(connection)?.ok_or(JournalError::CorruptStore)?;
    Ok(policy.max_operations_per_sandbox - 2)
}
fn reserved_records(connection: &Connection, sessions: u16) -> Result<u64, JournalError> {
    Ok(u64::from(sessions) * records_per_session(connection)?)
}
/// Pure `SQLite` `u64 -> i64` non-overflowing conversion guard extracted from
/// `source_work::codec::sql`.
#[must_use]
#[expect(
    clippy::cast_possible_wrap,
    clippy::checked_conversions,
    reason = "explicit bound avoids TryFrom in Aeneas extraction before casting"
)]
pub(crate) fn sql_i64(value: u64) -> Option<i64> {
    if value <= i64::MAX as u64 {
        Some(value as i64)
    } else {
        None
    }
}

/// Pure `SQLite` `controller_source_work_records` row-count, id-bounds,
/// reserve-bytes, and payload-length integrity check extracted from
/// `source_work::codec::load_records`. Accepts both lazy sparse rows
/// (`0 <= row_count <= expected_rows_sql`) and legacy pre-allocated rows.
#[must_use]
#[expect(
    clippy::cast_sign_loss,
    clippy::too_many_arguments,
    reason = "max_len is guarded non-negative before casting; arguments mirror the SQL aggregate row"
)]
pub(crate) fn source_work_rows_valid(
    expected_rows_sql: i64,
    reserve: u64,
    reserve_sql: i64,
    max_sql_value_bytes: u64,
    row_count: i64,
    min_id: i64,
    max_id: i64,
    min_reserve: i64,
    max_reserve: i64,
    max_len: i64,
) -> bool {
    if reserve > max_sql_value_bytes || reserve > VALUE_LIMIT || row_count < 0 {
        return false;
    }
    if row_count > expected_rows_sql {
        return false;
    }
    if row_count == 0 {
        return min_id == 0 && max_id == 0 && max_len == 0;
    }
    min_id >= 1
        && max_id <= expected_rows_sql
        && min_reserve == reserve_sql
        && max_reserve == reserve_sql
        && max_len >= 0
        && (max_len as u64) <= reserve
}

fn sql(value: u64) -> Result<i64, JournalError> {
    sql_i64(value).ok_or(JournalError::MaintenanceCapacity)
}
fn schema(connection: &Connection, name: &str, expected: &str) -> Result<(), JournalError> {
    let found: Option<String> = connection
        .query_row(
            "SELECT sql FROM sqlite_master WHERE type='table' AND name=?1",
            [name],
            |row| row.get(0),
        )
        .optional()?;
    if found.as_deref() != Some(expected) {
        return Err(JournalError::CorruptStore);
    }
    Ok(())
}
fn checked<T: serde::de::DeserializeOwned + Serialize>(
    bytes: &[u8],
    sha: &[u8],
) -> Result<T, JournalError> {
    let value: T = serde_json::from_slice(bytes).map_err(|_| JournalError::CorruptStore)?;
    if Sha256::digest(bytes).as_slice() != sha || serde_json::to_vec(&value)? != bytes {
        return Err(JournalError::CorruptStore);
    }
    Ok(value)
}

pub(super) fn load(connection: &Connection) -> Result<Option<Sources>, JournalError> {
    let version: i64 = connection.query_row(
        "SELECT version FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    let exists: bool = connection.query_row("SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE name IN ('controller_source_work','controller_source_work_records'))", [], |row| row.get(0))?;
    if version != crate::LIFECYCLE_STORE_FORMAT_VERSION {
        return if exists {
            Err(JournalError::CorruptStore)
        } else {
            Ok(None)
        };
    }
    schema(connection, "controller_source_work", TABLE)?;
    schema(connection, "controller_source_work_records", RECORDS_TABLE)?;
    let count: i64 =
        connection.query_row("SELECT count(*) FROM controller_source_work", [], |row| {
            row.get(0)
        })?;
    let (len, reserve): (i64, i64) = connection.query_row(
        "SELECT length(state_json),reserve_bytes FROM controller_source_work WHERE id=1",
        [],
        |row| Ok((row.get(0)?, row.get(1)?)),
    )?;
    let cap =
        super::super::super::capacity::config(connection)?.ok_or(JournalError::CorruptStore)?;
    if count != 1
        || reserve != sql(METADATA_BYTES)?
        || u64::try_from(len).map_err(|_| JournalError::CorruptStore)? > METADATA_BYTES
        || METADATA_BYTES > cap.max_sql_value_bytes
    {
        return Err(JournalError::CorruptStore);
    }
    let (bytes, sha): (Vec<u8>, Vec<u8>) = connection.query_row(
        "SELECT state_json,sha256 FROM controller_source_work WHERE id=1",
        [],
        |row| Ok((row.get(0)?, row.get(1)?)),
    )?;
    let config: Configuration = checked(&bytes, &sha)?;
    if !config.config.valid() || !(1..=4096).contains(&config.max_sessions) {
        return Err(JournalError::CorruptStore);
    }
    let records = load_records(connection, &config, &cap)?;
    Ok(Some(Sources {
        config: config.config,
        node: config.node,
        max_sessions: config.max_sessions,
        records,
    }))
}

fn load_records(
    connection: &Connection,
    config: &Configuration,
    cap: &crate::CapacityConfig,
) -> Result<Vec<SourceWorkRecord>, JournalError> {
    let reserve = config.config.required_bytes(1);
    let rows = reserved_records(connection, config.max_sessions)?;
    let bounds: (i64, i64, i64, i64, i64, i64) = connection.query_row("SELECT count(*),COALESCE(min(id),0),COALESCE(max(id),0),COALESCE(min(reserve_bytes),0),COALESCE(max(reserve_bytes),0),COALESCE(max(length(state_json)),0) FROM controller_source_work_records", [], |row| Ok((row.get(0)?,row.get(1)?,row.get(2)?,row.get(3)?,row.get(4)?,row.get(5)?)))?;
    if reserve > cap.max_sql_value_bytes || reserve > VALUE_LIMIT {
        return Err(JournalError::CorruptStore);
    }
    let rows_sql = sql(rows)?;
    let reserve_sql = sql(reserve)?;
    if !source_work_rows_valid(
        rows_sql,
        reserve,
        reserve_sql,
        cap.max_sql_value_bytes,
        bounds.0,
        bounds.1,
        bounds.2,
        bounds.3,
        bounds.4,
        bounds.5,
    ) {
        return Err(JournalError::CorruptStore);
    }
    let mut statement = connection.prepare(
        "SELECT state_json,sha256,work_key FROM controller_source_work_records ORDER BY id",
    )?;
    let mut records = Vec::new();
    for row in statement.query_map([], |row| {
        Ok((
            row.get::<_, Vec<u8>>(0)?,
            row.get::<_, Vec<u8>>(1)?,
            row.get::<_, Option<Vec<u8>>>(2)?,
        ))
    })? {
        let (bytes, sha, key) = row?;
        if bytes.as_slice() == b"null"
            && sha.as_slice() == NULL_JSON_SHA256.as_slice()
            && key.is_none()
        {
            continue;
        }
        let record: Option<SourceWorkRecord> = checked(&bytes, &sha)?;
        match (record, key) {
            (None, None) => (),
            (Some(record), Some(key))
                if key.as_slice() == record.work.requirement.work_binding.as_bytes()
                    && record.work.requirement.work_binding
                        == super::digest(&serde_json::to_vec(&record.work.anchor)?) =>
            {
                records.push(record);
            }
            _ => return Err(JournalError::CorruptStore),
        }
    }
    Ok(records)
}

pub(super) fn save(
    connection: &Connection,
    sources: &Sources,
    max_sessions: u16,
) -> Result<(), JournalError> {
    save_returning_ids(connection, sources, max_sessions).map(|_| ())
}

#[expect(
    clippy::too_many_lines,
    reason = "keeps O(mutated rows) header check, digest compare, and lazy insert/update localized"
)]
pub(super) fn save_returning_ids(
    connection: &Connection,
    sources: &Sources,
    max_sessions: u16,
) -> Result<Vec<i64>, JournalError> {
    // Verify metadata header only (O(1)) without reading, JSON-parsing, or
    // SHA-256ing unchanged rows in `controller_source_work_records`.
    let version: i64 = connection.query_row(
        "SELECT version FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    if version != crate::LIFECYCLE_STORE_FORMAT_VERSION {
        return Err(JournalError::CorruptStore);
    }
    let cap =
        super::super::super::capacity::config(connection)?.ok_or(JournalError::CorruptStore)?;
    let (meta_len, meta_reserve): (i64, i64) = connection.query_row(
        "SELECT length(state_json),reserve_bytes FROM controller_source_work WHERE id=1",
        [],
        |row| Ok((row.get(0)?, row.get(1)?)),
    )?;
    if meta_reserve != sql(METADATA_BYTES)?
        || u64::try_from(meta_len).map_err(|_| JournalError::CorruptStore)? > METADATA_BYTES
        || METADATA_BYTES > cap.max_sql_value_bytes
    {
        return Err(JournalError::CorruptStore);
    }
    let (meta_bytes, meta_sha): (Vec<u8>, Vec<u8>) = connection.query_row(
        "SELECT state_json,sha256 FROM controller_source_work WHERE id=1",
        [],
        |row| Ok((row.get(0)?, row.get(1)?)),
    )?;
    let config: Configuration = checked(&meta_bytes, &meta_sha)?;
    if sources.config != config.config
        || sources.node != config.node
        || sources.max_sessions != config.max_sessions
        || max_sessions != sources.max_sessions
    {
        return Err(JournalError::CorruptStore);
    }
    let max_rows = reserved_records(connection, max_sessions)?;
    if sources.records.len() as u64 > max_rows {
        return Err(JournalError::MaintenanceCapacity);
    }
    let reserve = sources.config.required_bytes(1);
    if reserve > cap.max_sql_value_bytes || reserve > VALUE_LIMIT {
        return Err(JournalError::CorruptStore);
    }
    let mut keys = BTreeSet::new();
    let mut encoded = Vec::with_capacity(sources.records.len());
    for record in &sources.records {
        let key = *record.work.requirement.work_binding.as_bytes();
        if !keys.insert(key)
            || super::digest(&serde_json::to_vec(&record.work.anchor)?)
                != record.work.requirement.work_binding
        {
            return Err(JournalError::CorruptStore);
        }
        let bytes = serde_json::to_vec(record)?;
        if bytes.len() as u64 > reserve {
            return Err(JournalError::MaintenanceCapacity);
        }
        let digest: [u8; 32] = Sha256::digest(&bytes).into();
        encoded.push((key, bytes, digest, record));
    }
    // Existing responsibilities cannot be dropped by a general source update.
    // Check only the indexed 32-byte `work_key` column without decoding blobs.
    let mut existing_keys_stmt = connection.prepare(
        "SELECT work_key FROM controller_source_work_records WHERE work_key IS NOT NULL",
    )?;
    for row in existing_keys_stmt.query_map([], |row| row.get::<_, Vec<u8>>(0))? {
        let existing_key = row?;
        let Ok(arr): Result<[u8; 32], _> = existing_key.try_into() else {
            return Err(JournalError::CorruptStore);
        };
        if !keys.contains(&arr) {
            return Err(JournalError::Conflict);
        }
    }
    let max_rows_sql = sql(max_rows)?;
    let mut mutated_ids = Vec::new();
    for (key, bytes, digest, record) in encoded {
        let existing: Option<(i64, Vec<u8>)> = connection
            .query_row(
                "SELECT id, sha256 FROM controller_source_work_records WHERE work_key=?1",
                [key.as_slice()],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )
            .optional()?;
        if let Some((id, existing_sha)) = existing {
            if existing_sha.as_slice() == digest.as_slice() {
                // Unchanged row: skip JSON decode, fact check, and SQL UPDATE.
                continue;
            }
            // Only decode & fact-check the mutated row(s).
            let (old_bytes, old_reserve): (Vec<u8>, i64) = connection.query_row(
                "SELECT state_json, reserve_bytes FROM controller_source_work_records WHERE id=?1",
                [id],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )?;
            if old_reserve != sql(reserve)? {
                return Err(JournalError::CorruptStore);
            }
            let old_record: SourceWorkRecord = checked(&old_bytes, &existing_sha)?;
            if old_record.work != record.work
                || !super::retirement::preserves_saved_facts(&old_record, record)
            {
                return Err(JournalError::Conflict);
            }
            if connection.execute(
                "UPDATE controller_source_work_records SET state_json=?1,sha256=?2,work_key=?3 WHERE id=?4 AND (work_key IS NULL OR work_key=?3)",
                params![bytes, digest.as_slice(), key.as_slice(), id],
            )? != 1
            {
                return Err(JournalError::CorruptStore);
            }
            mutated_ids.push(id);
            continue;
        }
        // Prefer reusing an empty legacy slot if present; otherwise lazily
        // insert a new row on demand within 1..=max_rows.
        let free_legacy: Option<i64> = connection.query_row(
            "SELECT min(id) FROM controller_source_work_records WHERE work_key IS NULL",
            [],
            |row| row.get(0),
        )?;
        if let Some(id) = free_legacy {
            if connection.execute(
                "UPDATE controller_source_work_records SET state_json=?1,sha256=?2,work_key=?3 WHERE id=?4 AND work_key IS NULL",
                params![bytes, digest.as_slice(), key.as_slice(), id],
            )? != 1
            {
                return Err(JournalError::CorruptStore);
            }
            mutated_ids.push(id);
            continue;
        }
        let (count, max_id): (i64, i64) = connection.query_row(
            "SELECT count(*), COALESCE(max(id), 0) FROM controller_source_work_records",
            [],
            |row| Ok((row.get(0)?, row.get(1)?)),
        )?;
        if count >= max_rows_sql {
            return Err(JournalError::MaintenanceCapacity);
        }
        let next_id = if max_id < max_rows_sql {
            max_id + 1
        } else {
            let mut stmt =
                connection.prepare("SELECT id FROM controller_source_work_records ORDER BY id")?;
            let mut expected = 1_i64;
            for row in stmt.query_map([], |row| row.get::<_, i64>(0))? {
                let id = row?;
                if id != expected {
                    break;
                }
                expected += 1;
            }
            if expected > max_rows_sql {
                return Err(JournalError::MaintenanceCapacity);
            }
            expected
        };
        if connection.execute(
            "INSERT INTO controller_source_work_records(id,state_json,sha256,reserve_bytes,work_key) VALUES(?1,?2,?3,?4,?5)",
            params![next_id, bytes, digest.as_slice(), sql(reserve)?, key.as_slice()],
        )? != 1
        {
            return Err(JournalError::CorruptStore);
        }
        mutated_ids.push(next_id);
    }
    Ok(mutated_ids)
}

// Only final native Retire may consume the exact rows validated against its
// OLD World in the same transaction. General save still cannot drop a row.
pub(in crate::controller) fn remove_retired(
    connection: &Connection,
    expected: &[SourceWorkRecord],
) -> Result<(), JournalError> {
    if connection.is_autocommit() {
        return Err(JournalError::UnsupportedInput);
    }
    if expected.is_empty() {
        return Ok(());
    }
    let current = load(connection)?.ok_or(JournalError::UnsupportedStore)?;
    let mut keys = BTreeSet::new();
    for record in expected {
        let key = record.work.requirement.work_binding;
        if !keys.insert(key.as_bytes().to_vec())
            || !current.records.contains(record)
            || (record.capture.is_some() && !super::retirement::is_settled(record))
            || (record.capture.is_none() && record.retirement.is_some())
            || super::retirement::material_charge(record)? != 0
        {
            return Err(JournalError::UnresolvedAction);
        }
        let (id,bytes,sha,reserve):(i64,Vec<u8>,Vec<u8>,i64)=connection.query_row(
            "SELECT id,state_json,sha256,reserve_bytes FROM controller_source_work_records WHERE work_key=?1",
            [key.as_bytes().as_slice()],|row|Ok((row.get(0)?,row.get(1)?,row.get(2)?,row.get(3)?)),
        )?;
        let stored: Option<SourceWorkRecord> = checked(&bytes, &sha)?;
        if id < 1
            || stored.as_ref() != Some(record)
            || bytes != serde_json::to_vec(record)?
            || reserve != sql(current.config.required_bytes(1))?
        {
            return Err(JournalError::CorruptStore);
        }
        let empty = b"null";
        if connection.execute(
            "UPDATE controller_source_work_records SET state_json=?1,sha256=?2,work_key=NULL WHERE id=?3 AND state_json=?4 AND sha256=?5 AND work_key=?6",
            params![empty.as_slice(),Sha256::digest(empty).as_slice(),id,bytes,sha,key.as_bytes().as_slice()],
        )?!=1 {return Err(JournalError::CorruptStore)}
    }
    Ok(())
}

pub(super) fn initialize(
    connection: &Connection,
    config: SourceObservationConfig,
    inbox: &super::super::LifecycleInboxConfig,
) -> Result<(), JournalError> {
    if !config.valid() || !(1..=4096).contains(&inbox.max_sessions) {
        return Err(JournalError::UnsupportedInput);
    }
    let rows = reserved_records(connection, inbox.max_sessions)?;
    let reserve = config.required_bytes(1);
    let cap =
        super::super::super::capacity::config(connection)?.ok_or(JournalError::CorruptStore)?;
    // All rows are created now, including each future 32-byte work key. This
    // lower bound excludes other tables; the original final transaction check
    // also includes their actual/reserved bytes and rows before committing.
    let source_bytes = METADATA_BYTES + 48 + rows * (reserve + 80);
    if reserve > cap.max_sql_value_bytes
        || reserve > VALUE_LIMIT
        || METADATA_BYTES > cap.max_sql_value_bytes
        || rows + 1 > cap.max_sql_rows
        || source_bytes > cap.max_sql_bytes
    {
        return Err(JournalError::MaintenanceCapacity);
    }
    let value = Configuration {
        config,
        node: inbox.node.clone(),
        max_sessions: inbox.max_sessions,
    };
    let bytes = serde_json::to_vec(&value)?;
    if bytes.len() as u64 > METADATA_BYTES {
        return Err(JournalError::MaintenanceCapacity);
    }
    connection.execute_batch(TABLE)?;
    connection.execute_batch(RECORDS_TABLE)?;
    connection.execute(
        "INSERT INTO controller_source_work VALUES(1,?1,?2,?3)",
        params![
            bytes,
            Sha256::digest(&bytes).as_slice(),
            sql(METADATA_BYTES)?
        ],
    )?;
    // Lazy insertion: do NOT pre-insert `max_sessions * (N - 2)` empty rows
    // at startup; rows are inserted on demand inside `save()` within `1..=rows`.
    Ok(())
}

pub(in crate::controller) fn validate(
    connection: &Connection,
    world: &sandbox_controller_core::World,
) -> Result<(), JournalError> {
    let Some(sources) = load(connection)? else {
        return Ok(());
    };
    let inbox = super::super::codec::load(connection)?.ok_or(JournalError::CorruptStore)?;
    validate_loaded(connection, world, &sources, &inbox)
}

pub(in crate::controller) fn validate_with_inbox(
    connection: &Connection,
    world: &sandbox_controller_core::World,
    inbox: &super::super::Inbox,
) -> Result<(), JournalError> {
    let Some(sources) = load(connection)? else {
        return Ok(());
    };
    validate_loaded(connection, world, &sources, inbox)
}

/// Targeted `O(|dirty_ids|)` pre-commit validation for `controller_source_work_records`
/// rows mutated in the current transaction: checks table schemas, metadata header,
/// row-bound aggregate invariants, exact SHA-256 + canonical JSON round-trip, and
/// per-record world invariants. Falls back to full `validate_with_inbox` if any
/// dirty row involves cross-record retirement relations.
#[allow(
    clippy::too_many_lines,
    reason = "targeted dirty source-work validation keeps schema, metadata, digest and world checks together"
)]
pub(in crate::controller) fn validate_dirty_records(
    connection: &Connection,
    world: &sandbox_controller_core::World,
    inbox: &super::super::Inbox,
    dirty_ids: &BTreeSet<i64>,
    cached_namespace: Option<&str>,
) -> Result<(), JournalError> {
    type SourceWorkRow = (Vec<u8>, Vec<u8>, i64, Option<Vec<u8>>);
    if dirty_ids.is_empty() {
        return Ok(());
    }
    let version: i64 = connection.query_row(
        "SELECT version FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    if version != crate::LIFECYCLE_STORE_FORMAT_VERSION {
        return Err(JournalError::CorruptStore);
    }
    schema(connection, "controller_source_work", TABLE)?;
    schema(connection, "controller_source_work_records", RECORDS_TABLE)?;
    let cap =
        super::super::super::capacity::config(connection)?.ok_or(JournalError::CorruptStore)?;
    let (meta_len, meta_reserve): (i64, i64) = connection.query_row(
        "SELECT length(state_json),reserve_bytes FROM controller_source_work WHERE id=1",
        [],
        |row| Ok((row.get(0)?, row.get(1)?)),
    )?;
    if meta_reserve != sql(METADATA_BYTES)?
        || u64::try_from(meta_len).map_err(|_| JournalError::CorruptStore)? > METADATA_BYTES
        || METADATA_BYTES > cap.max_sql_value_bytes
    {
        return Err(JournalError::CorruptStore);
    }
    let (meta_bytes, meta_sha): (Vec<u8>, Vec<u8>) = connection.query_row(
        "SELECT state_json,sha256 FROM controller_source_work WHERE id=1",
        [],
        |row| Ok((row.get(0)?, row.get(1)?)),
    )?;
    let config: Configuration = checked(&meta_bytes, &meta_sha)?;
    if !config.config.valid()
        || !(1..=4096).contains(&config.max_sessions)
        || config.node != inbox.config.node
        || config.max_sessions != inbox.config.max_sessions
    {
        return Err(JournalError::CorruptStore);
    }
    let reserve = config.config.required_bytes(1);
    let max_rows = reserved_records(connection, config.max_sessions)?;
    let bounds: (i64, i64, i64, i64, i64, i64) = connection.query_row(
        "SELECT count(*),COALESCE(min(id),0),COALESCE(max(id),0),COALESCE(min(reserve_bytes),0),COALESCE(max(reserve_bytes),0),COALESCE(max(length(state_json)),0) FROM controller_source_work_records",
        [],
        |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?, row.get(4)?, row.get(5)?)),
    )?;
    if !source_work_rows_valid(
        sql(max_rows)?,
        reserve,
        sql(reserve)?,
        cap.max_sql_value_bytes,
        bounds.0,
        bounds.1,
        bounds.2,
        bounds.3,
        bounds.4,
        bounds.5,
    ) {
        return Err(JournalError::CorruptStore);
    }
    let reserve_sql = sql(reserve)?;
    let high_water = crate::controller::allocators::input_high_water(connection)?;
    let owned_ns;
    let namespace = if let Some(ns) = cached_namespace {
        ns
    } else {
        owned_ns = crate::controller::checkpoint::namespace(connection)?;
        owned_ns.as_str()
    };
    let mut needs_full = false;
    for &id in dirty_ids {
        let row: Option<SourceWorkRow> = connection
            .query_row(
                "SELECT state_json,sha256,reserve_bytes,work_key FROM controller_source_work_records WHERE id=?1",
                [id],
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?)),
            )
            .optional()?;
        let Some((bytes, sha, row_reserve, key)) = row else {
            return Err(JournalError::CorruptStore);
        };
        if row_reserve != reserve_sql || bytes.len() as u64 > reserve {
            return Err(JournalError::CorruptStore);
        }
        if bytes.as_slice() == b"null"
            && sha.as_slice() == NULL_JSON_SHA256.as_slice()
            && key.is_none()
        {
            continue;
        }
        let record: Option<SourceWorkRecord> = checked(&bytes, &sha)?;
        match (record, key) {
            (None, None) => {}
            (Some(record), Some(key))
                if key.as_slice() == record.work.requirement.work_binding.as_bytes()
                    && record.work.requirement.work_binding
                        == super::digest(&serde_json::to_vec(&record.work.anchor)?) =>
            {
                let _ = super::retirement::material_charge(&record)?;
                super::retirement::validate_material_release(&record, world, high_water)?;
                super::snapshot::validate_record_with_namespace_and_verified_anchor(
                    world,
                    inbox,
                    &config.config,
                    namespace,
                    &record,
                )?;
                super::full::validate_record(&record, world)?;
                super::restore::validate_record(&record, world)?;
                super::retirement::validate_record(&record, world)?;
                if record.retirement.is_some() {
                    needs_full = true;
                }
            }
            _ => return Err(JournalError::CorruptStore),
        }
    }
    if needs_full {
        return validate_with_inbox(connection, world, inbox);
    }
    Ok(())
}

fn validate_loaded(
    connection: &Connection,
    world: &sandbox_controller_core::World,
    sources: &Sources,
    inbox: &super::super::Inbox,
) -> Result<(), JournalError> {
    if sources.node != inbox.config.node || sources.max_sessions != inbox.config.max_sessions {
        return Err(JournalError::CorruptStore);
    }
    let reserved = sources.records.iter().try_fold(0_u64, |sum, r| {
        sum.checked_add(super::retirement::material_charge(r)?)
            .ok_or(JournalError::CorruptStore)
    })?;
    if reserved > sources.config.max_material_bytes {
        return Err(JournalError::CorruptStore);
    }
    super::retirement::validate_relations(&sources.records, world)?;
    if !sources.records.is_empty() {
        let high_water = crate::controller::allocators::input_high_water(connection)?;
        let per_session_limit = records_per_session(connection)?;
        let namespace = crate::controller::checkpoint::namespace(connection)?;
        let mut session_counts: BTreeMap<&str, u64> = BTreeMap::new();
        let mut seen_keys: BTreeSet<(&str, &str, u64, u64)> = BTreeSet::new();
        for record in &sources.records {
            super::retirement::validate_material_release(record, world, high_water)?;
            super::snapshot::validate_record_with_namespace_and_verified_anchor(
                world,
                inbox,
                &sources.config,
                &namespace,
                record,
            )?;
            super::full::validate_record(record, world)?;
            super::restore::validate_record(record, world)?;
            super::retirement::validate_record(record, world)?;
            let binding = &record.work.request().request.binding;
            let count = session_counts
                .entry(binding.session.as_protocol_id().as_str())
                .or_insert(0);
            *count += 1;
            let key = (
                binding.key.deployment.as_str(),
                binding.key.owner.as_str(),
                binding.key.window.get(),
                binding.key.sequence.get(),
            );
            if *count > per_session_limit || !seen_keys.insert(key) {
                return Err(JournalError::CorruptStore);
            }
        }
    }
    Ok(())
}

pub(in crate::controller) fn charged_bytes_from_sizes(
    current: u64,
    length: u64,
    is_blob: bool,
    future_sql: i64,
    has_null_work_key: bool,
    cap: &crate::CapacityConfig,
) -> Result<u64, JournalError> {
    let bytes =
        super::super::codec::charged_bytes_from_sizes(current, length, is_blob, future_sql, cap)?;
    // Empty pre-reserved rows still owe their future unique 32-byte work key.
    // The four-column metadata row has no key. Populated record rows already
    // have these bytes in the ordinary SQL value accounting.
    if has_null_work_key {
        return bytes
            .checked_add(32)
            .ok_or(JournalError::MaintenanceCapacity);
    }
    Ok(bytes)
}

#[cfg(test)]
pub(in crate::controller) fn charged_bytes(
    row: &rusqlite::Row<'_>,
    current: u64,
    cap: &crate::CapacityConfig,
) -> Result<u64, JournalError> {
    let bytes = super::super::codec::charged_bytes(row, current, cap)?;
    // Empty pre-reserved rows still owe their future unique 32-byte work key.
    // The four-column metadata row has no key. Populated record rows already
    // have these bytes in the ordinary SQL value accounting.
    if row.as_ref().column_count() == 5
        && matches!(row.get_ref(4)?, rusqlite::types::ValueRef::Null)
    {
        return bytes
            .checked_add(32)
            .ok_or(JournalError::MaintenanceCapacity);
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::tests_support::lifecycle_application as v3;
    use crate::{
        ControllerJournal, NeverCrash,
        application::WorkEvidence,
        capture::{HostEpochObservation, RawSourceObservation, SourceProcessIdentity},
    };
    use sandproof_protocol::lifecycle::{
        CaptureId, ExpectedSession, IncarnationId, LifecycleOperation,
    };
    use std::sync::{Arc, Mutex};
    use v3::fixture::{State, TestEpoch, TestHost};

    type Evidence = <TestHost as WorkEvidence>::Evidence;

    fn prepared_store(path: &std::path::Path) -> (ControllerJournal, SourceWorkRecord) {
        let state = Arc::new(Mutex::new(State {
            epoch: TestEpoch::Matching,
            source: Some(SourceProcessIdentity {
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
        let record = journal
            .prepare_lifecycle_source_work::<Evidence>(&unload, &v3::context(), 10, &mut NeverCrash)
            .unwrap();
        (journal, record)
    }

    #[test]
    fn load_records_tampered_empty_row_fails_closed() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("db");
        let (journal, _record) = prepared_store(&path);
        let world = journal.world().unwrap();

        // Seed an empty legacy `b"null"` row so we tamper strictly with the fast-path cases.
        let (next_id, reserve): (i64, i64) = journal
            .journal
            .connection
            .query_row(
                "SELECT COALESCE(max(id), 0) + 1, COALESCE(min(reserve_bytes), 0) FROM controller_source_work_records",
                [],
                |row| Ok((row.get(0)?, row.get(1)?)),
            )
            .unwrap();
        journal
            .journal
            .connection
            .execute(
                "INSERT INTO controller_source_work_records(id,state_json,sha256,reserve_bytes,work_key) VALUES(?1,?2,?3,?4,NULL)",
                params![
                    next_id,
                    b"null".as_slice(),
                    NULL_JSON_SHA256.as_slice(),
                    reserve
                ],
            )
            .unwrap();
        let empty_id = next_id;

        // Baseline valid empty rows succeed via fast path.
        assert!(load(&journal.journal.connection).unwrap().is_some());

        // Case 1: b"null" with wrong sha256.
        {
            let tx = journal.journal.connection.unchecked_transaction().unwrap();
            let wrong_sha = [0xAA_u8; 32];
            tx.execute(
                "UPDATE controller_source_work_records SET state_json=?1, sha256=?2, work_key=NULL WHERE id=?3",
                params![b"null".as_slice(), wrong_sha.as_slice(), empty_id],
            )
            .unwrap();
            assert!(matches!(load(&tx), Err(JournalError::CorruptStore)));
            assert!(matches!(
                validate(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
        }

        // Case 2: b"null" with valid sha256 but non-null work_key.
        {
            let tx = journal.journal.connection.unchecked_transaction().unwrap();
            let valid_sha = Sha256::digest(b"null");
            let fake_key = [0xBB_u8; 32];
            tx.execute(
                "UPDATE controller_source_work_records SET state_json=?1, sha256=?2, work_key=?3 WHERE id=?4",
                params![
                    b"null".as_slice(),
                    valid_sha.as_slice(),
                    fake_key.as_slice(),
                    empty_id
                ],
            )
            .unwrap();
            assert!(matches!(load(&tx), Err(JournalError::CorruptStore)));
            assert!(matches!(
                validate(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
        }

        // Case 3: padded b" null " even with matching sha256.
        {
            let tx = journal.journal.connection.unchecked_transaction().unwrap();
            let padded = b" null ";
            let padded_sha = Sha256::digest(padded);
            tx.execute(
                "UPDATE controller_source_work_records SET state_json=?1, sha256=?2, work_key=NULL WHERE id=?3",
                params![padded.as_slice(), padded_sha.as_slice(), empty_id],
            )
            .unwrap();
            assert!(matches!(load(&tx), Err(JournalError::CorruptStore)));
            assert!(matches!(
                validate(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
        }
    }

    #[test]
    fn save_skips_unchanged_rows_and_persists_modified_and_new_rows() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("db");
        let (journal, record) = prepared_store(&path);
        let world = journal.world().unwrap();

        let tx = journal.journal.connection.unchecked_transaction().unwrap();
        let inbox = super::super::super::codec::load(&tx).unwrap().unwrap();
        let mut sources = load(&tx).unwrap().unwrap();
        let max_sessions = inbox.config.max_sessions;

        // No-op re-save must execute zero SQL row modifications.
        let before = tx.total_changes();
        save(&tx, &sources, max_sessions).unwrap();
        assert_eq!(tx.total_changes() - before, 0);

        // Modified row must be persisted (exactly 1 row change).
        let req = record.work.requirement();
        sources.records[0].observation = Some(RawSourceObservation {
            work_binding: req.work_binding,
            resource: req.resource.clone(),
            source: req.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 100,
            disk_bytes: 4096,
        });
        let before = tx.total_changes();
        save(&tx, &sources, max_sessions).unwrap();
        assert_eq!(tx.total_changes() - before, 1);

        // Re-saving the now-current modified row must again skip rewriting.
        let before = tx.total_changes();
        save(&tx, &sources, max_sessions).unwrap();
        assert_eq!(tx.total_changes() - before, 0);

        // Loaded and validated state matches exactly.
        let reloaded = load(&tx).unwrap().unwrap();
        assert_eq!(reloaded, sources);
        validate_with_inbox(&tx, &world, &inbox).unwrap();

        // New-row insertion path: reset the slot in-tx and save `sources` back.
        let empty = b"null";
        tx.execute(
            "UPDATE controller_source_work_records SET state_json=?1, sha256=?2, work_key=NULL WHERE work_key=?3",
            params![
                empty.as_slice(),
                Sha256::digest(empty).as_slice(),
                record.work.requirement.work_binding.as_bytes().as_slice()
            ],
        )
        .unwrap();
        let before = tx.total_changes();
        save(&tx, &sources, max_sessions).unwrap();
        assert_eq!(tx.total_changes() - before, 1);
        assert_eq!(load(&tx).unwrap().unwrap(), sources);
        validate_with_inbox(&tx, &world, &inbox).unwrap();
    }

    #[test]
    fn orphan_source_work_without_inbox_fails_validate_and_load() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("db");
        let (journal, _record) = prepared_store(&path);
        let world = journal.world().unwrap();

        // Case 1: valid store with inbox + source_work succeeds.
        assert!(
            super::super::super::codec::validate_and_load(&journal.journal.connection, &world)
                .unwrap()
                .is_some()
        );

        // Case 2: current format version with source_work present but inbox table dropped.
        {
            let tx = journal.journal.connection.unchecked_transaction().unwrap();
            tx.execute_batch("DROP TABLE controller_lifecycle_inbox")
                .unwrap();
            assert!(matches!(
                super::super::super::codec::validate_and_load(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
            assert!(matches!(
                validate(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
        }

        // Case 3: older format version with orphan source_work tables present.
        {
            let tx = journal.journal.connection.unchecked_transaction().unwrap();
            let older_version = crate::LIFECYCLE_STORE_FORMAT_VERSION - 1;
            tx.execute(
                "UPDATE controller_meta SET version=?1 WHERE id=1",
                [older_version],
            )
            .unwrap();
            assert!(matches!(
                super::super::super::codec::validate_and_load(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
            assert!(matches!(
                validate(&tx, &world),
                Err(JournalError::CorruptStore)
            ));
        }
    }
}
