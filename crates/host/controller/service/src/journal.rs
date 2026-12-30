use crate::{JournalError, WorkerTransportError};
use rusqlite::{Connection, params};
use sandproof_protocol::{
    ActionIdentity, OperationId, SandboxId, TenantId, WorkAction, WorkReceipt,
};
use serde::Serialize;
use std::path::Path;
use std::time::Duration;

const APPLICATION_ID: i64 = 0x5350_4631; // SPF1
pub(crate) const MAINTAINED_FORMAT_VERSION: i64 = 5;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DispatchResult<E> {
    NoReadyAction,
    ReceiptRecorded(WorkReceipt<E>),
    OutcomeUnknown {
        identity: ActionIdentity,
        transport: WorkerTransportError,
    },
}

/// Bytes are a projection supplied by the controller reducer's adapter.
/// This journal never interprets or independently changes business state.
pub struct AcceptedWrite<C> {
    pub owner: TenantId,
    pub sandbox: SandboxId,
    pub operation: OperationId,
    pub expected_revision: Option<u64>,
    pub sandbox_state: Vec<u8>,
    pub operation_state: Vec<u8>,
    pub actions: Vec<WorkAction<C>>,
}

pub struct Journal {
    pub(crate) connection: Connection,
}

fn as_sql_integer(value: u64) -> Result<i64, JournalError> {
    i64::try_from(value).map_err(|_| JournalError::Conflict)
}

fn constraint_as_conflict(error: rusqlite::Error) -> JournalError {
    match &error {
        rusqlite::Error::SqliteFailure(code, _)
            if code.code == rusqlite::ErrorCode::ConstraintViolation =>
        {
            JournalError::Conflict
        }
        _ => JournalError::Sqlite(error),
    }
}

/// Controller-owned journals supply transactionally reserved outbox IDs.
pub(crate) fn write_accepted_with_ids<C: Serialize>(
    transaction: &rusqlite::Transaction<'_>,
    write: &AcceptedWrite<C>,
    outbox_ids: Option<&[i64]>,
) -> Result<u64, JournalError> {
    if outbox_ids.is_some_and(|ids| ids.len() != write.actions.len()) {
        return Err(JournalError::CorruptStore);
    }
    for action in &write.actions {
        action.identity.validate_version()?;
        if action.identity.owner != write.owner
            || action.identity.sandbox != write.sandbox
            || action.identity.operation != write.operation
        {
            return Err(JournalError::Conflict);
        }
        as_sql_integer(action.identity.attempt)?;
    }

    let next_revision = match write.expected_revision {
        Some(revision) => revision
            .checked_add(1)
            .ok_or(JournalError::RevisionConflict)?,
        None => 1,
    };
    let next_revision_sql = as_sql_integer(next_revision)?;
    if let Some(expected) = write.expected_revision {
        let changed = transaction.execute(
            "UPDATE sandboxes SET revision=?1, state_blob=?2
             WHERE sandbox_id=?3 AND owner_id=?4 AND revision=?5",
            params![
                next_revision_sql,
                &write.sandbox_state,
                write.sandbox.as_str(),
                write.owner.as_str(),
                as_sql_integer(expected)?
            ],
        )?;
        if changed != 1 {
            return Err(JournalError::RevisionConflict);
        }
    } else {
        transaction
            .execute(
                "INSERT INTO sandboxes (sandbox_id, owner_id, revision, state_blob)
                 VALUES (?1, ?2, ?3, ?4)",
                params![
                    write.sandbox.as_str(),
                    write.owner.as_str(),
                    next_revision_sql,
                    &write.sandbox_state
                ],
            )
            .map_err(constraint_as_conflict)?;
    }

    let changed = transaction.execute(
        "INSERT INTO operations (operation_id, sandbox_id, owner_id, state_blob)
         VALUES (?1, ?2, ?3, ?4)
         ON CONFLICT(operation_id) DO UPDATE SET state_blob=excluded.state_blob
         WHERE operations.sandbox_id=excluded.sandbox_id
           AND operations.owner_id=excluded.owner_id",
        params![
            write.operation.as_str(),
            write.sandbox.as_str(),
            write.owner.as_str(),
            &write.operation_state
        ],
    )?;
    if changed != 1 {
        return Err(JournalError::Conflict);
    }

    for (index, action) in write.actions.iter().enumerate() {
        transaction
            .execute(
                "INSERT INTO outbox
                 (id, sandbox_id, owner_id, operation_id, logical_action_id, attempt,
                  action_json, dispatch_state)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, 'ready')",
                params![
                    outbox_ids.map(|ids| ids[index]),
                    write.sandbox.as_str(),
                    write.owner.as_str(),
                    write.operation.as_str(),
                    action.identity.logical_action.as_str(),
                    as_sql_integer(action.identity.attempt)?,
                    serde_json::to_vec(action)?
                ],
            )
            .map_err(constraint_as_conflict)?;
    }
    Ok(next_revision)
}

/// Inspect only: the formal service never imports an older controller schema.
/// This also runs under the writer lease and again in the open transaction.
pub(crate) fn require_current_controller_store(
    connection: &Connection,
) -> Result<(), JournalError> {
    let app: i64 = connection.query_row("PRAGMA application_id", [], |row| row.get(0))?;
    let format: i64 = connection.query_row("PRAGMA user_version", [], |row| row.get(0))?;
    if app != APPLICATION_ID || format != MAINTAINED_FORMAT_VERSION {
        return Err(JournalError::UnsupportedStore);
    }
    let version: i64 = connection.query_row(
        "SELECT version FROM controller_meta WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    // 7 is the current base lifecycle schema. 8..11 and LIFECYCLE_STORE_FORMAT_VERSION
    // are durable feature gates (network/template/private-window/lifecycle evidence).
    if !(7..=11).contains(&version) && version != crate::LIFECYCLE_STORE_FORMAT_VERSION {
        return Err(JournalError::UnsupportedStore);
    }
    let maintenance: Vec<u8> = connection.query_row(
        "SELECT config_json FROM controller_maintenance_config WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    let maintenance: crate::MaintenanceConfig = serde_json::from_slice(&maintenance)?;
    let host: Vec<u8> = connection.query_row(
        "SELECT config_json FROM controller_bounded_config WHERE id=1",
        [],
        |row| row.get(0),
    )?;
    let host: crate::BoundedHostConfig = serde_json::from_slice(&host)?;
    if maintenance.capacity.is_none()
        || host.physical_storage.is_none()
        || host.console_policy != Some(crate::ConsolePolicy::Discard)
    {
        return Err(JournalError::UnsupportedStore);
    }
    Ok(())
}

impl Journal {
    pub(crate) fn open_controller(path: impl AsRef<Path>) -> Result<Self, JournalError> {
        let connection = Connection::open(path)?;
        connection.busy_timeout(Duration::from_secs(5))?;
        connection.execute_batch("PRAGMA trusted_schema=OFF; PRAGMA foreign_keys=ON;")?;

        let app_id: i64 = connection.query_row("PRAGMA application_id", [], |row| row.get(0))?;
        let format: i64 = connection.query_row("PRAGMA user_version", [], |row| row.get(0))?;
        if app_id != 0 || format != 0 {
            require_current_controller_store(&connection)?;
        } else {
            let user_objects: i64 = connection.query_row(
                "SELECT count(*) FROM sqlite_master WHERE name NOT LIKE 'sqlite_%'",
                [],
                |row| row.get(0),
            )?;
            if user_objects != 0 {
                return Err(JournalError::UnsupportedStore);
            }
        }

        let mode: String = connection.query_row("PRAGMA journal_mode=WAL", [], |row| row.get(0))?;
        if mode != "wal" {
            return Err(JournalError::UnsupportedStore);
        }
        connection.execute_batch("PRAGMA synchronous=FULL;")?;
        let synchronous: i64 = connection.query_row("PRAGMA synchronous", [], |row| row.get(0))?;
        let foreign_keys: i64 =
            connection.query_row("PRAGMA foreign_keys", [], |row| row.get(0))?;
        let trusted_schema: i64 =
            connection.query_row("PRAGMA trusted_schema", [], |row| row.get(0))?;
        if synchronous != 2 || foreign_keys != 1 || trusted_schema != 0 {
            return Err(JournalError::UnsupportedStore);
        }
        Ok(Self { connection })
    }
}
