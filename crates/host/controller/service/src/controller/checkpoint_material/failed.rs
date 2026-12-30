//! Material-free terminal rows keep the originally accepted plan.
use super::digest;
use crate::JournalError;
use rusqlite::{Connection, OptionalExtension, params};

pub(super) const SQL: &str = "CREATE TABLE IF NOT EXISTS host_checkpoint_material_failed (
    operation BLOB PRIMARY KEY NOT NULL CHECK(length(operation)<=512),
    checkpoint TEXT UNIQUE NOT NULL,
    digest BLOB NOT NULL CHECK(length(digest)=32),
    plan BLOB CHECK(plan IS NULL OR (typeof(plan)='blob' AND length(plan) BETWEEN 1 AND 32768))
)";

type FailedRow = (Vec<u8>, String, Vec<u8>, Option<Vec<u8>>);

pub(super) fn reject_replay(
    connection: &Connection,
    key: &[u8],
    checkpoint: &str,
    canonical: &[u8],
) -> Result<(), JournalError> {
    let failed: Option<FailedRow> = connection
        .query_row(
            "SELECT operation,checkpoint,digest,plan FROM host_checkpoint_material_failed
             WHERE operation=?1 OR checkpoint=?2 LIMIT 1",
            params![key, checkpoint],
            |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?, row.get(3)?)),
        )
        .optional()?;
    let Some((original_key, original_checkpoint, hash, plan)) = failed else {
        return Ok(());
    };
    if original_key != key
        || original_checkpoint != checkpoint
        || hash != digest(canonical).as_bytes()
    {
        return Err(JournalError::Conflict);
    }
    let Some(plan) = plan else {
        // A plan-free tombstone fences both identities. It supplies no original
        // body that can authenticate a terminal replay or admit new work.
        return Err(JournalError::UnresolvedAction);
    };
    if plan != canonical {
        return Err(JournalError::Conflict);
    }
    Err(JournalError::OperationFailed)
}

pub(super) fn copy_original(connection: &Connection, key: &[u8]) -> Result<(), JournalError> {
    connection.execute_batch(SQL)?;
    let copied = connection.execute(
        "INSERT INTO host_checkpoint_material_failed(operation,checkpoint,digest,plan)
         SELECT operation,checkpoint,digest,plan FROM host_checkpoint_material
         WHERE operation=?1 AND phase=0",
        [key],
    )?;
    if copied != 1 {
        return Err(JournalError::Conflict);
    }
    Ok(())
}
