//! Durable Mode 1 fork snapshot pins charged to the child sandbox's SQL budget.
//!
//! A child sandbox acquires a pin (`pinned = 1`) atomically inside
//! `admit_lifecycle_create`'s `WorldTransaction` and releases it (`pinned = 0`)
//! once `PrepareVm` completes (or compensation/destruction finishes), while
//! preserving `launch_target_json` so recovery during `Starting` still resolves
//! [`ForkLaunchTarget`]. The row is deleted only during child retirement
//! (`delete_details`).

use super::{codec, identity, model::Inbox, source_work};
use crate::{InternalLocalBinding, JournalError, capture::ForkLaunchTarget};
use rusqlite::{Connection, OptionalExtension, params};
use sandbox_controller_core as core;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CaptureId, ContentDigest, IncarnationId, LifecycleOperation, SessionId,
};

const TABLE_NAME: &str = "controller_fork_snapshot_pins";

const CREATE_TABLE_SQL: &str = "CREATE TABLE IF NOT EXISTS controller_fork_snapshot_pins(
    sandbox_id TEXT PRIMARY KEY NOT NULL CHECK(length(sandbox_id)>0 AND length(sandbox_id)<=128),
    parent_sandbox_id TEXT NOT NULL CHECK(length(parent_sandbox_id)>0 AND length(parent_sandbox_id)<=128),
    parent_work_binding BLOB NOT NULL CHECK(length(parent_work_binding)=32),
    manifest_digest BLOB NOT NULL CHECK(length(manifest_digest)=32),
    launch_target_json BLOB NOT NULL,
    pinned INTEGER NOT NULL CHECK(pinned IN (0,1))
);";

fn table_exists(conn: &Connection) -> Result<bool, JournalError> {
    Ok(conn.query_row(
        "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type='table' AND name=?1)",
        [TABLE_NAME],
        |row| row.get(0),
    )?)
}

fn add_count(total: u64, delta: u64) -> Result<u64, JournalError> {
    total
        .checked_add(delta)
        .ok_or(JournalError::MaintenanceCapacity)
}

fn sql_count_to_u64(count: i64) -> Result<u64, JournalError> {
    u64::try_from(count).map_err(|_| JournalError::CorruptStore)
}

/// Create `controller_fork_snapshot_pins` lazily on first fork pin acquire so
/// legacy/non-fork databases keep their original schema untouched.
pub(in crate::controller) fn ensure_table_tx(tx: &Connection) -> Result<(), JournalError> {
    tx.execute_batch(CREATE_TABLE_SQL)?;
    Ok(())
}

/// Insert an active (`pinned = 1`) fork pin row charged to `child_sandbox`.
pub(in crate::controller) fn acquire_pin_tx(
    tx: &Connection,
    namespace: &str,
    child_sandbox: core::SandboxId,
    parent_sandbox: core::SandboxId,
    parent_work_binding: ContentDigest,
    manifest_digest: ContentDigest,
    launch_target: &ForkLaunchTarget,
) -> Result<(), JournalError> {
    ensure_table_tx(tx)?;
    let child_id = identity::sandbox_id(namespace, child_sandbox)?;
    let parent_id = identity::sandbox_id(namespace, parent_sandbox)?;
    if launch_target.parent_sandbox != parent_sandbox
        || launch_target.work_binding != parent_work_binding
        || launch_target.manifest_digest != manifest_digest
    {
        return Err(JournalError::CorruptStore);
    }
    let bytes = serde_json::to_vec(launch_target)?;
    tx.execute(
        "INSERT INTO controller_fork_snapshot_pins(sandbox_id,parent_sandbox_id,parent_work_binding,manifest_digest,launch_target_json,pinned) VALUES(?1,?2,?3,?4,?5,1)",
        params![
            child_id.as_str(),
            parent_id.as_str(),
            parent_work_binding.as_bytes().as_slice(),
            manifest_digest.as_bytes().as_slice(),
            bytes,
        ],
    )?;
    Ok(())
}

/// Release a child sandbox's fork pin (`pinned = 0`) while keeping
/// `launch_target_json` intact for recovery while the child is still `Starting`.
/// Idempotent no-op when the table or row is absent.
pub(in crate::controller) fn release_pin_tx(
    tx: &Connection,
    namespace: &str,
    child_sandbox: core::SandboxId,
) -> Result<(), JournalError> {
    if !table_exists(tx)? {
        return Ok(());
    }
    let child_id = identity::sandbox_id(namespace, child_sandbox)?;
    tx.execute(
        "UPDATE controller_fork_snapshot_pins SET pinned = 0 WHERE sandbox_id = ?1",
        [child_id.as_str()],
    )?;
    Ok(())
}

/// Delete a child sandbox's fork pin row during terminal retirement
/// (`delete_details`). Idempotent no-op when the table or row is absent.
pub(in crate::controller) fn delete_child_row_tx(
    tx: &Connection,
    namespace: &str,
    child_sandbox: core::SandboxId,
) -> Result<(), JournalError> {
    if !table_exists(tx)? {
        return Ok(());
    }
    let child_id = identity::sandbox_id(namespace, child_sandbox)?;
    tx.execute(
        "DELETE FROM controller_fork_snapshot_pins WHERE sandbox_id = ?1",
        [child_id.as_str()],
    )?;
    Ok(())
}

/// Load the durable [`ForkLaunchTarget`] for `child_sandbox` regardless of
/// whether `pinned` is `1` or `0`.
pub(in crate::controller) fn load_launch_target(
    conn: &Connection,
    namespace: &str,
    child_sandbox: core::SandboxId,
) -> Result<Option<ForkLaunchTarget>, JournalError> {
    if !table_exists(conn)? {
        return Ok(None);
    }
    let child_id = identity::sandbox_id(namespace, child_sandbox)?;
    let row = conn
        .query_row(
            "SELECT parent_sandbox_id,parent_work_binding,manifest_digest,launch_target_json FROM controller_fork_snapshot_pins WHERE sandbox_id = ?1",
            [child_id.as_str()],
            |row| {
                Ok((
                    row.get::<_, String>(0)?,
                    row.get::<_, Vec<u8>>(1)?,
                    row.get::<_, Vec<u8>>(2)?,
                    row.get::<_, Vec<u8>>(3)?,
                ))
            },
        )
        .optional()?;
    let Some((parent_sandbox_id, parent_work_binding, manifest_digest, bytes)) = row else {
        return Ok(None);
    };
    let target: ForkLaunchTarget =
        serde_json::from_slice(&bytes).map_err(|_| JournalError::CorruptStore)?;
    let expected_parent = identity::sandbox_id(namespace, target.parent_sandbox)?;
    if parent_sandbox_id != expected_parent.as_str()
        || parent_work_binding.as_slice() != target.work_binding.as_bytes()
        || manifest_digest.as_slice() != target.manifest_digest.as_bytes()
    {
        return Err(JournalError::CorruptStore);
    }
    Ok(Some(target))
}

/// Count active (`pinned = 1`) fork pins matching `parent_work_binding` plus
/// any recorded-but-not-yet-admitted `Create { fork_source: Some(src), .. }`
/// rows in `controller_lifecycle_inbox` matching `parent_match` (same owner).
pub(in crate::controller) fn active_pins_for_capture(
    conn: &Connection,
    parent_work_binding: ContentDigest,
    parent_match: Option<(&SessionId, IncarnationId, CaptureId, ContentDigest)>,
) -> Result<u64, JournalError> {
    let mut total = if table_exists(conn)? {
        sql_count_to_u64(conn.query_row(
            "SELECT count(*) FROM controller_fork_snapshot_pins WHERE pinned = 1 AND parent_work_binding = ?1",
            [parent_work_binding.as_bytes().as_slice()],
            |row| row.get(0),
        )?)?
    } else {
        0
    };
    if let Some((parent_session, parent_incarnation, capture, manifest_digest)) = parent_match
        && let Some(inbox) = codec::load(conn)?
    {
        let parent_owner = inbox
            .sessions
            .iter()
            .find(|session| session.id == *parent_session)
            .map(|session| &session.owner);
        if let Some(parent_owner) = parent_owner {
            for session in &inbox.sessions {
                if session.local.is_some()
                    || session.terminal
                    || session.refusal.is_some()
                    || &session.owner != parent_owner
                {
                    continue;
                }
                let matches_pending_fork = session.entries.iter().any(|entry| {
                    matches!(
                        &entry.intent.request.operation,
                        LifecycleOperation::Create {
                            fork_source: Some(src),
                            ..
                        } if src.parent_session == *parent_session
                            && src.parent_incarnation == parent_incarnation
                            && src.capture == capture
                            && src.manifest_digest == manifest_digest
                    )
                });
                if matches_pending_fork {
                    total = add_count(total, 1)?;
                }
            }
        }
    }
    Ok(total)
}

/// Count active (`pinned = 1`) fork pins matching `parent_sandbox` plus any
/// recorded-but-not-yet-admitted `Create { fork_source: Some(src), .. }` rows
/// in `controller_lifecycle_inbox` whose same-owner `src.parent_session` maps
/// to `parent_sandbox`.
pub(in crate::controller) fn active_pins_for_parent_sandbox(
    conn: &Connection,
    namespace: &str,
    parent_sandbox: core::SandboxId,
) -> Result<u64, JournalError> {
    let parent_id = identity::sandbox_id(namespace, parent_sandbox)?;
    let mut total = if table_exists(conn)? {
        sql_count_to_u64(conn.query_row(
            "SELECT count(*) FROM controller_fork_snapshot_pins WHERE pinned = 1 AND parent_sandbox_id = ?1",
            [parent_id.as_str()],
            |row| row.get(0),
        )?)?
    } else {
        0
    };
    if let Some(inbox) = codec::load(conn)? {
        for session in &inbox.sessions {
            if session.local.is_some() || session.terminal || session.refusal.is_some() {
                continue;
            }
            let matches_pending_fork = session.entries.iter().any(|entry| {
                let LifecycleOperation::Create {
                    fork_source: Some(src),
                    ..
                } = &entry.intent.request.operation
                else {
                    return false;
                };
                inbox.sessions.iter().any(|parent| {
                    parent.id == src.parent_session
                        && parent.owner == session.owner
                        && parent
                            .local
                            .is_some_and(|local| local.sandbox == parent_sandbox)
                })
            });
            if matches_pending_fork {
                total = add_count(total, 1)?;
            }
        }
    }
    Ok(total)
}

/// Atomically validate the parent Mode 1 snapshot record and acquire the child
/// sandbox's durable fork pin inside `admit_lifecycle_create`'s write tx.
#[expect(
    clippy::too_many_arguments,
    reason = "called inside attach_create with the active tx, world snapshot, inbox, and fork coordinates"
)]
pub(super) fn acquire_for_create_tx(
    tx: &Connection,
    world: &core::World,
    namespace: &str,
    inbox: &Inbox,
    intent: &AcceptedLifecycleIntent,
    local: InternalLocalBinding,
    src: &sandproof_protocol::lifecycle::ForkSnapshotSource,
    workspace: sandproof_protocol::checkpoint::host::InitialWorkspaceTarget,
) -> Result<(), JournalError> {
    let child_owner = &intent.request.binding.key.owner;
    let parent_session = inbox
        .sessions
        .iter()
        .find(|session| session.id == src.parent_session)
        .ok_or(JournalError::Conflict)?;
    if &parent_session.owner != child_owner {
        return Err(JournalError::Conflict);
    }
    let records = source_work::load_records(tx)?.ok_or(JournalError::UnsupportedStore)?;
    let record = records
        .iter()
        .find(|record| {
            let req = record.work.request();
            req.request.binding.session == src.parent_session
                && req.request.binding.key.owner == *child_owner
                && matches!(
                    req.request.operation,
                    LifecycleOperation::Unload {
                        source_incarnation,
                        capture,
                    } if source_incarnation == src.parent_incarnation && capture == src.capture
                )
        })
        .ok_or(JournalError::Conflict)?;
    if record.captured_manifest() != Some(src.manifest_digest)
        || record.branch_freeze().is_some()
        || record.is_retiring_or_settled()
    {
        return Err(JournalError::Conflict);
    }
    let parent_sandbox = record.source_sandbox();
    let capture_op = record.capture_operation().ok_or(JournalError::Conflict)?;
    let capture_key = core::OperationKey {
        sandbox: parent_sandbox,
        operation: capture_op,
    };
    if !world
        .operation_plan(capture_key)
        .and_then(|plan| plan.capture)
        .is_some_and(|handoff| handoff.commit() == core::capture::CaptureCommit::Registered)
    {
        return Err(JournalError::Conflict);
    }
    let work = record.full_capture().ok_or(JournalError::Conflict)?.clone();
    let seal_action = record
        .capture_action()
        .ok_or(JournalError::Conflict)?
        .clone();
    let work_binding = record.work.requirement().work_binding;
    let launch_target = ForkLaunchTarget {
        workspace,
        parent_session: src.parent_session.clone(),
        parent_sandbox,
        work,
        manifest_digest: src.manifest_digest,
        seal_action,
        work_binding,
    };
    acquire_pin_tx(
        tx,
        namespace,
        local.sandbox,
        parent_sandbox,
        work_binding,
        src.manifest_digest,
        &launch_target,
    )
}

/// Return `true` only when the referenced same-owner parent session/record is
/// absent (already retired/deleted) or already entering/finished material
/// retirement, so `admit_lifecycle_create` can refuse the child cleanly without
/// masking cross-owner or integrity conflicts.
pub(in crate::controller) fn parent_retired_or_missing(
    conn: &Connection,
    intent: &AcceptedLifecycleIntent,
    src: &sandproof_protocol::lifecycle::ForkSnapshotSource,
) -> Result<bool, JournalError> {
    let Some(inbox) = codec::load(conn)? else {
        return Ok(false);
    };
    let child_owner = &intent.request.binding.key.owner;
    let Some(parent_session) = inbox
        .sessions
        .iter()
        .find(|session| session.id == src.parent_session)
    else {
        return Ok(true);
    };
    if &parent_session.owner != child_owner {
        return Ok(false);
    }
    let Some(records) = source_work::load_records(conn)? else {
        return Ok(false);
    };
    let Some(record) = records.iter().find(|record| {
        let req = record.work.request();
        req.request.binding.session == src.parent_session
            && req.request.binding.key.owner == *child_owner
            && matches!(
                req.request.operation,
                LifecycleOperation::Unload {
                    source_incarnation,
                    capture,
                } if source_incarnation == src.parent_incarnation && capture == src.capture
            )
    }) else {
        return Ok(true);
    };
    Ok(record.is_retiring_or_settled())
}

#[cfg(test)]
mod tests {
    use super::super::source_work::permits_parent_material_retirement_with_fork_pins;

    #[test]
    fn parent_material_retirement_guard_covers_all_boolean_and_pin_combinations() {
        for release_complete in [false, true] {
            for writer_closed in [false, true] {
                for retirement_preconditions_met in [false, true] {
                    for active_fork_pins in [0_u64, 1, 2, u64::MAX] {
                        let expected = release_complete
                            && writer_closed
                            && retirement_preconditions_met
                            && active_fork_pins == 0;
                        assert_eq!(
                            permits_parent_material_retirement_with_fork_pins(
                                release_complete,
                                writer_closed,
                                retirement_preconditions_met,
                                active_fork_pins,
                            ),
                            expected,
                            "release={release_complete} writer={writer_closed} pre={retirement_preconditions_met} pins={active_fork_pins}"
                        );
                    }
                }
            }
        }
    }
}
