//! Synchronous protocol recording inside an already-open world transaction.
//! Native facts and local termination remain the original controller's work.
use super::super::checkpoint::{MaintenanceConfig, ReadConfigEffects, StandardConfigRead};
use super::super::deltabox_guard::{
    RecordingUnloadBranchAction, RecordingUnloadMaterialAction, decide_recording_unload_hooks,
};
use super::super::transaction::WorldTransaction;
use super::codec::{self, InboxLoadEffects, InboxSaveEffects, StandardInboxSave};
use super::model::{Inbox, LifecycleWorkState, TerminalEncoding};
use super::native_retirement::RetirementEncoding;
use super::renewal_confirmation::RenewalEncoding;
use super::unload_resolution::UnloadEncoding;
use crate::{CrashInjector, CrashPoint, InternalLocalBinding, JournalError};
use sandbox_controller_core as core;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, AuthenticatedCenterContext, IncarnationId, LifecycleOperation,
    OperationBinding,
};

#[cfg(test)]
#[path = "branching_tests.rs"]
mod branching_tests;

#[path = "unload_guards.rs"]
mod unload_guards;

pub(super) enum RecordOutcome {
    Replay(LifecycleWorkState),
    Recorded(LifecycleWorkState),
}

pub(super) trait RecordEffects: InboxLoadEffects + InboxSaveEffects {
    fn releasing(&mut self, local: InternalLocalBinding) -> bool;
    fn paused_reclaim_pending(&mut self, local: InternalLocalBinding)
    -> Result<bool, JournalError>;
    fn terminate_local(&mut self, local: InternalLocalBinding) -> Result<(), JournalError>;
    fn current_operation(&mut self, sandbox: core::SandboxId) -> Option<core::OperationId>;
}

pub(super) trait RecordTransaction: RecordEffects {
    fn check_before_commit(&mut self, intent: &AcceptedLifecycleIntent)
    -> Result<(), JournalError>;
    fn commit(self) -> Result<(), JournalError>;
}

pub(super) fn record_using<
    R: RetirementEncoding,
    T: TerminalEncoding,
    N: RenewalEncoding,
    U: UnloadEncoding,
    B: crate::capture::GraphicBytes,
    E: RecordEffects,
>(
    effects: &mut E,
    intent: &AcceptedLifecycleIntent,
    context: &AuthenticatedCenterContext,
) -> Result<RecordOutcome, JournalError> {
    let loaded = codec::load_using::<R, T, N, U, B, E>(effects)?;
    let mut inbox = loaded.ok_or(JournalError::UnsupportedStore)?;
    super::authenticated(&inbox, intent, context)?;
    if let Some((s, e)) = inbox.find(intent)? {
        return Ok(RecordOutcome::Replay(inbox.state(s, e)));
    }
    guard_destroy(effects, &inbox, intent)?;
    let (s, e) = inbox.record(intent)?;
    attach_destroy(effects, &mut inbox, intent, s, e)?;
    codec::save_using::<R, T, N, U, B, E>(&inbox, effects)?;
    Ok(RecordOutcome::Recorded(inbox.state(s, e)))
}

// One owner carries the original transaction through recording and commit.
// Replay and every early error drop that same owner; only commit consumes it.
pub(super) fn record_transaction_using<
    R: RetirementEncoding,
    T: TerminalEncoding,
    N: RenewalEncoding,
    U: UnloadEncoding,
    B: crate::capture::GraphicBytes,
    E: RecordTransaction,
    C: CrashInjector,
>(
    mut transaction: E,
    intent: &AcceptedLifecycleIntent,
    context: &AuthenticatedCenterContext,
    crashes: &mut C,
) -> Result<LifecycleWorkState, JournalError> {
    let outcome = record_using::<R, T, N, U, B, E>(&mut transaction, intent, context)?;
    let state = match outcome {
        RecordOutcome::Replay(state) => return Ok(state),
        RecordOutcome::Recorded(state) => state,
    };
    transaction.check_before_commit(intent)?;
    crashes.hit(CrashPoint::BeforeCommit)?;
    transaction.commit()?;
    crashes.hit(CrashPoint::AfterCommit)?;
    Ok(state)
}

/// Pure Destroy recording gate: refuses recording `Destroy` while the host
/// slot is `Releasing` or a fast-committed `Paused` sandbox still has pending
/// physical reclaim (`CleanupVm -> CleanupSlot -> BeginRelease -> ConfirmRelease`),
/// preventing `released_execution` from seeing `CorruptStore`.
#[must_use]
pub(crate) fn permits_destroy_recording(
    host_slot_releasing: bool,
    paused_reclaim_pending: bool,
) -> bool {
    !host_slot_releasing && !paused_reclaim_pending
}

fn guard_destroy<E: RecordEffects>(
    effects: &mut E,
    inbox: &Inbox,
    intent: &AcceptedLifecycleIntent,
) -> Result<(), JournalError> {
    if matches!(intent.request.operation, LifecycleOperation::Destroy {})
        && let Some(index) = inbox.session_index(&intent.request.binding.session)
        && let Some(local) = inbox.sessions[index].local
    {
        let releasing = effects.releasing(local);
        let reclaim_pending = effects.paused_reclaim_pending(local)?;
        if !permits_destroy_recording(releasing, reclaim_pending) {
            return Err(JournalError::UnresolvedAction);
        }
    }
    Ok(())
}

fn attach_destroy<E: RecordEffects>(
    effects: &mut E,
    inbox: &mut Inbox,
    intent: &AcceptedLifecycleIntent,
    s: usize,
    e: usize,
) -> Result<(), JournalError> {
    if matches!(intent.request.operation, LifecycleOperation::Destroy {})
        && let Some(local) = inbox.sessions[s].local
    {
        effects.terminate_local(local)?;
        let operation = effects
            .current_operation(local.sandbox)
            .ok_or(JournalError::CorruptStore)?;
        inbox.sessions[s].entries[e].local_operation = Some(operation);
    }
    Ok(())
}

// These three fixed-schema calls carry the actual codec state explicitly.
// The connection argument preserves the original transaction dereference and
// immutable borrow across the call; the standard codec performs no SQL.
pub(super) trait RecordCodec {
    fn decode_maintenance(
        &mut self,
        connection: &rusqlite::Connection,
        bytes: &[u8],
    ) -> serde_json::Result<MaintenanceConfig>;
    fn decode_inbox(
        &mut self,
        connection: &rusqlite::Connection,
        bytes: &[u8],
    ) -> serde_json::Result<Inbox>;
    fn encode_inbox(
        &mut self,
        connection: &rusqlite::Connection,
        inbox: &Inbox,
    ) -> serde_json::Result<Vec<u8>>;
}

pub(super) struct StandardRecordCodec;

impl RecordCodec for StandardRecordCodec {
    fn decode_maintenance(
        &mut self,
        _connection: &rusqlite::Connection,
        bytes: &[u8],
    ) -> serde_json::Result<MaintenanceConfig> {
        serde_json::from_slice(bytes)
    }

    fn decode_inbox(
        &mut self,
        _connection: &rusqlite::Connection,
        bytes: &[u8],
    ) -> serde_json::Result<Inbox> {
        serde_json::from_slice(bytes)
    }

    fn encode_inbox(
        &mut self,
        _connection: &rusqlite::Connection,
        inbox: &Inbox,
    ) -> serde_json::Result<Vec<u8>> {
        serde_json::to_vec(inbox)
    }
}

pub(super) struct StandardRecord<'a, 'journal, D = StandardRecordCodec> {
    pub(super) tx: WorldTransaction<'journal>,
    pub(super) namespace: &'a str,
    pub(super) codec: D,
    pub(super) roster: Option<&'a crate::application::branching::BranchSnapshot>,
}

impl<D: RecordCodec> ReadConfigEffects for StandardRecord<'_, '_, D> {
    fn query_i64(&mut self, statement: &str) -> Result<i64, JournalError> {
        StandardConfigRead {
            connection: &self.tx,
        }
        .query_i64(statement)
    }
    fn query_bytes(&mut self, statement: &str) -> Result<Vec<u8>, JournalError> {
        StandardConfigRead {
            connection: &self.tx,
        }
        .query_bytes(statement)
    }
    fn decode_maintenance(&mut self, bytes: &[u8]) -> Result<MaintenanceConfig, JournalError> {
        let connection: &rusqlite::Connection = &self.tx;
        Ok(self.codec.decode_maintenance(connection, bytes)?)
    }
}

impl<D: RecordCodec> InboxLoadEffects for StandardRecord<'_, '_, D> {
    fn query_bool(&mut self, statement: &str) -> Result<bool, JournalError> {
        StandardConfigRead {
            connection: &self.tx,
        }
        .query_bool(statement)
    }
    fn query_i64_pair(&mut self, statement: &str) -> Result<(i64, i64), JournalError> {
        StandardConfigRead {
            connection: &self.tx,
        }
        .query_i64_pair(statement)
    }
    fn query_bytes_pair(&mut self, statement: &str) -> Result<(Vec<u8>, Vec<u8>), JournalError> {
        StandardConfigRead {
            connection: &self.tx,
        }
        .query_bytes_pair(statement)
    }
    fn decode_inbox(&mut self, bytes: &[u8]) -> Result<Inbox, JournalError> {
        let connection: &rusqlite::Connection = &self.tx;
        Ok(self.codec.decode_inbox(connection, bytes)?)
    }
    fn encode_inbox(&mut self, inbox: &Inbox) -> Result<Vec<u8>, JournalError> {
        let connection: &rusqlite::Connection = &self.tx;
        Ok(self.codec.encode_inbox(connection, inbox)?)
    }
    fn digest(&mut self, bytes: &[u8]) -> [u8; 32] {
        InboxLoadEffects::digest(
            &mut StandardConfigRead {
                connection: &self.tx,
            },
            bytes,
        )
    }
}

impl<D: RecordCodec> InboxSaveEffects for StandardRecord<'_, '_, D> {
    fn encode(&mut self, inbox: &Inbox) -> Result<Vec<u8>, JournalError> {
        let connection: &rusqlite::Connection = &self.tx;
        Ok(self.codec.encode_inbox(connection, inbox)?)
    }
    fn digest(&mut self, bytes: &[u8]) -> [u8; 32] {
        InboxSaveEffects::digest(
            &mut StandardInboxSave {
                connection: &self.tx,
            },
            bytes,
        )
    }
    fn update(
        &mut self,
        statement: &str,
        bytes: &[u8],
        digest: &[u8],
    ) -> Result<usize, JournalError> {
        self.tx.execute_inbox_update(statement, bytes, digest)
    }
}

impl<D: RecordCodec> RecordEffects for StandardRecord<'_, '_, D> {
    fn releasing(&mut self, local: InternalLocalBinding) -> bool {
        self.tx.world().maintenance_state().is_some_and(|state| {
            state.host_slots().iter().any(|(_, slot)| {
                slot.binding.sandbox == local.sandbox
                    && slot.phase == core::maintenance::slots::HostSlotPhase::Releasing
            })
        })
    }
    fn paused_reclaim_pending(
        &mut self,
        local: InternalLocalBinding,
    ) -> Result<bool, JournalError> {
        let world = self.tx.world();
        let Some(row) = world.sandbox_record(local.sandbox) else {
            return Ok(false);
        };
        if row.owner != local.owner {
            return Err(JournalError::CorruptStore);
        }
        let committed = super::pending::unload_execution_committed_locally(
            row.terminal,
            row.phase,
            row.current_vm.is_some(),
            row.durable_snapshot.is_some(),
        );
        if !committed {
            return Ok(false);
        }
        let resources = world.resource_index(local.sandbox);
        let all_vms_reclaimed = resources.vms.iter().all(|vm| {
            world
                .vm_record(*vm)
                .is_some_and(|v| v.status == core::VmStatus::Reclaimed)
        });
        let all_slots_reclaimed = resources.slots.iter().all(|slot| {
            world
                .slot_record(*slot)
                .is_some_and(|sl| sl.reclaimed && !sl.active)
        });
        let workflow_complete = matches!(
            core::workflow::next_step(&world, local.sandbox),
            core::workflow::WorkflowStep::Complete
        );
        let host_slots = match super::super::bounded::config(&self.tx)? {
            Some(host) => super::super::bounded::validate_contexts(&self.tx, &world, &host)?,
            None => Vec::new(),
        };
        let has_non_free_host_slot = host_slots.iter().any(|context| {
            context.binding.sandbox == local.sandbox
                && world
                    .maintenance_state()
                    .and_then(|state| state.host_slot(context.position))
                    .is_none_or(|slot| slot.phase != core::maintenance::slots::HostSlotPhase::Free)
        });
        let completed = super::pending::unload_completed_locally(
            row.terminal,
            row.phase,
            row.current_vm.is_some(),
            row.net_slot.is_some(),
            row.durable_snapshot.is_some(),
            all_vms_reclaimed,
            all_slots_reclaimed,
            workflow_complete,
            has_non_free_host_slot,
        );
        Ok(committed && !completed)
    }
    fn terminate_local(&mut self, local: InternalLocalBinding) -> Result<(), JournalError> {
        super::super::admission::terminate_local(&self.tx, self.namespace, local)
    }
    fn current_operation(&mut self, sandbox: core::SandboxId) -> Option<core::OperationId> {
        self.tx
            .world()
            .sandbox_record(sandbox)
            .and_then(|record| record.current_operation)
            .map(|operation| operation.id)
    }
}

impl<D: RecordCodec> RecordTransaction for StandardRecord<'_, '_, D> {
    fn check_before_commit(
        &mut self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<(), JournalError> {
        // The original write is still tentative under the same world transaction.
        // Rejection drops the transaction before any new intent can be observed.
        let scope = unload_branch_scope(intent);
        let is_unload = scope.is_some();
        let has_roster = self.roster.is_some();
        let branching_registered =
            is_unload && !has_roster && any_sqlite_table_present(&self.tx, BRANCHING_TABLES)?;
        #[cfg(unix)]
        let checkpoint_registered =
            is_unload && any_sqlite_table_present(&self.tx, CHECKPOINT_MATERIAL_TABLES)?;
        #[cfg(not(unix))]
        let checkpoint_registered = false;
        let decision = decide_recording_unload_hooks(
            is_unload,
            has_roster,
            branching_registered,
            checkpoint_registered,
        );
        if matches!(decision.branch, RecordingUnloadBranchAction::NoOp)
            && matches!(decision.material, RecordingUnloadMaterialAction::NoOp)
        {
            return Ok(());
        }
        let Some((binding, source)) = scope else {
            return Ok(());
        };
        unload_guards::branch_then_material(
            || match decision.branch {
                RecordingUnloadBranchAction::NoOp => Ok(()),
                RecordingUnloadBranchAction::SaveFrozenBranchRoster => {
                    let Some(roster) = self.roster else {
                        return Ok(());
                    };
                    super::save_frozen_branch_roster(&self.tx, intent, roster)
                }
                RecordingUnloadBranchAction::CheckParentUnload => {
                    super::super::branching::check_parent_unload(&self.tx, binding, source)
                }
            },
            || match decision.material {
                RecordingUnloadMaterialAction::NoOp => Ok(()),
                RecordingUnloadMaterialAction::CheckParentUnload => {
                    #[cfg(unix)]
                    {
                        super::super::checkpoint_material::check_parent_unload(
                            &self.tx, binding, source,
                        )
                    }
                    #[cfg(not(unix))]
                    {
                        Ok(())
                    }
                }
            },
        )
    }

    fn commit(self) -> Result<(), JournalError> {
        self.tx.commit()
    }
}

pub(super) struct BorrowedRecord<'a, 'tx, 'journal> {
    pub(super) tx: &'tx mut WorldTransaction<'journal>,
    pub(super) namespace: &'a str,
    pub(super) roster: Option<&'a crate::application::branching::BranchSnapshot>,
}

impl ReadConfigEffects for BorrowedRecord<'_, '_, '_> {
    fn query_i64(&mut self, statement: &str) -> Result<i64, JournalError> {
        StandardConfigRead {
            connection: &*self.tx,
        }
        .query_i64(statement)
    }
    fn query_bytes(&mut self, statement: &str) -> Result<Vec<u8>, JournalError> {
        StandardConfigRead {
            connection: &*self.tx,
        }
        .query_bytes(statement)
    }
    fn decode_maintenance(&mut self, bytes: &[u8]) -> Result<MaintenanceConfig, JournalError> {
        Ok(serde_json::from_slice(bytes)?)
    }
}

impl InboxLoadEffects for BorrowedRecord<'_, '_, '_> {
    fn query_bool(&mut self, statement: &str) -> Result<bool, JournalError> {
        StandardConfigRead {
            connection: &*self.tx,
        }
        .query_bool(statement)
    }
    fn query_i64_pair(&mut self, statement: &str) -> Result<(i64, i64), JournalError> {
        StandardConfigRead {
            connection: &*self.tx,
        }
        .query_i64_pair(statement)
    }
    fn query_bytes_pair(&mut self, statement: &str) -> Result<(Vec<u8>, Vec<u8>), JournalError> {
        StandardConfigRead {
            connection: &*self.tx,
        }
        .query_bytes_pair(statement)
    }
    fn decode_inbox(&mut self, bytes: &[u8]) -> Result<Inbox, JournalError> {
        Ok(serde_json::from_slice(bytes)?)
    }
    fn encode_inbox(&mut self, inbox: &Inbox) -> Result<Vec<u8>, JournalError> {
        Ok(serde_json::to_vec(inbox)?)
    }
    fn digest(&mut self, bytes: &[u8]) -> [u8; 32] {
        InboxLoadEffects::digest(
            &mut StandardConfigRead {
                connection: &*self.tx,
            },
            bytes,
        )
    }
}

impl InboxSaveEffects for BorrowedRecord<'_, '_, '_> {
    fn encode(&mut self, inbox: &Inbox) -> Result<Vec<u8>, JournalError> {
        Ok(serde_json::to_vec(inbox)?)
    }
    fn digest(&mut self, bytes: &[u8]) -> [u8; 32] {
        InboxSaveEffects::digest(
            &mut StandardInboxSave {
                connection: &*self.tx,
            },
            bytes,
        )
    }
    fn update(
        &mut self,
        statement: &str,
        bytes: &[u8],
        digest: &[u8],
    ) -> Result<usize, JournalError> {
        self.tx.execute_inbox_update(statement, bytes, digest)
    }
}

fn check_before_commit_in_tx(
    tx: &WorldTransaction<'_>,
    roster: Option<&crate::application::branching::BranchSnapshot>,
    intent: &AcceptedLifecycleIntent,
) -> Result<(), JournalError> {
    let scope = unload_branch_scope(intent);
    let is_unload = scope.is_some();
    let has_roster = roster.is_some();
    let branching_registered =
        is_unload && !has_roster && any_sqlite_table_present(tx, BRANCHING_TABLES)?;
    #[cfg(unix)]
    let checkpoint_registered =
        is_unload && any_sqlite_table_present(tx, CHECKPOINT_MATERIAL_TABLES)?;
    #[cfg(not(unix))]
    let checkpoint_registered = false;
    let decision = decide_recording_unload_hooks(
        is_unload,
        has_roster,
        branching_registered,
        checkpoint_registered,
    );
    if matches!(decision.branch, RecordingUnloadBranchAction::NoOp)
        && matches!(decision.material, RecordingUnloadMaterialAction::NoOp)
    {
        return Ok(());
    }
    let Some((binding, source)) = scope else {
        return Ok(());
    };
    unload_guards::branch_then_material(
        || match decision.branch {
            RecordingUnloadBranchAction::NoOp => Ok(()),
            RecordingUnloadBranchAction::SaveFrozenBranchRoster => {
                let Some(roster) = roster else {
                    return Ok(());
                };
                super::save_frozen_branch_roster(tx, intent, roster)
            }
            RecordingUnloadBranchAction::CheckParentUnload => {
                super::super::branching::check_parent_unload(tx, binding, source)
            }
        },
        || match decision.material {
            RecordingUnloadMaterialAction::NoOp => Ok(()),
            RecordingUnloadMaterialAction::CheckParentUnload => {
                #[cfg(unix)]
                {
                    super::super::checkpoint_material::check_parent_unload(tx, binding, source)
                }
                #[cfg(not(unix))]
                {
                    Ok(())
                }
            }
        },
    )
}

fn paused_reclaim_pending_in_tx(
    tx: &WorldTransaction<'_>,
    local: InternalLocalBinding,
) -> Result<bool, JournalError> {
    let world = tx.world();
    let Some(row) = world.sandbox_record(local.sandbox) else {
        return Ok(false);
    };
    if row.owner != local.owner {
        return Err(JournalError::CorruptStore);
    }
    let committed = super::pending::unload_execution_committed_locally(
        row.terminal,
        row.phase,
        row.current_vm.is_some(),
        row.durable_snapshot.is_some(),
    );
    if !committed {
        return Ok(false);
    }
    let resources = world.resource_index(local.sandbox);
    let all_vms_reclaimed = resources.vms.iter().all(|vm| {
        world
            .vm_record(*vm)
            .is_some_and(|v| v.status == core::VmStatus::Reclaimed)
    });
    let all_slots_reclaimed = resources.slots.iter().all(|slot| {
        world
            .slot_record(*slot)
            .is_some_and(|sl| sl.reclaimed && !sl.active)
    });
    let workflow_complete = matches!(
        core::workflow::next_step(&world, local.sandbox),
        core::workflow::WorkflowStep::Complete
    );
    let host_slots = match super::super::bounded::config(tx)? {
        Some(host) => super::super::bounded::validate_contexts(tx, &world, &host)?,
        None => Vec::new(),
    };
    let has_non_free_host_slot = host_slots.iter().any(|context| {
        context.binding.sandbox == local.sandbox
            && world
                .maintenance_state()
                .and_then(|state| state.host_slot(context.position))
                .is_none_or(|slot| slot.phase != core::maintenance::slots::HostSlotPhase::Free)
    });
    let completed = super::pending::unload_completed_locally(
        row.terminal,
        row.phase,
        row.current_vm.is_some(),
        row.net_slot.is_some(),
        row.durable_snapshot.is_some(),
        all_vms_reclaimed,
        all_slots_reclaimed,
        workflow_complete,
        has_non_free_host_slot,
    );
    Ok(committed && !completed)
}

impl RecordEffects for BorrowedRecord<'_, '_, '_> {
    fn releasing(&mut self, local: InternalLocalBinding) -> bool {
        self.tx.world().maintenance_state().is_some_and(|state| {
            state.host_slots().iter().any(|(_, slot)| {
                slot.binding.sandbox == local.sandbox
                    && slot.phase == core::maintenance::slots::HostSlotPhase::Releasing
            })
        })
    }
    fn paused_reclaim_pending(
        &mut self,
        local: InternalLocalBinding,
    ) -> Result<bool, JournalError> {
        paused_reclaim_pending_in_tx(self.tx, local)
    }
    fn terminate_local(&mut self, local: InternalLocalBinding) -> Result<(), JournalError> {
        super::super::admission::terminate_local(self.tx, self.namespace, local)
    }
    fn current_operation(&mut self, sandbox: core::SandboxId) -> Option<core::OperationId> {
        self.tx
            .world()
            .sandbox_record(sandbox)
            .and_then(|record| record.current_operation)
            .map(|operation| operation.id)
    }
}

pub(super) fn record_in_tx(
    tx: &mut WorldTransaction<'_>,
    namespace: &str,
    roster: Option<&crate::application::branching::BranchSnapshot>,
    intent: &AcceptedLifecycleIntent,
    context: &AuthenticatedCenterContext,
) -> Result<(LifecycleWorkState, bool), JournalError> {
    let mut effects = BorrowedRecord {
        tx,
        namespace,
        roster,
    };
    let outcome = record_using::<
        super::native_retirement::StandardRetirementEncoding,
        super::model::StandardTerminalEncoding,
        super::renewal_confirmation::StandardRenewalEncoding,
        super::unload_resolution::StandardUnloadEncoding,
        crate::capture::StandardGraphicBytes,
        _,
    >(&mut effects, intent, context)?;
    let state = match outcome {
        RecordOutcome::Replay(state) => return Ok((state, false)),
        RecordOutcome::Recorded(state) => state,
    };
    check_before_commit_in_tx(effects.tx, effects.roster, intent)?;
    Ok((state, true))
}

pub(super) const BRANCHING_TABLES: &[&str] = &[
    "controller_host_branch_config",
    "controller_host_branch_batches",
    "controller_host_branch_parent",
    "controller_host_branch_execution",
];

#[cfg(unix)]
const CHECKPOINT_MATERIAL_TABLES: &[&str] = &[
    "host_checkpoint_material_config",
    "host_checkpoint_material",
    "host_checkpoint_material_parent",
    "host_checkpoint_material_by_parent",
    "host_checkpoint_material_reader",
    "host_checkpoint_material_reader_target",
    "host_checkpoint_material_retirement",
];

pub(super) fn any_sqlite_table_present(
    connection: &rusqlite::Connection,
    names: &[&str],
) -> Result<bool, JournalError> {
    for name in names {
        let present: bool = connection.query_row(
            "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE name=?1)",
            [name],
            |row| row.get(0),
        )?;
        if present {
            return Ok(true);
        }
    }
    Ok(false)
}

fn unload_branch_scope(
    intent: &AcceptedLifecycleIntent,
) -> Option<(&OperationBinding, IncarnationId)> {
    match intent.request.operation {
        LifecycleOperation::Unload {
            source_incarnation, ..
        } => Some((&intent.request.binding, source_incarnation)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn permits_destroy_recording_exhaustive() {
        assert!(permits_destroy_recording(false, false));
        assert!(!permits_destroy_recording(true, false));
        assert!(!permits_destroy_recording(false, true));
        assert!(!permits_destroy_recording(true, true));
    }
}
