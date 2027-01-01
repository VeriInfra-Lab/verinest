//! Read only actual persisted material custody plus original runtime release.
use super::super::{ControllerJournal, authenticated};
use super::{JournalError, codec, core, key};
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, AuthenticatedCenterContext, LifecycleOperation, UnloadedFacts,
};

/// Pure unloaded-row completeness guard extracted from `lifecycle_unloaded`.
#[must_use]
pub(crate) fn row_ready_for_unloaded(
    row: &core::SandboxRecord,
    operation: core::OperationId,
    plan: &core::OperationPlan,
) -> bool {
    !row.terminal
        && row.phase == core::Phase::Paused
        && row.current_vm.is_none()
        && row.current_operation.is_some_and(|op| op.id == operation)
        && row.durable_snapshot.is_some()
        && row.durable_snapshot == plan.target_snapshot
        && plan
            .capture
            .is_some_and(core::capture::CaptureHandoff::may_stop_original)
}

/// Pure fast-commit unloaded readiness guard: permits returning `UnloadedFacts`
/// immediately once `row_ready_for_unloaded` holds, capture manifest/bytes are
/// recorded, `StopVm` has succeeded (`Paused RSS = 0.0 MiB`), and lifetime is valid.
#[must_use]
#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
pub(crate) fn unloaded_fast_commit_ready(
    row: &core::SandboxRecord,
    operation: core::OperationId,
    plan: &core::OperationPlan,
    capture_completed: bool,
    has_material_bytes: bool,
    stop_vm_succeeded: bool,
    lifetime_matches: bool,
    within_deadline: bool,
) -> bool {
    row_ready_for_unloaded(row, operation, plan)
        && capture_completed
        && has_material_bytes
        && stop_vm_succeeded
        && lifetime_matches
        && within_deadline
}

impl ControllerJournal {
    /// No observed helper exit, absent VM row or terminal input implies Unloaded.
    /// # Errors
    /// Foreign/stale requests and corrupt original storage refuse the query.
    pub fn lifecycle_unloaded(
        &self,
        intent: &AcceptedLifecycleIntent,
        context: &AuthenticatedCenterContext,
        now_ms: i64,
    ) -> Result<Option<UnloadedFacts>, JournalError> {
        let world = self.world()?;
        let tx = self.journal.connection.unchecked_transaction()?;
        self.committed_world.check_identity(&tx)?;
        let inbox = super::super::super::codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        authenticated(&inbox, intent, context)?;
        let (s, e) = inbox.find(intent)?.ok_or(JournalError::Conflict)?;
        let current = inbox.state(s, e);
        if !current.current || current.terminal {
            return Ok(None);
        }
        let LifecycleOperation::Unload {
            source_incarnation,
            capture,
        } = intent.request.operation
        else {
            return Err(JournalError::Conflict);
        };
        let sources = codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        let Some(record) = sources.records.iter().find(|r| r.work.request() == intent) else {
            return Ok(None);
        };
        let Some(work) = &record.capture else {
            return Ok(None);
        };
        let key = key(record).ok_or(JournalError::CorruptStore)?;
        let row = world
            .sandbox_record(key.sandbox)
            .ok_or(JournalError::CorruptStore)?;
        let plan = world
            .operation_plan(key)
            .ok_or(JournalError::CorruptStore)?;
        let Some(local) = current.local else {
            return Err(JournalError::CorruptStore);
        };
        let lifetime = crate::controller::admission::read_lifetime(
            &tx,
            &self.namespace,
            key.sandbox,
            local.owner,
        )
        .map_err(|_| JournalError::CorruptStore)?
        .ok_or(JournalError::CorruptStore)?;
        let stop_vm_succeeded = plan.vm.is_some_and(|vm| {
            core::effect::effect_succeeded_check(
                &world,
                &core::Command::StopVm {
                    sandbox: key.sandbox,
                    epoch: plan.epoch,
                    generation: plan.generation,
                    vm,
                },
            )
        });
        let lifetime_matches = Some(lifetime) == record.work.anchor.native.lifetime;
        let within_deadline = now_ms >= 0 && now_ms < lifetime.deadline_ms;
        if !unloaded_fast_commit_ready(
            row,
            key.operation,
            plan,
            work.completed.is_some(),
            work.material_bytes.is_some(),
            stop_vm_succeeded,
            lifetime_matches,
            within_deadline,
        ) {
            return Ok(None);
        }
        let (Some(manifest_digest), Some(material_bytes)) = (work.completed, work.material_bytes)
        else {
            return Ok(None);
        };
        let convert = |n: i64| u64::try_from(n).map_err(|_| JournalError::CorruptStore);
        let result = UnloadedFacts {
            source_incarnation,
            capture,
            manifest_digest,
            material_bytes,
            started_at_ms: convert(lifetime.started_at_ms.ok_or(JournalError::CorruptStore)?)?,
            end_at_ms: convert(lifetime.deadline_ms)?,
            max_end_at_ms: convert(lifetime.max_deadline_ms)?,
            startup_deadline_ms: convert(lifetime.startup_deadline_ms)?,
        };
        self.committed_world.check_identity(&tx)?;
        tx.commit()?;
        Ok(Some(result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sandbox_controller_core::capture::CaptureHandoff;
    use sandbox_controller_core::model::{
        Authority, NetworkPolicy, Operation, OperationKind, OperationPlan, OperationStatus, Phase,
        SandboxRecord, WorkspaceApiAccess,
    };
    use sandbox_controller_core::{
        FilePolicyRef, FsId, OperationId, OperationKey, PolicyDigest, SandboxId, TenantId,
    };

    #[test]
    fn row_ready_for_unloaded_rejects_both_none_snapshots() {
        let sandbox = SandboxId(1);
        let op_id = OperationId(10);
        let mut handoff = CaptureHandoff::accepted();
        handoff = handoff.observe_bundle().unwrap();
        let row = SandboxRecord {
            owner: TenantId(1),
            phase: Phase::Paused,
            terminal: false,
            epoch: 2,
            generation: 1,
            current_vm: None,
            workspace: FsId(1),
            workspace_access: WorkspaceApiAccess::ManagedReadWrite,
            file_policy: FilePolicyRef {
                digest: PolicyDigest(1),
            },
            durable_snapshot: None,
            restore_from: None,
            net_slot: None,
            policy: NetworkPolicy::DenyAll,
            desired: Authority::Closed,
            effective: Authority::Closed,
            current_operation: Some(Operation {
                id: op_id,
                epoch: 2,
                kind: OperationKind::Pause,
                status: OperationStatus::Succeeded,
            }),
        };
        let plan = OperationPlan {
            key: OperationKey {
                sandbox,
                operation: op_id,
            },
            epoch: 2,
            generation: 1,
            vm: None,
            slot: None,
            restore_from: None,
            target_snapshot: None,
            capture: Some(handoff),
            stop_vms: Vec::new(),
            close_slots: Vec::new(),
            retry_limit: 3,
            sealed: false,
        };
        assert!(!row_ready_for_unloaded(&row, op_id, &plan));
    }

    #[test]
    fn unloaded_fast_commit_ready_checks_every_boolean_branch() {
        let sandbox = SandboxId(1);
        let op_id = OperationId(10);
        let snap = sandbox_controller_core::RestoreSource {
            snapshot: sandbox_controller_core::SnapshotId(99),
            manifest: sandbox_controller_core::SnapshotManifestRef {
                digest: sandbox_controller_core::ManifestDigest(1),
            },
        };
        let mut handoff = CaptureHandoff::accepted();
        handoff = handoff.observe_bundle().unwrap();
        let row = SandboxRecord {
            owner: TenantId(1),
            phase: Phase::Paused,
            terminal: false,
            epoch: 2,
            generation: 1,
            current_vm: None,
            workspace: FsId(1),
            workspace_access: WorkspaceApiAccess::ManagedReadWrite,
            file_policy: FilePolicyRef {
                digest: PolicyDigest(1),
            },
            durable_snapshot: Some(snap),
            restore_from: None,
            net_slot: None,
            policy: NetworkPolicy::DenyAll,
            desired: Authority::Closed,
            effective: Authority::Closed,
            current_operation: Some(Operation {
                id: op_id,
                epoch: 2,
                kind: OperationKind::Pause,
                status: OperationStatus::Succeeded,
            }),
        };
        let plan = OperationPlan {
            key: OperationKey {
                sandbox,
                operation: op_id,
            },
            epoch: 2,
            generation: 1,
            vm: None,
            slot: None,
            restore_from: None,
            target_snapshot: Some(snap),
            capture: Some(handoff),
            stop_vms: Vec::new(),
            close_slots: Vec::new(),
            retry_limit: 3,
            sealed: false,
        };
        assert!(row_ready_for_unloaded(&row, op_id, &plan));
        for capture_completed in [false, true] {
            for has_material_bytes in [false, true] {
                for stop_vm_succeeded in [false, true] {
                    for lifetime_matches in [false, true] {
                        for within_deadline in [false, true] {
                            let expected = capture_completed
                                && has_material_bytes
                                && stop_vm_succeeded
                                && lifetime_matches
                                && within_deadline;
                            assert_eq!(
                                unloaded_fast_commit_ready(
                                    &row,
                                    op_id,
                                    &plan,
                                    capture_completed,
                                    has_material_bytes,
                                    stop_vm_succeeded,
                                    lifetime_matches,
                                    within_deadline,
                                ),
                                expected
                            );
                        }
                    }
                }
            }
        }
        let mut not_ready_row = row;
        not_ready_row.phase = Phase::Pausing;
        assert!(!unloaded_fast_commit_ready(
            &not_ready_row,
            op_id,
            &plan,
            true,
            true,
            true,
            true,
            true,
        ));
    }
}
