//! Original Resume admission and action routing; slow Host work stays outside
//! the shared application lock and original `SQLite` decision transaction.
use super::{ApplicationError, ControllerApplication, ControllerHost, core, map_journal};
use crate::application::branching::{
    BranchResumeMemberReceipt, BranchResumePermit, BranchResumeReceipt,
};
use crate::capture::{RestoreActivationPermit, RestoreWorkRequest};
use sandproof_protocol::{WorkAction, internal::NodeIdentity, lifecycle::AcceptedLifecycleIntent};

type RestoreExecution = (RestoreWorkRequest, Option<RestoreActivationPermit>);

impl<H: ControllerHost> ControllerApplication<H> {
    /// Current recorded Resume work not already owned by another local driver.
    /// # Errors
    /// Busy application or unreadable original authority refuses the scan.
    pub fn lifecycle_pending_resumes(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, crate::JournalError> {
        let mut pending = self.readers.lifecycle_pending_resumes(node)?;
        let runtime = self
            .runtime
            .lock()
            .map_err(|_| crate::JournalError::ControllerBusy)?;
        pending.retain(|intent| {
            !runtime
                .active_sessions
                .contains(intent.request.binding.session.as_protocol_id().as_str())
        });
        Ok(pending)
    }

    /// Advance a received Resume using the same journal, resource scheduler,
    /// credentials and outbox as initial execution. Replay never re-loads.
    /// # Errors
    /// Unknown or mismatched work retains its original candidate and source pin.
    pub fn advance_recorded_lifecycle_resume(
        &self,
        intent: &AcceptedLifecycleIntent,
        node: &NodeIdentity,
        compute: crate::templates::ComputeLimits,
    ) -> Result<bool, ApplicationError> {
        self.advance_lifecycle_resume(intent, node, compute, None)
    }

    /// Advance an authenticated original Resume under the center's exact selection.
    /// # Errors
    /// Old pins, altered decisions and unknown physical installation retain the work.
    pub fn advance_recorded_branch_resume(
        &self,
        permit: &BranchResumePermit,
        node: &NodeIdentity,
        compute: crate::templates::ComputeLimits,
    ) -> Result<bool, ApplicationError> {
        self.advance_lifecycle_resume(&permit.resume, node, compute, Some(permit))
    }

    fn advance_lifecycle_resume(
        &self,
        intent: &AcceptedLifecycleIntent,
        node: &NodeIdentity,
        compute: crate::templates::ComputeLimits,
        permit: Option<&BranchResumePermit>,
    ) -> Result<bool, ApplicationError> {
        let context = {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            inner
                .journal
                .recorded_lifecycle_context(intent, node)
                .map_err(map_journal)?
        };
        let Some(_session) = self.acquire_lifecycle_session(intent, &context)? else {
            return Ok(false);
        };
        let pending_reclaim_sandbox = {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let state = inner
                .journal
                .lifecycle_work_state(intent, &context)
                .map_err(map_journal)?;
            (state.local_operation.is_none())
                .then_some(state.local)
                .flatten()
                .map(|local| local.sandbox)
        };
        if let Some(target_sandbox) = pending_reclaim_sandbox
            && self.cleanup_sandboxes()?.contains(&target_sandbox)
        {
            self.advance_current_workflow(target_sandbox)?;
            if self.cleanup_sandboxes()?.contains(&target_sandbox) {
                return Ok(false);
            }
        }
        let sandbox = {
            let mut inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let now_ms = self.clock.now_ms()?;
            let mut revoke = true;
            if let Some(permit) = permit {
                let state = inner
                    .journal
                    .lifecycle_work_state(intent, &context)
                    .map_err(map_journal)?;
                let sandbox = state.local.ok_or(ApplicationError::OutcomeUnknown)?.sandbox;
                revoke = state.local_operation.is_none();
                if inner.branch_data_pins.get(&sandbox.0).is_some_and(|pins| {
                    pins.values()
                        .any(|pin| !pin.belongs_to(permit.selection.target_incarnation))
                }) {
                    return Err(ApplicationError::Busy);
                }
            }
            let state = inner
                .journal
                .admit_lifecycle_resume_with_branches(
                    intent,
                    &context,
                    now_ms,
                    (self.config.limits, compute),
                    permit,
                    &mut self.crash_injector(),
                )
                .map_err(map_journal)?;
            let local = state.local.ok_or(ApplicationError::OutcomeUnknown)?;
            if revoke {
                inner.revoke_data(local.sandbox);
            }
            local.sandbox
        };
        self.advance_current_workflow(sandbox)
    }

    /// Read back the exact committed per-member installation and original
    /// live Resume observation for the authenticated center.
    /// # Errors
    /// Unknown physical work, stale intent or changed permit produces no receipt.
    pub fn observe_branch_resume_receipt(
        &self,
        permit: &BranchResumePermit,
        context: &sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<Option<BranchResumeReceipt>, crate::JournalError> {
        use sandproof_protocol::lifecycle::CurrentResumeReadiness;
        let mut observation =
            self.observe_lifecycle_resume_scoped(&permit.resume, context, true)?;
        if observation.current_request != permit.resume {
            return Ok(None);
        }
        let CurrentResumeReadiness::Observed { facts } = &mut observation.readiness else {
            return Ok(None);
        };
        let mut inner = self
            .lock_exclusive()
            .map_err(|_| crate::JournalError::ControllerBusy)?;
        let Some((installed, observed_at_ms, revoked)) = inner
            .journal
            .lifecycle_branch_install_result(permit, context, facts.observed_at_ms)?
        else {
            return Ok(None);
        };
        facts.observed_at_ms = observed_at_ms;
        drop(inner);
        let resume = &permit.resume;
        let binding = &resume.request.binding;
        let parent = sandproof_protocol::lifecycle::LifecycleAccessIdentity {
            protocol_version: binding.protocol_version,
            center: resume.center.clone(),
            node: binding.node.clone(),
            session: binding.session.clone(),
            operation: binding.key.clone(),
            accepted_version: resume.accepted_version,
            incarnation: permit.selection.target_incarnation,
        };
        for member in permit
            .selection
            .retained
            .iter()
            .filter(|member| !revoked.contains(member))
        {
            let mut selector = member.selector.clone();
            selector.batch.incarnation = parent.incarnation;
            let identity = crate::application::branching::BranchAccessIdentity {
                parent: parent.clone(),
                selector,
            };
            let mut effective = member.target.clone();
            effective.port = member.effective_port();
            self.observe_host_branch_data_ready(&identity, context, &effective)
                .map_err(|_| crate::JournalError::UnresolvedAction)?;
        }
        let receipts = |members: &[crate::application::branching::BranchSnapshotMember],
                        outcomes: Vec<_>|
         -> Vec<BranchResumeMemberReceipt> {
            members
                .iter()
                .cloned()
                .zip(outcomes)
                .map(|(member, durable_outcome)| BranchResumeMemberReceipt {
                    member,
                    durable_outcome,
                })
                .collect()
        };
        Ok(Some(BranchResumeReceipt {
            permit: permit.clone(),
            observation,
            retained_receipts: receipts(&permit.selection.retained, installed.retained)
                .into_iter()
                .filter(|entry| !revoked.contains(&entry.member))
                .collect(),
            discard_receipts: receipts(&permit.selection.discard, installed.discard),
            restored_routes: installed
                .restored_routes
                .into_iter()
                .filter(|route| {
                    !revoked.iter().any(|member| {
                        member.restored.as_ref().is_some_and(|source| {
                            source.operation == route.operation
                                && source.execution.target == route.execution.target
                        })
                    })
                })
                .collect(),
        }))
    }

    pub(super) fn restore_execution_context(
        &self,
        action: &WorkAction<core::EffectId>,
        world_override: Option<&core::World>,
    ) -> Result<Option<RestoreExecution>, ApplicationError> {
        if !matches!(
            action.command.command(),
            core::Command::PrepareVm {
                source: Some(_),
                ..
            } | core::Command::ConfigureNetwork { .. }
                | core::Command::ApplyFilePolicy { .. }
                | core::Command::ActivateVm { .. }
        ) {
            return Ok(None);
        }
        {
            let proj = self.readers.projection().map_err(map_journal)?;
            let world = world_override.unwrap_or(&proj.world);
            let sandbox = action.command.command().sandbox();
            if world.sandbox_record(sandbox).is_some_and(|r| {
                r.phase == core::Phase::Starting
                    && r.current_operation
                        .is_some_and(|op| op.kind == core::OperationKind::Create)
            }) {
                return Ok(None);
            }
        }
        let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
        let Some(work) = inner
            .journal
            .lifecycle_restore_action_work_in_world(action, world_override)
            .map_err(map_journal)?
        else {
            return Ok(None);
        };
        let context = inner
            .journal
            .recorded_lifecycle_context(work.intent(), &work.intent().request.binding.node)
            .map_err(map_journal)?;
        let state = inner
            .journal
            .lifecycle_work_state(work.intent(), &context)
            .map_err(map_journal)?;
        if !state.current || state.terminal {
            return Err(ApplicationError::OutcomeUnknown);
        }
        let owned_world;
        let world = if let Some(sim_world) = world_override {
            sim_world
        } else {
            owned_world = inner.journal.world().map_err(map_journal)?;
            &owned_world
        };
        let row = world
            .sandbox_record(action.command.command().sandbox())
            .ok_or(ApplicationError::OutcomeUnknown)?;
        if row.terminal
            || row.generation != work.generation()
            || row
                .current_operation
                .is_none_or(|op| op.id != work.operation())
        {
            return Err(ApplicationError::OutcomeUnknown);
        }
        let activation = if matches!(action.command.command(), core::Command::ActivateVm { .. }) {
            Some(
                inner
                    .journal
                    .lifecycle_restore_activation_permit(
                        &work,
                        action,
                        &context,
                        self.clock.now_ms()?,
                    )
                    .map_err(map_journal)?,
            )
        } else {
            None
        };
        Ok(Some((work, activation)))
    }

    // Called only by the owner of ActiveSandbox, after a readonly observation
    // did not recover a result. This is an explicit effectful continuation of
    // the same saved activation, never an upgraded observation or a new load.
    pub(super) fn continue_restore_activation(
        &self,
        host: &H,
        action: &WorkAction<core::EffectId>,
    ) -> Result<Option<sandproof_protocol::WorkReceipt<H::Evidence>>, ApplicationError> {
        if !matches!(action.command.command(), core::Command::ActivateVm { .. }) {
            return Ok(None);
        }
        {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let world = inner.journal.world().map_err(map_journal)?;
            if world
                .sandbox_record(action.command.command().sandbox())
                .is_none_or(|row| {
                    row.terminal
                        || row.phase != core::Phase::Starting
                        || row
                            .current_operation
                            .is_none_or(|operation| operation.kind != core::OperationKind::Resume)
                })
            {
                return Ok(None);
            }
        }
        let Some((work, Some(permit))) = self.restore_execution_context(action, None)? else {
            return Ok(None);
        };
        match host.execute_lifecycle_restore_action(action, &work, Some(&permit)) {
            Ok(receipt)
                if matches!(
                    &receipt.outcome,
                    sandproof_protocol::WorkOutcome::ObservedSuccess(_)
                ) =>
            {
                Ok(Some(receipt))
            }
            Ok(_) | Err(_) => Ok(None),
        }
    }

    // Called only by the owner of ActiveSandbox, after a readonly observation
    // did not recover a result for an unlaunched Resume PrepareVm whose
    // MayHaveExecuted marker is still unset.
    pub(super) fn continue_unlaunched_restore_prepare(
        &self,
        host: &H,
        action: &WorkAction<core::EffectId>,
    ) -> Result<Option<sandproof_protocol::WorkReceipt<H::Evidence>>, ApplicationError> {
        let core::Command::PrepareVm {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
            source: Some(_),
        } = *action.command.command()
        else {
            return Ok(None);
        };
        {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let world = inner.journal.world().map_err(map_journal)?;
            if world.sandbox_record(sandbox).is_none_or(|row| {
                row.terminal
                    || row.phase != core::Phase::Starting
                    || row.epoch != epoch
                    || row.generation != generation
                    || row
                        .current_operation
                        .is_none_or(|operation| operation.kind != core::OperationKind::Resume)
            }) {
                return Ok(None);
            }
            if world.vm_record(vm).is_some() || world.slot_record(slot).is_some() {
                return Ok(None);
            }
            if !inner
                .journal
                .lifecycle_restore_pre_activation_unmarked(action)
                .map_err(map_journal)?
            {
                return Ok(None);
            }
        }
        let Some((work, None)) = self.restore_execution_context(action, None)? else {
            return Ok(None);
        };
        match host.continue_unlaunched_restore_prepare(action, &work)? {
            Some(receipt)
                if matches!(
                    &receipt.outcome,
                    sandproof_protocol::WorkOutcome::ObservedSuccess(_)
                ) =>
            {
                Ok(Some(receipt))
            }
            Some(_) | None => Ok(None),
        }
    }

    // Contract B (C-3): called only by the owner of `ActiveSandbox` for a
    // `Dispatched`/`OutcomeUnknown` `PrepareVm { source: Some(_) }` under
    // terminal `Revoking` after readonly observation returned `None`.
    // - If unlaunched, `host.reclaim_incomplete_prepare` resets restore staging
    //   and records aborted unlaunched state so `observe_capture_action` returns
    //   `DefinitiveFailure`.
    // - If already launched/loaded, `host.reclaim_incomplete_prepare` no-ops so
    //   `observe_capture_action` returns `ObservedSuccess` and
    //   `record_late_startup` converges via `StopVm + CleanupVm`.
    pub(super) fn reclaim_terminal_restore_prepare(
        &self,
        host: &H,
        action: &WorkAction<core::EffectId>,
    ) -> Result<Option<sandproof_protocol::WorkReceipt<H::Evidence>>, ApplicationError> {
        let core::Command::PrepareVm {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
            source: Some(_),
        } = *action.command.command()
        else {
            return Ok(None);
        };
        let (phase, terminal) = {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let world = inner.journal.world().map_err(map_journal)?;
            let Some(row) = world.sandbox_record(sandbox) else {
                return Ok(None);
            };
            let is_kill_abort = row.current_operation.is_some_and(|op| {
                op.kind == core::OperationKind::Kill
                    && op.epoch == row.epoch
                    && matches!(
                        op.status,
                        core::OperationStatus::Pending | core::OperationStatus::OutcomeUnknown
                    )
            }) && epoch.checked_add(1) == Some(row.epoch)
                && row.current_vm.is_none()
                && row.net_slot.is_none()
                && matches!(
                    world.effect_status(&action.command),
                    Some(core::EffectStatus::Dispatched | core::EffectStatus::OutcomeUnknown)
                );
            let is_compensating_abort = row.epoch == epoch
                && core::terminal::startup_effect_in_current_abort(&world, &action.command);
            if !row.terminal
                || row.phase != core::Phase::Revoking
                || row.generation != generation
                || !(is_compensating_abort || is_kill_abort)
                || !world
                    .logical_effect(&action.command.logical)
                    .is_some_and(|logical| {
                        matches!(logical.origin, core::EffectOrigin::Operation(origin)
                            if world.operation_record(origin).is_some_and(|op|
                                op.operation.kind == core::OperationKind::Resume))
                    })
            {
                return Ok(None);
            }
            if world.vm_record(vm).is_some() || world.slot_record(slot).is_some() {
                return Ok(None);
            }
            (row.phase, row.terminal)
        };
        host.reclaim_incomplete_prepare(action)?;
        Ok(self
            .observe_capture_action(host, action)?
            .and_then(|receipt| {
                super::crash_dispatch::filter_observed_receipt(
                    action.command.command(),
                    receipt,
                    phase,
                    terminal,
                )
            }))
    }

    // Called only by the owner of ActiveSandbox, after a readonly observation
    // did not recover a result for an unlaunched Mode 1 Fork PrepareVm
    // (`source: None` with durable `secret.fork_target`).
    // Unlike Resume, Fork is a Create operation without a `lifecycle_restore_work`
    // row; `row.current_vm.is_none() && world.vm_record(vm).is_none()` structurally
    // proves PrepareVm never completed and ActivateVm was never dispatched.
    pub(super) fn continue_unlaunched_fork_prepare(
        &self,
        host: &H,
        action: &WorkAction<core::EffectId>,
    ) -> Result<Option<sandproof_protocol::WorkReceipt<H::Evidence>>, ApplicationError> {
        let core::Command::PrepareVm {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
            source: None,
        } = *action.command.command()
        else {
            return Ok(None);
        };
        {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let world = inner.journal.world().map_err(map_journal)?;
            if world.sandbox_record(sandbox).is_none_or(|row| {
                row.terminal
                    || row.phase != core::Phase::Starting
                    || row.epoch != epoch
                    || row.generation != generation
                    || row.current_vm.is_some()
                    || row.net_slot.is_some()
                    || row.current_operation.is_none_or(|operation| {
                        operation.kind != core::OperationKind::Create || operation.epoch != epoch
                    })
            }) {
                return Ok(None);
            }
            if world.vm_record(vm).is_some() || world.slot_record(slot).is_some() {
                return Ok(None);
            }
            if !matches!(
                world.effect_status(&action.command),
                Some(core::EffectStatus::Dispatched | core::EffectStatus::OutcomeUnknown)
            ) {
                return Ok(None);
            }
        }
        match host.continue_unlaunched_fork_prepare(action)? {
            Some(receipt)
                if matches!(
                    &receipt.outcome,
                    sandproof_protocol::WorkOutcome::ObservedSuccess(_)
                ) =>
            {
                Ok(Some(receipt))
            }
            Some(_) | None => Ok(None),
        }
    }

    // Mirror of `reclaim_terminal_restore_prepare` for a `Dispatched`/
    // `OutcomeUnknown` Mode 1 Fork `PrepareVm { source: None }` racing a
    // terminal `Revoking` transition after readonly observation returned `None`.
    pub(super) fn reclaim_terminal_fork_prepare(
        &self,
        host: &H,
        action: &WorkAction<core::EffectId>,
    ) -> Result<Option<sandproof_protocol::WorkReceipt<H::Evidence>>, ApplicationError> {
        let core::Command::PrepareVm {
            sandbox,
            epoch,
            generation,
            vm,
            slot,
            source: None,
        } = *action.command.command()
        else {
            return Ok(None);
        };
        let (phase, terminal) = {
            let inner = self.lock_exclusive().map_err(|_| ApplicationError::Busy)?;
            let world = inner.journal.world().map_err(map_journal)?;
            let Some(row) = world.sandbox_record(sandbox) else {
                return Ok(None);
            };
            let is_kill_abort = row.current_operation.is_some_and(|op| {
                op.kind == core::OperationKind::Kill
                    && op.epoch == row.epoch
                    && matches!(
                        op.status,
                        core::OperationStatus::Pending | core::OperationStatus::OutcomeUnknown
                    )
            }) && epoch.checked_add(1) == Some(row.epoch)
                && row.current_vm.is_none()
                && row.net_slot.is_none()
                && matches!(
                    world.effect_status(&action.command),
                    Some(core::EffectStatus::Dispatched | core::EffectStatus::OutcomeUnknown)
                );
            let is_compensating_abort = row.epoch == epoch
                && core::terminal::startup_effect_in_current_abort(&world, &action.command);
            if !row.terminal
                || row.phase != core::Phase::Revoking
                || row.generation != generation
                || !(is_compensating_abort || is_kill_abort)
                || !world
                    .logical_effect(&action.command.logical)
                    .is_some_and(|logical| {
                        matches!(logical.origin, core::EffectOrigin::Operation(origin)
                            if world.operation_record(origin).is_some_and(|op|
                                op.operation.kind == core::OperationKind::Create))
                    })
            {
                return Ok(None);
            }
            if world.vm_record(vm).is_some() || world.slot_record(slot).is_some() {
                return Ok(None);
            }
            (row.phase, row.terminal)
        };
        host.reclaim_incomplete_prepare(action)?;
        Ok(self
            .observe_capture_action(host, action)?
            .and_then(|receipt| {
                super::crash_dispatch::filter_observed_receipt(
                    action.command.command(),
                    receipt,
                    phase,
                    terminal,
                )
            }))
    }
}
