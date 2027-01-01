//! Short journal decisions, one physical executor per logical sandbox, and
//! shared host calls outside the application lock. The outbox remains durable.
use super::{
    ApplicationError, ControllerApplication, ControllerHost, CoordinatorRuntime, DataLease, core,
    data_credentials, map_admission, map_journal, same_secret, stuttering, token,
};
use crate::controller::{
    FlushStutterOwned, PendingDataCredential, StutterReceipt, WorkflowBatchOutcome,
};
use sandproof_protocol::{WorkAction, WorkOutcome, WorkReceipt};
use std::sync::{Arc, atomic::Ordering};

pub(super) struct ActiveSandbox<'a, H: ControllerHost> {
    application: &'a ControllerApplication<H>,
    sandbox: core::SandboxId,
}
pub(super) struct ActiveSession<'a, H: ControllerHost> {
    application: &'a ControllerApplication<H>,
    session: String,
}
impl<H: ControllerHost> Drop for ActiveSession<'_, H> {
    fn drop(&mut self) {
        if let Ok(mut rt) = self.application.runtime.lock() {
            rt.active_sessions.remove(&self.session);
        }
    }
}
impl<H: ControllerHost> Drop for ActiveSandbox<'_, H> {
    fn drop(&mut self) {
        // A host panic happens outside this mutex. Persistent Dispatched rows
        // remain unresolved even after this process-local occupancy disappears.
        if let Ok(mut rt) = self.application.runtime.lock() {
            rt.active_sandboxes.remove(&self.sandbox);
        }
    }
}

impl<H: ControllerHost> ControllerApplication<H> {
    pub(super) fn acquire_lifecycle_session(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: &sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<Option<ActiveSession<'_, H>>, ApplicationError> {
        let state = self
            .readers
            .lifecycle_work_state(intent, context)
            .map_err(map_journal)?;
        if !state.current || state.terminal {
            return Ok(None);
        }
        let session = intent
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let mut rt = self.runtime.lock().map_err(|_| ApplicationError::Busy)?;
        if !rt.active_sessions.insert(session.clone()) {
            return Err(ApplicationError::Busy);
        }
        Ok(Some(ActiveSession {
            application: self,
            session,
        }))
    }
    /// Record deadlines before scheduling host work. No host operation or
    /// semaphore wait occurs while this authority lock is held.
    /// # Errors
    /// Invalid time and uncertain storage stop the scan without dropping work.
    pub fn accept_due_work(&self) -> Result<(), ApplicationError> {
        let now = self.clock.now_ms()?;
        if matches!(self.readers.has_due_work(now), Ok(false)) {
            return Ok(());
        }
        let mut inner = self.lock_exclusive().map_err(map_journal)?;
        let now = self.clock.now_ms()?;
        let mut crashes = self.crash_injector();
        inner
            .journal
            .abort_due_startups(now, &mut crashes)
            .map_err(map_admission)?;
        for sandbox in inner.journal.due_lifetimes(now).map_err(map_admission)? {
            let operation = super::next_operation(&inner.journal, sandbox)?;
            let result = inner
                .journal
                .accept_expiry(sandbox, operation, now, &mut crashes);
            if result.is_ok()
                || matches!(
                    result,
                    Err(crate::AdmissionError::Journal(
                        crate::JournalError::CommitUncertain(_)
                    ))
                )
            {
                inner.revoke_data(sandbox);
            }
            result.map_err(map_admission)?;
        }
        Ok(())
    }

    fn workflow_cleanup_scan_from_projection(
        proj: &crate::controller::CommittedProjection,
    ) -> Vec<(core::SandboxId, bool)> {
        let world = &proj.world;
        let reclaimed = world
            .sandbox_records()
            .iter()
            .filter_map(|(sandbox, _)| {
                runtime_resources_reclaimed(world, *sandbox).then_some(*sandbox)
            })
            .collect::<std::collections::BTreeSet<_>>();
        let pending_release = proj
            .host_slots
            .iter()
            .filter_map(|(context, phase)| {
                (*phase != core::maintenance::slots::HostSlotPhase::Free)
                    .then_some(context.binding.sandbox)
            })
            .collect::<std::collections::BTreeSet<_>>();
        world
            .sandbox_records()
            .iter()
            .filter_map(|(sandbox, record)| {
                let is_reclaimed = reclaimed.contains(sandbox);
                let is_pending_release = pending_release.contains(sandbox);
                let is_cleanup = classify_pending_workflow_cleanup(
                    record.terminal,
                    record.phase,
                    record.current_vm.is_some(),
                    record.durable_snapshot.is_some(),
                    is_reclaimed,
                    is_pending_release,
                );
                ((!is_reclaimed || is_pending_release) && record.phase != core::Phase::Running)
                    .then_some((*sandbox, is_cleanup))
            })
            .collect()
    }

    /// A finite scan of native responsibility; never a second authoritative
    /// queue. The boolean selects a reserved termination/cleanup work budget.
    /// # Errors
    /// Fenced or invalid authority refuses the complete scan.
    pub fn pending_workflows(&self) -> Result<Vec<(core::SandboxId, bool)>, ApplicationError> {
        let proj = self.readers.projection().map_err(map_journal)?;
        let scanned = Self::workflow_cleanup_scan_from_projection(&proj);
        let rt = self.runtime.lock().map_err(|_| ApplicationError::Busy)?;
        Ok(scanned
            .into_iter()
            .filter(|(sandbox, _)| !rt.active_sandboxes.contains(sandbox))
            .collect())
    }

    /// All sandboxes with pending terminal cleanup or fast-committed `Paused`
    /// reclaim/slot-release work, including sandboxes currently executing
    /// inside `active_sandboxes`. Used so concurrent `Resume` scheduling defers
    /// cleanly instead of spinning against `acquire_sandbox`.
    /// # Errors
    /// Fenced or invalid authority refuses the complete scan.
    pub fn cleanup_sandboxes(
        &self,
    ) -> Result<std::collections::BTreeSet<core::SandboxId>, ApplicationError> {
        let proj = self.readers.projection().map_err(map_journal)?;
        Ok(Self::workflow_cleanup_scan_from_projection(&proj)
            .into_iter()
            .filter_map(|(sandbox, is_cleanup)| is_cleanup.then_some(sandbox))
            .collect())
    }

    pub(super) fn acquire_sandbox(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<ActiveSandbox<'_, H>, ApplicationError> {
        let _ = self.readers.projection().map_err(map_journal)?;
        let mut rt = self.runtime.lock().map_err(|_| ApplicationError::Busy)?;
        if !rt.active_sandboxes.insert(sandbox) {
            return Err(ApplicationError::Busy);
        }
        Ok(ActiveSandbox {
            application: self,
            sandbox,
        })
    }

    fn prepare_execution(
        &self,
        sandbox: core::SandboxId,
        host: &H,
    ) -> Result<Option<PendingDataCredential>, ApplicationError> {
        let proj = self.readers.projection().map_err(map_journal)?;
        let world = &proj.world;
        let record = world
            .sandbox_record(sandbox)
            .ok_or(ApplicationError::NotFound)?;
        if record.phase == core::Phase::Starting && !proj.startup_epoch_ready() {
            return Err(ApplicationError::Busy);
        }
        if let Some((context, _)) = proj.host_slots.iter().find(|(context, phase)| {
            context.binding.sandbox == sandbox
                && *phase == core::maintenance::slots::HostSlotPhase::Occupied
        }) {
            // Slot binding has a small cross-position identity reservation;
            // serialize only slot binding without blocking readers or writer.
            let _bind_guard = self
                .slot_bind_lock
                .lock()
                .map_err(|_| ApplicationError::Busy)?;
            host.bind_host_slot(
                context,
                super::recovery::can_install_host_slot_binding(world, sandbox),
            )?;
        }
        if record.phase != core::Phase::Starting || record.terminal {
            return Ok(None);
        }
        let key = core::OperationKey {
            sandbox,
            operation: record
                .current_operation
                .ok_or(ApplicationError::OutcomeUnknown)?
                .id,
        };
        let unclaimed = world.effect_ids().iter().all(|effect| {
            world
                .logical_effect(&effect.logical)
                .is_none_or(|logical| logical.origin != core::EffectOrigin::Operation(key))
                || world.effect_status(effect) == Some(core::EffectStatus::Committed)
        });
        let (options, registered, launch_target) = self
            .readers
            .prepare_execution_details(sandbox, key)
            .map_err(map_admission)?;
        let generation = record.generation;

        if registered.is_none() && !unclaimed {
            return Err(ApplicationError::OutcomeUnknown);
        }
        if !host.has_lifecycle_launch_config(sandbox, generation, &options, &launch_target)? {
            if registered.is_some() || !unclaimed {
                return Err(ApplicationError::OutcomeUnknown);
            }
            host.put_lifecycle_launch_config(
                sandbox,
                generation,
                &token()?,
                &options,
                &launch_target,
            )?;
        }
        let secret = host.token_for(sandbox, generation)?;
        let digest = data_credentials::digest(&secret)?;
        match registered {
            Some((stored_generation, stored))
                if stored_generation == generation && same_secret(&stored, &digest) =>
            {
                Ok(None)
            }
            None if unclaimed => Ok(Some(PendingDataCredential {
                key,
                generation,
                options,
                launch_target,
                digest,
                unclaimed,
            })),
            Some(_) | None => Err(ApplicationError::OutcomeUnknown),
        }
    }

    fn prepare_workflow_turn(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<(Arc<H>, Option<PendingDataCredential>), ApplicationError> {
        let host = Arc::clone(&self.host);
        let needs_close_released = {
            let proj = self.readers.projection().map_err(map_journal)?;
            proj.world.sandbox_record(sandbox).is_some_and(|row| {
                row.phase == core::Phase::Revoking && row.terminal && row.current_vm.is_none()
            })
        };
        if needs_close_released {
            let mut inner = self.lock_exclusive().map_err(map_journal)?;
            inner
                .journal
                .close_released_lifecycle_execution(sandbox, &mut self.crash_injector())
                .map_err(map_journal)?;
        }
        self.prepare_unload_drain(sandbox, host.as_ref())?;
        let pending_credential = self.prepare_execution(sandbox, host.as_ref())?;
        let has_uncertain = {
            let proj = self.readers.projection().map_err(map_journal)?;
            proj.world.effect_ids().iter().any(|effect| {
                effect.command().sandbox() == sandbox
                    && matches!(
                        proj.world.effect_status(effect),
                        Some(core::EffectStatus::Dispatched | core::EffectStatus::OutcomeUnknown)
                    )
            })
        };
        if has_uncertain {
            self.reconcile_current_actions(sandbox, host.as_ref())?;
        }
        let is_pausing = {
            let proj = self.readers.projection().map_err(map_journal)?;
            proj.world
                .sandbox_record(sandbox)
                .is_some_and(|row| !row.terminal && row.phase == core::Phase::Pausing)
        };
        if is_pausing {
            self.prepare_original_continue_if_ended(sandbox, host.as_ref())?;
        }
        Ok((host, pending_credential))
    }

    /// One bounded turn for an original sandbox. Host I/O uses the same shared
    /// host; no global management or host mutex is held during execution.
    /// # Errors
    /// Active, uncertain and conflicting responsibility stays durable; no
    /// absent in-process worker is interpreted as absence of physical effects.
    #[allow(clippy::too_many_lines)]
    pub fn advance_current_workflow(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<bool, ApplicationError> {
        let _active = self.acquire_sandbox(sandbox)?;
        let (host, mut pending_credential) = self.prepare_workflow_turn(sandbox)?;
        let timing_enabled = workflow_timing_enabled();
        let mut sqlite_commits = 0_u64;
        let mut steps = 0_u64;
        let mut progressed = false;

        // Check startup deadlines once per turn via `CommittedProjection`;
        // skip acquiring the writer completely when no startup is overdue.
        {
            let now = self.clock.now_ms()?;
            if self.readers.has_due_startup(now).map_err(map_journal)? {
                let mut inner = self.lock_exclusive().map_err(map_journal)?;
                let aborted = inner
                    .journal
                    .abort_due_startups(now, &mut self.crash_injector())
                    .map_err(map_admission)?;
                if aborted > 0 {
                    sqlite_commits = sqlite_commits.saturating_add(1);
                }
            }
        }

        let mut pending_barrier_receipt: Option<(
            WorkAction<core::EffectId>,
            WorkReceipt<H::Evidence>,
        )> = None;
        let mut pending_barrier_timing: Option<(&'static str, f64)> = None;

        let result = (|| -> Result<bool, ApplicationError> {
            for _ in 0..128 {
                steps = steps.saturating_add(1);
                let (phase, terminal, max_tx_inputs, base_world) = {
                    let proj = self.readers.projection().map_err(map_journal)?;
                    let max_tx_inputs = proj.transaction_input_budget().effective_max_inputs();
                    let (phase, terminal) = proj
                        .world
                        .sandbox_record(sandbox)
                        .map_or((core::Phase::Destroyed, true), |r| (r.phase, r.terminal));
                    (phase, terminal, max_tx_inputs, (*proj.world).clone())
                };

                if pending_barrier_receipt.is_none()
                    && stuttering::should_poll_capture_ends(phase, terminal)
                {
                    self.observe_capture_ends(sandbox, host.as_ref())?;
                    // The failed Pause can have no reserved snapshot. Publish its exact
                    // acknowledged continuation before the ordinary Pause scheduler
                    // considers reserving one on the already closed plan.
                    if let Some(published) =
                        self.publish_original_continue_if_ready(sandbox, host.as_ref())?
                    {
                        if published {
                            sqlite_commits = sqlite_commits.saturating_add(1);
                        }
                        return Ok(published);
                    }
                }

                let mut sim_world = base_world;
                let mut pending_inputs = 0_u64;
                let mut allow_accumulate = true;
                let mut preceding_receipt_ref: Option<WorkReceipt<H::Evidence>> = None;

                let mut pending_capture_poll_before_stop = false;
                if let Some((barrier_action, barrier_receipt)) = pending_barrier_receipt.take() {
                    let is_seal = matches!(
                        barrier_action.command.command(),
                        core::Command::SealSnapshot { .. }
                    );
                    let is_commit = matches!(
                        barrier_action.command.command(),
                        core::Command::CommitSnapshot { .. }
                    );
                    // After `SealSnapshot` completes in `Phase::Pausing`, poll
                    // `observe_capture_ends` before the next barrier so `capture.end`
                    // is recorded in time for `StopVm`. If polling fails, flush the
                    // already-received barrier receipt before propagating the error.
                    if is_seal
                        && stuttering::should_poll_capture_ends(phase, terminal)
                        && let Err(error) = self.observe_capture_ends(sandbox, host.as_ref())
                    {
                        self.flush_preceding_barrier_receipt(
                            sandbox,
                            &barrier_receipt,
                            &mut sqlite_commits,
                            &mut progressed,
                        )?;
                        return Err(error);
                    }
                    // If `CommitSnapshot` just completed and `capture.end` is still absent,
                    // flush `CommitSnapshot` before attempting to claim `StopVm`.
                    let needs_poll =
                        is_commit && stuttering::should_poll_capture_ends(phase, terminal) && {
                            let inner = self.lock_exclusive().map_err(map_journal)?;
                            inner
                                .journal
                                .lifecycle_capture_record(sandbox)
                                .map_err(map_journal)?
                                .is_some_and(|r| !r.capture_has_end())
                        };
                    pending_capture_poll_before_stop = needs_poll;
                    let cost = crate::controller::receipt_input_cost(
                        &sim_world,
                        &barrier_receipt,
                        barrier_action.command.command(),
                    );
                    if !pending_capture_poll_before_stop
                        && let Some(next_sim) =
                            simulate_complete_receipt(&sim_world, &barrier_action, &barrier_receipt)
                    {
                        sim_world = next_sim;
                        pending_inputs = pending_inputs.saturating_add(cost);
                    } else {
                        allow_accumulate = false;
                    }
                    preceding_receipt_ref = Some(barrier_receipt);
                }

                let mut batch: Vec<StutterReceipt<H::Evidence>> = Vec::new();
                let mut batch_timings: Vec<(&'static str, f64)> = Vec::new();
                let mut excluded_outbox_ids: Vec<i64> = Vec::new();
                let mut excluded_commands: Vec<core::EffectId> = Vec::new();
                let mut sim_hit_complete = false;

                if allow_accumulate {
                    loop {
                        match core::workflow::next_step(&sim_world, sandbox) {
                            core::workflow::WorkflowStep::Apply(input) => {
                                let is_paused_pub = matches!(
                                    input.as_ref(),
                                    core::ControllerInput::Publication(
                                        core::PublicationInput::Paused(..)
                                    )
                                );
                                let flush = stuttering::decide_stutter_batch_flush(
                                    stuttering::CommandBarrierClass::CoalesceStutteringStep,
                                    is_paused_pub,
                                    false,
                                    pending_inputs,
                                    1,
                                    max_tx_inputs,
                                );
                                match flush {
                                    stuttering::StutterBatchFlushDecision::AccumulateInBatch => {}
                                    stuttering::StutterBatchFlushDecision::FlushAndCommitBarrier => {
                                        break;
                                    }
                                }
                                let Ok(decision) = core::handle_controller(&sim_world, *input)
                                else {
                                    break;
                                };
                                sim_world = decision.next;
                                pending_inputs = pending_inputs.saturating_add(1);
                            }
                            core::workflow::WorkflowStep::Claim => {
                                let preview = self
                                    .readers
                                    .preview_ready_stutter_action(
                                        sandbox,
                                        &sim_world,
                                        &excluded_outbox_ids,
                                        &excluded_commands,
                                    )
                                    .map_err(map_journal)?;
                                let Some((outbox_id, action, has_branch_freeze)) = preview else {
                                    break;
                                };
                                let Some(row) = sim_world.sandbox_record(sandbox) else {
                                    break;
                                };
                                let barrier = stuttering::classify_command_barrier(
                                    action.command.command(),
                                    row.phase,
                                    row.terminal,
                                    capture_commit_for(&sim_world, sandbox),
                                );
                                let complete_cost =
                                    if core::capture::continuation::continuation_activation_pending(
                                        &sim_world,
                                        action.command.command(),
                                    ) || !core::effect::command_result_present(
                                        &sim_world,
                                        action.command.command(),
                                    ) {
                                        2
                                    } else {
                                        1
                                    };
                                let next_cost = 1_u64.saturating_add(complete_cost);
                                let decision = stuttering::decide_stutter_batch_flush(
                                    barrier,
                                    false,
                                    has_branch_freeze,
                                    pending_inputs,
                                    next_cost,
                                    max_tx_inputs,
                                );
                                match decision {
                                    stuttering::StutterBatchFlushDecision::AccumulateInBatch => {}
                                    stuttering::StutterBatchFlushDecision::FlushAndCommitBarrier => {
                                        break;
                                    }
                                }
                                // Execute ready stuttering command outside `inner.mutex` and with
                                // no SQLite transaction open.
                                let cmd_started = timing_enabled.then(std::time::Instant::now);
                                let exec_result = match self.execute_capture_action_in_world(
                                    host.as_ref(),
                                    &action,
                                    Some(&sim_world),
                                ) {
                                    Ok(result) => result,
                                    Err(error) => {
                                        // Discard uncommitted stuttering batch on host error,
                                        // while preserving any already-received barrier receipt.
                                        batch.clear();
                                        if let Some(receipt) = preceding_receipt_ref.take() {
                                            self.flush_preceding_barrier_receipt(
                                                sandbox,
                                                &receipt,
                                                &mut sqlite_commits,
                                                &mut progressed,
                                            )?;
                                        }
                                        if self.prepare_original_continue_if_ended(
                                            sandbox,
                                            host.as_ref(),
                                        )? {
                                            progressed = true;
                                            break;
                                        }
                                        return Err(error);
                                    }
                                };
                                let Ok(stutter_receipt) = exec_result else {
                                    // Transport error: discard uncommitted batch so failed
                                    // stuttering commands are never committed, while preserving
                                    // any already-received barrier receipt.
                                    batch.clear();
                                    if let Some(receipt) = preceding_receipt_ref.take() {
                                        self.flush_preceding_barrier_receipt(
                                            sandbox,
                                            &receipt,
                                            &mut sqlite_commits,
                                            &mut progressed,
                                        )?;
                                    }
                                    if self.prepare_original_continue_if_ended(
                                        sandbox,
                                        host.as_ref(),
                                    )? {
                                        progressed = true;
                                        break;
                                    }
                                    return Ok(false);
                                };
                                if let Some(started) = cmd_started {
                                    batch_timings.push((
                                        command_timing_label(action.command.command()),
                                        started.elapsed().as_secs_f64() * 1000.0,
                                    ));
                                }
                                let is_success = matches!(
                                    stutter_receipt.outcome,
                                    WorkOutcome::ObservedSuccess(_)
                                );
                                // A speculative preview (`outbox_id.is_none()`) has not been
                                // durably dispatched in SQLite `outbox` yet and only runs
                                // idempotent/read-only stuttering steps. On any non-success
                                // (such as `WorkOutcome::Unknown`), stop accumulating without
                                // pushing it into `batch` so `preceding_receipt` and prior
                                // successes commit cleanly and the next turn executes the
                                // durable FIFO `outbox` row directly (recording any persistent
                                // failure/unknown receipt cleanly without stranding an
                                // uncommitted speculative action).
                                if !is_success && outbox_id.is_none() {
                                    break;
                                }
                                let next_sim = if is_success {
                                    simulate_dispatch_and_complete(
                                        &sim_world,
                                        &action,
                                        &stutter_receipt,
                                        outbox_id.unwrap_or(0),
                                    )
                                } else {
                                    None
                                };
                                if let Some(id) = outbox_id {
                                    excluded_outbox_ids.push(id);
                                }
                                excluded_commands.push(action.command.clone());
                                batch.push(StutterReceipt {
                                    outbox_id,
                                    action,
                                    receipt: stutter_receipt,
                                });
                                if let Some(next_sim) = next_sim {
                                    sim_world = next_sim;
                                    pending_inputs = pending_inputs.saturating_add(next_cost);
                                } else {
                                    break;
                                }
                            }
                            core::workflow::WorkflowStep::Complete => {
                                sim_hit_complete = true;
                                break;
                            }
                            core::workflow::WorkflowStep::PublishRunning
                            | core::workflow::WorkflowStep::Blocked => break,
                        }
                    }
                }

                let pub_ms = if matches!(
                    core::workflow::next_step(&sim_world, sandbox),
                    core::workflow::WorkflowStep::PublishRunning
                ) {
                    Some(self.clock.publication_ms().map_err(map_journal)?)
                } else {
                    None
                };

                let commit_started = timing_enabled.then(std::time::Instant::now);
                let (outcome, fused_slot_ctx) = {
                    let slot_release_ctx =
                        if sim_hit_complete && runtime_resources_reclaimed(&sim_world, sandbox) {
                            self.known_exit_slot_release_candidate(sandbox)?
                        } else {
                            None
                        };
                    let had_pending_cred = pending_credential.clone();
                    let had_preceding = preceding_receipt_ref.is_some();
                    let batch_was_empty = batch.is_empty();
                    let flush_res =
                        self.writer
                            .flush_stutter_batch_and_advance(FlushStutterOwned {
                                sandbox,
                                preceding_receipt: preceding_receipt_ref.take(),
                                batch: std::mem::take(&mut batch),
                                publish_running_ms: pub_ms,
                                slot_release_ctx,
                                allow_claim_next: allow_accumulate,
                                claim_transition: decide_claim_transition,
                                pending_credential: had_pending_cred.clone(),
                            });
                    let outcome = match flush_res {
                        Ok(outcome) => outcome,
                        Err(crate::JournalError::CredentialIndexPoisoned) => {
                            if let Some(cred) = had_pending_cred {
                                let mut inner = self.lock_exclusive().map_err(map_journal)?;
                                inner
                                    .journal
                                    .register_data_credential(
                                        sandbox,
                                        cred.generation,
                                        cred.digest,
                                        &mut self.crash_injector(),
                                    )
                                    .map_err(map_journal)?;
                            }
                            return Err(ApplicationError::Busy);
                        }
                        Err(err) => return Err(map_journal(err)),
                    };
                    if outcome.committed() {
                        sqlite_commits = sqlite_commits.saturating_add(1);
                        pending_credential = None;
                    }
                    let _ = (had_preceding, batch_was_empty);
                    (outcome, slot_release_ctx)
                };
                if let Some(started) = commit_started {
                    let commit_ms = if outcome.committed() {
                        started.elapsed().as_secs_f64() * 1000.0
                    } else {
                        0.0
                    };
                    if let Some((cmd, exec_ms)) = pending_barrier_timing.take() {
                        eprintln!(
                            "[sandproof-timing] stage=workflow_cmd sandbox={} cmd={cmd} exec_ms={exec_ms:.2} commit_ms={commit_ms:.2}",
                            sandbox.0
                        );
                    }
                    for (cmd, exec_ms) in batch_timings.drain(..) {
                        eprintln!(
                            "[sandproof-timing] stage=workflow_cmd sandbox={} cmd={cmd} exec_ms={exec_ms:.2} commit_ms={commit_ms:.2}",
                            sandbox.0
                        );
                    }
                    if preceding_receipt_ref.is_none() && batch.is_empty() && outcome.committed() {
                        eprintln!(
                            "[sandproof-timing] stage=workflow_cmd sandbox={} cmd=batch_apply exec_ms=0.00 commit_ms={commit_ms:.2}",
                            sandbox.0
                        );
                    }
                } else {
                    pending_barrier_timing = None;
                }

                if pending_capture_poll_before_stop
                    && matches!(outcome, WorkflowBatchOutcome::FlushedMidBatch { .. })
                {
                    self.observe_capture_ends(sandbox, host.as_ref())?;
                }

                match outcome {
                    WorkflowBatchOutcome::PausedCommitted { .. } => return Ok(true),
                    WorkflowBatchOutcome::FlushedMidBatch { progressed: p, .. } => {
                        progressed = progressed || p;
                    }
                    WorkflowBatchOutcome::Complete {
                        progressed: p,
                        slot_release_began,
                        ..
                    } => {
                        progressed = progressed || p;
                        let released = if slot_release_began {
                            if let Some(ctx) = fused_slot_ctx {
                                self.finish_release_current_slot_after_begin(
                                    sandbox,
                                    host.as_ref(),
                                    ctx,
                                    &mut sqlite_commits,
                                )?
                            } else {
                                self.release_current_slot_counted(
                                    sandbox,
                                    host.as_ref(),
                                    &mut sqlite_commits,
                                )?
                            }
                        } else {
                            self.release_current_slot_counted(
                                sandbox,
                                host.as_ref(),
                                &mut sqlite_commits,
                            )?
                        };
                        return Ok(released || progressed);
                    }
                    WorkflowBatchOutcome::Blocked { progressed: p, .. } => {
                        progressed = progressed || p;
                        if stuttering::should_poll_capture_ends(phase, terminal) {
                            self.observe_capture_ends(sandbox, host.as_ref())?;
                        } else if terminal {
                            // A terminal sandbox may still have an unfinished original
                            // capture writer whose end must be observed before cleanup.
                            let had_end = {
                                let inner = self.lock_exclusive().map_err(map_journal)?;
                                inner
                                    .journal
                                    .lifecycle_capture_record(sandbox)
                                    .map_err(map_journal)?
                                    .map(|r| r.capture_has_end())
                            };
                            if had_end == Some(false) {
                                self.observe_capture_ends(sandbox, host.as_ref())?;
                                let has_end_now = {
                                    let inner = self.lock_exclusive().map_err(map_journal)?;
                                    inner
                                        .journal
                                        .lifecycle_capture_record(sandbox)
                                        .map_err(map_journal)?
                                        .is_some_and(|r| r.capture_has_end())
                                };
                                if has_end_now {
                                    progressed = true;
                                    continue;
                                }
                            }
                        }
                        if self.prepare_original_continue_if_ended(sandbox, host.as_ref())? {
                            progressed = true;
                            continue;
                        }
                        if p && stuttering::should_poll_capture_ends(phase, terminal) {
                            continue;
                        }
                        return Ok(self
                            .publish_original_continue_if_ready(sandbox, host.as_ref())?
                            .unwrap_or(false));
                    }
                    WorkflowBatchOutcome::Claimed { action, .. } => {
                        progressed = true;
                        let cmd_started = timing_enabled.then(std::time::Instant::now);
                        let result = match self.execute_capture_action(host.as_ref(), &action) {
                            Ok(result) => result,
                            Err(error) => {
                                if self
                                    .prepare_original_continue_if_ended(sandbox, host.as_ref())?
                                {
                                    progressed = true;
                                    continue;
                                }
                                return Err(error);
                            }
                        };
                        if let Ok(receipt) = result {
                            if let Some(started) = cmd_started {
                                pending_barrier_timing = Some((
                                    command_timing_label(action.command.command()),
                                    started.elapsed().as_secs_f64() * 1000.0,
                                ));
                            }
                            pending_barrier_receipt = Some((*action, receipt));
                        } else {
                            if self.prepare_original_continue_if_ended(sandbox, host.as_ref())? {
                                progressed = true;
                                continue;
                            }
                            return Ok(false);
                        }
                    }
                }
            }
            // A finite turn is a fairness bound, not a failure or a new job queue.
            Ok(false)
        })();

        self.last_advance_sqlite_commits
            .store(sqlite_commits, Ordering::Relaxed);
        if timing_enabled {
            eprintln!(
                "[sandproof-timing] stage=advance_current_workflow sandbox={} sqlite_commits={sqlite_commits} steps={steps}",
                sandbox.0
            );
        }
        result
    }

    // The caller owns ActiveSandbox; host observations remain outside the lock.
    #[allow(clippy::too_many_lines)]
    fn reconcile_current_actions(
        &self,
        sandbox: core::SandboxId,
        host: &H,
    ) -> Result<(), ApplicationError> {
        // Reconciliation observes only original Dispatched/Unknown identities.
        // It cannot race an in-process worker: this turn owns the session gate.
        let uncertain = {
            let inner = self.lock_exclusive().map_err(map_journal)?;
            inner
                .journal
                .uncertain_actions()
                .map_err(map_journal)?
                .into_iter()
                .filter(|action| action.command.command().sandbox() == sandbox)
                .collect::<Vec<_>>()
        };
        for action in uncertain {
            let (should_observe, unlaunched_abort_permit, phase, sandbox_terminal) = {
                let inner = self.lock_exclusive().map_err(map_journal)?;
                let world = inner.journal.world().map_err(map_journal)?;
                let Some(record) = world.sandbox_record(sandbox) else {
                    continue;
                };
                let permit =
                    if matches!(action.command.command(), core::Command::AbortPrepare { .. }) {
                        inner
                            .journal
                            .unlaunched_abort_permit(&action)
                            .map_err(map_journal)?
                    } else {
                        None
                    };
                let should_observe =
                    !(matches!(action.command.command(), core::Command::ActivateVm { .. })
                        && record.terminal);
                (should_observe, permit, record.phase, record.terminal)
            };
            let observed = if should_observe {
                self.observe_capture_action(host, &action)?
                    .and_then(|receipt| {
                        super::crash_dispatch::filter_observed_receipt(
                            action.command.command(),
                            receipt,
                            phase,
                            sandbox_terminal,
                        )
                    })
            } else {
                None
            };
            let Some(resolution) = ({
                let inner = self.lock_exclusive().map_err(map_journal)?;
                let world = inner.journal.world().map_err(map_journal)?;
                super::crash_dispatch::resolve_crash_dispatch(
                    &inner.journal,
                    &world,
                    &action,
                    observed.is_some(),
                    unlaunched_abort_permit,
                )?
            }) else {
                continue;
            };
            let receipt = match resolution.route {
                super::crash_dispatch::CrashDispatchRoute::ObserveOnly => {
                    if observed.is_none() && sandbox_terminal && phase == core::Phase::Revoking {
                        match action.command.command() {
                            core::Command::PrepareVm {
                                source: Some(_), ..
                            } => self.reclaim_terminal_restore_prepare(host, &action)?,
                            core::Command::PrepareVm { source: None, .. }
                                if host.is_unlaunched_fork_prepare(&action) =>
                            {
                                self.reclaim_terminal_fork_prepare(host, &action)?
                            }
                            _ => observed,
                        }
                    } else {
                        observed
                    }
                }
                super::crash_dispatch::CrashDispatchRoute::SafeResumeAction => {
                    match action.command.command() {
                        core::Command::InstallFence {
                            terminal: false, ..
                        } => {
                            host.reclaim_incomplete_open_fence(&action)?;
                            host.observe(&action)
                        }
                        core::Command::ActivateVm { .. } => {
                            if let Some(receipt) =
                                self.continue_original_activation(host, &action)?
                            {
                                Some(receipt)
                            } else if let Some(receipt) =
                                self.continue_restore_activation(host, &action)?
                            {
                                Some(receipt)
                            } else if resolution.journal_binding_matched {
                                host.reclaim_incomplete_activation(&action)?;
                                host.observe(&action)
                            } else {
                                None
                            }
                        }
                        core::Command::StopVm { .. }
                        | core::Command::CleanupVm { .. }
                        | core::Command::CleanupSlot { .. } => {
                            let Some((src_record, expected)) = resolution.capture_ctx else {
                                continue;
                            };
                            let full = src_record
                                .full_capture()
                                .ok_or(ApplicationError::OutcomeUnknown)?;
                            let _ = host
                                .execute_lifecycle_capture_action(
                                    &action,
                                    full,
                                    src_record.work.requirement(),
                                    src_record.capture_worker(),
                                    Some(&expected),
                                )
                                .map_err(|_| ApplicationError::Busy)?;
                            self.observe_capture_action(host, &action)?
                        }
                        _ => None,
                    }
                }
                super::crash_dispatch::CrashDispatchRoute::SafeCompensateFailLive => {
                    match action.command.command() {
                        core::Command::PrepareVm {
                            source: Some(_), ..
                        } => self.continue_unlaunched_restore_prepare(host, &action)?,
                        core::Command::PrepareVm { source: None, .. } => {
                            if host.is_unlaunched_fork_prepare(&action) {
                                self.continue_unlaunched_fork_prepare(host, &action)?
                            } else {
                                host.reclaim_incomplete_prepare(&action)?;
                                self.observe_capture_action(host, &action)?
                            }
                        }
                        core::Command::ConfigureNetwork {
                            policy: core::NetworkPolicy::Ipv4 { .. },
                            ..
                        } => {
                            host.reclaim_incomplete_network(&action)?;
                            self.observe_capture_action(host, &action)?
                        }
                        _ => None,
                    }
                }
                super::crash_dispatch::CrashDispatchRoute::SafeAbortTerminal => {
                    match action.command.command() {
                        core::Command::InstallFence { terminal: true, .. } => {
                            host.reclaim_incomplete_terminal_fence(&action)?;
                            host.observe(&action)
                        }
                        core::Command::StopVm { .. } => {
                            host.reclaim_incomplete_stop(&action)?;
                            host.observe(&action)
                        }
                        core::Command::AbortPrepare { .. } => {
                            host.reclaim_incomplete_abort_prepare(&action)?;
                            host.observe(&action)
                        }
                        core::Command::CleanupVm { .. } => {
                            host.reclaim_incomplete_cleanup(&action)?;
                            host.observe(&action)
                        }
                        core::Command::CleanupSlot { .. } => {
                            let _ = host.execute(&action).map_err(|_| ApplicationError::Busy)?;
                            host.observe(&action)
                        }
                        _ => None,
                    }
                }
                super::crash_dispatch::CrashDispatchRoute::RejectInvalid => None,
            };
            if let Some(receipt) = receipt {
                let mut inner = self.lock_exclusive().map_err(map_journal)?;
                // complete loads the latest World and validates the full action.
                // A terminal result can add physical facts, never grant access.
                match inner.journal.reconcile_observed(&action, &receipt) {
                    Ok(_) => {}
                    Err(crate::JournalError::ObsoleteReceipt)
                        if inner
                            .journal
                            .world()
                            .map_err(map_journal)?
                            .sandbox_record(action.command.command().sandbox())
                            .is_some_and(|row| row.terminal) =>
                    {
                        // Concurrent Destroy already marked this sandbox terminal;
                        // ignore the obsolete receipt idempotently and continue
                        // advancing Revoking without recording a bogus FaultRecord.
                    }
                    Err(error) => return Err(map_journal(error)),
                }
            }
        }
        Ok(())
    }

    fn flush_preceding_barrier_receipt(
        &self,
        sandbox: core::SandboxId,
        receipt: &sandproof_protocol::WorkReceipt<H::Evidence>,
        sqlite_commits: &mut u64,
        progressed: &mut bool,
    ) -> Result<(), ApplicationError> {
        let owned_receipt: WorkReceipt<H::Evidence> = serde_json::from_slice(
            &serde_json::to_vec(receipt).map_err(|_| ApplicationError::Busy)?,
        )
        .map_err(|_| ApplicationError::Busy)?;
        let outcome = self
            .writer
            .flush_stutter_batch_and_advance(FlushStutterOwned {
                sandbox,
                preceding_receipt: Some(owned_receipt),
                batch: Vec::new(),
                publish_running_ms: None,
                slot_release_ctx: None,
                allow_claim_next: false,
                claim_transition: decide_claim_transition,
                pending_credential: None,
            })
            .map_err(map_journal)?;
        if outcome.committed() {
            *sqlite_commits = sqlite_commits.saturating_add(1);
            *progressed = true;
        }
        Ok(())
    }

    // The caller owns ActiveSandbox. All checks remain against original state;
    // no local boolean is accepted as proof of physical release.
    fn known_exit_slot_release_candidate(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<Option<crate::HostSlotContext>, ApplicationError> {
        let proj = self.readers.projection().map_err(map_journal)?;
        let Some((context, _)) = proj.host_slots.iter().find(|(c, p)| {
            c.binding.sandbox == sandbox && *p != core::maintenance::slots::HostSlotPhase::Free
        }) else {
            return Ok(None);
        };
        let (watches_dropped, lease_sc, lease_unk) = {
            let rt = self.runtime.lock().map_err(|_| ApplicationError::Busy)?;
            let watches = watches_revoked_and_empty(&rt, sandbox);
            let sc = rt.data_drains.get(&sandbox.0).map(DataLease::strong_count);
            let unk = rt
                .data_drains
                .get(&sandbox.0)
                .is_some_and(DataLease::is_unknown);
            (watches, sc, unk)
        };
        let release_pinned = self
            .readers
            .host_slot_release_pinned(sandbox)
            .map_err(map_journal)?;
        if permits_slot_release_drain(
            true,
            watches_dropped,
            lease_sc,
            lease_unk,
            false,
            release_pinned,
        ) {
            Ok(Some(*context))
        } else {
            Ok(None)
        }
    }

    #[allow(clippy::too_many_lines)]
    fn release_current_slot_counted(
        &self,
        sandbox: core::SandboxId,
        host: &H,
        sqlite_commits: &mut u64,
    ) -> Result<bool, ApplicationError> {
        {
            let proj = self.readers.projection().map_err(map_journal)?;
            if !runtime_resources_reclaimed(&proj.world, sandbox) {
                return Ok(proj
                    .world
                    .sandbox_record(sandbox)
                    .is_some_and(|r| r.phase == core::Phase::Running));
            }
        }
        let total_started = std::env::var_os("SANDPROOF_TIMING_LOG")
            .is_some_and(|v| v == "1")
            .then(std::time::Instant::now);
        let candidate = {
            let mut inner = self.lock_exclusive().map_err(map_journal)?;
            let world = inner.journal.world().map_err(map_journal)?;
            if !runtime_resources_reclaimed(&world, sandbox) {
                return Ok(world
                    .sandbox_record(sandbox)
                    .is_some_and(|r| r.phase == core::Phase::Running));
            }
            let Some((context, _)) = inner
                .journal
                .host_slot_inventory()
                .map_err(map_journal)?
                .into_iter()
                .find(|(c, p)| {
                    c.binding.sandbox == sandbox
                        && *p != core::maintenance::slots::HostSlotPhase::Free
                })
            else {
                return Ok(false);
            };
            inner.revoke_data(sandbox);
            let watches_dropped = watches_revoked_and_empty(&inner, sandbox);
            let lease_sc = inner
                .data_drains
                .get(&sandbox.0)
                .map(DataLease::strong_count);
            let lease_unk = inner
                .data_drains
                .get(&sandbox.0)
                .is_some_and(DataLease::is_unknown);
            let release_pinned = inner
                .journal
                .host_slot_release_pinned(sandbox)
                .map_err(map_journal)?;
            let routes_dropped = watches_dropped
                && !release_pinned
                && lease_sc.is_none_or(crate::application::data_drain::lease_routes_dropped);
            if !routes_dropped {
                return Ok(false);
            }
            let known_exit = lease_sc
                .is_some_and(|sc| crate::application::data_drain::lease_drained(sc, lease_unk));
            (context, known_exit)
        };
        let (context, known_exit) = candidate;
        let drain_t0 = total_started.map(|_| std::time::Instant::now());
        let host_drained = if known_exit {
            false
        } else {
            super::recovery::host_routes_drained(host, &context)
        };
        let drain_check_ms = drain_t0.map_or(0.0, |t0| t0.elapsed().as_secs_f64() * 1_000.0);
        let begin_t0 = total_started.map(|_| std::time::Instant::now());
        {
            let mut inner = self.lock_exclusive().map_err(map_journal)?;
            let world = inner.journal.world().map_err(map_journal)?;
            let resources_reclaimed = runtime_resources_reclaimed(&world, sandbox);
            let watches_dropped = watches_revoked_and_empty(&inner, sandbox);
            let lease_sc = inner
                .data_drains
                .get(&sandbox.0)
                .map(DataLease::strong_count);
            let lease_unk = inner
                .data_drains
                .get(&sandbox.0)
                .is_some_and(DataLease::is_unknown);
            let release_pinned = inner
                .journal
                .host_slot_release_pinned(sandbox)
                .map_err(map_journal)?;
            if !permits_slot_release_drain(
                resources_reclaimed,
                watches_dropped,
                lease_sc,
                lease_unk,
                host_drained,
                release_pinned,
            ) || !inner
                .journal
                .host_slot_inventory()
                .map_err(map_journal)?
                .into_iter()
                .any(|(c, p)| c == context && p != core::maintenance::slots::HostSlotPhase::Free)
            {
                return Ok(false);
            }
            // This validates the full current context, terminal resource facts
            // and durable pins and commits Releasing before touching the host.
            inner
                .journal
                .begin_host_slot_release(context, &mut self.crash_injector())
                .map_err(map_journal)?;
            *sqlite_commits = sqlite_commits.saturating_add(1);
        }
        let begin_tx_ms = begin_t0.map_or(0.0, |t0| t0.elapsed().as_secs_f64() * 1_000.0);
        self.finish_release_current_slot_with_timing(
            sandbox,
            host,
            context,
            total_started,
            drain_check_ms,
            begin_tx_ms,
            sqlite_commits,
        )
    }

    fn finish_release_current_slot_after_begin(
        &self,
        sandbox: core::SandboxId,
        host: &H,
        context: crate::HostSlotContext,
        sqlite_commits: &mut u64,
    ) -> Result<bool, ApplicationError> {
        let total_started = std::env::var_os("SANDPROOF_TIMING_LOG")
            .is_some_and(|v| v == "1")
            .then(std::time::Instant::now);
        self.finish_release_current_slot_with_timing(
            sandbox,
            host,
            context,
            total_started,
            0.0,
            0.0,
            sqlite_commits,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_release_current_slot_with_timing(
        &self,
        sandbox: core::SandboxId,
        host: &H,
        context: crate::HostSlotContext,
        total_started: Option<std::time::Instant>,
        drain_check_ms: f64,
        begin_tx_ms: f64,
        sqlite_commits: &mut u64,
    ) -> Result<bool, ApplicationError> {
        let unloaded = {
            let proj = self.readers.projection().map_err(map_journal)?;
            if proj
                .world
                .sandbox_record(sandbox)
                .is_some_and(|r| r.phase == core::Phase::Paused && !r.terminal)
            {
                let inner = self.lock_exclusive().map_err(map_journal)?;
                let record = inner
                    .journal
                    .lifecycle_capture_record(sandbox)
                    .map_err(map_journal)?
                    .ok_or(ApplicationError::OutcomeUnknown)?;
                let expected = inner
                    .journal
                    .committed_capture_expectation(&record.work)
                    .map_err(map_journal)?
                    .ok_or(ApplicationError::OutcomeUnknown)?;
                Some((record, expected))
            } else {
                None
            }
        };
        let host_t0 = total_started.map(|_| std::time::Instant::now());
        let backing = if let Some((record, expected)) = &unloaded {
            host.release_lifecycle_host_slot(
                &context,
                record
                    .full_capture()
                    .ok_or(ApplicationError::OutcomeUnknown)?,
                record.work.requirement(),
                expected,
            )?;
            None
        } else {
            host.release_host_slot_with_save_backing(&context)?
        };
        let host_release_ms = host_t0.map_or(0.0, |t0| t0.elapsed().as_secs_f64() * 1_000.0);
        let confirm_t0 = total_started.map(|_| std::time::Instant::now());
        {
            let rt = self.runtime.lock().map_err(|_| ApplicationError::Busy)?;
            if !local_routes_dropped(&rt, sandbox) {
                return Err(ApplicationError::OutcomeUnknown);
            }
        }
        self.writer
            .confirm_host_slot_release(sandbox, context, backing)
            .map_err(map_journal)?;
        *sqlite_commits = sqlite_commits.saturating_add(1);
        if let Some(t0) = total_started {
            let confirm_tx_ms =
                confirm_t0.map_or(0.0, |start| start.elapsed().as_secs_f64() * 1_000.0);
            eprintln!(
                "[sandproof-timing] stage=release_current_slot drain_check_ms={drain_check_ms:.3} begin_tx_ms={begin_tx_ms:.3} host_release_ms={host_release_ms:.3} confirm_tx_ms={confirm_tx_ms:.3} total_ms={:.3}",
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }
        Ok(true)
    }
}

#[allow(clippy::too_many_arguments, clippy::fn_params_excessive_bools)]
fn decide_claim_transition(
    command: &core::Command,
    phase: core::Phase,
    sandbox_terminal: bool,
    capture_commit: Option<core::capture::CaptureCommit>,
    allow_claim_next: bool,
    has_input_room: bool,
    progressed: bool,
    batch_len: u64,
    max_batch_steps: u64,
) -> crate::controller::ClaimTransition {
    let class =
        stuttering::classify_command_barrier(command, phase, sandbox_terminal, capture_commit);
    let is_freeze_vm = matches!(command, core::Command::FreezeVm { .. });
    match stuttering::decide_workflow_batch_transition(
        class,
        is_freeze_vm,
        allow_claim_next,
        has_input_room,
        progressed,
        batch_len,
        max_batch_steps,
    ) {
        stuttering::WorkflowBatchTransitionDecision::CoalesceNextStutter => {
            crate::controller::ClaimTransition::CoalesceNextStutter
        }
        stuttering::WorkflowBatchTransitionDecision::CommitNextBarrier => {
            crate::controller::ClaimTransition::CommitNextBarrier
        }
        stuttering::WorkflowBatchTransitionDecision::FlushCurrentBatch => {
            crate::controller::ClaimTransition::FlushCurrentBatch
        }
        stuttering::WorkflowBatchTransitionDecision::StopBlocked => {
            crate::controller::ClaimTransition::StopBlocked
        }
    }
}

fn capture_commit_for(
    world: &core::World,
    sandbox: core::SandboxId,
) -> Option<core::capture::CaptureCommit> {
    let record = world.sandbox_record(sandbox)?;
    let operation = record.current_operation?;
    let plan = world.operation_plan(core::OperationKey {
        sandbox,
        operation: operation.id,
    })?;
    plan.capture.map(core::capture::CaptureHandoff::commit)
}

fn simulate_complete_receipt<E: crate::HostEvidence>(
    world: &core::World,
    action: &WorkAction<core::EffectId>,
    receipt: &WorkReceipt<E>,
) -> Option<core::World> {
    let WorkOutcome::ObservedSuccess(evidence) = &receipt.outcome else {
        return None;
    };
    if !evidence.validates(action.command.command()) {
        return None;
    }
    let mut sim = world.clone();
    if core::capture::continuation::continuation_activation_pending(&sim, action.command.command())
        || !core::effect::command_result_present(&sim, action.command.command())
    {
        sim = core::handle_controller(&sim, core::ControllerInput::Worker(action.command.clone()))
            .ok()?
            .next;
    }
    // Simulation uses a placeholder digest (never persisted or used as a SQLite ID).
    sim = core::handle_controller(
        &sim,
        core::ControllerInput::Effect(core::EffectInput::Receipt(
            action.command.clone(),
            core::EffectOutcome::Succeeded(core::ResultDigest(0)),
        )),
    )
    .ok()?
    .next;
    Some(sim)
}

fn simulate_dispatch_and_complete<E: crate::HostEvidence>(
    world: &core::World,
    action: &WorkAction<core::EffectId>,
    receipt: &WorkReceipt<E>,
    outbox_id: i64,
) -> Option<core::World> {
    let WorkOutcome::ObservedSuccess(evidence) = &receipt.outcome else {
        return None;
    };
    if !evidence.validates(action.command.command()) {
        return None;
    }
    let digest = u64::try_from(outbox_id).ok()?;
    let mut sim = core::handle_controller(
        world,
        core::ControllerInput::Effect(core::EffectInput::Dispatch(action.command.clone())),
    )
    .ok()?
    .next;
    if core::capture::continuation::continuation_activation_pending(&sim, action.command.command())
        || !core::effect::command_result_present(&sim, action.command.command())
    {
        sim = core::handle_controller(&sim, core::ControllerInput::Worker(action.command.clone()))
            .ok()?
            .next;
    }
    sim = core::handle_controller(
        &sim,
        core::ControllerInput::Effect(core::EffectInput::Receipt(
            action.command.clone(),
            core::EffectOutcome::Succeeded(core::ResultDigest(digest)),
        )),
    )
    .ok()?
    .next;
    Some(sim)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DispatchedRecoveryAction {
    Reject,
    ResumePostCommitUnload,
    ResumeTerminalCleanup,
}

/// Pure crash-recovery decision guard for an uncertain (`Dispatched` or
/// `OutcomeUnknown`) action whose initial read-only observation returned `None`.
///
/// Permits resuming idempotent execution ONLY when:
/// - `effect_status` is `Some(EffectStatus::Dispatched | EffectStatus::OutcomeUnknown)`;
/// - **Post-commit Unload (`ResumePostCommitUnload`)**: non-terminal sandbox,
///   `capture_commit == Some(CaptureCommit::Registered)`, `has_committed_expectation`,
///   `capture_action_matched`, and either `StopVm` in `Phase::Pausing` OR
///   `CleanupVm` / `CleanupSlot` in `Phase::Paused`;
/// - **Terminal cleanup (`ResumeTerminalCleanup`)**: terminal sandbox in
///   `Phase::Revoking | Phase::Destroyed`, `terminal_cleanup_matched`, and
///   `CleanupVm` / `CleanupSlot`.
///
/// Strictly forbids `StopVm` before `CaptureCommit::Registered` as well as
/// `FreezeVm`, `SealSnapshot`, `CommitSnapshot`, and all startup/fence commands.
#[allow(clippy::too_many_arguments, clippy::fn_params_excessive_bools)]
pub(crate) fn reconcile_dispatched_post_commit_action(
    command: &core::Command,
    effect_status: Option<core::EffectStatus>,
    phase: core::Phase,
    sandbox_terminal: bool,
    capture_commit: Option<core::capture::CaptureCommit>,
    has_committed_expectation: bool,
    capture_action_matched: bool,
    terminal_cleanup_matched: bool,
) -> DispatchedRecoveryAction {
    if !matches!(
        effect_status,
        Some(core::EffectStatus::Dispatched | core::EffectStatus::OutcomeUnknown)
    ) {
        return DispatchedRecoveryAction::Reject;
    }
    if sandbox_terminal {
        if matches!(phase, core::Phase::Revoking | core::Phase::Destroyed)
            && terminal_cleanup_matched
            && matches!(
                command,
                core::Command::CleanupVm { .. } | core::Command::CleanupSlot { .. }
            )
        {
            return DispatchedRecoveryAction::ResumeTerminalCleanup;
        }
        return DispatchedRecoveryAction::Reject;
    }
    if !matches!(
        capture_commit,
        Some(core::capture::CaptureCommit::Registered)
    ) || !has_committed_expectation
        || !capture_action_matched
    {
        return DispatchedRecoveryAction::Reject;
    }
    match command {
        core::Command::StopVm { .. } if matches!(phase, core::Phase::Pausing) => {
            DispatchedRecoveryAction::ResumePostCommitUnload
        }
        core::Command::CleanupVm { .. } | core::Command::CleanupSlot { .. }
            if matches!(phase, core::Phase::Paused) =>
        {
            DispatchedRecoveryAction::ResumePostCommitUnload
        }
        _ => DispatchedRecoveryAction::Reject,
    }
}

/// Pure slot-release drain guard: requires reclaimed resources, revoked/empty local watches,
/// dropped local lease pins, unpinned release, and either a known clean lease exit or explicit
/// host-side route-drain confirmation.
#[allow(clippy::fn_params_excessive_bools)]
pub(crate) fn permits_slot_release_drain(
    resources_reclaimed: bool,
    all_watch_revoked_and_empty: bool,
    lease_strong_count: Option<usize>,
    lease_unknown: bool,
    host_routes_drained: bool,
    release_pinned: bool,
) -> bool {
    if !resources_reclaimed || !all_watch_revoked_and_empty || release_pinned {
        return false;
    }
    let routes_dropped = match lease_strong_count {
        Some(sc) => crate::application::data_drain::lease_routes_dropped(sc),
        None => true,
    };
    if !routes_dropped {
        return false;
    }
    let known_exit = match lease_strong_count {
        Some(sc) => crate::application::data_drain::lease_drained(sc, lease_unknown),
        None => false,
    };
    known_exit || host_routes_drained
}

pub(super) fn watches_revoked_and_empty(
    runtime: &CoordinatorRuntime,
    sandbox: core::SandboxId,
) -> bool {
    runtime
        .data_revocations
        .get(&sandbox.0)
        .is_none_or(|signals| {
            signals
                .iter()
                .all(|sender| *sender.borrow() && sender.receiver_count() == 0)
        })
}

pub(super) fn local_routes_dropped(runtime: &CoordinatorRuntime, sandbox: core::SandboxId) -> bool {
    watches_revoked_and_empty(runtime, sandbox)
        && runtime
            .data_drains
            .get(&sandbox.0)
            .is_none_or(DataLease::routes_dropped)
}

/// Pure workflow resource-reclamation guard for `runtime_resources_reclaimed`:
/// returns `true` iff either the sandbox is in the reclaimed terminal set,
/// or it is terminal and `validate_terminal_cleanup` passes,
/// or it is non-terminal `Phase::Paused` with a `durable_snapshot`, all VMs
/// reclaimed, and all slots closed and reclaimed.
pub(crate) fn permits_workflow_resource_reclaimed(
    in_reclaimed_set: bool,
    row: Option<&core::SandboxRecord>,
    terminal_cleanup_ok: Option<bool>,
    all_vms_reclaimed: bool,
    all_slots_closed_and_reclaimed: bool,
) -> bool {
    if in_reclaimed_set {
        return true;
    }
    let Some(row) = row else {
        return false;
    };
    if row.terminal {
        return matches!(terminal_cleanup_ok, Some(true));
    }
    matches!(row.phase, core::Phase::Paused)
        && row.durable_snapshot.is_some()
        && all_vms_reclaimed
        && all_slots_closed_and_reclaimed
}

/// Pure workflow cleanup-priority classifier: returns `true` for terminal
/// sandboxes or fast-committed `Paused` sandboxes (`current_vm == None`,
/// `durable_snapshot.is_some()`) that still need physical reclaim or host-slot release.
#[must_use]
#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
pub(crate) fn classify_pending_workflow_cleanup(
    terminal: bool,
    phase: core::Phase,
    has_current_vm: bool,
    has_durable_snapshot: bool,
    is_reclaimed: bool,
    is_pending_release: bool,
) -> bool {
    terminal
        || (matches!(phase, core::Phase::Paused)
            && !has_current_vm
            && has_durable_snapshot
            && (!is_reclaimed || is_pending_release))
}

pub(super) fn runtime_resources_reclaimed(world: &core::World, sandbox: core::SandboxId) -> bool {
    let in_reclaimed_set = super::recovery::reclaimed_sandboxes(world).contains(&sandbox);
    let row = world.sandbox_record(sandbox);
    let terminal_cleanup_ok = row.and_then(|record| {
        record.terminal.then(|| {
            core::maintenance::retirement::validate_terminal_cleanup(world, sandbox).is_ok()
        })
    });
    let resources = world.resource_index(sandbox);
    let all_vms_reclaimed = resources.vms.iter().all(|vm| {
        world
            .vm_record(*vm)
            .is_some_and(|v| v.status == core::VmStatus::Reclaimed)
    });
    let all_slots_closed_and_reclaimed = resources.slots.iter().all(|slot| {
        world
            .slot_record(*slot)
            .is_some_and(|s| s.reclaimed && !s.active)
    });
    permits_workflow_resource_reclaimed(
        in_reclaimed_set,
        row,
        terminal_cleanup_ok,
        all_vms_reclaimed,
        all_slots_closed_and_reclaimed,
    )
}

fn workflow_timing_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("SANDPROOF_TIMING_LOG").is_some_and(|v| v == "1"))
}

const fn command_timing_label(command: &core::Command) -> &'static str {
    match command {
        core::Command::InstallFence { .. } => "InstallFence",
        core::Command::PrepareVm { .. } => "PrepareVm",
        core::Command::ConfigureNetwork { .. } => "ConfigureNetwork",
        core::Command::ActivateVm { .. } => "ActivateVm",
        core::Command::FreezeVm { .. } => "FreezeVm",
        core::Command::ApplyFilePolicy { .. } => "ApplyFilePolicy",
        core::Command::SealSnapshot { .. } => "SealSnapshot",
        core::Command::CommitSnapshot { .. } => "CommitSnapshot",
        core::Command::StopVm { .. } => "StopVm",
        core::Command::AbortPrepare { .. } => "AbortPrepare",
        core::Command::CleanupVm { .. } => "CleanupVm",
        core::Command::CleanupSlot { .. } => "CleanupSlot",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_pending_workflow_cleanup_exhaustive() {
        let phases = [
            core::Phase::Starting,
            core::Phase::Running,
            core::Phase::Pausing,
            core::Phase::Paused,
            core::Phase::Revoking,
            core::Phase::Destroyed,
        ];
        for terminal in [false, true] {
            for phase in phases {
                for has_current_vm in [false, true] {
                    for has_durable_snapshot in [false, true] {
                        for is_reclaimed in [false, true] {
                            for is_pending_release in [false, true] {
                                let expected = terminal
                                    || (phase == core::Phase::Paused
                                        && !has_current_vm
                                        && has_durable_snapshot
                                        && (!is_reclaimed || is_pending_release));
                                assert_eq!(
                                    classify_pending_workflow_cleanup(
                                        terminal,
                                        phase,
                                        has_current_vm,
                                        has_durable_snapshot,
                                        is_reclaimed,
                                        is_pending_release,
                                    ),
                                    expected
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
