//! Original authoritative pending inputs and detached current Create queries.
//! Recorded never removes work or stands in for a current physical observation.
use crate::application::authority_error;
use crate::application::diagnostics::{
    self, Failure as DiagnosticFailure, Stage as DiagnosticStage,
};
use crate::lifecycle_policy::{
    AuthoritySaveOutcome, CreateObservationFinalizeDecision, CreateObservationReadinessDecision,
    CreateReadinessKind, LifecyclePhaseKind, ReconcileOperationKind, ReconcileTarget,
    RenewalCheckpointRouteDecision, TerminalConfirmDecision, TerminalObserveDecision,
    UnloadObserveDecision, WaitRunningDecision, WaitTerminalDecision,
    decide_create_observation_finalize, decide_create_observation_readiness,
    decide_reconcile_target, decide_reconcile_terminal_confirm,
    decide_reconcile_terminal_observation, decide_reconcile_unload_observation,
    decide_renewal_checkpoint_route, decide_wait_running_step, decide_wait_terminal_absent,
    decide_wait_terminal_present,
};
use crate::public_snapshot::{checkpoint_fenced, restored_fenced};
use crate::{
    AuthorityPort, CenterApplication, HostPort, NodeObservationPolicy, RenewalCheckpointView,
    TemplateProvider,
};
use sandproof_api::PortError;
use sandproof_center_core::{CenterState, DecisionError, Sandbox, SessionPhase};
use sandproof_center_store::authority::AuthorityError;
use sandproof_protocol::{
    TenantId,
    checkpoint::{TargetId, restore::RestoreRouteIdentity},
    lifecycle::{
        AcceptedLifecycleIntent, CreateObservation, CurrentCreateReadiness,
        LifecycleAccessIdentity, LifecycleOperation, SessionId,
    },
};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
use std::time::Instant;

#[derive(Debug)]
pub(crate) enum CurrentObservationError {
    Shared(PortError),
    Host(PortError),
    Superseded,
    Pending,
    Deadline,
}
impl From<PortError> for CurrentObservationError {
    fn from(error: PortError) -> Self {
        Self::Shared(error)
    }
}
impl CurrentObservationError {
    pub(crate) fn into_port(self) -> PortError {
        match self {
            Self::Shared(error) | Self::Host(error) => error,
            Self::Superseded => {
                diagnostics::emit(
                    DiagnosticStage::CreateObservationSuperseded,
                    DiagnosticFailure::Port(PortError::Busy),
                );
                PortError::Busy
            }
            Self::Pending => PortError::Busy,
            Self::Deadline => PortError::OutcomeUnknown,
        }
    }
}

pub(crate) const fn create_readiness_kind(
    readiness: &CurrentCreateReadiness,
) -> CreateReadinessKind {
    match readiness {
        CurrentCreateReadiness::Observed { .. } => CreateReadinessKind::Observed,
        CurrentCreateReadiness::Refused { .. } => CreateReadinessKind::Refused,
        CurrentCreateReadiness::Pending => CreateReadinessKind::Pending,
        CurrentCreateReadiness::NotCurrent => CreateReadinessKind::NotCurrent,
        CurrentCreateReadiness::NotRunning => CreateReadinessKind::NotRunning,
        CurrentCreateReadiness::Expired => CreateReadinessKind::Expired,
    }
}

fn renewal_checkpoint_route(
    view: &RenewalCheckpointView,
    current: &AcceptedLifecycleIntent,
) -> Result<Option<RestoreRouteIdentity>, CurrentObservationError> {
    let LifecycleOperation::Renew { incarnation, .. } = current.request.operation else {
        return match decide_renewal_checkpoint_route(false, 0, false) {
            RenewalCheckpointRouteDecision::UseOrdinaryListener => Ok(None),
            RenewalCheckpointRouteDecision::UseSelectedRoute
            | RenewalCheckpointRouteDecision::Pending => Err(CurrentObservationError::Pending),
        };
    };
    let binding = &current.request.binding;
    let identity = LifecycleAccessIdentity {
        protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
        center: current.center.clone(),
        node: binding.node.clone(),
        session: binding.session.clone(),
        operation: binding.key.clone(),
        accepted_version: current.accepted_version,
        incarnation,
    };
    let mut candidates = view.routes.iter().filter(|route| {
        matches!(route.execution.target, TargetId::Original { .. })
            && route.matches_parent(&identity)
            && !restored_fenced(&view.fences, route)
    });
    let route = candidates.next().cloned();
    let matching_unfenced_routes = match (&route, candidates.next().is_some()) {
        (None, _) => 0,
        (Some(_), false) => 1,
        (Some(_), true) => 2,
    };
    let checkpoint_is_fenced = if matching_unfenced_routes == 0 {
        checkpoint_fenced(&view.fences, &identity, None)
    } else {
        false
    };
    match decide_renewal_checkpoint_route(true, matching_unfenced_routes, checkpoint_is_fenced) {
        RenewalCheckpointRouteDecision::UseOrdinaryListener => Ok(None),
        RenewalCheckpointRouteDecision::UseSelectedRoute => Ok(route),
        RenewalCheckpointRouteDecision::Pending => Err(CurrentObservationError::Pending),
    }
}

impl<A: AuthorityPort, H: HostPort, T: TemplateProvider> CenterApplication<A, H, T> {
    /// The protected existing node clock/freshness policy is reused; setting it
    /// does not provision a profile or install a public route.
    /// # Errors
    /// Zero/unbounded/mismatched time policy remains refused.
    pub fn with_lifecycle_observation_policy(
        mut self,
        policy: NodeObservationPolicy,
    ) -> Result<Self, PortError> {
        policy.validate(self.config.poll_interval)?;
        self.lifecycle_observation_policy = Some(policy);
        Ok(self)
    }

    pub(crate) fn current_create_observation_attempt(
        &self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<CreateObservation, CurrentObservationError> {
        let deadline = self
            .reply_deadline()
            .map_err(CurrentObservationError::Shared)?;
        self.current_create_observation_before(intent, deadline)
    }

    pub(crate) fn current_create_observation_before(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
    ) -> Result<CreateObservation, CurrentObservationError> {
        self.current_create_observation_before_with_wait(intent, deadline, true)
    }

    pub(crate) fn current_create_observation_before_with_wait(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<CreateObservation, CurrentObservationError> {
        let policy = self
            .lifecycle_observation_policy
            .ok_or(CurrentObservationError::Shared(PortError::Busy))?;
        // A Renew changes the current key/version, not the execution's Create
        // source. Query that original source and retain the real current value
        // in the response; never relabel Renew as another Create.
        let (state, checkpoint) =
            if matches!(intent.request.operation, LifecycleOperation::Renew { .. }) {
                self.renewal_observation_snapshot()?
            } else {
                (self.snapshot()?, None)
            };
        let original = original_create(&state, intent)?;
        let checkpoint_route = checkpoint
            .as_ref()
            .map(|view| renewal_checkpoint_route(view, intent))
            .transpose()?
            .flatten();
        let before = self.now().map_err(CurrentObservationError::Shared)?;
        let budget = time_left(deadline).map_err(|_| CurrentObservationError::Deadline)?;
        let wait_ms = if wait_on_host {
            policy.safe_long_poll_wait_ms(budget)
        } else {
            0
        };
        let view = match &checkpoint_route {
            Some(selected) => self
                .hosts
                .observe_checkpoint_create(original, selected, budget),
            None => self
                .hosts
                .observe_lifecycle_create_with_wait(original, budget, wait_ms),
        }
        .map_err(CurrentObservationError::Host)?;
        let after = self.now().map_err(CurrentObservationError::Shared)?;
        let deadline_ok = time_left(deadline).is_ok();
        let readiness_kind = create_readiness_kind(&view.readiness);
        match decide_create_observation_readiness(
            before,
            after,
            deadline_ok,
            view.matches_request(original),
            view.current_request == *intent,
            readiness_kind,
        ) {
            CreateObservationReadinessDecision::FailClockRegression => {
                return Err(CurrentObservationError::Shared(PortError::OutcomeUnknown));
            }
            CreateObservationReadinessDecision::TimedOut => {
                return Err(CurrentObservationError::Deadline);
            }
            CreateObservationReadinessDecision::Superseded => {
                return Err(CurrentObservationError::Superseded);
            }
            CreateObservationReadinessDecision::AcceptRefused => return Ok(view),
            CreateObservationReadinessDecision::Pending => {
                diagnostics::emit(
                    DiagnosticStage::CreateObservationPending,
                    DiagnosticFailure::Port(PortError::Busy),
                );
                return Err(CurrentObservationError::Pending);
            }
            CreateObservationReadinessDecision::HostBusy => {
                let rejection = match &view.readiness {
                    CurrentCreateReadiness::NotCurrent => {
                        DiagnosticStage::CreateObservationNotCurrent
                    }
                    CurrentCreateReadiness::NotRunning => {
                        DiagnosticStage::CreateObservationNotRunning
                    }
                    CurrentCreateReadiness::Expired => DiagnosticStage::CreateObservationExpired,
                    _ => DiagnosticStage::CreateObservationPending,
                };
                diagnostics::emit(rejection, DiagnosticFailure::Port(PortError::Busy));
                return Err(CurrentObservationError::Host(PortError::Busy));
            }
            CreateObservationReadinessDecision::ProceedToFinalize => {}
        }
        self.finalize_create_observation(
            intent,
            deadline,
            policy,
            before,
            after,
            checkpoint.is_some(),
            checkpoint_route.as_ref(),
            view,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn finalize_create_observation(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        policy: NodeObservationPolicy,
        before: u64,
        after: u64,
        checkpoint_required: bool,
        checkpoint_route: Option<&RestoreRouteIdentity>,
        view: CreateObservation,
    ) -> Result<CreateObservation, CurrentObservationError> {
        let CurrentCreateReadiness::Observed { facts } = &view.readiness else {
            return Err(CurrentObservationError::Host(PortError::Busy));
        };
        // A checkpoint-enabled original can gain a fence or a selected
        // route during the detached probe. Check its actual current identity even
        // when the probe started on the ordinary listener.
        let (checkpoint_snapshot_present, checkpoint_route_matches, checkpoint_deadline_ok) =
            if checkpoint_required {
                let (state, current) = self.renewal_observation_snapshot()?;
                original_create(&state, intent)?;
                let snapshot_present = current.is_some();
                let route_matches = match current.as_ref() {
                    Some(view) => {
                        renewal_checkpoint_route(view, intent)?.as_ref() == checkpoint_route
                    }
                    None => false,
                };
                let deadline_ok = time_left(deadline).is_ok();
                (snapshot_present, route_matches, deadline_ok)
            } else {
                (false, false, false)
            };
        let policy_healthy = policy
            .healthy_until(before, after, facts.observed_at_ms)
            .is_some();
        match decide_create_observation_finalize(
            checkpoint_required,
            checkpoint_snapshot_present,
            checkpoint_route_matches,
            checkpoint_deadline_ok,
            policy_healthy,
            after,
            facts.end_at_ms,
        ) {
            CreateObservationFinalizeDecision::AcceptObserved => Ok(view),
            CreateObservationFinalizeDecision::Superseded => {
                Err(CurrentObservationError::Superseded)
            }
            CreateObservationFinalizeDecision::TimedOut => Err(CurrentObservationError::Deadline),
            CreateObservationFinalizeDecision::HostBusy => {
                diagnostics::emit(
                    DiagnosticStage::CreateObservationTimeRejected,
                    DiagnosticFailure::Port(PortError::Busy),
                );
                Err(CurrentObservationError::Host(PortError::Busy))
            }
        }
    }

    fn renewal_observation_snapshot(
        &self,
    ) -> Result<(CenterState, Option<RenewalCheckpointView>), CurrentObservationError> {
        self.authority
            .lock()
            .map_err(|_| CurrentObservationError::Shared(PortError::Busy))?
            .renewal_observation_snapshot()
            .map_err(|error| CurrentObservationError::Shared(authority_error(error)))
    }

    /// One original reply budget, current intent and current observation.
    /// SDK retries without a key are distinct requests; this internal wait
    /// never reallocates or resets an accepted request's clock.
    pub(crate) fn wait_current_session(
        &self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<sandproof_controller_service::application::Session, PortError> {
        let deadline = self.reply_deadline()?;
        self.wait_current_session_before(intent, deadline)
    }

    pub(crate) fn wait_current_session_before(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
    ) -> Result<sandproof_controller_service::application::Session, PortError> {
        let _fg_guard = self.begin_foreground_reconcile(&intent.request.binding.session);
        loop {
            time_left(deadline)?;
            self.reconcile_lifecycle_intent_with_wait(intent, deadline, true)?;
            let state = self.snapshot()?;
            let record = state
                .lifecycle_session(
                    &intent.request.binding.key.owner,
                    &intent.request.binding.session,
                )
                .ok_or(PortError::OutcomeUnknown)?;
            if let Some(destroy) = refused_create_destroy(record, intent)? {
                self.wait_current_terminal_before(&destroy, deadline)?;
                return Err(PortError::QuotaExceeded);
            }
            let current = record
                .operations()
                .last()
                .ok_or(PortError::OutcomeUnknown)?
                .intent();
            let intent_matches = current == intent;
            let is_terminating = record.terminating();
            let phase = lifecycle_phase_kind(record.phase());
            let (has_running_facts, now_ms, end_at_ms, post_deadline_ok) =
                if intent_matches && !is_terminating && record.phase() == SessionPhase::Running {
                    let facts = record.current_running();
                    let now_ms = self.now()?;
                    let end_at_ms = facts.map_or(0, |f| f.end_at_ms);
                    let post_deadline_ok = time_left(deadline).is_ok();
                    (facts.is_some(), now_ms, end_at_ms, post_deadline_ok)
                } else {
                    (false, 0, 0, true)
                };
            match decide_wait_running_step(
                intent_matches,
                is_terminating,
                record.phase() == SessionPhase::Running,
                phase,
                has_running_facts,
                now_ms,
                end_at_ms,
                post_deadline_ok,
            ) {
                WaitRunningDecision::RunningReady => {
                    if let Some(session) = self
                        .session_attempt(
                            intent.request.binding.key.owner.as_str(),
                            intent.request.binding.session.as_protocol_id().as_str(),
                        )
                        .inspect_err(|error| {
                            diagnostics::emit(
                                DiagnosticStage::SessionProjection,
                                DiagnosticFailure::Port(*error),
                            );
                        })?
                    {
                        time_left(deadline)?;
                        return Ok(session);
                    }
                }
                WaitRunningDecision::RetryPoll => {}
                WaitRunningDecision::TimedOut | WaitRunningDecision::FailClosedUnknown => {
                    return Err(PortError::OutcomeUnknown);
                }
            }
            self.poll_pause(deadline);
        }
    }

    /// Private workflows share the original current observation/commit path,
    /// without using the public visibility projection to obtain their result.
    pub(crate) fn wait_current_running(
        &self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<(), PortError> {
        let deadline = self.reply_deadline()?;
        let _fg_guard = self.begin_foreground_reconcile(&intent.request.binding.session);
        loop {
            time_left(deadline)?;
            let observed = self.reconcile_lifecycle_intent_with_wait(intent, deadline, true)?;
            let state = self.snapshot().inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::SendSnapshot,
                    DiagnosticFailure::Port(*error),
                );
            })?;
            let record = state
                .lifecycle_session(
                    &intent.request.binding.key.owner,
                    &intent.request.binding.session,
                )
                .ok_or(PortError::OutcomeUnknown)?;
            if let Some(destroy) = refused_create_destroy(record, intent)? {
                self.wait_current_terminal_before(&destroy, deadline)?;
                return Err(PortError::QuotaExceeded);
            }
            let current = record
                .operations()
                .last()
                .ok_or(PortError::OutcomeUnknown)?;
            let intent_matches = current.intent() == intent;
            let is_terminating = record.terminating();
            let phase = lifecycle_phase_kind(record.phase());
            let (has_running_facts, now_ms, end_at_ms, post_deadline_ok) = if intent_matches
                && !is_terminating
                && observed
                && record.phase() == SessionPhase::Running
            {
                match current.running() {
                    Some(facts) => {
                        let now_ms = self.now()?;
                        let post_deadline_ok = time_left(deadline).is_ok();
                        (true, now_ms, facts.end_at_ms, post_deadline_ok)
                    }
                    None => (false, 0, 0, false),
                }
            } else {
                (false, 0, 0, false)
            };
            match decide_wait_running_step(
                intent_matches,
                is_terminating,
                observed,
                phase,
                has_running_facts,
                now_ms,
                end_at_ms,
                post_deadline_ok,
            ) {
                WaitRunningDecision::RunningReady => return Ok(()),
                WaitRunningDecision::RetryPoll => self.poll_pause(deadline),
                WaitRunningDecision::TimedOut | WaitRunningDecision::FailClosedUnknown => {
                    return Err(PortError::OutcomeUnknown);
                }
            }
        }
    }

    pub(crate) fn wait_current_terminal(
        &self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<(), PortError> {
        let deadline = self.reply_deadline()?;
        self.wait_current_terminal_before(intent, deadline)
    }

    fn wait_current_terminal_before(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
    ) -> Result<(), PortError> {
        loop {
            time_left(deadline)?;
            self.reconcile_lifecycle_intent_with_wait(intent, deadline, true)?;
            let state = self.snapshot().inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::RetiredSnapshot,
                    DiagnosticFailure::Port(*error),
                );
            })?;
            let Some(record) = state.lifecycle_session(
                &intent.request.binding.key.owner,
                &intent.request.binding.session,
            ) else {
                // Only THIS already-accepted in-flight call may use the exact
                // recent retirement stamp. Generic queries do not use this as
                // an indefinitely retained result service.
                let retired = state
                    .lane(&intent.request.binding.node, intent.retention.slot)
                    .and_then(sandproof_center_core::RetentionLane::last_retired);
                let (present, cleaned, matches) = match retired {
                    Some(result) => (
                        true,
                        result.status == sandproof_protocol::lifecycle::TerminalStatus::Cleaned,
                        result.matches_request(intent),
                    ),
                    None => (false, false, false),
                };
                let deadline_ok = time_left(deadline).is_ok();
                return match decide_wait_terminal_absent(present, cleaned, matches, deadline_ok) {
                    WaitTerminalDecision::CleanedReady => Ok(()),
                    WaitTerminalDecision::RetryPoll
                    | WaitTerminalDecision::TimedOut
                    | WaitTerminalDecision::FailClosedUnknown => Err(PortError::OutcomeUnknown),
                };
            };
            let current = record.operations().last();
            let has_current_op = current.is_some();
            let intent_matches = current.is_some_and(|op| op.intent() == intent);
            let (has_terminal, terminal_cleaned, terminal_matches) =
                match current.and_then(|op| op.terminal()) {
                    Some(result) => (
                        true,
                        result.status == sandproof_protocol::lifecycle::TerminalStatus::Cleaned,
                        result.matches_request(intent),
                    ),
                    None => (false, false, false),
                };
            let deadline_ok = time_left(deadline).is_ok();
            match decide_wait_terminal_present(
                has_current_op,
                intent_matches,
                has_terminal,
                terminal_cleaned,
                terminal_matches,
                deadline_ok,
            ) {
                WaitTerminalDecision::CleanedReady => return Ok(()),
                WaitTerminalDecision::RetryPoll => self.poll_pause(deadline),
                WaitTerminalDecision::TimedOut | WaitTerminalDecision::FailClosedUnknown => {
                    return Err(PortError::OutcomeUnknown);
                }
            }
        }
    }

    pub(crate) fn current_lifecycle_intent(
        &self,
        owner: &TenantId,
        session: &SessionId,
    ) -> Result<(AcceptedLifecycleIntent, SessionPhase), PortError> {
        let state = self.snapshot().inspect_err(|error| {
            diagnostics::emit(
                DiagnosticStage::SendSnapshot,
                DiagnosticFailure::Port(*error),
            );
        })?;
        let record = state
            .lifecycle_session(owner, session)
            .ok_or(PortError::NotFound)?;
        let current = record
            .operations()
            .last()
            .ok_or(PortError::OutcomeUnknown)?
            .intent()
            .clone();
        Ok((current, record.phase()))
    }

    /// Exactly one finite current-input snapshot; no queue or new operation.
    /// Node Running may already be committed even when its result was never
    /// published at the center. Re-observe it; never ask for another Create.
    /// # Errors
    /// Shared authority/unknown CAS stops; one host's Busy keeps its original
    /// responsibility and allows the other bounded entries a turn.
    pub(crate) fn reconcile_lifecycle_once(&self) -> Result<usize, PortError> {
        let timing_started = std::env::var_os("SANDPROOF_TIMING_LOG")
            .is_some_and(|v| v == "1")
            .then(Instant::now);
        let pending = if let Some(mut shared) = self.shared_business_authority()? {
            shared.lifecycle_dispatch_batch().map_err(authority_error)?
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .lifecycle_dispatch_batch()
                .map_err(authority_error)?
        };
        let pending_count = pending.len();
        let background_pending: Vec<AcceptedLifecycleIntent> = pending
            .into_iter()
            .filter(|intent| !self.is_foreground_reconciling(&intent.request.binding.session))
            .collect();
        let pre_skipped = pending_count.saturating_sub(background_pending.len());
        let next = AtomicUsize::new(0);
        let skipped_foreground = AtomicUsize::new(pre_skipped);
        let outcome = if background_pending.is_empty() {
            Ok(0)
        } else {
            std::thread::scope(|scope| {
                let mut workers = Vec::new();
                let mut result = Ok(0usize);
                // No decision lock is held while obtaining a slot or performing
                // I/O. At most `lifecycle_dispatch_limit` actual calls exist across
                // concurrent scans; the lease lives in the worker until its real exit.
                for _ in 0..background_pending.len().min(self.lifecycle_dispatch_limit) {
                    let Ok(lease) = Arc::clone(&self.lifecycle_dispatch_slots).try_acquire_owned()
                    else {
                        break;
                    };
                    let pending = &background_pending;
                    let next = &next;
                    let skipped_foreground = &skipped_foreground;
                    let work = std::thread::Builder::new().spawn_scoped(scope, move || {
                        let _lease = lease;
                        let mut completed = 0;
                        while let Some(intent) = pending.get(next.fetch_add(1, Ordering::Relaxed)) {
                            if self.is_foreground_reconciling(&intent.request.binding.session) {
                                skipped_foreground.fetch_add(1, Ordering::Relaxed);
                                continue;
                            }
                            // Use bounded Host event long-poll (capped by `safe_long_poll_wait_ms`)
                            // when active pending items fit inside the dispatch worker budget,
                            // eliminating 15 ms `wait_ms=0` spin polling without starving queued items.
                            let wait_on_host = pending.len() <= self.lifecycle_dispatch_limit
                                && self.lifecycle_observation_policy.is_some();
                            completed += usize::from(self.reconcile_lifecycle_intent_with_wait(
                                intent,
                                self.reply_deadline()?,
                                wait_on_host,
                            )?);
                        }
                        Ok::<usize, PortError>(completed)
                    });
                    if let Ok(worker) = work {
                        workers.push(worker);
                    } else {
                        result = Err(PortError::OutcomeUnknown);
                        break;
                    }
                }
                // Always join all started work, including after another worker's
                // error. Unknown commits do not abandon in-flight responsibility.
                for worker in workers {
                    let completion = worker.join().unwrap_or(Err(PortError::OutcomeUnknown));
                    result = match (result, completion) {
                        (Ok(total), Ok(completed)) => Ok(total + completed),
                        (Err(error), _) | (_, Err(error)) => Err(error),
                    };
                }
                result
            })
        };
        if let Some(t0) = timing_started
            && pending_count > 0
        {
            eprintln!(
                "[sandproof-timing] stage=center_reconcile_once pending_count={pending_count} skipped_fg={} completed={:?} elapsed_ms={:.3}",
                skipped_foreground.load(Ordering::Relaxed),
                outcome.as_ref().ok().copied(),
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }
        outcome
    }

    pub(crate) fn should_defer_projection_until_recorded(
        &self,
        phase: SessionPhase,
        intent: &AcceptedLifecycleIntent,
    ) -> bool {
        self.observer_active()
            && matches!(phase, SessionPhase::Creating | SessionPhase::Resuming)
            && !self.is_lifecycle_intent_recorded(intent)
    }

    fn ensure_lifecycle_intent_recorded(
        &self,
        intent: &AcceptedLifecycleIntent,
        budget: std::time::Duration,
    ) -> (bool, bool, bool) {
        if self.is_lifecycle_intent_recorded(intent) {
            return (true, true, true);
        }
        if let Ok(received) = self.hosts.record_lifecycle(intent, budget) {
            let matches = received.matches(intent);
            if matches && received.current {
                self.mark_lifecycle_intent_recorded(intent);
            } else {
                self.evict_recorded_lifecycle_intent(intent);
            }
            (true, matches, received.current)
        } else {
            self.evict_recorded_lifecycle_intent(intent);
            (false, false, false)
        }
    }

    fn reconcile_create_or_renew(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<bool, PortError> {
        match self.current_create_observation_before_with_wait(intent, deadline, wait_on_host) {
            Ok(observation) => {
                let applied = self.apply_create_observation(intent, &observation, deadline);
                if !matches!(applied, Ok(false)) {
                    self.evict_recorded_lifecycle_intent(intent);
                }
                applied
            }
            Err(CurrentObservationError::Pending) => Ok(false),
            Err(CurrentObservationError::Shared(error)) => {
                self.evict_recorded_lifecycle_intent(intent);
                Err(error)
            }
            Err(
                CurrentObservationError::Host(_)
                | CurrentObservationError::Superseded
                | CurrentObservationError::Deadline,
            ) => {
                self.evict_recorded_lifecycle_intent(intent);
                Ok(false)
            }
        }
    }

    pub(crate) fn reconcile_lifecycle_intent_with_wait(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<bool, PortError> {
        let total_started = std::env::var_os("SANDPROOF_TIMING_LOG")
            .is_some_and(|v| v == "1")
            .then(Instant::now);
        // Recheck immediately before detached dispatch. A fresh snapshot is
        // mandatory even when another worker has just fenced the authority.
        let (current, _) = match self.current_lifecycle_intent(
            &intent.request.binding.key.owner,
            &intent.request.binding.session,
        ) {
            Ok(current) => current,
            Err(PortError::NotFound) => {
                self.evict_recorded_lifecycle_intent(intent);
                return Ok(false);
            }
            Err(error) => return Err(error),
        };
        if current != *intent {
            self.evict_recorded_lifecycle_intent(intent);
            return Ok(false);
        }
        if let Some(completed) = self.reconcile_frozen_lifecycle(intent, deadline)? {
            return Ok(completed);
        }
        let budget = time_left(deadline)?;
        let record_t0 = total_started.map(|_| Instant::now());
        let (record_ok, record_matches, record_current) =
            self.ensure_lifecycle_intent_recorded(intent, budget);
        let record_ms = record_t0.map_or(0.0, |t0| t0.elapsed().as_secs_f64() * 1_000.0);
        let op_kind = reconcile_op_kind(&intent.request.operation);
        let is_resumed_exec = if record_ok
            && record_matches
            && record_current
            && !matches!(
                op_kind,
                ReconcileOperationKind::Unload | ReconcileOperationKind::Destroy
            ) {
            match self.is_resumed_execution(intent) {
                Ok(is_resumed) => is_resumed,
                Err(PortError::Busy | PortError::NotFound) => {
                    self.evict_recorded_lifecycle_intent(intent);
                    return Ok(false);
                }
                Err(error) => {
                    self.evict_recorded_lifecycle_intent(intent);
                    return Err(error);
                }
            }
        } else {
            false
        };
        let observe_t0 = total_started.map(|_| Instant::now());
        let result = match decide_reconcile_target(
            record_ok,
            record_matches,
            record_current,
            op_kind,
            is_resumed_exec,
        ) {
            ReconcileTarget::SkipNotCurrent => {
                self.evict_recorded_lifecycle_intent(intent);
                Ok(false)
            }
            ReconcileTarget::Unload => self.reconcile_unload(intent, deadline, wait_on_host),
            ReconcileTarget::Terminal => self.reconcile_terminal(intent, deadline, wait_on_host),
            ReconcileTarget::Resume => self.reconcile_resume(intent, deadline, wait_on_host),
            ReconcileTarget::CreateOrRenew => {
                self.reconcile_create_or_renew(intent, deadline, wait_on_host)
            }
        };
        if !matches!(result, Ok(false)) {
            self.evict_recorded_lifecycle_intent(intent);
        }
        if let Some(t0) = total_started {
            let observe_ms =
                observe_t0.map_or(0.0, |start| start.elapsed().as_secs_f64() * 1_000.0);
            eprintln!(
                "[sandproof-timing] stage=center_reconcile_intent op={op_kind:?} record_ms={record_ms:.3} observe_ms={observe_ms:.3} completed={:?} total_ms={:.3}",
                result.as_ref().ok().copied(),
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }
        result
    }

    fn apply_create_observation(
        &self,
        intent: &AcceptedLifecycleIntent,
        observation: &CreateObservation,
        deadline: Instant,
    ) -> Result<bool, PortError> {
        if matches!(
            observation.readiness,
            CurrentCreateReadiness::Refused { .. }
        ) {
            return match self
                .authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .accept_lifecycle_create_refusal(observation)
            {
                Ok(_) => {
                    self.notify_session_state_changed(&intent.request.binding.session);
                    self.wake_lifecycle();
                    Ok(true)
                }
                Err(AuthorityError::Decision(
                    DecisionError::Stale | DecisionError::Conflict | DecisionError::NotFound,
                )) => Ok(false),
                Err(error) => Err(authority_error(error)),
            };
        }
        let saved = if let Some(mut shared) = self.shared_business_authority()? {
            shared.accept_lifecycle_create_observation(observation)
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .accept_lifecycle_create_observation(observation)
        };
        // The temporary decision guard above is dropped before the Host ACK.
        // A saved applied result remains queryable if its confirmation is lost.
        match saved {
            Ok(()) => {
                self.notify_session_state_changed(&intent.request.binding.session);
                self.wake_lifecycle();
                match self.confirm_pending_sdk_renewal_before(
                    &intent.request.binding.key.owner,
                    &intent.request.binding.session,
                    deadline,
                ) {
                    Err(CurrentObservationError::Shared(error)) => Err(error),
                    Ok(_)
                    | Err(
                        CurrentObservationError::Host(_)
                        | CurrentObservationError::Pending
                        | CurrentObservationError::Superseded
                        | CurrentObservationError::Deadline,
                    ) => Ok(true),
                }
            }
            Err(AuthorityError::Decision(
                DecisionError::Stale
                | DecisionError::Conflict
                | DecisionError::Unavailable
                | DecisionError::NotFound,
            )) => Ok(false),
            Err(error) => {
                diagnostics::emit(
                    DiagnosticStage::ApplyResponse,
                    DiagnosticFailure::Authority(error),
                );
                Err(authority_error(error))
            }
        }
    }

    pub(crate) fn confirm_prior_sdk_renewal_before(
        &self,
        owner: &TenantId,
        session: &SessionId,
        deadline: Instant,
    ) -> Result<(), PortError> {
        // Public SDK calls must not confirm hidden builder/validation work
        // before their original owner and visibility admission checks.
        let public = self
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?
            .public_snapshot()
            .map_err(authority_error)?;
        if public.hidden_sandboxes.contains(session.as_protocol_id())
            || public.state.lifecycle_session(owner, session).is_none()
        {
            return Err(PortError::NotFound);
        }
        self.confirm_pending_sdk_renewal_before(owner, session, deadline)
            .map_err(CurrentObservationError::into_port)?;
        Ok(())
    }

    pub(crate) fn confirm_pending_sdk_renewal_before(
        &self,
        owner: &TenantId,
        session: &SessionId,
        deadline: Instant,
    ) -> Result<bool, CurrentObservationError> {
        time_left(deadline).map_err(|_| CurrentObservationError::Deadline)?;
        let state = self.snapshot().map_err(CurrentObservationError::Shared)?;
        let record = state
            .lifecycle_session(owner, session)
            .ok_or(CurrentObservationError::Host(PortError::NotFound))?;
        let Some(intent) = record.unconfirmed_sdk_renewal() else {
            return Ok(false);
        };
        // This exact result was committed by the original observation CAS.
        // The independent Host port must check its own full applied SQL row.
        let result = state
            .lifecycle_renewal_confirmation(intent)
            .map_err(|error| {
                if error == DecisionError::Unavailable {
                    CurrentObservationError::Host(PortError::Busy)
                } else {
                    CurrentObservationError::Shared(authority_error(error.into()))
                }
            })?;
        let budget = time_left(deadline).map_err(|_| CurrentObservationError::Deadline)?;
        let ack = self
            .hosts
            .confirm_lifecycle_renewal(&result, budget)
            .map_err(CurrentObservationError::Host)?;
        if !ack.matches(&result) {
            return Err(CurrentObservationError::Host(PortError::OutcomeUnknown));
        }
        let saved = self
            .authority
            .lock()
            .map_err(|_| CurrentObservationError::Shared(PortError::OutcomeUnknown))?
            .confirm_lifecycle_renewal(&ack);
        match saved {
            Ok(()) => {
                self.notify_session_state_changed(session);
            }
            Err(AuthorityError::Decision(
                DecisionError::Stale | DecisionError::Conflict | DecisionError::NotFound,
            )) => return Err(CurrentObservationError::Superseded),
            Err(error) => return Err(CurrentObservationError::Shared(authority_error(error))),
        }
        time_left(deadline).map_err(|_| CurrentObservationError::Deadline)?;
        Ok(true)
    }

    fn reconcile_unload(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<bool, PortError> {
        let budget = time_left(deadline)?;
        let wait_ms = if wait_on_host {
            self.lifecycle_observation_policy
                .map_or(0, |policy| policy.safe_long_poll_wait_ms(budget))
        } else {
            0
        };
        let observation = self
            .hosts
            .observe_lifecycle_unload_with_wait(intent, budget, wait_ms)
            .ok();
        let (host_ok, matches_request, has_unloaded, has_continued) = match &observation {
            Some(obs) => (
                true,
                obs.matches_request(intent),
                obs.outcome.unloaded().is_some(),
                obs.outcome.continued().is_some(),
            ),
            None => (false, false, false, false),
        };
        if !host_ok || !matches_request {
            self.evict_recorded_lifecycle_intent(intent);
        }
        let deadline_ok = time_left(deadline).is_ok();
        let accept_continued = match decide_reconcile_unload_observation(
            host_ok,
            matches_request,
            has_unloaded,
            has_continued,
            deadline_ok,
        ) {
            UnloadObserveDecision::NotReady => return Ok(false),
            UnloadObserveDecision::TimedOut => {
                self.evict_recorded_lifecycle_intent(intent);
                return Err(PortError::OutcomeUnknown);
            }
            UnloadObserveDecision::AcceptUnloaded => false,
            UnloadObserveDecision::AcceptContinued => true,
        };
        let Some(observation) = observation else {
            return Ok(false);
        };
        let saved = if let Some(mut shared) = self.shared_business_authority()? {
            shared.accept_lifecycle_unload_observation(&observation, self.now()?)
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .accept_lifecycle_unload_observation(&observation, self.now()?)
        };
        match saved {
            Ok(()) => {
                self.evict_recorded_lifecycle_intent(intent);
                self.notify_session_state_changed(&intent.request.binding.session);
                if accept_continued {
                    self.reconcile_continued_loss(intent, deadline, wait_on_host)?;
                    if let Err(CurrentObservationError::Shared(error)) = self
                        .confirm_pending_sdk_renewal_before(
                            &intent.request.binding.key.owner,
                            &intent.request.binding.session,
                            deadline,
                        )
                    {
                        return Err(error);
                    }
                }
                Ok(true)
            }
            Err(AuthorityError::Decision(
                DecisionError::Stale | DecisionError::Conflict | DecisionError::NotFound,
            )) => {
                self.evict_recorded_lifecycle_intent(intent);
                Ok(false)
            }
            Err(error) => {
                self.evict_recorded_lifecycle_intent(intent);
                Err(authority_error(error))
            }
        }
    }

    fn confirm_terminal_result(
        &self,
        result: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        deadline: Instant,
    ) -> Result<(bool, bool, AuthoritySaveOutcome, Option<AuthorityError>), PortError> {
        let confirmed = self
            .hosts
            .confirm_lifecycle_terminal(result, time_left(deadline)?)
            .ok();
        let (host_ok, host_matches) = match &confirmed {
            Some(ack) => (true, ack.matches(result)),
            None => (false, false),
        };
        if let Some(ack) = confirmed.as_ref().filter(|a| a.matches(result)) {
            let outcome = if let Some(shared) = self
                .shared_business_authority()
                .map_err(|_| PortError::OutcomeUnknown)?
            {
                shared.confirm_terminal_batched(ack)
            } else {
                self.authority
                    .lock()
                    .map_err(|_| PortError::OutcomeUnknown)?
                    .confirm_terminal(ack)
            };
            match outcome {
                Ok(()) => Ok((host_ok, host_matches, AuthoritySaveOutcome::Ok, None)),
                Err(AuthorityError::Decision(
                    DecisionError::Stale | DecisionError::Conflict | DecisionError::NotFound,
                )) => Ok((
                    host_ok,
                    host_matches,
                    AuthoritySaveOutcome::RecoverableConflict,
                    None,
                )),
                Err(error) => Ok((
                    host_ok,
                    host_matches,
                    AuthoritySaveOutcome::FatalError,
                    Some(error),
                )),
            }
        } else {
            Ok((
                host_ok,
                host_matches,
                AuthoritySaveOutcome::RecoverableConflict,
                None,
            ))
        }
    }

    fn reconcile_terminal(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<bool, PortError> {
        let budget = time_left(deadline)?;
        let wait_ms = if wait_on_host {
            self.lifecycle_observation_policy
                .map_or(0, |policy| policy.safe_long_poll_wait_ms(budget))
        } else {
            0
        };
        let result = self
            .hosts
            .observe_lifecycle_terminal_with_wait(intent, budget, wait_ms)
            .ok();
        let (host_ok, matches_request, is_cleaned) = match &result {
            Some(obs) => (
                true,
                obs.matches_request(intent),
                obs.status == sandproof_protocol::lifecycle::TerminalStatus::Cleaned,
            ),
            None => (false, false, false),
        };
        if !host_ok || !matches_request {
            self.evict_recorded_lifecycle_intent(intent);
        }
        if matches!(
            decide_reconcile_terminal_observation(host_ok, matches_request, is_cleaned),
            TerminalObserveDecision::NotReady
        ) {
            return Ok(false);
        }
        let Some(result) = result else {
            return Ok(false);
        };
        // Persist the actual completed fact BEFORE sending any result
        // confirmation. Unknown CAS prevents the acknowledgement call.
        let saved = if let Some(mut shared) = self.shared_business_authority()? {
            shared.accept_lifecycle_terminal_observation(&result, self.now()?)
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .accept_lifecycle_terminal_observation(&result, self.now()?)
        };
        let (observe_saved, observe_err) = match saved {
            Ok(()) => {
                self.evict_recorded_lifecycle_intent(intent);
                self.notify_session_state_changed(&intent.request.binding.session);
                self.wake_lifecycle();
                (AuthoritySaveOutcome::Ok, None)
            }
            Err(AuthorityError::Decision(
                DecisionError::Stale | DecisionError::Conflict | DecisionError::NotFound,
            )) => {
                self.evict_recorded_lifecycle_intent(intent);
                (AuthoritySaveOutcome::RecoverableConflict, None)
            }
            Err(error) => (AuthoritySaveOutcome::FatalError, Some(error)),
        };
        let (host_confirm_ok, host_confirm_matches, confirm_saved, confirm_err) =
            if observe_saved == AuthoritySaveOutcome::Ok {
                self.confirm_terminal_result(&result, deadline)?
            } else {
                (
                    false,
                    false,
                    AuthoritySaveOutcome::RecoverableConflict,
                    observe_err,
                )
            };
        match decide_reconcile_terminal_confirm(
            observe_saved,
            host_confirm_ok,
            host_confirm_matches,
            confirm_saved,
        ) {
            TerminalConfirmDecision::ConfirmedDone => Ok(true),
            TerminalConfirmDecision::NotReady => Ok(false),
            TerminalConfirmDecision::PropagateAuthorityError => {
                Err(confirm_err.map_or(PortError::OutcomeUnknown, authority_error))
            }
        }
    }
}

fn original_create<'a>(
    state: &'a CenterState,
    intent: &AcceptedLifecycleIntent,
) -> Result<&'a AcceptedLifecycleIntent, CurrentObservationError> {
    let binding = &intent.request.binding;
    let session = state
        .lifecycle_session(&binding.key.owner, &binding.session)
        .ok_or(CurrentObservationError::Superseded)?;
    let current = session
        .operations()
        .last()
        .ok_or(CurrentObservationError::Shared(PortError::OutcomeUnknown))?;
    if current.intent() != intent {
        return Err(CurrentObservationError::Superseded);
    }
    session
        .operations()
        .first()
        .map(sandproof_center_core::LifecycleOperationRecord::intent)
        .ok_or(CurrentObservationError::Shared(PortError::OutcomeUnknown))
}

/// Read the cause only from its same immutable original operation. A later
/// Destroy is cleanup responsibility, never a replacement creation or refund.
fn refused_create_destroy(
    record: &Sandbox,
    original: &AcceptedLifecycleIntent,
) -> Result<Option<AcceptedLifecycleIntent>, PortError> {
    let first = record
        .operations()
        .first()
        .ok_or(PortError::OutcomeUnknown)?;
    if first.intent() != original {
        return Ok(None);
    }
    match first.create_refusal() {
        Some(sandproof_protocol::lifecycle::CreateRefusalReason::Capacity) => {}
        None => return Ok(None),
    }
    let current = record
        .operations()
        .last()
        .ok_or(PortError::OutcomeUnknown)?
        .intent();
    if !matches!(current.request.operation, LifecycleOperation::Destroy {}) {
        return Err(PortError::OutcomeUnknown);
    }
    Ok(Some(current.clone()))
}

pub(crate) const fn lifecycle_phase_kind(phase: SessionPhase) -> LifecyclePhaseKind {
    match phase {
        SessionPhase::Creating => LifecyclePhaseKind::Creating,
        SessionPhase::Running => LifecyclePhaseKind::Running,
        SessionPhase::Terminating => LifecyclePhaseKind::Terminating,
        SessionPhase::Renewing
        | SessionPhase::Unloading
        | SessionPhase::Unloaded
        | SessionPhase::Resuming
        | SessionPhase::StateLost
        | SessionPhase::Cleaned => LifecyclePhaseKind::Other,
    }
}

const fn reconcile_op_kind(op: &LifecycleOperation) -> ReconcileOperationKind {
    match op {
        LifecycleOperation::Create { .. } => ReconcileOperationKind::Create,
        LifecycleOperation::Renew { .. } => ReconcileOperationKind::Renew,
        LifecycleOperation::Unload { .. } => ReconcileOperationKind::Unload,
        LifecycleOperation::Resume { .. } => ReconcileOperationKind::Resume,
        LifecycleOperation::Destroy {} => ReconcileOperationKind::Destroy,
    }
}

pub(crate) fn time_left(deadline: Instant) -> Result<std::time::Duration, PortError> {
    deadline
        .checked_duration_since(Instant::now())
        .filter(|left| !left.is_zero())
        .ok_or_else(|| {
            diagnostics::emit(
                DiagnosticStage::ReplyDeadline,
                DiagnosticFailure::Port(PortError::OutcomeUnknown),
            );
            PortError::OutcomeUnknown
        })
}

#[cfg(test)]
mod long_poll_tests {
    use super::*;
    use crate::{CenterConfig, PublicTemplate};
    use sandproof_center_core::{
        AvailableTemplate, Bounds, CenterState, LifecycleSubmission, LifecycleWindow, NodeMode,
        NodeRegistration, NodeRole, TenantBudget,
    };
    use sandproof_controller_service::{
        application::Clock,
        templates::{ResourceShape, TemplateArtifact, TemplateBinding},
    };
    use sandproof_protocol::{
        ResourceId, SandboxId,
        internal::{NodeIdentity, lifecycle::Resources},
        lifecycle::{
            CenterIdentity, CreateParameters, RecordedLifecycleIntent, TerminalLifecycleObservation,
        },
    };
    use std::sync::Mutex;
    use std::time::Duration;

    struct FixedClock(u64);
    impl Clock for FixedClock {
        fn now_ms(&self) -> Result<i64, PortError> {
            i64::try_from(self.0).map_err(|_| PortError::Busy)
        }
    }

    struct NoopTemplates;
    impl TemplateProvider for NoopTemplates {
        fn resolve(&self, _: &TenantId, _: &str) -> Result<PublicTemplate, PortError> {
            Err(PortError::NotFound)
        }
        fn bound(&self, _: &ResourceId, _: &[u8; 32]) -> Result<PublicTemplate, PortError> {
            Err(PortError::NotFound)
        }
        fn publish(
            &self,
            _: &dyn crate::CommittedDriver,
            _: &str,
            _: &str,
        ) -> Result<sandproof_api::PublicationView, PortError> {
            Err(PortError::NotFound)
        }
        fn publication(
            &self,
            _: &str,
            _: &str,
        ) -> Result<sandproof_api::PublicationView, PortError> {
            Err(PortError::NotFound)
        }
        fn get(&self, _: &str, _: &str) -> Result<sandproof_api::TemplateView, PortError> {
            Err(PortError::NotFound)
        }
        fn list(
            &self,
            _: &str,
            _: usize,
            _: Option<&str>,
        ) -> Result<sandproof_api::TemplatePage, PortError> {
            Err(PortError::NotFound)
        }
        fn set_alias(
            &self,
            _: &str,
            _: &str,
            _: &str,
            _: Option<&str>,
        ) -> Result<sandproof_api::TemplateView, PortError> {
            Err(PortError::NotFound)
        }
        fn delete_alias(&self, _: &str, _: &str) -> Result<(), PortError> {
            Err(PortError::NotFound)
        }
    }

    struct SimpleAuthority(CenterState);
    impl AuthorityPort for SimpleAuthority {
        fn expire_current(&mut self, _: u64) -> Result<(), AuthorityError> {
            Ok(())
        }
        fn accept_lifecycle_terminal_observation(
            &mut self,
            _: &TerminalLifecycleObservation,
            _: u64,
        ) -> Result<(), AuthorityError> {
            Ok(())
        }
        fn snapshot(&mut self) -> Result<CenterState, AuthorityError> {
            Ok(self.0.clone())
        }
        fn renewal_observation_snapshot(
            &mut self,
        ) -> Result<(CenterState, Option<RenewalCheckpointView>), AuthorityError> {
            Ok((self.0.clone(), None))
        }
        fn public_snapshot(&mut self) -> Result<crate::PublicSnapshot, AuthorityError> {
            Err(DecisionError::Unavailable.into())
        }
        fn create_current(
            &mut self,
            _: &TenantId,
            _: &CreateParameters,
            _: crate::LifecyclePolicy,
            _: u64,
        ) -> Result<AcceptedLifecycleIntent, PortError> {
            Err(PortError::Busy)
        }
        fn renew_current(
            &mut self,
            _: &TenantId,
            _: &SandboxId,
            _: u64,
            _: bool,
            _: u64,
        ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
            Err(DecisionError::Unavailable.into())
        }
        fn destroy_current(
            &mut self,
            _: &TenantId,
            _: &SandboxId,
        ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
            Err(DecisionError::Unavailable.into())
        }
        fn confirm_terminal(
            &mut self,
            _: &sandproof_protocol::lifecycle::ConfirmedLifecycleResult,
        ) -> Result<(), AuthorityError> {
            Ok(())
        }
        fn begin_drain(&mut self, _: &NodeIdentity) -> Result<(), AuthorityError> {
            Ok(())
        }
        fn begin_close(
            &mut self,
            _: &TerminalLifecycleObservation,
            _: u64,
        ) -> Result<sandproof_protocol::lifecycle::LifecycleWindowClose, AuthorityError> {
            Err(DecisionError::Unavailable.into())
        }
        fn close_batch(
            &mut self,
            _: u64,
        ) -> Result<Vec<sandproof_protocol::lifecycle::LifecycleWindowClose>, AuthorityError>
        {
            Ok(Vec::new())
        }
        fn apply_close_ack(
            &mut self,
            _: &sandproof_protocol::lifecycle::ClosedLifecycleWindow,
            _: u64,
        ) -> Result<(), AuthorityError> {
            Ok(())
        }
        fn recover(&mut self) -> Result<(), AuthorityError> {
            Ok(())
        }
    }

    #[derive(Clone, Default)]
    struct RecordingHost {
        record_calls: Arc<AtomicUsize>,
        create_waits: Arc<Mutex<Vec<u64>>>,
        record_current: Arc<std::sync::atomic::AtomicBool>,
        record_fail: Arc<std::sync::atomic::AtomicBool>,
        observe_fail: Arc<std::sync::atomic::AtomicBool>,
    }

    impl HostPort for RecordingHost {
        fn record_lifecycle(
            &self,
            intent: &AcceptedLifecycleIntent,
            _: Duration,
        ) -> Result<RecordedLifecycleIntent, PortError> {
            self.record_calls.fetch_add(1, Ordering::SeqCst);
            if self.record_fail.load(Ordering::SeqCst) {
                return Err(PortError::Busy);
            }
            Ok(RecordedLifecycleIntent {
                intent: intent.clone(),
                current_session_version: intent.accepted_version,
                current: self.record_current.load(Ordering::SeqCst),
                terminal: false,
            })
        }

        fn observe_lifecycle_create_with_wait(
            &self,
            intent: &AcceptedLifecycleIntent,
            _: Duration,
            wait_ms: u64,
        ) -> Result<CreateObservation, PortError> {
            self.create_waits.lock().unwrap().push(wait_ms);
            if self.observe_fail.load(Ordering::SeqCst) {
                return Err(PortError::Busy);
            }
            Ok(CreateObservation {
                request: intent.clone(),
                current_request: intent.clone(),
                historical_create_succeeded: false,
                readiness: CurrentCreateReadiness::Pending,
            })
        }
    }

    #[allow(clippy::too_many_lines)]
    fn setup_app() -> (
        CenterApplication<SimpleAuthority, RecordingHost, NoopTemplates>,
        RecordingHost,
        AcceptedLifecycleIntent,
    ) {
        let tpl = PublicTemplate::from_binding(
            TemplateBinding {
                guest: None,
                template_id: "base".into(),
                revision: "r1".into(),
                owner: None,
                kernel: TemplateArtifact {
                    path: "/protected/kernel".into(),
                    sha256: "1".repeat(64),
                    size_bytes: 4096,
                },
                rootfs: TemplateArtifact {
                    path: "/protected/rootfs".into(),
                    sha256: "2".repeat(64),
                    size_bytes: 1024 * 1024 * 1024,
                },
                resources: ResourceShape {
                    cpu_count: 1,
                    memory_mib: 128,
                    host_memory_bytes: 129 * 1024 * 1024,
                    disk_bytes: 1024 * 1024 * 1024,
                },
                envd_version: "0.9.0".into(),
                startup: None,
            },
            "base-r1".try_into().unwrap(),
        )
        .unwrap();
        let node = NodeIdentity {
            deployment_id: "deployment".try_into().unwrap(),
            node_id: "host".try_into().unwrap(),
            node_generation: 1.try_into().unwrap(),
        };
        let center = CenterIdentity {
            deployment: node.deployment_id.clone(),
            center: "center".try_into().unwrap(),
        };
        let res = |n: u64| Resources {
            instances: n,
            cpu: n,
            memory_bytes: tpl.resources().host_memory_bytes * n,
            disk_bytes: tpl.resources().disk_bytes * n,
        };
        let state = CenterState::new(
            node.deployment_id.clone(),
            Bounds {
                max_nodes: 1,
                max_templates_per_node: 1,
                max_sandboxes: 4,
                operations_per_sandbox: 8,
                max_options_bytes: 4096,
                result_retention_ms: 100,
                platform: res(4),
            },
            vec![NodeRegistration {
                retention_slots: 4,
                role: NodeRole::Runtime,
                identity: node,
                limit: res(4),
                mode: NodeMode::Accepting,
                healthy_until_ms: u64::MAX,
                free: res(4),
                free_execution_slots: 4,
                templates: vec![AvailableTemplate {
                    revision: tpl.revision().clone(),
                    digest: tpl.digest(),
                }],
                protocol_version: 2,
            }],
            vec![TenantBudget {
                tenant: "1".try_into().unwrap(),
                limit: res(4),
            }],
            center,
            vec![LifecycleWindow {
                owner: "1".try_into().unwrap(),
                window: 1.try_into().unwrap(),
            }],
        )
        .unwrap();
        let params = CreateParameters {
            template_revision: tpl.revision().clone(),
            template_digest: tpl.digest(),
            resources: res(1),
            options: b"{}".to_vec(),
            startup_timeout_ms: 5_000,
            timeout_ms: 60_000,
            max_lifetime_ms: 60_000,
        };
        let owner: TenantId = "1".try_into().unwrap();
        let key = state.next_sdk_operation_key(&owner).unwrap();
        let (state, intent) = state
            .accept_lifecycle(
                &owner,
                &LifecycleSubmission::Create {
                    key,
                    parameters: params,
                },
                1_000,
            )
            .unwrap();
        let host = RecordingHost {
            record_current: Arc::new(std::sync::atomic::AtomicBool::new(true)),
            ..RecordingHost::default()
        };
        let cfg = CenterConfig {
            domain: "verinest.local".into(),
            max_timeout_secs: 3600,
            max_lifetime_secs: 86_400,
            startup_timeout_secs: 30,
            reply_timeout: Duration::from_secs(5),
            poll_interval: Duration::from_millis(50),
            public_ipv4_enabled: false,
        };
        let app = CenterApplication::new(
            SimpleAuthority(state),
            host.clone(),
            NoopTemplates,
            cfg,
            &[7u8; 32],
        )
        .unwrap()
        .with_clock(Arc::new(FixedClock(1_000)))
        .with_lifecycle_observation_policy(NodeObservationPolicy {
            health_window_ms: 2_000,
            max_clock_skew_ms: 100,
        })
        .unwrap();
        (app, host, intent)
    }

    #[test]
    fn background_reconcile_uses_bounded_long_poll_caches_recorded_intent_and_evicts_on_failure() {
        let (app, host, intent) = setup_app();

        // 1) First background reconcile records intent once and observes with bounded wait_ms.
        // With health_window_ms=2000, max_clock_skew_ms=100, reply_timeout=5s -> 1000ms.
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 1);
        assert_eq!(*host.create_waits.lock().unwrap(), vec![1000]);

        // 2) Second background reconcile skips redundant record_lifecycle RPC and keeps bounded wait_ms.
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 1);
        assert_eq!(*host.create_waits.lock().unwrap(), vec![1000, 1000]);

        // 3) Host observation failure evicts the cached intent so the next attempt re-records.
        host.observe_fail.store(true, Ordering::SeqCst);
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 1);
        assert!(!app.is_lifecycle_intent_recorded(&intent));

        host.observe_fail.store(false, Ordering::SeqCst);
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 2);
        assert!(app.is_lifecycle_intent_recorded(&intent));

        // 4) Non-current record_lifecycle reply evicts cache.
        app.evict_recorded_lifecycle_intent(&intent);
        host.record_current.store(false, Ordering::SeqCst);
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 3);
        assert!(!app.is_lifecycle_intent_recorded(&intent));
    }

    #[tokio::test]
    async fn session_notifier_isolates_sessions_and_prunes_dead_weaks() {
        let (app, _host, intent) = setup_app();
        let s1 = intent.request.binding.session;
        let s2: SessionId = "other-session".try_into().unwrap();
        let n1 = app.lifecycle_session_notify(&s1);
        let n2 = app.lifecycle_session_notify(&s2);
        {
            let w1 = n1.notified();
            let w2 = n2.notified();
            tokio::pin!(w1);
            tokio::pin!(w2);
            w1.as_mut().enable();
            w2.as_mut().enable();

            app.notify_session_state_changed(&s1);
            assert!(
                tokio::time::timeout(Duration::from_millis(50), w1)
                    .await
                    .is_ok()
            );
            assert!(
                tokio::time::timeout(Duration::from_millis(30), w2)
                    .await
                    .is_err()
            );
        }

        drop(n1);
        drop(n2);
        let _ = app.lifecycle_session_notify(&s1);
        assert_eq!(
            app.lifecycle_session_notifiers_len(),
            1,
            "dead weak entry for s2 must be pruned"
        );
    }

    #[tokio::test]
    async fn wake_observer_and_wake_lifecycle_do_not_wake_session_waiters() {
        let (app, _host, intent) = setup_app();
        let s1 = intent.request.binding.session;
        let n1 = app.lifecycle_session_notify(&s1);
        let waiter = n1.notified();
        tokio::pin!(waiter);
        waiter.as_mut().enable();

        app.wake_observer();
        app.wake_lifecycle();
        assert!(
            tokio::time::timeout(Duration::from_millis(40), waiter.as_mut())
                .await
                .is_err(),
            "wake_observer/wake_lifecycle must not broadcast to session long-poll waiters"
        );

        app.notify_session_state_changed(&s1);
        assert!(
            tokio::time::timeout(Duration::from_millis(40), waiter)
                .await
                .is_ok(),
            "targeted notify_session_state_changed must wake matching session waiter"
        );
    }

    #[tokio::test]
    async fn foreground_reconcile_guard_skips_background_refcounts_and_wakes_on_drop() {
        let (app, host, intent) = setup_app();
        let session = intent.request.binding.session.clone();
        let wakeup = Arc::clone(app.lifecycle_wakeup());

        assert!(!app.is_foreground_reconciling(&session));

        // Acquire two concurrent foreground guards for the same session.
        let g1 = app.begin_foreground_reconcile(&session);
        let g2 = app.begin_foreground_reconcile(&session);
        assert!(app.is_foreground_reconciling(&session));

        // Background reconcile skips this session with zero host calls.
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 0);
        assert!(host.create_waits.lock().unwrap().is_empty());

        // Dropping the first guard keeps the session marked foreground-reconciling
        // and does not wake lifecycle or let background reconcile take over.
        {
            let wake_fut = wakeup.notified();
            tokio::pin!(wake_fut);
            wake_fut.as_mut().enable();

            drop(g1);
            assert!(app.is_foreground_reconciling(&session));
            assert!(
                tokio::time::timeout(Duration::from_millis(40), wake_fut)
                    .await
                    .is_err(),
                "dropping 1 of 2 guards must not wake lifecycle"
            );
        }
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 0);
        assert!(host.create_waits.lock().unwrap().is_empty());

        // Dropping the final guard clears the active entry and wakes lifecycle.
        {
            let wake_fut = wakeup.notified();
            tokio::pin!(wake_fut);
            wake_fut.as_mut().enable();

            drop(g2);
            assert!(!app.is_foreground_reconciling(&session));
            assert!(
                tokio::time::timeout(Duration::from_millis(40), wake_fut)
                    .await
                    .is_ok(),
                "dropping the last guard must wake lifecycle"
            );
        }

        // Next background reconcile immediately reconciles the session.
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert_eq!(host.record_calls.load(Ordering::SeqCst), 1);
        assert_eq!(*host.create_waits.lock().unwrap(), vec![1000]);
    }

    #[test]
    fn query_projection_defers_creating_and_resuming_until_intent_recorded_when_observer_active() {
        let (app, _host, intent) = setup_app();
        // Without an active background observer, query projection keeps direct
        // observe behavior for tests and manual callers.
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Creating, &intent));
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Resuming, &intent));

        // With an active observer, fresh unrecorded Creating/Resuming intents
        // defer instead of firing doomed 409 JournalConflict probes at Host.
        app.mark_observer_active();
        assert!(app.should_defer_projection_until_recorded(SessionPhase::Creating, &intent));
        assert!(app.should_defer_projection_until_recorded(SessionPhase::Resuming, &intent));
        // Running / Renewing / Unloading are never deferred by this guard.
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Running, &intent));
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Renewing, &intent));
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Unloading, &intent));

        // Once record_lifecycle succeeds and marks the intent recorded, query
        // projection proceeds immediately to observe Host.
        assert_eq!(app.reconcile_lifecycle_once().unwrap(), 0);
        assert!(app.is_lifecycle_intent_recorded(&intent));
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Creating, &intent));
        assert!(!app.should_defer_projection_until_recorded(SessionPhase::Resuming, &intent));

        // Eviction restores deferral until re-recorded.
        app.evict_recorded_lifecycle_intent(&intent);
        assert!(app.should_defer_projection_until_recorded(SessionPhase::Creating, &intent));
    }
}
