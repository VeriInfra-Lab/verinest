//! Current lifecycle admission and authorized observations use one authority.
//! Host I/O never holds the center's shared decision lock.
use crate::application::diagnostics::{
    self, Failure as DiagnosticFailure, Stage as DiagnosticStage,
};
use crate::application::tenant_id;
use crate::lifecycle_dispatch::{CurrentObservationError, lifecycle_phase_kind};
use crate::lifecycle_policy::{
    QueryProjectionDecision, UnloadAdmissionDecision, UnloadRetryDecision,
    decide_lifecycle_background_pending, decide_query_projection_running, decide_unload_admission,
    decide_unload_retry,
};
use crate::{
    AuthorityPort, CenterApplication, CenterPort, HostPort, TemplateProvider,
    business::{LifecycleQuery, SharedBusinessAuthority},
};
use sandproof_api::{PortError, lifecycle::LifecyclePort};
use sandproof_center_core::SessionPhase;
use sandproof_internal::status::HostIdleCandidate;
use sandproof_protocol::{
    TenantId,
    internal::NodeIdentity,
    lifecycle::{
        AcceptedLifecycleIntent, CreateObservation, CurrentCreateReadiness, LifecycleOperation,
        PublicAcceptance, PublicCreateRequest, PublicDestroyRequest, PublicForkRequest,
        PublicResumeRequest, PublicSessionPhase, PublicSessionView, PublicUnloadRequest, SessionId,
        TimeoutAction,
    },
};
use std::time::Instant;

fn query_lock_error(stage: DiagnosticStage) -> PortError {
    diagnostics::emit(stage, DiagnosticFailure::Port(PortError::OutcomeUnknown));
    PortError::OutcomeUnknown
}

fn timing_log_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED
        .get_or_init(|| std::env::var_os("SANDPROOF_TIMING_LOG").is_some_and(|value| value == "1"))
}

fn log_timing(op: &str, started: Option<Instant>, ok: bool) {
    if let Some(started) = started {
        let elapsed_ms = started.elapsed().as_secs_f64() * 1_000.0;
        let status = if ok { "ok" } else { "err" };
        eprintln!("[sandproof-timing] op={op} status={status} elapsed_ms={elapsed_ms:.3}");
    }
}

impl<H: HostPort, T: TemplateProvider> CenterApplication<SharedBusinessAuthority, H, T> {
    /// Run one lifecycle background round and report whether any pending
    /// lifecycle operations remain to be reconciled.
    pub fn lifecycle_background_round_has_pending(
        &self,
        refresh: impl FnOnce() -> Result<(), PortError>,
    ) -> bool {
        self.lifecycle_background_round(refresh);
        let (lock_ok, batch_ok, pending_count) = match self.authority.lock() {
            Ok(mut auth) => match crate::AuthorityPort::lifecycle_dispatch_batch(&mut *auth) {
                Ok(pending) => (true, true, pending.len()),
                Err(_) => (true, false, 0),
            },
            Err(_) => (false, false, 0),
        };
        decide_lifecycle_background_pending(lock_ok, batch_ok, pending_count)
    }

    /// # Errors
    /// No caller chooses another owner or resets the persisted window frontier.
    pub fn lifecycle_request_window(
        &self,
        owner: &str,
    ) -> Result<sandproof_protocol::lifecycle::PublicRequestWindow, PortError> {
        let owner = tenant_id(owner)?;
        let current = self.snapshot()?;
        let window = current
            .public_request_window(&owner)
            .map_err(|error| crate::application::authority_error(error.into()))?;
        let next_sequence = window.and_then(|w| current.public_next_sequence(&owner, w));
        Ok(sandproof_protocol::lifecycle::PublicRequestWindow {
            window,
            next_sequence,
        })
    }
    /// # Errors
    /// Acceptance only; cleanup still requires original physical receipts.
    pub fn destroy_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: &PublicDestroyRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let owner = tenant_id(owner)?;
        let intent = self
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?
            .accept_public_destroy(&owner, session, request)?;
        self.notify_session_state_changed(&intent.request.binding.session);
        self.wake_lifecycle();
        Ok(acceptance(intent))
    }
    /// # Errors
    /// Only the current confirmed authority can accept; host completion is separate.
    pub fn create_lifecycle(
        &self,
        owner: &str,
        request: &PublicCreateRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let started = timing_log_enabled().then(Instant::now);
        let result = (|| {
            let owner = tenant_id(owner)?;
            self.create_lifecycle_with_retry(
                &request.parameters,
                || {
                    self.authority
                        .lock()
                        .map_err(|_| PortError::OutcomeUnknown)?
                        .accept_public_create(&owner, request, (&self.config).into(), || self.now())
                },
                || self.snapshot(),
            )
        })();
        log_timing("create_lifecycle", started, result.is_ok());
        result
    }

    /// Fork a committed, unloaded Mode 1 parent session into a fresh sandbox.
    /// # Errors
    /// Rejects invalid parameters, missing/foreign parent, stale version,
    /// non-`Unloaded` parent, unreachable node, or insufficient capacity.
    pub fn fork_lifecycle(
        &self,
        owner: &str,
        parent_session: &SessionId,
        request: &PublicForkRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let started = timing_log_enabled().then(Instant::now);
        let result = (|| {
            let owner = tenant_id(owner)?;
            self.fork_lifecycle_with_retry(
                &owner,
                parent_session,
                || {
                    self.authority
                        .lock()
                        .map_err(|_| PortError::OutcomeUnknown)?
                        .accept_public_fork(
                            &owner,
                            parent_session.clone(),
                            request,
                            (&self.config).into(),
                            || self.now(),
                        )
                },
                || {
                    self.authority
                        .lock()
                        .ok()?
                        .parent_fork_resources(&owner, parent_session)
                },
                || self.snapshot(),
            )
        })();
        log_timing("fork_lifecycle", started, result.is_ok());
        result
    }

    /// # Errors
    /// A new stale version rejects; a matching full replay returns its original acceptance.
    pub fn unload_lifecycle(
        &self,
        owner: &str,
        session: &SessionId,
        request: &PublicUnloadRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let started = timing_log_enabled().then(Instant::now);
        let result = self.unload_lifecycle_inner(owner, session, request);
        log_timing("unload_lifecycle", started, result.is_ok());
        result
    }

    fn unload_lifecycle_inner(
        &self,
        owner: &str,
        session: &SessionId,
        request: &PublicUnloadRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let owner = tenant_id(owner)?;
        if let Some(intent) = self
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?
            .replay_public_unload_in_scope(
                &owner,
                session,
                request,
                &self.whole_machine_branch_lifecycle,
            )?
        {
            return Ok(acceptance(intent));
        }
        let deadline = self.reply_deadline()?;
        loop {
            match self.accept_unload_from_current_observation(&owner, session, request, deadline) {
                Ok(intent) => {
                    self.notify_session_state_changed(&intent.request.binding.session);
                    self.wake_lifecycle();
                    return Ok(acceptance(intent));
                }
                Err(cause) => {
                    let pending = matches!(cause, CurrentObservationError::Pending);
                    let observation_expired = matches!(cause, CurrentObservationError::Deadline);
                    let error = cause.into_port();
                    // A duplicate may have committed while this observation was
                    // detached. Unknown authority never becomes a cached success.
                    let replay = self
                        .authority
                        .lock()
                        .map_err(|_| PortError::OutcomeUnknown)?
                        .replay_public_unload_in_scope(
                            &owner,
                            session,
                            request,
                            &self.whole_machine_branch_lifecycle,
                        )?;
                    let left = if replay.is_some() {
                        std::time::Duration::ZERO
                    } else {
                        deadline.saturating_duration_since(Instant::now())
                    };
                    match decide_unload_retry(
                        replay.is_some(),
                        pending,
                        !left.is_zero(),
                        observation_expired,
                    ) {
                        UnloadRetryDecision::ReturnReplay => {
                            if let Some(intent) = replay {
                                return Ok(acceptance(intent));
                            }
                            return Err(PortError::OutcomeUnknown);
                        }
                        UnloadRetryDecision::FailEmitDiagnostic {
                            map_deadline_to_busy,
                        } => {
                            // No acceptance was attempted by this readonly observation.
                            // Only the successful exact replay above establishes absence;
                            // unknown shared storage or host results remain unchanged.
                            let error = if map_deadline_to_busy {
                                PortError::Busy
                            } else {
                                error
                            };
                            diagnostics::emit(
                                DiagnosticStage::LifecycleUnloadReplayAbsent,
                                DiagnosticFailure::Port(error),
                            );
                            return Err(error);
                        }
                        UnloadRetryDecision::SleepAndRetry => {
                            // Wake background observer without broadcasting a state-change
                            // wakeup to long-polling client sessions.
                            self.wake_observer();
                            self.poll_pause(deadline);
                            if Instant::now() >= deadline {
                                return Err(error);
                            }
                        }
                    }
                }
            }
        }
    }

    fn accept_unload_from_current_observation(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        deadline: Instant,
    ) -> Result<AcceptedLifecycleIntent, CurrentObservationError> {
        // Collapse intent lookup, frozen-branch check, and execution-origin
        // classification into ONE authority snapshot instead of three Redis reads.
        let (current, phase, freeze_branches, is_resumed) = {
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
            let phase = record.phase();
            let freeze_branches = self
                .whole_machine_branch_lifecycle
                .iter()
                .any(|scope| owner.as_str().parse::<u64>().ok() == Some(scope.tenant.get()))
                && record.operations().first().is_some_and(|first| {
                    self.whole_machine_branch_lifecycle.iter().any(|scope| {
                        crate::lifecycle_frozen::matches_frozen_create(scope, owner, first.intent())
                    })
                });
            let is_resumed = record.current_execution_origin().is_some_and(|origin| {
                matches!(origin.request.operation, LifecycleOperation::Resume { .. })
            });
            (current, phase, freeze_branches, is_resumed)
        };
        let phase_kind = lifecycle_phase_kind(phase);
        if matches!(
            decide_unload_admission(phase_kind, false, false),
            UnloadAdmissionDecision::RejectConflict
        ) {
            return Err(PortError::Conflict.into());
        }
        match decide_unload_admission(phase_kind, is_resumed, freeze_branches) {
            UnloadAdmissionDecision::RejectConflict => Err(PortError::Conflict.into()),
            UnloadAdmissionDecision::AcceptFrozenResumed => {
                let observation = self.current_resume_observation_before(&current, deadline)?;
                let authority = self
                    .authority
                    .lock()
                    .map_err(|_| PortError::OutcomeUnknown)?;
                let now = self.now()?;
                Ok(authority.accept_frozen_branch_resumed_unload(
                    owner,
                    session,
                    request,
                    &observation,
                    now,
                )?)
            }
            UnloadAdmissionDecision::AcceptPublicResumed => {
                let observation = self.current_resume_observation_before(&current, deadline)?;
                let authority = self
                    .authority
                    .lock()
                    .map_err(|_| PortError::OutcomeUnknown)?;
                let now = self.now()?;
                Ok(authority.accept_public_resumed_unload(
                    owner,
                    session,
                    request,
                    &observation,
                    now,
                )?)
            }
            UnloadAdmissionDecision::AcceptFrozenCreate => {
                let observation = self.current_create_observation_before(&current, deadline)?;
                let now = self.now()?;
                let authority = self
                    .authority
                    .lock()
                    .map_err(|_| PortError::OutcomeUnknown)?;
                Ok(authority.accept_frozen_branch_unload(
                    owner,
                    session,
                    request,
                    &observation,
                    now,
                )?)
            }
            UnloadAdmissionDecision::AcceptPublicCreate => {
                let observation = self.current_create_observation_before(&current, deadline)?;
                let now = self.now()?;
                let authority = self
                    .authority
                    .lock()
                    .map_err(|_| PortError::OutcomeUnknown)?;
                Ok(authority.accept_public_unload(owner, session, request, &observation, now)?)
            }
        }
    }

    /// # Errors
    /// Replay uses the complete original input before current phase or time.
    /// This accepts durable work only, not a completed resumed execution.
    pub fn resume_lifecycle(
        &self,
        owner: &str,
        session: &SessionId,
        request: &PublicResumeRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let started = timing_log_enabled().then(Instant::now);
        let result = (|| {
            let owner = tenant_id(owner)?;
            self.resume_lifecycle_with_retry(
                &owner,
                session,
                || {
                    self.authority
                        .lock()
                        .map_err(|_| PortError::OutcomeUnknown)?
                        .accept_public_resume(&owner, session, request, || self.now())
                },
                || self.snapshot(),
            )
        })();
        log_timing("resume_lifecycle", started, result.is_ok());
        result
    }

    /// # Errors
    /// This view never infers a physical fact from timeouts or an internal Paused.
    pub fn query_lifecycle(
        &self,
        owner: &str,
        session: &SessionId,
    ) -> Result<PublicSessionView, PortError> {
        let _query = sandproof_center_store::DiagnosticScope::enter(
            sandproof_center_store::DiagnosticFlow::LifecycleQuery,
            sandproof_center_store::DiagnosticStep::Lookup,
        );
        let owner = tenant_id(owner)?;
        let prepared = self
            .authority
            .lock()
            .map_err(|_| query_lock_error(DiagnosticStage::LifecycleQueryLookup))?
            .begin_lifecycle_query(&owner, session, || self.now())
            .inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::LifecycleQueryLookup,
                    DiagnosticFailure::Port(*error),
                );
            })?;
        match prepared {
            LifecycleQuery::Ready(view) => Ok(view),
            LifecycleQuery::Current { intent, phase } => {
                let result = self.query_lifecycle_projection(&owner, session, &intent, phase);
                if matches!(
                    &result,
                    Ok(view) if is_transitional_public_phase(view.phase)
                ) || (matches!(result, Err(PortError::Busy))
                    && is_transitional_session_phase(phase))
                {
                    self.wake_observer();
                }
                result
            }
        }
    }

    fn create_projection_observation(
        &self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<Option<CreateObservation>, PortError> {
        match self.current_create_observation_attempt(intent) {
            Ok(observation) => Ok(Some(observation)),
            Err(CurrentObservationError::Shared(error)) => Err(error),
            Err(
                CurrentObservationError::Host(_)
                | CurrentObservationError::Pending
                | CurrentObservationError::Superseded
                | CurrentObservationError::Deadline,
            ) => Ok(None),
        }
    }

    fn query_lifecycle_projection(
        &self,
        owner: &sandproof_protocol::TenantId,
        session: &SessionId,
        intent: &AcceptedLifecycleIntent,
        phase: SessionPhase,
    ) -> Result<PublicSessionView, PortError> {
        let _projection = sandproof_center_store::DiagnosticScope::step(
            sandproof_center_store::DiagnosticStep::Projection,
        );
        if matches!(phase, SessionPhase::Unloading | SessionPhase::Resuming) {
            let deadline = self.reply_deadline()?;
            if let Some(completed) = self.reconcile_frozen_lifecycle(intent, deadline)? {
                if completed && phase == SessionPhase::Resuming {
                    return self.query_resumed(owner, session, intent, deadline);
                }
                return self
                    .authority
                    .lock()
                    .map_err(|_| PortError::OutcomeUnknown)?
                    .query_public_lifecycle(owner, session);
            }
        }
        if phase == SessionPhase::Running
            && matches!(intent.request.operation, LifecycleOperation::Unload { .. })
        {
            return self.query_continued(owner, session, intent);
        }
        // Avoid premature 409 JournalConflict probes against Host before the
        // background reconciler has recorded this fresh Creating/Resuming intent.
        if self.should_defer_projection_until_recorded(phase, intent) {
            self.wake_lifecycle();
            return self
                .authority
                .lock()
                .map_err(|_| query_lock_error(DiagnosticStage::LifecycleQueryResult))?
                .query_public_lifecycle(owner, session)
                .inspect_err(|error| {
                    diagnostics::emit(
                        DiagnosticStage::LifecycleQueryResult,
                        DiagnosticFailure::Port(*error),
                    );
                });
        }
        if matches!(
            phase,
            SessionPhase::Resuming | SessionPhase::Running | SessionPhase::Renewing
        ) && self.is_resumed_execution(intent)?
        {
            return self.query_resumed(owner, session, intent, self.reply_deadline()?);
        }
        if matches!(
            phase,
            SessionPhase::Creating | SessionPhase::Running | SessionPhase::Renewing
        ) && matches!(
            intent.request.operation,
            LifecycleOperation::Create { .. } | LifecycleOperation::Renew { .. }
        ) && let Some(view) = self.query_create_projection(owner, session, intent)?
        {
            return Ok(view);
        }
        // Creating is a logical acceptance; Unloading/Terminating report only
        // the current intent. The authority refuses historical-only Running.
        self.authority
            .lock()
            .map_err(|_| query_lock_error(DiagnosticStage::LifecycleQueryResult))?
            .query_public_lifecycle(owner, session)
            .inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::LifecycleQueryResult,
                    DiagnosticFailure::Port(*error),
                );
            })
    }

    fn query_create_projection(
        &self,
        owner: &sandproof_protocol::TenantId,
        session: &SessionId,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<Option<PublicSessionView>, PortError> {
        // A local Running can already be committed while the center still
        // retains pending Create. Observe that same operation; never issue
        // another create or infer current readiness from saved history.
        let Some(observation) = self.create_projection_observation(intent)? else {
            return Ok(None);
        };
        if matches!(
            observation.readiness,
            CurrentCreateReadiness::Refused { .. }
        ) {
            let mut authority = self
                .authority
                .lock()
                .map_err(|_| query_lock_error(DiagnosticStage::LifecycleQueryResult))?;
            match crate::AuthorityPort::accept_lifecycle_create_refusal(
                &mut *authority,
                &observation,
            ) {
                Ok(_) => {
                    self.notify_session_state_changed(session);
                    self.wake_lifecycle();
                }
                Err(sandproof_center_store::authority::AuthorityError::Decision(
                    sandproof_center_core::DecisionError::Stale
                    | sandproof_center_core::DecisionError::Conflict,
                )) => {}
                Err(error) => return Err(crate::application::authority_error(error)),
            }
            return authority
                .query_public_lifecycle(owner, session)
                .inspect_err(|error| {
                    diagnostics::emit(
                        DiagnosticStage::LifecycleQueryResult,
                        DiagnosticFailure::Port(*error),
                    );
                })
                .map(Some);
        }
        let CurrentCreateReadiness::Observed { facts } = &observation.readiness else {
            return Err(PortError::Busy);
        };
        let mut authority = self
            .authority
            .lock()
            .map_err(|_| query_lock_error(DiagnosticStage::LifecycleQueryResult))?;
        match crate::AuthorityPort::accept_lifecycle_create_observation(
            &mut *authority,
            &observation,
        ) {
            Ok(()) => {
                self.notify_session_state_changed(session);
                self.wake_lifecycle();
            }
            Err(sandproof_center_store::authority::AuthorityError::Decision(
                sandproof_center_core::DecisionError::Stale
                | sandproof_center_core::DecisionError::Conflict,
            )) => {
                return authority
                    .query_public_lifecycle(owner, session)
                    .inspect_err(|error| {
                        diagnostics::emit(
                            DiagnosticStage::LifecycleQueryResult,
                            DiagnosticFailure::Port(*error),
                        );
                    })
                    .map(Some);
            }
            Err(error) => return Err(crate::application::authority_error(error)),
        }
        // Commit/reaffirm first, then inspect a fresh authority under
        // the same short lock. A newer unload/termination cannot be
        // overwritten by the result of the detached observation.
        let (current, phase) = authority.public_lifecycle_intent(owner, session)?;
        let intent_matches = current == *intent;
        let now_ms = if intent_matches && phase == SessionPhase::Running {
            self.now()?
        } else {
            0
        };
        if matches!(
            decide_query_projection_running(
                intent_matches,
                lifecycle_phase_kind(phase),
                now_ms,
                facts.end_at_ms,
            ),
            QueryProjectionDecision::ReturnBusy
        ) {
            return Err(PortError::Busy);
        }
        let auto_resume = authority.public_lifecycle_auto_resume(owner, session);
        Ok(Some(PublicSessionView {
            session: session.clone(),
            operation: current.request.binding.key.clone(),
            current_version: current.accepted_version,
            phase: PublicSessionPhase::Running,
            unload_outcome: None,
            create_refusal: None,
            auto_resume,
        }))
    }

    /// Process authenticated idle candidates reported by `node`, enforcing strict
    /// node/tenant isolation and per-candidate CAS versioning so one candidate
    /// failure never aborts remaining candidates.
    pub fn process_idle_candidates(&self, node: &NodeIdentity, candidates: &[HostIdleCandidate]) {
        if candidates.is_empty() {
            return;
        }
        let Ok(view) = self.public_snapshot() else {
            return;
        };
        let mut seen_sessions = std::collections::BTreeSet::new();
        let mut any_accepted = false;
        for candidate in candidates {
            if candidate.active_user_leases > 0
                || candidate.last_activity_ms == 0
                || !seen_sessions.insert(candidate.session.as_protocol_id().as_str())
            {
                continue;
            }
            let Some(record) = view.state.sandboxes().iter().find(|record| {
                view.visible(record)
                    && record.phase() == SessionPhase::Running
                    && !record.terminating()
                    && record.operations().last().is_some_and(|op| {
                        let binding = &op.intent().request.binding;
                        binding.node == *node && binding.session == candidate.session
                    })
            }) else {
                continue;
            };
            let Some((owner, current_intent, expected_version, is_resumed)) =
                idle_candidate_target(record)
            else {
                continue;
            };

            let Ok(deadline) = self.reply_deadline() else {
                continue;
            };
            let (create_obs, resume_obs) = match candidate.action {
                TimeoutAction::Pause => {
                    if is_resumed {
                        match self.current_resume_observation_before(&current_intent, deadline) {
                            Ok(obs) => (None, Some(obs)),
                            Err(error) => {
                                diagnostics::emit(
                                    DiagnosticStage::BackgroundReconcile,
                                    DiagnosticFailure::Port(error.into_port()),
                                );
                                continue;
                            }
                        }
                    } else {
                        match self.current_create_observation_before(&current_intent, deadline) {
                            Ok(obs) => (Some(obs), None),
                            Err(error) => {
                                diagnostics::emit(
                                    DiagnosticStage::BackgroundReconcile,
                                    DiagnosticFailure::Port(error.into_port()),
                                );
                                continue;
                            }
                        }
                    }
                }
                TimeoutAction::Destroy => (None, None),
            };
            let Ok(now_ms) = self.now() else {
                continue;
            };
            let Ok(authority) = self.authority.lock().map(|guard| guard.clone()) else {
                continue;
            };
            match authority.accept_internal_idle_action(
                &owner,
                &candidate.session,
                expected_version,
                candidate.action,
                create_obs.as_ref(),
                resume_obs.as_ref(),
                now_ms,
            ) {
                Ok(_) => {
                    self.notify_session_state_changed(&candidate.session);
                    any_accepted = true;
                }
                Err(error) => {
                    diagnostics::emit(
                        DiagnosticStage::BackgroundReconcile,
                        DiagnosticFailure::Port(error),
                    );
                }
            }
        }
        if any_accepted {
            self.wake_lifecycle();
        }
    }
}

impl<A: AuthorityPort, H: HostPort, T: TemplateProvider> CenterApplication<A, H, T> {
    /// Trigger an internal auto-resume for an `Unloaded` sandbox and wake
    /// lifecycle reconciliation.
    ///
    /// # Errors
    /// Propagates authority/CAS rejection or `NotFound` when the authority port
    /// does not expose shared business lifecycle admission.
    pub fn trigger_auto_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
    ) -> Result<(), PortError> {
        let shared = self
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?
            .frozen_lifecycle_authority()
            .ok_or(PortError::NotFound)?;
        #[allow(clippy::items_after_statements)]
        const RECENT_UNLOAD_GRACE_MS: u64 = 60_000;
        #[allow(clippy::items_after_statements)]
        const RESUME_CAPACITY_RETRY_WINDOW: std::time::Duration = std::time::Duration::from_secs(8);
        #[allow(clippy::items_after_statements)]
        const INITIAL_BACKOFF: std::time::Duration = std::time::Duration::from_millis(50);
        #[allow(clippy::items_after_statements)]
        const MAX_BACKOFF: std::time::Duration = std::time::Duration::from_millis(200);

        let mut deadline: Option<Instant> = None;
        let mut backoff = INITIAL_BACKOFF;
        loop {
            let seen_seq = self.lifecycle_state_seq();
            let now_ms = self.now()?;
            match shared.accept_internal_auto_resume(owner, session, expected_version, now_ms) {
                Ok(_) => {
                    self.notify_session_state_changed(session);
                    self.wake_lifecycle();
                    return Ok(());
                }
                Err(PortError::QuotaExceeded) if self.observer_active() => {
                    let should_retry = self.snapshot().is_ok_and(|state| {
                        should_retry_resume_after_quota_exceeded(
                            &state,
                            owner,
                            session,
                            now_ms,
                            RECENT_UNLOAD_GRACE_MS,
                        )
                    });
                    if !should_retry {
                        return Err(PortError::QuotaExceeded);
                    }
                    let dl = *deadline
                        .get_or_insert_with(|| Instant::now() + RESUME_CAPACITY_RETRY_WINDOW);
                    let now = Instant::now();
                    if now >= dl {
                        return Err(PortError::QuotaExceeded);
                    }
                    self.request_observation_refresh();
                    self.wake_observer();
                    self.wait_for_lifecycle_state_change(seen_seq, (dl - now).min(backoff));
                    backoff = (backoff * 2).min(MAX_BACKOFF);
                }
                Err(error) => return Err(error),
            }
        }
    }
}

impl<H: HostPort, T: TemplateProvider> LifecyclePort for CenterPort<SharedBusinessAuthority, H, T> {
    fn request_window(
        &self,
        owner: &str,
    ) -> Result<sandproof_protocol::lifecycle::PublicRequestWindow, PortError> {
        self.application().lifecycle_request_window(owner)
    }
    fn destroy_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicDestroyRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.application()
            .destroy_lifecycle(owner, session, &request)
    }
    fn create_lifecycle(
        &self,
        owner: &str,
        request: PublicCreateRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.application().create_lifecycle(owner, &request)
    }
    fn fork_lifecycle(
        &self,
        owner: &str,
        parent_session: SessionId,
        request: PublicForkRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.application()
            .fork_lifecycle(owner, &parent_session, &request)
    }
    fn unload_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicUnloadRequest,
    ) -> Result<PublicAcceptance, PortError> {
        use sandproof_center_store::{DiagnosticFlow, DiagnosticScope, DiagnosticStep};
        let _scope =
            DiagnosticScope::enter(DiagnosticFlow::LifecycleUnload, DiagnosticStep::Lookup);
        self.application()
            .unload_lifecycle(owner, &session, &request)
            .inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::LifecycleUnloadResult,
                    DiagnosticFailure::Port(*error),
                );
            })
    }
    fn query_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
    ) -> Result<PublicSessionView, PortError> {
        self.application().query_lifecycle(owner, &session)
    }
    fn lifecycle_state_notify(&self) -> Option<std::sync::Arc<tokio::sync::Notify>> {
        Some(std::sync::Arc::clone(
            self.application().lifecycle_state_notify(),
        ))
    }
    fn lifecycle_session_notify(
        &self,
        session: &SessionId,
    ) -> Option<std::sync::Arc<tokio::sync::Notify>> {
        Some(self.application().lifecycle_session_notify(session))
    }
    fn resume_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicResumeRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.application()
            .resume_lifecycle(owner, &session, &request)
    }
    fn resume_lifecycle_once(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicResumeRequest,
    ) -> Result<PublicAcceptance, PortError> {
        let owner = tenant_id(owner)?;
        let intent = self
            .application()
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?
            .accept_public_resume(&owner, &session, &request, || self.application().now())?;
        self.application()
            .notify_session_state_changed(&intent.request.binding.session);
        self.application().wake_lifecycle();
        Ok(acceptance(intent))
    }
    fn is_resume_quota_retryable(&self, owner: &str, session: &SessionId) -> bool {
        if !self.application().observer_active() {
            return false;
        }
        let Ok(owner) = tenant_id(owner) else {
            return false;
        };
        let Ok(now_ms) = self.application().now() else {
            return false;
        };
        self.application().snapshot().is_ok_and(|state| {
            should_retry_resume_after_quota_exceeded(&state, &owner, session, now_ms, 60_000)
        })
    }
    fn request_observer_refresh(&self) {
        self.application().request_observation_refresh();
        self.application().wake_observer();
    }
    fn promote_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: sandproof_protocol::lifecycle::PublicPromoteRequest,
    ) -> Result<sandproof_protocol::lifecycle::PublicPromoteView, PortError> {
        self.application()
            .promote_lifecycle(owner, &session, &request)
    }
    fn query_promote(
        &self,
        owner: &str,
        session: SessionId,
        promote_key: String,
    ) -> Result<sandproof_protocol::lifecycle::PublicPromoteView, PortError> {
        self.application()
            .query_promote(owner, &session, &promote_key)
    }
}

impl<A: AuthorityPort, H: HostPort, T: TemplateProvider> CenterApplication<A, H, T> {
    pub(crate) fn fork_lifecycle_with_retry<F, R, S>(
        &self,
        _owner: &sandproof_protocol::TenantId,
        _parent_session: &SessionId,
        mut attempt_accept: F,
        parent_resources: R,
        snapshot_state: S,
    ) -> Result<PublicAcceptance, PortError>
    where
        F: FnMut() -> Result<AcceptedLifecycleIntent, PortError>,
        R: Fn() -> Option<sandproof_protocol::internal::lifecycle::Resources>,
        S: Fn() -> Result<sandproof_center_core::CenterState, PortError>,
    {
        const RECENT_UNLOAD_GRACE_MS: u64 = 60_000;
        const CAPACITY_RETRY_WINDOW: std::time::Duration = std::time::Duration::from_secs(8);
        const INITIAL_BACKOFF: std::time::Duration = std::time::Duration::from_millis(50);
        const MAX_BACKOFF: std::time::Duration = std::time::Duration::from_millis(200);

        let mut deadline: Option<Instant> = None;
        let mut backoff = INITIAL_BACKOFF;
        loop {
            let seen_seq = self.lifecycle_state_seq();
            match attempt_accept() {
                Ok(intent) => {
                    self.notify_session_state_changed(&intent.request.binding.session);
                    self.wake_lifecycle();
                    return Ok(acceptance(intent));
                }
                Err(PortError::QuotaExceeded) if self.observer_active() => {
                    let now_ms = self.now()?;
                    let Some(resources) = parent_resources() else {
                        return Err(PortError::QuotaExceeded);
                    };
                    let should_retry = snapshot_state().is_ok_and(|state| {
                        should_retry_create_after_quota_exceeded(
                            &state,
                            resources,
                            now_ms,
                            RECENT_UNLOAD_GRACE_MS,
                        )
                    });
                    if !should_retry {
                        return Err(PortError::QuotaExceeded);
                    }
                    let dl =
                        *deadline.get_or_insert_with(|| Instant::now() + CAPACITY_RETRY_WINDOW);
                    let now = Instant::now();
                    if now >= dl {
                        return Err(PortError::QuotaExceeded);
                    }
                    self.request_observation_refresh();
                    self.wake_observer();
                    self.wait_for_lifecycle_state_change(seen_seq, (dl - now).min(backoff));
                    backoff = (backoff * 2).min(MAX_BACKOFF);
                }
                Err(error) => return Err(error),
            }
        }
    }

    pub(crate) fn create_lifecycle_with_retry<F, S>(
        &self,
        parameters: &sandproof_protocol::lifecycle::CreateParameters,
        mut attempt_accept: F,
        snapshot_state: S,
    ) -> Result<PublicAcceptance, PortError>
    where
        F: FnMut() -> Result<AcceptedLifecycleIntent, PortError>,
        S: Fn() -> Result<sandproof_center_core::CenterState, PortError>,
    {
        const RECENT_UNLOAD_GRACE_MS: u64 = 60_000;
        const CAPACITY_RETRY_WINDOW: std::time::Duration = std::time::Duration::from_secs(8);
        const INITIAL_BACKOFF: std::time::Duration = std::time::Duration::from_millis(50);
        const MAX_BACKOFF: std::time::Duration = std::time::Duration::from_millis(200);

        let mut deadline: Option<Instant> = None;
        let mut backoff = INITIAL_BACKOFF;
        loop {
            let seen_seq = self.lifecycle_state_seq();
            match attempt_accept() {
                Ok(intent) => {
                    self.notify_session_state_changed(&intent.request.binding.session);
                    self.wake_lifecycle();
                    return Ok(acceptance(intent));
                }
                Err(PortError::QuotaExceeded) if self.observer_active() => {
                    let now_ms = self.now()?;
                    let should_retry = snapshot_state().is_ok_and(|state| {
                        should_retry_create_after_quota_exceeded(
                            &state,
                            parameters.resources,
                            now_ms,
                            RECENT_UNLOAD_GRACE_MS,
                        )
                    });
                    if !should_retry {
                        return Err(PortError::QuotaExceeded);
                    }
                    let dl =
                        *deadline.get_or_insert_with(|| Instant::now() + CAPACITY_RETRY_WINDOW);
                    let now = Instant::now();
                    if now >= dl {
                        return Err(PortError::QuotaExceeded);
                    }
                    self.request_observation_refresh();
                    self.wake_observer();
                    self.wait_for_lifecycle_state_change(seen_seq, (dl - now).min(backoff));
                    backoff = (backoff * 2).min(MAX_BACKOFF);
                }
                Err(error) => return Err(error),
            }
        }
    }

    pub(crate) fn resume_lifecycle_with_retry<F, S>(
        &self,
        owner: &sandproof_protocol::TenantId,
        session: &SessionId,
        mut attempt_accept: F,
        snapshot_state: S,
    ) -> Result<PublicAcceptance, PortError>
    where
        F: FnMut() -> Result<AcceptedLifecycleIntent, PortError>,
        S: Fn() -> Result<sandproof_center_core::CenterState, PortError>,
    {
        #[allow(clippy::items_after_statements)]
        const RECENT_UNLOAD_GRACE_MS: u64 = 60_000;
        #[allow(clippy::items_after_statements)]
        const RESUME_CAPACITY_RETRY_WINDOW: std::time::Duration = std::time::Duration::from_secs(8);
        #[allow(clippy::items_after_statements)]
        const INITIAL_BACKOFF: std::time::Duration = std::time::Duration::from_millis(50);
        #[allow(clippy::items_after_statements)]
        const MAX_BACKOFF: std::time::Duration = std::time::Duration::from_millis(200);

        let mut deadline: Option<Instant> = None;
        let mut backoff = INITIAL_BACKOFF;
        loop {
            let seen_seq = self.lifecycle_state_seq();
            match attempt_accept() {
                Ok(intent) => {
                    self.notify_session_state_changed(&intent.request.binding.session);
                    self.wake_lifecycle();
                    return Ok(acceptance(intent));
                }
                Err(PortError::QuotaExceeded) if self.observer_active() => {
                    let now_ms = self.now()?;
                    // Single unlocked snapshot (avoids double Redis fetch under the outer
                    // authority mutex): retry ONLY when the session was recently unloaded
                    // and its target node currently reports zero free execution slots
                    // while having configured capacity (i.e. stale observation lag after
                    // PR-6 fast-commit unload). Genuinely full hosts fail fast in 0 ms.
                    let should_retry = snapshot_state().is_ok_and(|state| {
                        should_retry_resume_after_quota_exceeded(
                            &state,
                            owner,
                            session,
                            now_ms,
                            RECENT_UNLOAD_GRACE_MS,
                        )
                    });
                    if !should_retry {
                        return Err(PortError::QuotaExceeded);
                    }
                    let dl = *deadline
                        .get_or_insert_with(|| Instant::now() + RESUME_CAPACITY_RETRY_WINDOW);
                    let now = Instant::now();
                    if now >= dl {
                        return Err(PortError::QuotaExceeded);
                    }
                    self.request_observation_refresh();
                    self.wake_observer();
                    self.wait_for_lifecycle_state_change(seen_seq, (dl - now).min(backoff));
                    backoff = (backoff * 2).min(MAX_BACKOFF);
                }
                Err(error) => return Err(error),
            }
        }
    }
}

pub(crate) fn should_retry_resume_after_quota_exceeded(
    state: &sandproof_center_core::CenterState,
    owner: &sandproof_protocol::TenantId,
    session: &SessionId,
    now_ms: u64,
    grace_ms: u64,
) -> bool {
    let Some(record) = state.lifecycle_session(owner, session) else {
        return false;
    };
    if record.phase() != SessionPhase::Unloaded || record.terminating() {
        return false;
    }
    let Some(last) = record.operations().last() else {
        return false;
    };
    if !matches!(
        last.intent().request.operation,
        LifecycleOperation::Unload { .. }
    ) {
        return false;
    }
    let Some(accepted_ms) = last.acceptance_time().sampled_at_ms() else {
        return false;
    };
    if now_ms < accepted_ms || now_ms.saturating_sub(accepted_ms) > grace_ms {
        return false;
    }
    let target_node = &last.intent().request.binding.node;
    let create_resources =
        record
            .operations()
            .first()
            .and_then(|op| match &op.intent().request.operation {
                LifecycleOperation::Create { create, .. } => Some(create.resources),
                _ => None,
            });
    state
        .reserved(None, Some(target_node))
        .is_some_and(|reserved| {
            state.nodes().iter().any(|node| {
                if &node.identity != target_node || node.limit.instances == 0 {
                    return false;
                }
                let slots_lagging = reserved.instances < node.limit.instances
                    && node.effective_free_execution_slots() == 0;
                let resources_lagging = create_resources.is_some_and(|req| {
                    let cpu_lagging = reserved.cpu.saturating_add(req.cpu) <= node.limit.cpu
                        && node.free.cpu < req.cpu;
                    let mem_lagging = reserved.memory_bytes.saturating_add(req.memory_bytes)
                        <= node.limit.memory_bytes
                        && node.free.memory_bytes < req.memory_bytes;
                    cpu_lagging || mem_lagging
                });
                slots_lagging || resources_lagging
            })
        })
}

pub(crate) fn should_retry_create_after_quota_exceeded(
    state: &sandproof_center_core::CenterState,
    req: sandproof_protocol::internal::lifecycle::Resources,
    now_ms: u64,
    grace_ms: u64,
) -> bool {
    state.nodes().iter().any(|node| {
        if node.limit.instances == 0 {
            return false;
        }
        let has_recent_unload = state.sandboxes().iter().any(|record| {
            if record.phase() != SessionPhase::Unloaded || record.terminating() {
                return false;
            }
            let Some(last) = record.operations().last() else {
                return false;
            };
            if last.intent().request.binding.node != node.identity
                || !matches!(
                    last.intent().request.operation,
                    LifecycleOperation::Unload { .. }
                )
            {
                return false;
            }
            last.acceptance_time()
                .sampled_at_ms()
                .is_some_and(|accepted_ms| {
                    now_ms >= accepted_ms && now_ms.saturating_sub(accepted_ms) <= grace_ms
                })
        });
        if !has_recent_unload {
            return false;
        }
        let Some(reserved) = state.reserved(None, Some(&node.identity)) else {
            return false;
        };
        let fits_reserved = reserved.instances.saturating_add(req.instances)
            <= node.limit.instances
            && reserved.cpu.saturating_add(req.cpu) <= node.limit.cpu
            && reserved.memory_bytes.saturating_add(req.memory_bytes) <= node.limit.memory_bytes;
        let free_shortfall = node.free.instances < req.instances
            || node.free.cpu < req.cpu
            || node.free.memory_bytes < req.memory_bytes;
        fits_reserved && free_shortfall
    })
}

fn acceptance(intent: AcceptedLifecycleIntent) -> PublicAcceptance {
    PublicAcceptance {
        session: intent.request.binding.session,
        key: intent.request.binding.key,
        accepted_version: intent.accepted_version,
    }
}

const fn is_transitional_session_phase(phase: SessionPhase) -> bool {
    matches!(
        phase,
        SessionPhase::Creating
            | SessionPhase::Renewing
            | SessionPhase::Unloading
            | SessionPhase::Resuming
            | SessionPhase::Terminating
    )
}

const fn is_transitional_public_phase(phase: PublicSessionPhase) -> bool {
    matches!(
        phase,
        PublicSessionPhase::Creating
            | PublicSessionPhase::Renewing
            | PublicSessionPhase::Unloading
            | PublicSessionPhase::Resuming
            | PublicSessionPhase::Terminating
    )
}

pub(crate) fn idle_candidate_target(
    record: &sandproof_center_core::Sandbox,
) -> Option<(TenantId, AcceptedLifecycleIntent, u64, bool)> {
    let first = record.operations().first()?;
    let last = record.operations().last()?;
    let origin_intent = record.current_execution_origin()?;
    let current_intent = last.intent().clone();
    let owner = first.intent().request.binding.key.owner.clone();
    let expected_version = current_intent.accepted_version;
    let is_resumed = matches!(
        origin_intent.request.operation,
        LifecycleOperation::Resume { .. }
    );
    Some((owner, current_intent, expected_version, is_resumed))
}
