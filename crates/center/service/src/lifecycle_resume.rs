//! Detached observations of the same persisted resumed execution.
use crate::application::{authority_error, diagnostics};
use crate::lifecycle_dispatch::{CurrentObservationError, time_left};
use crate::{AuthorityPort, CenterApplication, HostPort, TemplateProvider};
use sandproof_api::PortError;
use sandproof_center_core::{DecisionError, SessionPhase};
use sandproof_center_store::authority::AuthorityError;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CurrentResumeReadiness, LifecycleOperation, ResumeObservation,
};
use std::time::Instant;

fn superseded() -> CurrentObservationError {
    diagnostics::emit(
        diagnostics::Stage::ResumeObservationSuperseded,
        diagnostics::Failure::Port(PortError::Busy),
    );
    CurrentObservationError::Superseded
}

fn observation_deadline() -> CurrentObservationError {
    diagnostics::emit(
        diagnostics::Stage::ResumeObservationDeadline,
        diagnostics::Failure::Port(PortError::Busy),
    );
    CurrentObservationError::Deadline
}

fn not_running(stage: diagnostics::Stage) -> CurrentObservationError {
    diagnostics::emit(stage, diagnostics::Failure::Port(PortError::Busy));
    CurrentObservationError::Host(PortError::Busy)
}

impl<A: AuthorityPort, H: HostPort, T: TemplateProvider> CenterApplication<A, H, T> {
    pub(crate) fn is_resumed_execution(
        &self,
        intent: &AcceptedLifecycleIntent,
    ) -> Result<bool, PortError> {
        let state = self.snapshot()?;
        let record = state
            .lifecycle_session(
                &intent.request.binding.key.owner,
                &intent.request.binding.session,
            )
            .ok_or(PortError::NotFound)?;
        if record
            .operations()
            .last()
            .is_none_or(|current| current.intent() != intent)
        {
            return Err(PortError::Busy);
        }
        // A failed Unload can keep the resumed execution running. Classify
        // its actual execution origin, independently of the latest input kind.
        Ok(record.current_execution_origin().is_some_and(|origin| {
            matches!(origin.request.operation, LifecycleOperation::Resume { .. })
        }))
    }

    pub(crate) fn current_resume_observation_before(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
    ) -> Result<ResumeObservation, CurrentObservationError> {
        self.current_resume_observation_before_with_wait(intent, deadline, true)
    }

    pub(crate) fn current_resume_observation_before_with_wait(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<ResumeObservation, CurrentObservationError> {
        let policy = self
            .lifecycle_observation_policy
            .ok_or(CurrentObservationError::Shared(PortError::Busy))?;
        let state = self.snapshot().map_err(CurrentObservationError::Shared)?;
        let record = state
            .lifecycle_session(
                &intent.request.binding.key.owner,
                &intent.request.binding.session,
            )
            .ok_or_else(superseded)?;
        if record
            .operations()
            .last()
            .is_none_or(|value| value.intent() != intent)
        {
            return Err(superseded());
        }
        let origin = record.current_execution_origin().ok_or_else(superseded)?;
        if !matches!(origin.request.operation, LifecycleOperation::Resume { .. }) {
            return Err(superseded());
        }
        let before = self.now().map_err(CurrentObservationError::Shared)?;
        let budget = time_left(deadline).map_err(|_| observation_deadline())?;
        let wait_ms = if wait_on_host {
            policy.safe_long_poll_wait_ms(budget)
        } else {
            0
        };
        let view = self
            .hosts
            .observe_lifecycle_resume_with_wait(origin, budget, wait_ms)
            .map_err(CurrentObservationError::Host)?;
        let after = self.now().map_err(CurrentObservationError::Shared)?;
        if after < before {
            diagnostics::emit(
                diagnostics::Stage::ResumeObservationTimeRejected,
                diagnostics::Failure::ClockInterval {
                    before_ms: before,
                    after_ms: after,
                },
            );
            return Err(CurrentObservationError::Shared(PortError::OutcomeUnknown));
        }
        time_left(deadline).map_err(|_| observation_deadline())?;
        if !view.matches_request(origin) || view.current_request != *intent {
            return Err(superseded());
        }
        match &view.readiness {
            CurrentResumeReadiness::Observed { facts } => {
                if policy
                    .healthy_until(before, after, facts.observed_at_ms)
                    .is_none()
                    || after >= facts.end_at_ms
                {
                    diagnostics::emit(
                        diagnostics::Stage::ResumeObservationTimeRejected,
                        diagnostics::Failure::ObservationTime {
                            before_ms: before,
                            after_ms: after,
                            observed_at_ms: facts.observed_at_ms,
                            end_at_ms: facts.end_at_ms,
                            health_window_ms: policy.health_window_ms,
                            max_clock_skew_ms: policy.max_clock_skew_ms,
                        },
                    );
                    return Err(CurrentObservationError::Host(PortError::Busy));
                }
            }
            CurrentResumeReadiness::StateLost => {}
            CurrentResumeReadiness::Pending => {
                diagnostics::emit(
                    diagnostics::Stage::ResumeObservationPending,
                    diagnostics::Failure::Port(PortError::Busy),
                );
                return Err(CurrentObservationError::Pending);
            }
            CurrentResumeReadiness::NotCurrent => {
                return Err(not_running(diagnostics::Stage::ResumeObservationNotCurrent));
            }
            CurrentResumeReadiness::NotRunning => {
                diagnostics::emit(
                    diagnostics::Stage::ResumeObservationNotRunning,
                    diagnostics::Failure::Port(PortError::Busy),
                );
                return Err(CurrentObservationError::Pending);
            }
            CurrentResumeReadiness::Expired => {
                return Err(not_running(diagnostics::Stage::ResumeObservationExpired));
            }
        }
        Ok(view)
    }

    pub(crate) fn reconcile_resume(
        &self,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
        wait_on_host: bool,
    ) -> Result<bool, PortError> {
        let observation = match self.current_resume_observation_before_with_wait(
            intent,
            deadline,
            wait_on_host,
        ) {
            Ok(value) => value,
            Err(CurrentObservationError::Pending) => return Ok(false),
            Err(CurrentObservationError::Shared(error)) => {
                self.evict_recorded_lifecycle_intent(intent);
                return Err(error);
            }
            Err(_) => {
                self.evict_recorded_lifecycle_intent(intent);
                return Ok(false);
            }
        };
        let result = if let Some(mut shared) = self.shared_business_authority()? {
            shared.accept_lifecycle_resume_observation(&observation)
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .accept_lifecycle_resume_observation(&observation)
        };
        match result {
            Ok(()) => {
                self.evict_recorded_lifecycle_intent(intent);
                self.notify_session_state_changed(&intent.request.binding.session);
                match self.confirm_pending_sdk_renewal_before(
                    &intent.request.binding.key.owner,
                    &intent.request.binding.session,
                    deadline,
                ) {
                    Err(CurrentObservationError::Shared(error)) => Err(error),
                    Ok(_) | Err(_) => Ok(true),
                }
            }
            Err(AuthorityError::Decision(
                DecisionError::Stale
                | DecisionError::Conflict
                | DecisionError::Unavailable
                | DecisionError::NotFound,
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
}

impl<H: HostPort, T: TemplateProvider>
    CenterApplication<crate::business::SharedBusinessAuthority, H, T>
{
    pub(crate) fn query_resumed(
        &self,
        owner: &sandproof_protocol::TenantId,
        session: &sandproof_protocol::lifecycle::SessionId,
        intent: &AcceptedLifecycleIntent,
        deadline: Instant,
    ) -> Result<sandproof_protocol::lifecycle::PublicSessionView, PortError> {
        let observation = match self.current_resume_observation_before(intent, deadline) {
            Ok(view) => Some(view),
            Err(CurrentObservationError::Shared(error)) => return Err(error),
            Err(_) => None,
        };
        let mut authority = self
            .authority
            .lock()
            .map(|guard| guard.clone())
            .map_err(|_| PortError::OutcomeUnknown)?;
        if let Some(observation) = observation {
            match authority.accept_lifecycle_resume_observation(&observation) {
                Ok(()) => {
                    self.notify_session_state_changed(session);
                    let (current, phase) = authority.public_lifecycle_intent(owner, session)?;
                    if let CurrentResumeReadiness::Observed { facts } = observation.readiness {
                        let intent_matches = current == *intent;
                        let now_ms = if intent_matches && phase == SessionPhase::Running {
                            self.now()?
                        } else {
                            0
                        };
                        if matches!(
                            crate::lifecycle_policy::decide_query_projection_running(
                                intent_matches,
                                crate::lifecycle_dispatch::lifecycle_phase_kind(phase),
                                now_ms,
                                facts.end_at_ms,
                            ),
                            crate::lifecycle_policy::QueryProjectionDecision::ReturnBusy
                        ) {
                            return Err(PortError::Busy);
                        }
                        let auto_resume = authority.public_lifecycle_auto_resume(owner, session);
                        return Ok(sandproof_protocol::lifecycle::PublicSessionView {
                            session: session.clone(),
                            operation: current.request.binding.key,
                            current_version: current.accepted_version,
                            phase: sandproof_protocol::lifecycle::PublicSessionPhase::Running,
                            unload_outcome: None,
                            create_refusal: None,
                            auto_resume,
                        });
                    }
                }
                Err(AuthorityError::Decision(DecisionError::Stale | DecisionError::Conflict)) => {}
                Err(error) => return Err(authority_error(error)),
            }
        }
        authority
            .query_public_lifecycle(owner, session)
            .inspect_err(|error| {
                diagnostics::emit(
                    diagnostics::Stage::LifecycleQueryResult,
                    diagnostics::Failure::Port(*error),
                );
            })
    }
}
