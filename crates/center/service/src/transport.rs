//! Registered mTLS network adapter. Public strings never choose destinations.
use crate::HostPort;
use sandproof_api::PortError;
use sandproof_internal::InternalClient;
use sandproof_protocol::internal::NodeIdentity;
use std::{collections::BTreeSet, time::Duration};
use tokio::runtime::Handle;

#[derive(Clone)]
pub struct RegisteredHost {
    pub identity: NodeIdentity,
    pub client: InternalClient,
}
#[derive(Clone)]
pub struct RegisteredHosts {
    hosts: Vec<RegisteredHost>,
    pub(crate) runtime: Handle,
}

fn long_poll_wait_ms(deadline: Duration) -> u64 {
    let deadline_ms = u64::try_from(deadline.as_millis()).unwrap_or(u64::MAX);
    if deadline_ms <= 250 {
        0
    } else {
        deadline_ms.saturating_sub(250).min(500)
    }
}
impl RegisteredHosts {
    /// Send one original checkpoint work call to its registered host.
    ///
    /// # Errors
    /// A failed call is an unknown result. The authority may read the same
    /// immutable plan; this adapter never retries Prepare.
    pub async fn checkpoint_preparation(
        &self,
        call: &sandproof_internal::checkpoint_preparation::PreparationCall,
    ) -> Result<sandproof_internal::checkpoint_preparation::PreparationReply, PortError> {
        self.client(&call.plan.carrier.node)?
            .checkpoint_preparation(call)
            .await
            .map_err(|_| PortError::OutcomeUnknown)
    }

    /// Protected candidate preparation, never a public address/URL selector.
    /// # Errors
    /// Unknown results remain replayable for the SAME immutable cache request.
    pub fn cache_template(
        &self,
        request: &sandproof_internal::cache::CacheRequest,
        deadline: Duration,
    ) -> Result<sandproof_internal::cache::CacheAvailability, PortError> {
        let client = self.client(&request.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.cache_template(request))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }
    /// # Errors
    /// Refuses unbounded, duplicate or cross-deployment registration.
    pub fn new(hosts: Vec<RegisteredHost>, runtime: Handle) -> Result<Self, PortError> {
        let Some(first) = hosts.first() else {
            return Err(PortError::Invalid);
        };
        if hosts.len() > 256
            || hosts
                .iter()
                .any(|host| host.identity != *host.client.node_identity())
            || hosts
                .iter()
                .any(|host| host.identity.deployment_id != first.identity.deployment_id)
            || hosts
                .iter()
                .map(|host| host.identity.node_id.as_str())
                .collect::<BTreeSet<_>>()
                .len()
                != hosts.len()
        {
            return Err(PortError::Invalid);
        }
        Ok(Self { hosts, runtime })
    }
    pub(crate) fn client(&self, node: &NodeIdentity) -> Result<InternalClient, PortError> {
        self.hosts
            .iter()
            .find(|host| host.identity == *node)
            .map(|host| host.client.clone())
            .ok_or(PortError::Busy)
    }
    /// Registered read-only physical status, sharing the existing client budget.
    /// # Errors
    /// Unknown transport is not evidence of resource absence or VM termination.
    pub async fn status(
        &self,
        node: &NodeIdentity,
    ) -> Result<sandproof_internal::status::HostStatus, PortError> {
        self.client(node)?
            .status()
            .await
            .map_err(|_| PortError::Busy)
    }
}
impl HostPort for RegisteredHosts {
    fn frozen_lifecycle(
        &self,
        call: &sandproof_internal::frozen_lifecycle::FrozenLifecycleCall,
        deadline: Duration,
    ) -> Result<sandproof_internal::frozen_lifecycle::FrozenLifecycleReply, PortError> {
        let client = self.client(&call.intent().request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.frozen_lifecycle(call))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }

    fn branch_resume_cleanup(
        &self,
        work: &sandproof_controller_service::application::branching::BranchResumeCleanup,
        deadline: Duration,
    ) -> Result<
        Option<sandproof_controller_service::application::branching::BranchResumeCleanupReceipt>,
        PortError,
    > {
        let client = self.client(&work.resume.request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.branch_resume_cleanup(work))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }

    fn confirm_lifecycle_renewal(
        &self,
        result: &sandproof_protocol::lifecycle::RenewalConfirmation,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::ConfirmedRenewal, PortError> {
        let client = self.client(&result.request.request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.confirm_lifecycle_renewal(result))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }
    fn confirm_lifecycle_terminal(
        &self,
        result: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::ConfirmedLifecycleResult, PortError> {
        let client = self.client(&result.request.request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.confirm_lifecycle_terminal(result))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }
    fn close_lifecycle_window(
        &self,
        request: &sandproof_protocol::lifecycle::LifecycleWindowClose,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::ClosedLifecycleWindow, PortError> {
        let client = self.client(&request.terminal.request.request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.close_lifecycle_window(request))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }
    fn observe_lifecycle_unload(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::UnloadObservation, PortError> {
        self.observe_lifecycle_unload_with_wait(intent, deadline, 0)
    }
    fn observe_lifecycle_unload_with_wait(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::UnloadObservation, PortError> {
        let client = self.client(&intent.request.binding.node)?;
        let effective_wait_ms = wait_ms.min(long_poll_wait_ms(deadline));
        self.runtime.block_on(async {
            tokio::time::timeout(
                deadline,
                client.observe_lifecycle_unload_wait(intent, effective_wait_ms),
            )
            .await
            .map_err(|_| PortError::OutcomeUnknown)?
            .map_err(|_| PortError::OutcomeUnknown)
        })
    }
    fn observe_lifecycle_terminal(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::TerminalLifecycleObservation, PortError> {
        self.observe_lifecycle_terminal_with_wait(intent, deadline, 0)
    }
    fn observe_lifecycle_terminal_with_wait(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::TerminalLifecycleObservation, PortError> {
        let client = self.client(&intent.request.binding.node)?;
        let effective_wait_ms = wait_ms.min(long_poll_wait_ms(deadline));
        self.runtime.block_on(async {
            tokio::time::timeout(
                deadline,
                client.observe_lifecycle_terminal_wait(intent, effective_wait_ms),
            )
            .await
            .map_err(|_| PortError::OutcomeUnknown)?
            .map_err(|_| PortError::OutcomeUnknown)
        })
    }
    fn observe_lifecycle_create(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, PortError> {
        self.observe_lifecycle_create_with_wait(intent, deadline, 0)
    }
    fn observe_lifecycle_create_with_wait(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, PortError> {
        let client = self.client(&intent.request.binding.node)?;
        let effective_wait_ms = wait_ms.min(long_poll_wait_ms(deadline));
        self.runtime.block_on(async {
            tokio::time::timeout(
                deadline,
                client.observe_lifecycle_create_wait(intent, effective_wait_ms),
            )
            .await
            .map_err(|_| {
                crate::application::diagnostics::emit(
                    crate::application::diagnostics::Stage::CreateObservationDeadline,
                    crate::application::diagnostics::Failure::Port(PortError::Busy),
                );
                PortError::Busy
            })?
            .map_err(|error| {
                crate::application::diagnostics::emit(
                    crate::application::diagnostics::Stage::CreateObservationTransport,
                    crate::application::diagnostics::Failure::Transport(error),
                );
                PortError::Busy
            })
        })
    }
    fn observe_checkpoint_create(
        &self,
        original: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        selected: &sandproof_protocol::checkpoint::restore::RestoreRouteIdentity,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, PortError> {
        let client = self.client(&original.request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(
                deadline,
                client.observe_checkpoint_create(original, selected),
            )
            .await
            .map_err(|_| PortError::Busy)?
            .map_err(|_| PortError::Busy)
        })
    }
    fn observe_lifecycle_resume(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, PortError> {
        self.observe_lifecycle_resume_with_wait(intent, deadline, 0)
    }
    fn observe_lifecycle_resume_with_wait(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, PortError> {
        let client = self.client(&intent.request.binding.node)?;
        let effective_wait_ms = wait_ms.min(long_poll_wait_ms(deadline));
        self.runtime.block_on(async {
            tokio::time::timeout(
                deadline,
                client.observe_lifecycle_resume_wait(intent, effective_wait_ms),
            )
            .await
            .map_err(|_| {
                crate::application::diagnostics::emit(
                    crate::application::diagnostics::Stage::ResumeObservationDeadline,
                    crate::application::diagnostics::Failure::Port(PortError::Busy),
                );
                PortError::Busy
            })?
            .map_err(|error| {
                crate::application::diagnostics::emit(
                    crate::application::diagnostics::Stage::ResumeObservationTransport,
                    crate::application::diagnostics::Failure::Transport(error),
                );
                PortError::Busy
            })
        })
    }
    fn record_lifecycle(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        deadline: Duration,
    ) -> Result<sandproof_protocol::lifecycle::RecordedLifecycleIntent, PortError> {
        let client = self.client(&intent.request.binding.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.record_lifecycle(intent))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|_| PortError::OutcomeUnknown)
        })
    }

    fn promote_lifecycle(
        &self,
        call: &sandproof_internal::promote::HostPromoteCall,
        deadline: Duration,
    ) -> Result<sandproof_internal::promote::HostPromoteReply, PortError> {
        let client = self.client(&call.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.promote_lifecycle(call))
                .await
                .map_err(|_| PortError::OutcomeUnknown)?
                .map_err(|error| match error {
                    sandproof_internal::TransportError::Overloaded => PortError::Busy,
                    _ => PortError::OutcomeUnknown,
                })
        })
    }

    fn query_promote(
        &self,
        query: &sandproof_internal::promote::HostPromoteQuery,
        deadline: Duration,
    ) -> Result<sandproof_internal::promote::HostPromoteReply, PortError> {
        let client = self.client(&query.node)?;
        self.runtime.block_on(async {
            tokio::time::timeout(deadline, client.query_promote(query))
                .await
                .map_err(|_| PortError::Busy)?
                .map_err(|_| PortError::Busy)
        })
    }
}

impl crate::CheckpointSaveHost for RegisteredHosts {
    fn send_save(
        &self,
        request: &sandproof_protocol::checkpoint::host::SaveDispatch,
    ) -> Result<Option<sandproof_protocol::checkpoint::host::SaveAdoption>, PortError> {
        self.call_checkpoint_save(request, false)
    }

    fn observe_save(
        &self,
        request: &sandproof_protocol::checkpoint::host::SaveDispatch,
    ) -> Result<Option<sandproof_protocol::checkpoint::host::SaveAdoption>, PortError> {
        self.call_checkpoint_save(request, true)
    }

    fn save_outcome(
        &self,
        request: &sandproof_protocol::checkpoint::host::SaveDispatch,
        initial: bool,
    ) -> Result<Option<sandproof_protocol::checkpoint::host::SaveOutcome>, PortError> {
        let client = self.client(&request.intent.node)?;
        self.runtime
            .block_on(client.checkpoint_save_outcome(
                &sandproof_protocol::checkpoint::host::SaveCall {
                    dispatch: request.clone(),
                    observe: !initial,
                },
            ))
            .map_err(|_| PortError::OutcomeUnknown)
    }
}

impl RegisteredHosts {
    fn call_checkpoint_save(
        &self,
        request: &sandproof_protocol::checkpoint::host::SaveDispatch,
        observe: bool,
    ) -> Result<Option<sandproof_protocol::checkpoint::host::SaveAdoption>, PortError> {
        let client = self.client(&request.intent.node)?;
        self.runtime
            .block_on(
                client.checkpoint_save(&sandproof_protocol::checkpoint::host::SaveCall {
                    dispatch: request.clone(),
                    observe,
                }),
            )
            .map_err(|_| PortError::OutcomeUnknown)
    }
}

impl crate::checkpoint::CheckpointRestoreHost for RegisteredHosts {
    fn restore_activation(
        &self,
        permit: &sandproof_protocol::checkpoint::restore::RestoreActivationPermit,
        poll: sandproof_protocol::checkpoint::restore::RestorePoll,
    ) -> Result<Option<sandproof_protocol::checkpoint::restore::RestoreActivationReceipt>, PortError>
    {
        use sandproof_internal::checkpoint_restore::{
            RestoreActivationAction, RestoreActivationCall,
        };
        use sandproof_protocol::checkpoint::restore::RestorePoll;
        let client = self.client(&permit.dispatch.carrier.node)?;
        let action = match poll {
            RestorePoll::Start => RestoreActivationAction::Activate,
            RestorePoll::Observe => RestoreActivationAction::Observe,
        };
        self.runtime
            .block_on(
                client.checkpoint_restore_activation(&RestoreActivationCall {
                    permit: permit.clone(),
                    action,
                }),
            )
            .map_err(|_| PortError::OutcomeUnknown)
    }
    fn restore_ended_before_prepare(
        &self,
        dispatch: &sandproof_protocol::checkpoint::restore::RestoreDispatch,
    ) -> Result<Option<sandproof_protocol::checkpoint::restore::RestorePreparationReceipt>, PortError>
    {
        use sandproof_internal::checkpoint_restore::{
            RestorePreparationAction, RestorePreparationCall,
        };
        let client = self.client(&dispatch.carrier.node)?;
        self.runtime
            .block_on(client.checkpoint_restore(&RestorePreparationCall {
                dispatch: dispatch.clone(),
                action: RestorePreparationAction::ObserveEndedBeforePrepare,
            }))
            .map_err(|_| PortError::OutcomeUnknown)
    }

    fn finish_fenced_restore_after_terminal(
        &self,
        dispatch: &sandproof_protocol::checkpoint::restore::RestoreDispatch,
        terminal: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
    ) -> Result<Option<sandproof_protocol::checkpoint::restore::RestorePreparationReceipt>, PortError>
    {
        use sandproof_internal::checkpoint_restore::{
            RestorePreparationAction, RestorePreparationCall,
        };
        let client = self.client(&dispatch.carrier.node)?;
        self.runtime
            .block_on(client.checkpoint_restore(&RestorePreparationCall {
                dispatch: dispatch.clone(),
                action: RestorePreparationAction::FinishFencedAfterTerminal {
                    terminal: Box::new(terminal.clone()),
                },
            }))
            .map_err(|_| PortError::OutcomeUnknown)
    }

    fn finish_dispatched_restore_after_terminal(
        &self,
        dispatch: &sandproof_protocol::checkpoint::restore::RestoreDispatch,
        terminal: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        expected_prepared: Option<sandproof_protocol::lifecycle::ContentDigest>,
    ) -> Result<Option<sandproof_protocol::checkpoint::restore::RestorePreparationReceipt>, PortError>
    {
        use sandproof_internal::checkpoint_restore::{
            RestorePreparationAction, RestorePreparationCall,
        };
        let client = self.client(&dispatch.carrier.node)?;
        self.runtime
            .block_on(client.checkpoint_restore(&RestorePreparationCall {
                dispatch: dispatch.clone(),
                action: RestorePreparationAction::FinishDispatchedAfterTerminal {
                    terminal: Box::new(terminal.clone()),
                    expected_prepared,
                },
            }))
            .map_err(|_| PortError::OutcomeUnknown)
    }

    fn restore_preparation(
        &self,
        dispatch: &sandproof_protocol::checkpoint::restore::RestoreDispatch,
        poll: sandproof_protocol::checkpoint::restore::RestorePoll,
    ) -> Result<Option<sandproof_protocol::checkpoint::restore::RestorePreparationReceipt>, PortError>
    {
        use sandproof_internal::checkpoint_restore::{
            RestorePreparationAction, RestorePreparationCall,
        };
        use sandproof_protocol::checkpoint::restore::RestorePoll;
        let client = self.client(&dispatch.carrier.node)?;
        let action = match poll {
            RestorePoll::Start => RestorePreparationAction::Prepare,
            RestorePoll::Observe => RestorePreparationAction::Observe,
        };
        self.runtime
            .block_on(client.checkpoint_restore(&RestorePreparationCall {
                dispatch: dispatch.clone(),
                action,
            }))
            .map_err(|_| PortError::OutcomeUnknown)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::NodeObservationPolicy;
    use axum::body::Body;
    use axum::http::{Request, Response};
    use sandproof_internal::{
        ClientTls, DataReceiver, InternalServer, LifecycleReceiver, Limits, ReceiveError,
        RegisteredEndpoint, RejectLifecycle, ServerTls,
        cache::{CacheAvailability, CacheReceiver, CacheRequest},
        diagnostic::RejectTemplateCache,
        lifecycle::CenterPeerRegistration,
        status::{HostStatus, StatusReceiver, StatusRequest},
        template::{ValidationEvidence, ValidationReceiver, ValidationRequest},
    };
    use sandproof_protocol::{
        internal::lifecycle::{CreateBinding, Resources},
        lifecycle::{
            AcceptedLifecycleIntent, AuthenticatedCenterContext, CenterIdentity, ContentDigest,
            CreateObservation, CurrentCreateReadiness, CurrentReadyFacts, CurrentResumeReadiness,
            ExpectedSession, LifecycleAccessIdentity, LifecycleOperation, LifecycleRequest,
            OperationBinding, OperationKey, ResumeObservation, RetentionBinding,
        },
    };
    use std::sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    };
    use tokio::{net::TcpListener, sync::oneshot};

    struct RecordingReceiver {
        last_create_wait_ms: AtomicU64,
        last_resume_wait_ms: AtomicU64,
        simulate_wait: bool,
    }

    impl LifecycleReceiver for RecordingReceiver {
        async fn observe_resume(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.observe_resume_wait(intent, context, 0).await
        }

        async fn observe_resume_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.last_resume_wait_ms.store(wait_ms, Ordering::SeqCst);
            if self.simulate_wait && wait_ms > 0 {
                tokio::time::sleep(Duration::from_millis(wait_ms.min(50))).await;
            }
            Ok(ResumeObservation {
                request: intent.clone(),
                current_request: intent,
                readiness: CurrentResumeReadiness::Observed {
                    facts: CurrentReadyFacts {
                        started_at_ms: 1_000,
                        end_at_ms: 61_000,
                        max_end_at_ms: 121_000,
                        startup_deadline_ms: 10_000,
                        observed_at_ms: 1_050,
                    },
                },
            })
        }

        async fn observe_create(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
        ) -> Result<CreateObservation, ReceiveError> {
            self.observe_create_wait(intent, context, 0).await
        }

        async fn observe_create_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<CreateObservation, ReceiveError> {
            self.last_create_wait_ms.store(wait_ms, Ordering::SeqCst);
            if self.simulate_wait && wait_ms > 0 {
                tokio::time::sleep(Duration::from_millis(wait_ms.min(50))).await;
            }
            Ok(CreateObservation {
                request: intent.clone(),
                current_request: intent,
                readiness: CurrentCreateReadiness::Observed {
                    facts: CurrentReadyFacts {
                        started_at_ms: 1_000,
                        end_at_ms: 61_000,
                        max_end_at_ms: 121_000,
                        startup_deadline_ms: 10_000,
                        observed_at_ms: 1_050,
                    },
                },
                historical_create_succeeded: true,
            })
        }
    }

    struct SharedReceiver(Arc<RecordingReceiver>);
    impl LifecycleReceiver for SharedReceiver {
        async fn observe_resume(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.0.observe_resume(intent, context).await
        }
        async fn observe_resume_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.0.observe_resume_wait(intent, context, wait_ms).await
        }
        async fn observe_create(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
        ) -> Result<CreateObservation, ReceiveError> {
            self.0.observe_create(intent, context).await
        }
        async fn observe_create_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<CreateObservation, ReceiveError> {
            self.0.observe_create_wait(intent, context, wait_ms).await
        }
    }
    impl DataReceiver for SharedReceiver {
        async fn receive_data(
            &self,
            identity: LifecycleAccessIdentity,
            context: AuthenticatedCenterContext,
            request: Request<Body>,
        ) -> Response<Body> {
            RejectLifecycle
                .receive_data(identity, context, request)
                .await
        }
    }
    impl ValidationReceiver for SharedReceiver {
        async fn validation_evidence(
            &self,
            request: ValidationRequest,
            context: AuthenticatedCenterContext,
        ) -> Result<ValidationEvidence, ReceiveError> {
            RejectLifecycle.validation_evidence(request, context).await
        }
    }
    impl CacheReceiver for SharedReceiver {
        async fn cache_template(&self, _: CacheRequest) -> Result<CacheAvailability, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }
    impl StatusReceiver for SharedReceiver {
        async fn status(&self, _: StatusRequest) -> Result<HostStatus, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }

    fn test_node() -> NodeIdentity {
        NodeIdentity {
            deployment_id: "center-lp".try_into().unwrap(),
            node_id: "host-a".try_into().unwrap(),
            node_generation: 1.try_into().unwrap(),
        }
    }

    fn test_center() -> CenterIdentity {
        CenterIdentity {
            deployment: "center-lp".try_into().unwrap(),
            center: "primary".try_into().unwrap(),
        }
    }

    fn create_intent() -> AcceptedLifecycleIntent {
        AcceptedLifecycleIntent {
            center: test_center(),
            retention: RetentionBinding {
                slot: 1,
                window: 1.try_into().unwrap(),
            },
            accepted_version: 1,
            request: LifecycleRequest {
                binding: OperationBinding {
                    protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
                    node: test_node(),
                    session: "session-lp".try_into().unwrap(),
                    key: OperationKey {
                        deployment: "center-lp".try_into().unwrap(),
                        owner: "8".try_into().unwrap(),
                        window: 1.try_into().unwrap(),
                        sequence: 1.try_into().unwrap(),
                    },
                    expected: ExpectedSession::Absent,
                },
                operation: LifecycleOperation::Create {
                    create: CreateBinding {
                        template_revision: "base-r1".try_into().unwrap(),
                        template_digest: [1; 32],
                        resources: Resources {
                            instances: 1,
                            cpu: 1,
                            memory_bytes: 128 * 1024 * 1024,
                            disk_bytes: 1024 * 1024,
                        },
                        options: b"{}".to_vec(),
                        startup_deadline_ms: 10_000,
                        timeout_ms: 60_000,
                        max_lifetime_ms: 120_000,
                    },
                    target_incarnation: 1.try_into().unwrap(),
                    fork_source: None,
                },
            },
        }
    }

    fn resume_intent() -> AcceptedLifecycleIntent {
        let mut intent = create_intent();
        intent.accepted_version = 2;
        intent.request.binding.key.sequence = 2.try_into().unwrap();
        intent.request.binding.expected = ExpectedSession::Version(1);
        intent.request.operation = LifecycleOperation::Resume {
            source_incarnation: 1.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            target_incarnation: 2.try_into().unwrap(),
            manifest_digest: ContentDigest::from_sha256([2; 32]),
        };
        intent
    }

    fn setup_registered_hosts(
        rt: &tokio::runtime::Runtime,
        receiver: &Arc<RecordingReceiver>,
    ) -> (
        RegisteredHosts,
        oneshot::Sender<()>,
        tokio::task::JoinHandle<Result<(), sandproof_internal::TransportError>>,
    ) {
        let certs = crate::test_tls::certificates();
        let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
        let (addr, stop, task) = rt.block_on(async {
            let server = InternalServer::new(
                ServerTls::new(
                    certs.host.material(),
                    vec![certs.ca.der().clone()],
                    vec![certs.center.pin()],
                )
                .unwrap(),
                test_node(),
                limits,
                RejectTemplateCache::new(SharedReceiver(Arc::clone(receiver))),
            )
            .with_center_peer(
                CenterPeerRegistration::new(test_center(), test_node(), vec![certs.center.pin()])
                    .unwrap(),
            )
            .unwrap();
            let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let addr = listener.local_addr().unwrap();
            let (stop, shutdown) = oneshot::channel();
            let run = server.clone();
            let task = tokio::spawn(async move { run.serve(listener, shutdown).await });
            (addr, stop, task)
        });
        let client = InternalClient::new(
            ClientTls::new(
                certs.center.material(),
                vec![certs.ca.der().clone()],
                vec![certs.host.pin()],
            )
            .unwrap(),
            RegisteredEndpoint::new(addr, "host.test".into(), test_node()).unwrap(),
            limits,
        );
        let hosts = RegisteredHosts::new(
            vec![RegisteredHost {
                identity: test_node(),
                client,
            }],
            rt.handle().clone(),
        )
        .unwrap();
        (hosts, stop, task)
    }

    #[test]
    fn registered_hosts_observe_with_wait_respects_policy_health_window() {
        let rt = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()
            .unwrap();
        let receiver = Arc::new(RecordingReceiver {
            last_create_wait_ms: AtomicU64::new(999),
            last_resume_wait_ms: AtomicU64::new(999),
            simulate_wait: true,
        });
        let (hosts, stop, task) = setup_registered_hosts(&rt, &receiver);

        let create = create_intent();
        let resume = resume_intent();
        let budget = Duration::from_secs(4);

        // Non-wait observe_lifecycle_{create,resume} defaults to wait_ms = 0.
        hosts.observe_lifecycle_create(&create, budget).unwrap();
        assert_eq!(receiver.last_create_wait_ms.load(Ordering::SeqCst), 0);
        hosts.observe_lifecycle_resume(&resume, budget).unwrap();
        assert_eq!(receiver.last_resume_wait_ms.load(Ordering::SeqCst), 0);

        // With 600ms policy, safe_long_poll_wait_ms is 0 (no stale healthy_until risk).
        let tight_policy = NodeObservationPolicy {
            health_window_ms: 600,
            max_clock_skew_ms: 100,
        };
        assert_eq!(tight_policy.safe_long_poll_wait_ms(budget), 0);
        hosts
            .observe_lifecycle_create_with_wait(
                &create,
                budget,
                tight_policy.safe_long_poll_wait_ms(budget),
            )
            .unwrap();
        assert_eq!(receiver.last_create_wait_ms.load(Ordering::SeqCst), 0);

        // With 1000ms policy, safe_long_poll_wait_ms is 500ms and healthy_until stays valid.
        let one_sec_policy = NodeObservationPolicy {
            health_window_ms: 1_000,
            max_clock_skew_ms: 100,
        };
        let wait_ms = one_sec_policy.safe_long_poll_wait_ms(budget);
        assert_eq!(wait_ms, 500);
        let obs = hosts
            .observe_lifecycle_create_with_wait(&create, budget, wait_ms)
            .unwrap();
        assert_eq!(receiver.last_create_wait_ms.load(Ordering::SeqCst), 500);
        let CurrentCreateReadiness::Observed { facts } = obs.readiness else {
            panic!("expected Observed");
        };
        assert!(
            one_sec_policy
                .healthy_until(1_000, 1_000 + 50, facts.observed_at_ms)
                .is_some()
        );

        let obs = hosts
            .observe_lifecycle_resume_with_wait(&resume, budget, wait_ms)
            .unwrap();
        assert_eq!(receiver.last_resume_wait_ms.load(Ordering::SeqCst), 500);
        assert!(matches!(
            obs.readiness,
            CurrentResumeReadiness::Observed { .. }
        ));

        // With 5000ms policy, transport clamps wait_ms to 500ms (and below budget)
        // to avoid head-of-line blocking background reconcile rounds.
        let five_sec_policy = NodeObservationPolicy {
            health_window_ms: 5_000,
            max_clock_skew_ms: 100,
        };
        let wait_ms = five_sec_policy.safe_long_poll_wait_ms(budget);
        assert_eq!(wait_ms, 500);
        hosts
            .observe_lifecycle_resume_with_wait(&resume, budget, wait_ms)
            .unwrap();
        assert_eq!(receiver.last_resume_wait_ms.load(Ordering::SeqCst), 500);

        // Even if caller passes 9999ms directly, transport caps at long_poll_wait_ms(budget) <= 500ms.
        hosts
            .observe_lifecycle_create_with_wait(&create, budget, 9_999)
            .unwrap();
        assert_eq!(receiver.last_create_wait_ms.load(Ordering::SeqCst), 500);

        let _ = stop.send(());
        let _ = rt.block_on(task);
    }
}
