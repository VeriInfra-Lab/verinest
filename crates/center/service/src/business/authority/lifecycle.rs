//! Public lifecycle decisions remain in the original complete business CAS.
use super::{
    DiagnosticFailure, DiagnosticStage, Envelope, SharedBusinessAuthority, diagnostics,
    to_authority,
};
use crate::business::LifecycleQuery;
use crate::lifecycle_frozen::matches_frozen_create;
use crate::{LifecyclePolicy, application::authority_error};
use sandproof_api::PortError;
use sandproof_center_core::{CenterState, DecisionError, LifecycleSubmission, SessionPhase};
use sandproof_center_store::authority::AuthorityState;
use sandproof_controller_service::{
    CreateOptions,
    application::{CreateCommand, selected_policy},
};
use sandproof_protocol::{
    TenantId,
    checkpoint::host::IsolatedSaveValidation,
    lifecycle::{
        AcceptedLifecycleIntent, CreateObservation, CurrentCreateReadiness, CurrentResumeReadiness,
        LifecycleOperation, OperationKey, PublicCreateRequest, PublicDestroyRequest,
        PublicForkRequest, PublicResumeRequest, PublicSessionPhase, PublicSessionView,
        PublicUnloadRequest, ResumeObservation, SessionId, TimeoutAction,
    },
};

impl SharedBusinessAuthority {
    /// One confirmed envelope supplies lookup, expiry and the Unloaded view.
    /// The actual shared authority mutex stays held throughout; a pure no-op
    /// needs no second confirmation. A changed expiry is committed before its
    /// view escapes. Other phases retain the existing detached observation path.
    pub(crate) fn begin_lifecycle_query(
        &self,
        owner: &TenantId,
        session: &SessionId,
        now: impl FnOnce() -> Result<u64, PortError>,
    ) -> Result<LifecycleQuery, PortError> {
        let mut authority = self.0.lock().map_err(|_| {
            diagnostics::emit(
                DiagnosticStage::AuthoritySnapshotLock,
                DiagnosticFailure::Port(PortError::OutcomeUnknown),
            );
            PortError::OutcomeUnknown
        })?;
        let current = authority
            .snapshot_envelope()
            .inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::AuthoritySnapshot,
                    DiagnosticFailure::Authority(*error),
                );
            })
            .map_err(authority_error)?;
        let record = public_record(&current, owner, session)?;
        if record.phase() != SessionPhase::Unloaded {
            return Ok(LifecycleQuery::Current {
                intent: Box::new(
                    record
                        .operations()
                        .last()
                        .ok_or(PortError::OutcomeUnknown)?
                        .intent()
                        .clone(),
                ),
                phase: record.phase(),
            });
        }
        let _expiry = sandproof_center_store::DiagnosticScope::step(
            sandproof_center_store::DiagnosticStep::Expiry,
        );
        let view = (|| {
            let next = current
                .center
                .terminate_expired(now()?)
                .map_err(|error| authority_error(error.into()))?;
            if next == current.center {
                return public_view(record);
            }
            authority
                .decide(|confirmed| {
                    // The same inner mutex has remained held since confirmation.
                    let updated = confirmed.with_center(next);
                    let record = public_record(&updated, owner, session).map_err(to_authority)?;
                    let view = public_view(record).map_err(to_authority)?;
                    Ok((updated, view))
                })
                .map_err(authority_error)
        })()
        .inspect_err(|error| {
            diagnostics::emit(
                DiagnosticStage::LifecycleQueryExpiry,
                DiagnosticFailure::Port(*error),
            );
        })?;
        Ok(LifecycleQuery::Ready(view))
    }

    pub(crate) fn public_lifecycle_intent(
        &self,
        owner: &TenantId,
        session: &SessionId,
    ) -> Result<(AcceptedLifecycleIntent, SessionPhase), PortError> {
        let record = self.public_lifecycle_record(owner, session)?;
        let intent = record
            .operations()
            .last()
            .ok_or(PortError::OutcomeUnknown)?
            .intent()
            .clone();
        Ok((intent, record.phase()))
    }

    pub(crate) fn public_lifecycle_record(
        &self,
        owner: &TenantId,
        session: &SessionId,
    ) -> Result<sandproof_center_core::Sandbox, PortError> {
        let current = self.snapshot()?;
        Ok(public_record(&current, owner, session)?.clone())
    }
    pub(super) fn accept_bound_destroy(
        &self,
        original: &AcceptedLifecycleIntent,
    ) -> Result<AcceptedLifecycleIntent, sandproof_center_store::authority::AuthorityError> {
        let mut authority = self
            .0
            .lock()
            .map_err(|_| sandproof_center_store::authority::AuthorityError::RecoveryRequired)?;
        authority.snapshot_envelope()?;
        authority.decide(|current| {
            let binding = &original.request.binding;
            let record = current
                .center
                .lifecycle_session(&binding.key.owner, &binding.session)
                .ok_or(DecisionError::NotFound)?;
            if record
                .operations()
                .first()
                .is_none_or(|first| first.intent() != original)
            {
                return Err(DecisionError::Conflict.into());
            }
            let prior = record
                .operations()
                .last()
                .ok_or(DecisionError::Invalid)?
                .intent();
            if record.terminating() {
                return Ok((current.clone(), prior.clone()));
            }
            let submission = LifecycleSubmission::Destroy {
                key: current.center.next_sdk_operation_key(&binding.key.owner)?,
                session: binding.session.clone(),
                expected_version: prior.accepted_version,
            };
            let (center, intent) =
                current
                    .center
                    .accept_lifecycle(&binding.key.owner, &submission, 0)?;
            Ok((current.with_center(center), intent))
        })
    }
    /// # Errors
    /// Public owner/visibility, current version and key allocation share one CAS.
    pub(super) fn accept_sdk_followup(
        &self,
        owner: &TenantId,
        sandbox: &sandproof_protocol::SandboxId,
        renewal: Option<(u64, bool)>,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, sandproof_center_store::authority::AuthorityError> {
        let mut authority = self
            .0
            .lock()
            .map_err(|_| sandproof_center_store::authority::AuthorityError::RecoveryRequired)?;
        authority.snapshot_envelope()?;
        authority.decide(|current| {
            if current.metadata.private_sandboxes().contains(sandbox) {
                return Err(DecisionError::NotFound.into());
            }
            let session = SessionId::from_protocol_id(sandbox.clone());
            let record = current
                .center
                .lifecycle_session(owner, &session)
                .ok_or(DecisionError::NotFound)?;
            let prior = record
                .operations()
                .last()
                .ok_or(DecisionError::Invalid)?
                .intent();
            if renewal.is_none() && record.terminating() {
                return Ok((current.clone(), prior.clone()));
            }
            let key = current.center.next_sdk_operation_key(owner)?;
            let submission = match renewal {
                Some((timeout_secs, extend_only)) => LifecycleSubmission::Renew {
                    key,
                    session,
                    expected_version: prior.accepted_version,
                    timeout_secs,
                    extend_only,
                },
                None => LifecycleSubmission::Destroy {
                    key,
                    session,
                    expected_version: prior.accepted_version,
                },
            };
            let (center, intent) = current
                .center
                .accept_lifecycle(owner, &submission, now_ms)?;
            Ok((current.with_center(center), intent))
        })
    }

    /// Persist termination without waiting for any host operation. Exact
    /// replay returns the same intent; unknown CAS never means no effect.
    /// # Errors
    /// Owner, full input, expected version, window and authority must match.
    pub fn accept_public_destroy(
        &self,
        owner: &TenantId,
        session: SessionId,
        request: &PublicDestroyRequest,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        check_public_window(request.window)?;
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let submission = LifecycleSubmission::Destroy {
                    key: key(&current.center, owner, request.window, request.sequence),
                    session,
                    expected_version: request.expected_version,
                };
                if current.metadata.has_training_key(submission.key()) {
                    return Err(DecisionError::Conflict.into());
                }
                let (next, intent) = current.center.accept_lifecycle(owner, &submission, 0)?;
                Ok((current.with_center(next), intent))
            })
            .map_err(authority_error)
    }

    /// # Errors
    /// Replays confirm the original full input before the current policy/clock.
    /// New requests check the protected descriptor in the SAME envelope as CAS.
    pub fn accept_public_create(
        &self,
        owner: &TenantId,
        request: &PublicCreateRequest,
        policy: LifecyclePolicy,
        now: impl FnOnce() -> Result<u64, PortError>,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        check_public_window(request.window)?;
        let parameters = if let Some(idle_policy) = request.idle_policy {
            let mut options: CreateOptions = serde_json::from_slice(&request.parameters.options)
                .map_err(|_| PortError::Invalid)?;
            if let Some(existing) = options.idle_policy
                && existing != idle_policy
            {
                return Err(PortError::Conflict);
            }
            options.idle_policy = Some(idle_policy);
            let mut updated = request.parameters.clone();
            updated.options = serde_json::to_vec(&options).map_err(|_| PortError::Invalid)?;
            updated
        } else {
            request.parameters.clone()
        };
        self.accept_create_from(
            owner,
            &parameters,
            policy,
            now,
            CreateKeySource::Explicit(request.window, request.sequence),
        )
    }

    /// SDK inputs have no caller replay key. Allocate only in this same
    /// authoritative CAS; subsequent internal work keeps the accepted key.
    /// # Errors
    /// The same descriptor/policy/capacity checks as explicit creation apply.
    pub fn accept_sdk_create(
        &self,
        owner: &TenantId,
        parameters: &sandproof_protocol::lifecycle::CreateParameters,
        policy: LifecyclePolicy,
        now: impl FnOnce() -> Result<u64, PortError>,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        self.accept_create_from(
            owner,
            parameters,
            policy,
            now,
            CreateKeySource::AllocatedSdk,
        )
    }

    fn accept_create_from(
        &self,
        owner: &TenantId,
        parameters: &sandproof_protocol::lifecycle::CreateParameters,
        policy: LifecyclePolicy,
        now: impl FnOnce() -> Result<u64, PortError>,
        source: CreateKeySource,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let submission = LifecycleSubmission::Create {
                    key: match source {
                        CreateKeySource::Explicit(window, sequence) => {
                            key(&current.center, owner, window, sequence)
                        }
                        CreateKeySource::AllocatedSdk => {
                            current.center.next_sdk_operation_key(owner)?
                        }
                    },
                    parameters: parameters.clone(),
                };
                if current.metadata.has_training_key(submission.key()) {
                    return Err(DecisionError::Conflict.into());
                }
                if let Some(intent) = current.center.replay_lifecycle(owner, &submission)? {
                    return Ok((current.clone(), intent));
                }
                validate_create_parameters(current, owner, parameters, policy)?;
                let (center, intent) = current.center.accept_lifecycle(
                    owner,
                    &submission,
                    now().map_err(to_authority)?,
                )?;
                Ok((current.with_center(center), intent))
            })
            .map_err(authority_error)
    }

    /// Accept a single-layer Mode 1 live fork from a committed `Unloaded`
    /// parent session. Replay precedes current parent phase/version checks.
    ///
    /// # Errors
    /// Rejects invalid window/options/policy, missing/foreign parent, stale
    /// `expected_parent_version`, non-`Unloaded` parent, unreachable node, or
    /// insufficient node/tenant capacity.
    pub fn accept_public_fork(
        &self,
        owner: &TenantId,
        parent_session: SessionId,
        request: &PublicForkRequest,
        policy: LifecyclePolicy,
        now: impl FnOnce() -> Result<u64, PortError>,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        check_public_window(request.window)?;
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(parent_session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let fork_key = key(&current.center, owner, request.window, request.sequence);
                if current.metadata.has_training_key(&fork_key) {
                    return Err(DecisionError::Conflict.into());
                }
                let request_digest = Some(fork_request_digest(request)?);
                if let Some(existing) = current.center.sandboxes().iter().find_map(|record| {
                    record
                        .operations()
                        .iter()
                        .find(|op| op.intent().request.binding.key == fork_key)
                }) {
                    if let Some(parent) = current.center.lifecycle_session(owner, &parent_session) {
                        let parent_params = parent_create_parameters(parent)?;
                        let merged = merge_fork_parameters(parent_params, request)?;
                        let submission = LifecycleSubmission::Fork {
                            key: fork_key,
                            parent_session: parent_session.clone(),
                            expected_parent_version: request.expected_parent_version,
                            parameters: merged,
                            request_digest,
                        };
                        if let Some(intent) = current.center.replay_lifecycle(owner, &submission)? {
                            return Ok((current.clone(), intent));
                        }
                        return Err(DecisionError::Conflict.into());
                    }
                    // Parent has already been cleaned and pruned: require exact
                    // canonical request digest match against the saved fork.
                    return replay_fork_without_parent(existing, &parent_session, request)
                        .map(|intent| (current.clone(), intent))
                        .map_err(Into::into);
                }
                let parent = current
                    .center
                    .lifecycle_session(owner, &parent_session)
                    .ok_or(DecisionError::NotFound)?;
                let parent_params = parent_create_parameters(parent)?;
                let parameters = merge_fork_parameters(parent_params, request)?;
                validate_create_parameters(current, owner, &parameters, policy)?;
                let submission = LifecycleSubmission::Fork {
                    key: fork_key,
                    parent_session,
                    expected_parent_version: request.expected_parent_version,
                    parameters,
                    request_digest,
                };
                let (center, intent) = current.center.accept_lifecycle(
                    owner,
                    &submission,
                    now().map_err(to_authority)?,
                )?;
                Ok((current.with_center(center), intent))
            })
            .map_err(authority_error)
    }

    /// # Errors
    /// Return a confirmed full replay before any new host observation.
    pub fn replay_public_unload(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
    ) -> Result<Option<AcceptedLifecycleIntent>, PortError> {
        self.replay_public_unload_in_scope(owner, session, request, &[])
    }

    pub(crate) fn replay_public_unload_in_scope(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        scope: &[IsolatedSaveValidation],
    ) -> Result<Option<AcceptedLifecycleIntent>, PortError> {
        check_public_window(request.window)?;
        let current = self.snapshot()?;
        if current
            .metadata
            .private_sandboxes()
            .contains(session.as_protocol_id())
        {
            return Err(PortError::NotFound);
        }
        let replay = current
            .center
            .replay_lifecycle(
                owner,
                &LifecycleSubmission::Unload {
                    key: key(&current.center, owner, request.window, request.sequence),
                    session: session.clone(),
                    expected_version: request.expected_version,
                },
            )
            .map_err(|error| authority_error(error.into()))?;
        if replay.is_some() {
            return Ok(replay);
        }
        let freeze_branches = scope.iter().any(|scope| {
            current
                .center
                .lifecycle_session(owner, session)
                .and_then(|record| record.operations().first())
                .is_some_and(|record| matches_frozen_create(scope, owner, record.intent()))
        });
        let blocked = if freeze_branches {
            current.metadata.checkpoint_blocks_session(owner, session)
        } else {
            blocks_public_unload(&current, owner, session)
        };
        if blocked {
            return Err(PortError::Conflict);
        }
        Ok(None)
    }

    /// # Errors
    /// A new unload requires the same call's current observation. Its original
    /// Create and the new intent are rechecked and saved by one business CAS.
    pub fn accept_public_unload(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        observation: &CreateObservation,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        self.accept_public_unload_inner(owner, session, request, observation, now_ms, false)
    }

    /// Accept the original Unload and freeze its exact active members together.
    ///
    /// # Errors
    /// For use by the protected whole-machine adapter. Unfinished branches,
    /// checkpoint work, changed observations or an unknown CAS keep the gate shut.
    pub fn accept_frozen_branch_unload(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        observation: &CreateObservation,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        self.accept_public_unload_inner(owner, session, request, observation, now_ms, true)
    }

    fn accept_public_unload_inner(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        observation: &CreateObservation,
        now_ms: u64,
        freeze_branches: bool,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        check_public_window(request.window)?;
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let submission = LifecycleSubmission::Unload {
                    key: key(&current.center, owner, request.window, request.sequence),
                    session: session.clone(),
                    expected_version: request.expected_version,
                };
                if current.metadata.has_training_key(submission.key()) {
                    return Err(DecisionError::Conflict.into());
                }
                if let Some(intent) = current.center.replay_lifecycle(owner, &submission)? {
                    return Ok((current.clone(), intent));
                }
                let blocked = if freeze_branches {
                    current.metadata.checkpoint_blocks_session(owner, session)
                } else {
                    blocks_public_unload(current, owner, session)
                };
                if blocked {
                    return Err(DecisionError::Conflict.into());
                }
                let CurrentCreateReadiness::Observed { facts } = &observation.readiness else {
                    return Err(DecisionError::Unavailable.into());
                };
                if observation.request.request.binding.key.owner != *owner
                    || &observation.request.request.binding.session != session
                    || now_ms >= facts.end_at_ms
                {
                    return Err(DecisionError::Stale.into());
                }
                let observed = current
                    .center
                    .accept_lifecycle_create_observation(observation)?;
                let (next, intent) = observed.accept_lifecycle(owner, &submission, now_ms)?;
                let next = current.with_center(next);
                if freeze_branches {
                    super::branch_restore::freeze_unload(next, intent)
                } else {
                    Ok((next, intent))
                }
            })
            .map_err(authority_error)
    }

    /// # Errors
    /// Material, source and target identities come only from the original
    /// Unloaded record in this same CAS, never from public input.
    pub fn accept_public_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicResumeRequest,
        now: impl FnOnce() -> Result<u64, PortError>,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        check_public_window(request.window)?;
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let submission = LifecycleSubmission::Resume {
                    key: key(&current.center, owner, request.window, request.sequence),
                    session: session.clone(),
                    expected_version: request.expected_version,
                };
                if current.metadata.has_training_key(submission.key()) {
                    return Err(DecisionError::Conflict.into());
                }
                if let Some(intent) = current.center.replay_lifecycle(owner, &submission)? {
                    return Ok((current.clone(), intent));
                }
                let (next, intent) = current.center.accept_lifecycle(
                    owner,
                    &submission,
                    now().map_err(to_authority)?,
                )?;
                Ok((current.with_center(next), intent))
            })
            .map_err(authority_error)
    }

    /// # Errors
    /// A second Unload is bound to the current resumed execution and lifetime,
    /// not the historical first Create. The original replay still comes first.
    pub fn accept_public_resumed_unload(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        observation: &sandproof_protocol::lifecycle::ResumeObservation,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        self.accept_public_resumed_unload_inner(owner, session, request, observation, now_ms, false)
    }

    /// Accept the original Unload and freeze its exact active members together.
    ///
    /// # Errors
    /// For use by the protected whole-machine adapter. Unfinished branches,
    /// checkpoint work, changed observations or an unknown CAS keep the gate shut.
    pub fn accept_frozen_branch_resumed_unload(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        observation: &sandproof_protocol::lifecycle::ResumeObservation,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        self.accept_public_resumed_unload_inner(owner, session, request, observation, now_ms, true)
    }

    fn accept_public_resumed_unload_inner(
        &self,
        owner: &TenantId,
        session: &SessionId,
        request: &PublicUnloadRequest,
        observation: &sandproof_protocol::lifecycle::ResumeObservation,
        now_ms: u64,
        freeze_branches: bool,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        check_public_window(request.window)?;
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let submission = LifecycleSubmission::Unload {
                    key: key(&current.center, owner, request.window, request.sequence),
                    session: session.clone(),
                    expected_version: request.expected_version,
                };
                if current.metadata.has_training_key(submission.key()) {
                    return Err(DecisionError::Conflict.into());
                }
                if let Some(intent) = current.center.replay_lifecycle(owner, &submission)? {
                    return Ok((current.clone(), intent));
                }
                let blocked = if freeze_branches {
                    current.metadata.checkpoint_blocks_session(owner, session)
                } else {
                    blocks_public_unload(current, owner, session)
                };
                if blocked {
                    return Err(DecisionError::Conflict.into());
                }
                let sandproof_protocol::lifecycle::CurrentResumeReadiness::Observed { facts } =
                    &observation.readiness
                else {
                    return Err(DecisionError::Unavailable.into());
                };
                if observation.request.request.binding.key.owner != *owner
                    || &observation.request.request.binding.session != session
                    || now_ms >= facts.end_at_ms
                {
                    return Err(DecisionError::Stale.into());
                }
                super::branch_restore::guard_resume_publication(current, observation)?;
                let observed = current
                    .center
                    .accept_lifecycle_resume_observation(observation)?;
                let (next, intent) = observed.accept_lifecycle(owner, &submission, now_ms)?;
                let next = current.with_center(next);
                if freeze_branches {
                    super::branch_restore::freeze_unload(next, intent)
                } else {
                    Ok((next, intent))
                }
            })
            .map_err(authority_error)
    }

    /// Internal idle-timeout enforcement triggered by an authenticated host
    /// status candidate. Strict CAS (`expected_version`) prevents racing with a
    /// concurrent user `Destroy`.
    ///
    /// # Errors
    /// Rejects non-`Running`, stale versions, mismatched policy/action,
    /// branch-blocked unloads, or stale host observations.
    #[allow(clippy::too_many_arguments)]
    pub fn accept_internal_idle_action(
        &self,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
        action: TimeoutAction,
        observation: Option<&CreateObservation>,
        resumed_obs: Option<&ResumeObservation>,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let record = current
                    .center
                    .lifecycle_session(owner, session)
                    .ok_or(DecisionError::NotFound)?;
                if record.terminating() || record.phase() != SessionPhase::Running {
                    return Err(DecisionError::Conflict.into());
                }
                let prior = record
                    .operations()
                    .last()
                    .ok_or(DecisionError::Invalid)?
                    .intent();
                if prior.accepted_version != expected_version {
                    return Err(DecisionError::Stale.into());
                }
                let first = record
                    .operations()
                    .first()
                    .ok_or(DecisionError::Invalid)?
                    .intent();
                let LifecycleOperation::Create { create, .. } = &first.request.operation else {
                    return Err(DecisionError::Invalid.into());
                };
                let options: CreateOptions =
                    serde_json::from_slice(&create.options).map_err(|_| DecisionError::Invalid)?;
                let Some(policy) = options.idle_policy else {
                    return Err(DecisionError::Conflict.into());
                };
                if policy.idle_timeout_ms == 0 || policy.on_timeout != action {
                    return Err(DecisionError::Conflict.into());
                }

                match action {
                    TimeoutAction::Pause => {
                        if blocks_public_unload(current, owner, session) {
                            return Err(DecisionError::Conflict.into());
                        }
                        let observed = observe_idle_unload_state(
                            current,
                            record,
                            owner,
                            session,
                            observation,
                            resumed_obs,
                            now_ms,
                        )?;
                        let submission = LifecycleSubmission::Unload {
                            key: observed.next_sdk_operation_key(owner)?,
                            session: session.clone(),
                            expected_version,
                        };
                        let (next, intent) =
                            observed.accept_lifecycle(owner, &submission, now_ms)?;
                        Ok((current.with_center(next), intent))
                    }
                    TimeoutAction::Destroy => {
                        let submission = LifecycleSubmission::Destroy {
                            key: current.center.next_sdk_operation_key(owner)?,
                            session: session.clone(),
                            expected_version,
                        };
                        let (next, intent) =
                            current
                                .center
                                .accept_lifecycle(owner, &submission, now_ms)?;
                        Ok((current.with_center(next), intent))
                    }
                }
            })
            .map_err(authority_error)
    }

    /// Internal auto-resume triggered by an authenticated data-plane request.
    ///
    /// # Errors
    /// Requires `Unloaded` phase, non-terminating record, matching CAS version,
    /// `idle_policy.auto_resume == true`, and sufficient node execution headroom.
    pub fn accept_internal_auto_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        let mut authority = self.0.lock().map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .private_sandboxes()
                    .contains(session.as_protocol_id())
                {
                    return Err(DecisionError::NotFound.into());
                }
                let record = current
                    .center
                    .lifecycle_session(owner, session)
                    .ok_or(DecisionError::NotFound)?;
                if record.terminating() || record.phase() != SessionPhase::Unloaded {
                    return Err(DecisionError::Conflict.into());
                }
                let prior = record
                    .operations()
                    .last()
                    .ok_or(DecisionError::Invalid)?
                    .intent();
                if prior.accepted_version != expected_version {
                    return Err(DecisionError::Stale.into());
                }
                let first = record
                    .operations()
                    .first()
                    .ok_or(DecisionError::Invalid)?
                    .intent();
                let LifecycleOperation::Create { create, .. } = &first.request.operation else {
                    return Err(DecisionError::Invalid.into());
                };
                let options: CreateOptions =
                    serde_json::from_slice(&create.options).map_err(|_| DecisionError::Invalid)?;
                if !options.idle_policy.is_some_and(|policy| policy.auto_resume) {
                    return Err(DecisionError::Conflict.into());
                }
                let submission = LifecycleSubmission::Resume {
                    key: current.center.next_sdk_operation_key(owner)?,
                    session: session.clone(),
                    expected_version,
                };
                let (next, intent) = current
                    .center
                    .accept_lifecycle(owner, &submission, now_ms)?;
                Ok((current.with_center(next), intent))
            })
            .map_err(authority_error)
    }

    /// # Errors
    /// Fresh original authority, full owner and full session are mandatory.
    pub fn query_public_lifecycle(
        &self,
        owner: &TenantId,
        session: &SessionId,
    ) -> Result<PublicSessionView, PortError> {
        let record = self.public_lifecycle_record(owner, session)?;
        public_view(&record)
    }

    pub(crate) fn public_lifecycle_auto_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
    ) -> bool {
        self.public_lifecycle_record(owner, session)
            .is_ok_and(|record| sandbox_auto_resume(&record))
    }

    pub(crate) fn parent_fork_resources(
        &self,
        owner: &TenantId,
        parent_session: &SessionId,
    ) -> Option<sandproof_protocol::internal::lifecycle::Resources> {
        let state = self.snapshot().ok()?;
        let parent = state.center.lifecycle_session(owner, parent_session)?;
        parent_create_parameters(parent)
            .ok()
            .map(|params| params.resources)
    }
}

fn observe_idle_unload_state(
    current: &Envelope,
    record: &sandproof_center_core::Sandbox,
    owner: &TenantId,
    session: &SessionId,
    observation: Option<&CreateObservation>,
    resumed_obs: Option<&ResumeObservation>,
    now_ms: u64,
) -> Result<CenterState, sandproof_center_store::authority::AuthorityError> {
    match (observation, resumed_obs) {
        (Some(_), Some(_)) => Err(DecisionError::Invalid.into()),
        (Some(obs), None) => {
            let CurrentCreateReadiness::Observed { facts } = &obs.readiness else {
                return Err(DecisionError::Unavailable.into());
            };
            if obs.request.request.binding.key.owner != *owner
                || &obs.request.request.binding.session != session
                || now_ms >= facts.end_at_ms
                || now_ms >= facts.max_end_at_ms
            {
                return Err(DecisionError::Stale.into());
            }
            Ok(current.center.accept_lifecycle_create_observation(obs)?)
        }
        (None, Some(obs)) => {
            let CurrentResumeReadiness::Observed { facts } = &obs.readiness else {
                return Err(DecisionError::Unavailable.into());
            };
            if obs.request.request.binding.key.owner != *owner
                || &obs.request.request.binding.session != session
                || now_ms >= facts.end_at_ms
                || now_ms >= facts.max_end_at_ms
            {
                return Err(DecisionError::Stale.into());
            }
            super::branch_restore::guard_resume_publication(current, obs)?;
            Ok(current.center.accept_lifecycle_resume_observation(obs)?)
        }
        (None, None) => {
            let facts = record.current_running().ok_or(DecisionError::Unavailable)?;
            if now_ms >= facts.end_at_ms || now_ms >= facts.max_end_at_ms {
                return Err(DecisionError::Stale.into());
            }
            Ok(current.center.clone())
        }
    }
}

fn blocks_public_unload(current: &Envelope, owner: &TenantId, session: &SessionId) -> bool {
    if current.metadata.checkpoint_blocks_session(owner, session) {
        return true;
    }
    let Some(batches) = &current.metadata.branch_batches else {
        return false;
    };
    let Some(original) = current
        .center
        .lifecycle_session(owner, session)
        .and_then(|record| record.operations().first())
    else {
        return false;
    };
    let LifecycleOperation::Create { create, .. } = &original.intent().request.operation else {
        return false;
    };
    // Native training parents have a private checkpoint device that the
    // ordinary whole-VM restore path does not reconstruct.
    batches.templates().contains(&create.template_revision) || batches.blocks_parent_unload(session)
}

fn public_record<'a>(
    current: &'a Envelope,
    owner: &TenantId,
    session: &SessionId,
) -> Result<&'a sandproof_center_core::Sandbox, PortError> {
    if current
        .metadata
        .private_sandboxes()
        .contains(session.as_protocol_id())
    {
        return Err(PortError::NotFound);
    }
    current
        .center
        .lifecycle_session(owner, session)
        .ok_or(PortError::NotFound)
}

pub(crate) fn sandbox_auto_resume(record: &sandproof_center_core::Sandbox) -> bool {
    let Some(first) = record.operations().first() else {
        return false;
    };
    let LifecycleOperation::Create { create, .. } = &first.intent().request.operation else {
        return false;
    };
    serde_json::from_slice::<CreateOptions>(&create.options)
        .ok()
        .and_then(|options| options.idle_policy)
        .is_some_and(|policy| policy.auto_resume)
}

/// Pure projection; callers must supply their same-operation confirmed state.
fn public_view(record: &sandproof_center_core::Sandbox) -> Result<PublicSessionView, PortError> {
    let current = record
        .operations()
        .last()
        .ok_or(PortError::OutcomeUnknown)?
        .intent();
    let phase = match record.phase() {
        SessionPhase::Creating => PublicSessionPhase::Creating,
        // The ledger retains a historical Ready. A current publishable
        // Running needs the original host observation provider, still
        // absent here. A new query timestamp cannot supply that evidence.
        SessionPhase::Running => return Err(PortError::Busy),
        SessionPhase::Renewing => PublicSessionPhase::Renewing,
        SessionPhase::Unloading => PublicSessionPhase::Unloading,
        SessionPhase::Unloaded => PublicSessionPhase::Unloaded,
        SessionPhase::Resuming => PublicSessionPhase::Resuming,
        SessionPhase::StateLost => PublicSessionPhase::StateLost,
        SessionPhase::Terminating => PublicSessionPhase::Terminating,
        SessionPhase::Cleaned => PublicSessionPhase::Cleaned,
    };
    Ok(PublicSessionView {
        session: current.request.binding.session.clone(),
        operation: current.request.binding.key.clone(),
        current_version: current.accepted_version,
        phase,
        unload_outcome: record
            .operations()
            .last()
            .and_then(|operation| operation.unloaded())
            .map(|observation| observation.outcome.clone())
            .or_else(|| {
                matches!(current.request.operation, LifecycleOperation::Unload { .. })
                    .then_some(sandproof_protocol::lifecycle::UnloadOutcome::Pending)
            }),
        create_refusal: record
            .operations()
            .first()
            .and_then(sandproof_center_core::LifecycleOperationRecord::create_refusal),
        auto_resume: sandbox_auto_resume(record),
    })
}

#[derive(Clone, Copy)]
enum CreateKeySource {
    Explicit(
        sandproof_protocol::lifecycle::RequestWindowId,
        sandproof_protocol::lifecycle::RequestSequence,
    ),
    AllocatedSdk,
}

fn parent_create_parameters(
    parent: &sandproof_center_core::Sandbox,
) -> Result<&sandproof_protocol::lifecycle::CreateParameters, DecisionError> {
    let first = parent.operations().first().ok_or(DecisionError::Invalid)?;
    match first.submission() {
        LifecycleSubmission::Create { parameters, .. }
        | LifecycleSubmission::Fork { parameters, .. } => Ok(parameters),
        _ => Err(DecisionError::Invalid),
    }
}

fn merge_fork_parameters(
    parent_params: &sandproof_protocol::lifecycle::CreateParameters,
    request: &PublicForkRequest,
) -> Result<sandproof_protocol::lifecycle::CreateParameters, DecisionError> {
    let mut params = parent_params.clone();
    if let Some(timeout_ms) = request.timeout_ms {
        params.timeout_ms = timeout_ms;
    }
    if let Some(max_lifetime_ms) = request.max_lifetime_ms {
        params.max_lifetime_ms = max_lifetime_ms;
    }
    if let Some(startup_timeout_ms) = request.startup_timeout_ms {
        params.startup_timeout_ms = startup_timeout_ms;
    }
    if request.env_vars.is_some() || request.metadata.is_some() || request.idle_policy.is_some() {
        let mut options: CreateOptions =
            serde_json::from_slice(&params.options).map_err(|_| DecisionError::Invalid)?;
        if let Some(env_vars) = &request.env_vars {
            for (k, v) in env_vars {
                options.env_vars.insert(k.clone(), v.clone());
            }
        }
        if let Some(metadata) = &request.metadata {
            for (k, v) in metadata {
                options.metadata.insert(k.clone(), v.clone());
            }
        }
        if let Some(idle_policy) = request.idle_policy {
            options.idle_policy = Some(idle_policy);
        }
        params.options = serde_json::to_vec(&options).map_err(|_| DecisionError::Invalid)?;
    }
    Ok(params)
}

fn fork_request_digest(request: &PublicForkRequest) -> Result<[u8; 32], DecisionError> {
    use sha2::{Digest as _, Sha256};
    let encoded = serde_json::to_vec(request).map_err(|_| DecisionError::Invalid)?;
    Ok(Sha256::digest(encoded).into())
}

fn replay_fork_without_parent(
    existing: &sandproof_center_core::LifecycleOperationRecord,
    parent_session: &SessionId,
    request: &PublicForkRequest,
) -> Result<AcceptedLifecycleIntent, DecisionError> {
    let LifecycleSubmission::Fork {
        parent_session: orig_parent,
        expected_parent_version: orig_version,
        request_digest: orig_digest,
        ..
    } = existing.submission()
    else {
        return Err(DecisionError::Conflict);
    };
    let digest = fork_request_digest(request)?;
    if orig_parent != parent_session
        || *orig_version != request.expected_parent_version
        || *orig_digest != Some(digest)
    {
        return Err(DecisionError::Conflict);
    }
    Ok(existing.intent().clone())
}

fn validate_create_parameters(
    current: &Envelope,
    owner: &TenantId,
    parameters: &sandproof_protocol::lifecycle::CreateParameters,
    policy: LifecyclePolicy,
) -> Result<(), sandproof_center_store::authority::AuthorityError> {
    let template = current
        .metadata
        .bound(&parameters.template_revision, &parameters.template_digest)
        .map_err(to_authority)?;
    let descriptor = current
        .metadata
        .artifact_binding(&parameters.template_revision, &parameters.template_digest)
        .map_err(to_authority)?;
    let owner_number = owner
        .as_str()
        .parse::<u64>()
        .map_err(|_| DecisionError::Invalid)?;
    if descriptor
        .owner
        .is_some_and(|registered| registered != owner_number)
        || current.metadata.builder_revision() == Some(&parameters.template_revision)
    {
        return Err(DecisionError::NotFound.into());
    }
    let shape = template.resources();
    let millis = |seconds: u64| {
        sandproof_protocol::numeric::seconds_to_milliseconds(seconds).ok_or(DecisionError::Invalid)
    };
    if !policy.is_valid()
        || parameters.startup_timeout_ms > millis(policy.startup_timeout_secs)?
        || parameters.timeout_ms > millis(policy.max_timeout_secs)?
        || parameters.max_lifetime_ms > millis(policy.max_lifetime_secs)?
        || parameters.resources.instances != 1
        || parameters.resources.cpu != u64::from(shape.cpu_count)
        || parameters.resources.memory_bytes != shape.host_memory_bytes
        || parameters.resources.disk_bytes != shape.disk_bytes
    {
        return Err(DecisionError::Invalid.into());
    }
    let options: CreateOptions =
        serde_json::from_slice(&parameters.options).map_err(|_| DecisionError::Invalid)?;
    if options.template.is_some()
        || options.validate().is_err()
        || options
            .metadata
            .keys()
            .any(|key| key.starts_with("_sandproof_"))
    {
        return Err(DecisionError::Invalid.into());
    }
    let networking = options.networking.as_ref();
    let command = CreateCommand {
        template_id: template.template_id().to_owned(),
        timeout: None,
        allow_internet_access: networking.and_then(|n| n.allow_internet_access),
        network: networking.and_then(|n| n.network.clone()),
        metadata: None,
        env_vars: None,
        idle_policy: options.idle_policy,
    };
    if selected_policy(&command).map_err(to_authority)?
        != sandbox_controller_core::NetworkPolicy::DenyAll
        && !policy.public_ipv4_enabled
    {
        return Err(DecisionError::Invalid.into());
    }
    Ok(())
}

fn check_public_window(
    window: sandproof_protocol::lifecycle::RequestWindowId,
) -> Result<(), PortError> {
    if window.get().is_multiple_of(2) {
        Err(PortError::Invalid)
    } else {
        Ok(())
    }
}

fn key(
    center: &CenterState,
    owner: &TenantId,
    window: sandproof_protocol::lifecycle::RequestWindowId,
    sequence: sandproof_protocol::lifecycle::RequestSequence,
) -> OperationKey {
    OperationKey {
        deployment: center.deployment().clone(),
        owner: owner.clone(),
        window,
        sequence,
    }
}
