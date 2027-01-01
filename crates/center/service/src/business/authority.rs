//! One authority handle for lifecycle and metadata, using the original CAS.
use super::{
    LocalValidationBinding, RegistryMetadata, ValidationAdmission, ValidationLink,
    ValidationSettlement,
};
use crate::application::diagnostics::{
    self, Failure as DiagnosticFailure, Stage as DiagnosticStage,
};
use crate::{AuthorityPort, application::authority_error};
use sandproof_api::{PortError, TemplateView};
use sandproof_center_core::{
    CenterState, DecisionError, LifecycleOperationRecord, LifecycleSubmission,
};
use sandproof_center_store::{
    ControlState as _,
    authority::{AuthorityError, AuthorityState, BatchDecision, CenterAuthority},
    business::{BusinessEnvelope, BusinessMetadata},
};
use sandproof_controller_service::template_registry::{
    Publication, PublicationFailure, PublicationState, ValidationCertificate, ValidationEvidence,
};
use sandproof_internal::template::ValidationRequest;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CreateParameters, LifecycleOperation, TerminalLifecycleObservation,
};
use sandproof_protocol::{ResourceId, SandboxId, TenantId, internal::NodeIdentity};
use std::sync::Arc;
mod batch;
mod branch_restore;
mod branching;
mod checkpoint;
mod historical_fork;
pub use historical_fork::{HistoricalForkObservation, HistoricalForkProvision};
mod lifecycle;

type Envelope = BusinessEnvelope<RegistryMetadata>;
type Authority = CenterAuthority<Envelope>;
fn cache_has_lifecycle_users(
    current: &Envelope,
    item: &sandproof_internal::cache::CacheAvailability,
) -> bool {
    let batches = current.metadata.branch_batches.as_ref();
    if batches.is_some_and(|batches| {
        batches.batches().iter().any(|batch| {
            let (key, identity, _) = batch.recorded_plan();
            batch.reserved() != 0
                && current
                    .center
                    .lifecycle_session(&key.owner, &identity.parent)
                    .is_none()
        })
    }) {
        // Older branch history may have no recoverable parent placement.
        return true;
    }
    current.center.sandboxes().iter().any(|session| {
        let mut operations = session.operations().iter();
        let Some(first) = operations.next().map(LifecycleOperationRecord::intent) else {
            return true;
        };
        if first.request.binding.node != item.node
            && !operations.any(|operation| operation.intent().request.binding.node == item.node)
        {
            return false;
        }
        if session.released()
            && !batches.is_some_and(|batches| {
                batches.batches().iter().any(|batch| {
                    let (key, identity, _) = batch.recorded_plan();
                    key.owner == first.request.binding.key.owner
                        && identity.parent == first.request.binding.session
                        && batch.reserved() != 0
                })
            })
        {
            return false;
        }
        match &first.request.operation {
            LifecycleOperation::Create { create, .. } => {
                create.template_revision == item.revision || create.template_digest == item.digest
            }
            _ => true,
        }
    })
}

/// Both adapters clone one handle; neither owns a business-only cache.
#[derive(Clone)]
pub struct SharedBusinessAuthority(pub(super) Arc<batch::BatchedAuthority<Envelope, Authority>>);
impl SharedBusinessAuthority {
    pub(super) fn decide_batch<R, F>(&self, decision: F) -> Result<R, AuthorityError>
    where
        R: Send + 'static,
        F: FnOnce(&Envelope) -> Result<BatchDecision<Envelope, R>, AuthorityError> + Send + 'static,
    {
        self.0.decide_batch(decision)
    }

    /// Persist an exact authenticated host cache fact in the original envelope.
    /// Artifact download and RPC execution happen BEFORE this method, outside
    /// the decision mutex. The original descriptor is rechecked from fresh Redis.
    /// # Errors
    /// Unknown/mutated descriptors or storage faults cannot create availability.
    pub fn register_cache(
        &self,
        request: &sandproof_internal::cache::CacheRequest,
        evidence: &sandproof_internal::cache::CacheAvailability,
    ) -> Result<(), PortError> {
        request
            .validate(&request.node)
            .map_err(|_| PortError::Invalid)?;
        evidence
            .validate_for(request)
            .map_err(|_| PortError::Conflict)?;
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current
                    .metadata
                    .cache_is_cut_off(&request.node, &request.revision)
                {
                    return Err(DecisionError::Conflict.into());
                }
                let binding = current
                    .metadata
                    .artifact_binding(&request.revision, &request.digest)
                    .map_err(to_authority)?;
                if binding != request.descriptor {
                    return Err(DecisionError::Conflict.into());
                }
                if !current.center.nodes().iter().any(|node| {
                    node.identity == request.node
                        && node.role == current.metadata.artifact_role(&request.revision)
                }) {
                    return Err(DecisionError::Conflict.into());
                }
                let center = current.center.register_available_template(
                    &request.node,
                    sandproof_center_core::AvailableTemplate {
                        revision: request.revision.clone(),
                        digest: request.digest,
                    },
                )?;
                Ok((
                    Envelope {
                        center,
                        metadata: current.metadata.clone(),
                    },
                    (),
                ))
            })
            .map_err(authority_error)
    }

    /// Freeze new placement and cache publication for one original local copy.
    /// The operator must separately establish that this is a retired writer
    /// configuration; this transition preserves all global static registrations.
    ///
    /// # Errors
    /// Refuses live or unknown work and changed or unregistered original facts.
    pub(crate) fn cutoff_checkpoint_cache(
        &self,
        item: &sandproof_internal::cache::CacheAvailability,
    ) -> Result<(), PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                if current.metadata.cache_cutoff(item) {
                    return Ok((current.clone(), ()));
                }
                let binding = current
                    .metadata
                    .artifact_binding(&item.revision, &item.digest)
                    .map_err(to_authority)?;
                if current
                    .metadata
                    .cache_is_cut_off(&item.node, &item.revision)
                    || cache_has_lifecycle_users(current, item)
                    || current.metadata.checkpoints.as_ref().is_none_or(|ledger| {
                        !ledger.supports_template(&item.revision)
                            || ledger.cache_retirement_blocked(
                                &current.center,
                                &current.metadata,
                                item,
                                &binding.rootfs.sha256,
                            )
                    })
                {
                    return Err(DecisionError::Conflict.into());
                }
                let mut next = current.clone();
                next.center = next.center.withdraw_available_template(
                    &item.node,
                    &sandproof_center_core::AvailableTemplate {
                        revision: item.revision.clone(),
                        digest: item.digest,
                    },
                )?;
                next.metadata.cache_cutoffs.push(item.clone());
                Ok((next, ()))
            })
            .map_err(authority_error)
    }
    /// Fresh authenticated status refreshes only the physical veto and health;
    /// reservations, node mode and exact accepted cache facts remain untouched.
    /// # Errors
    /// Rejects unknown nodes, impossible free quantities and shared store faults.
    pub fn refresh_node(
        &self,
        node: &NodeIdentity,
        healthy_until_ms: u64,
        free: sandproof_protocol::internal::lifecycle::Resources,
    ) -> Result<(), PortError> {
        self.refresh_node_capacity(node, healthy_until_ms, free, free.instances)
    }
    /// Refresh the authenticated physical veto, health, and split execution-slot
    /// headroom (`free_execution_slots` for resuming retained sessions).
    /// # Errors
    /// Rejects unknown nodes, impossible free quantities and shared store faults.
    pub fn refresh_node_capacity(
        &self,
        node: &NodeIdentity,
        healthy_until_ms: u64,
        free: sandproof_protocol::internal::lifecycle::Resources,
        free_execution_slots: u64,
    ) -> Result<(), PortError> {
        let node = node.clone();
        self.decide_batch(move |current| {
            let center = current.center.refresh_node_capacity(
                &node,
                healthy_until_ms,
                free,
                free_execution_slots,
            )?;
            Ok(BatchDecision::Commit(
                Envelope {
                    center,
                    metadata: current.metadata.clone(),
                },
                (),
            ))
        })
        .map_err(authority_error)
    }
    #[must_use]
    pub fn new(authority: Authority) -> Self {
        Self(Arc::new(batch::BatchedAuthority::new(authority)))
    }
    /// # Errors
    /// A shared storage fault prevents even read-only template authorization.
    pub fn snapshot(&self) -> Result<Envelope, PortError> {
        self.0
            .snapshot()
            .inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::AuthoritySnapshot,
                    DiagnosticFailure::Authority(*error),
                );
            })
            .map_err(authority_error)
    }
    /// Protected operational node drain only, never a public client action.
    /// # Errors
    /// Uses the original drain decision, independently of terminal-lane retirement.
    pub fn begin_drain(&self, node: &NodeIdentity) -> Result<(), PortError> {
        self.0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?
            .begin_drain(node)
            .map_err(authority_error)
    }
    /// Preserve an exact acknowledgement obtained from the authenticated host.
    /// # Errors
    /// Nonterminal or changed results cannot authorize window removal.
    pub fn confirm_terminal(
        &self,
        response: &sandproof_protocol::lifecycle::ConfirmedLifecycleResult,
    ) -> Result<(), PortError> {
        self.confirm_terminal_batched(response)
            .map_err(authority_error)
    }
    pub(crate) fn confirm_terminal_batched(
        &self,
        response: &sandproof_protocol::lifecycle::ConfirmedLifecycleResult,
    ) -> Result<(), AuthorityError> {
        let response = response.clone();
        self.decide_batch(move |current| {
            let center = current.center.confirm_terminal(&response)?;
            if center == current.center {
                return Ok(BatchDecision::NoWrite(()));
            }
            Ok(BatchDecision::Commit(current.with_center(center), ()))
        })
    }
    /// Commit the fixed close before dispatching it outside this borrow.
    /// # Errors
    /// Unconfirmed or active windows refuse; no host I/O executes under the lock.
    pub fn begin_close(
        &self,
        terminal: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        now_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::LifecycleWindowClose, PortError> {
        self.begin_business_close(terminal, now_ms)
            .map_err(authority_error)
    }
    /// Apply authenticated exact close evidence to the SAME business envelope.
    /// # Errors
    /// Unsettled business references veto deletion; commit faults fence both views.
    pub fn apply_close_ack(
        &self,
        acknowledgement: &sandproof_protocol::lifecycle::ClosedLifecycleWindow,
        now_ms: u64,
    ) -> Result<(), PortError> {
        self.apply_business_close_ack(acknowledgement, now_ms)
            .map_err(authority_error)
    }

    fn begin_business_close(
        &self,
        terminal: &TerminalLifecycleObservation,
        now_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::LifecycleWindowClose, AuthorityError> {
        let terminal = terminal.clone();
        self.decide_batch(move |current| {
            if !current.is_valid() {
                return Err(sandproof_center_store::StoreError::InvalidState.into());
            }
            let binding = &terminal.request.request.binding;
            if current.metadata.checkpoints.as_ref().is_some_and(|ledger| {
                ledger.pins_save_source(&binding.key.owner, &binding.session, now_ms)
            }) {
                return Err(DecisionError::Conflict.into());
            }
            let (center, request) = current.center.begin_close(&terminal, now_ms)?;
            if !center.is_valid() {
                return Err(sandproof_center_store::StoreError::InvalidState.into());
            }
            let next = current.with_center(center);
            if !next.is_valid() {
                return Err(DecisionError::Conflict.into());
            }
            Ok(BatchDecision::Commit(next, request))
        })
    }

    pub(crate) fn begin_business_closes_batch(
        &self,
        terminals: Vec<TerminalLifecycleObservation>,
        now_ms: u64,
    ) -> Result<usize, AuthorityError> {
        if terminals.is_empty() {
            return Ok(0);
        }
        self.decide_batch(move |current| {
            if !current.is_valid() {
                return Err(sandproof_center_store::StoreError::InvalidState.into());
            }
            let mut working = current.clone();
            let mut transitioned = 0usize;
            for terminal in &terminals {
                let binding = &terminal.request.request.binding;
                if working.metadata.checkpoints.as_ref().is_some_and(|ledger| {
                    ledger.pins_save_source(&binding.key.owner, &binding.session, now_ms)
                }) {
                    continue;
                }
                match working.center.begin_close(terminal, now_ms) {
                    Ok((center, _)) => {
                        if !center.is_valid() {
                            return Err(sandproof_center_store::StoreError::InvalidState.into());
                        }
                        let candidate = working.with_center(center);
                        if candidate.is_valid() {
                            working = candidate;
                            transitioned += 1;
                        }
                    }
                    Err(
                        DecisionError::Conflict
                        | DecisionError::Stale
                        | DecisionError::NotFound
                        | DecisionError::Unavailable,
                    ) => {}
                    Err(error) => return Err(error.into()),
                }
            }
            if transitioned == 0 {
                Ok(BatchDecision::NoWrite(0))
            } else {
                Ok(BatchDecision::Commit(working, transitioned))
            }
        })
    }

    fn apply_business_close_ack(
        &self,
        acknowledgement: &sandproof_protocol::lifecycle::ClosedLifecycleWindow,
        now_ms: u64,
    ) -> Result<(), AuthorityError> {
        let acknowledgement = acknowledgement.clone();
        self.decide_batch(move |current| {
            let binding = &acknowledgement.terminal.request.request.binding;
            if current.metadata.checkpoints.as_ref().is_some_and(|ledger| {
                ledger.pins_save_source(&binding.key.owner, &binding.session, now_ms)
            }) {
                return Err(DecisionError::Conflict.into());
            }
            let center = current.center.apply_close_ack(&acknowledgement, now_ms)?;
            let next = current.with_center(center);
            if !next.is_valid() {
                return Err(DecisionError::Conflict.into());
            }
            Ok(BatchDecision::Commit(next, ()))
        })
    }

    pub(crate) fn apply_business_close_acks_batch(
        &self,
        acks: Vec<sandproof_protocol::lifecycle::ClosedLifecycleWindow>,
        now_ms: u64,
    ) -> Result<Vec<sandproof_protocol::lifecycle::SessionId>, AuthorityError> {
        if acks.is_empty() {
            return Ok(Vec::new());
        }
        self.decide_batch(move |current| {
            let mut working = current.clone();
            let mut closed_sessions = Vec::new();
            for ack in &acks {
                let binding = &ack.terminal.request.request.binding;
                if working.metadata.checkpoints.as_ref().is_some_and(|ledger| {
                    ledger.pins_save_source(&binding.key.owner, &binding.session, now_ms)
                }) {
                    continue;
                }
                match working.center.apply_close_ack(ack, now_ms) {
                    Ok(center) => {
                        let candidate = working.with_center(center);
                        if candidate.is_valid() {
                            working = candidate;
                            closed_sessions.push(binding.session.clone());
                        }
                    }
                    Err(
                        DecisionError::Conflict
                        | DecisionError::Stale
                        | DecisionError::NotFound
                        | DecisionError::Unavailable,
                    ) => {}
                    Err(error) => return Err(error.into()),
                }
            }
            if closed_sessions.is_empty() {
                Ok(BatchDecision::NoWrite(Vec::new()))
            } else {
                Ok(BatchDecision::Commit(working, closed_sessions))
            }
        })
    }
    /// Accept already checked protected metadata before sealing artifacts.
    /// # Errors
    /// Duplicate/mutated candidates, quota or storage faults write no replacement.
    pub fn begin_publication(
        &self,
        value: Publication,
        revision: ResourceId,
    ) -> Result<(), PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut next = current.clone();
                next.metadata = current
                    .metadata
                    .begin(value, revision)
                    .map_err(to_authority)?;
                Ok((next, ()))
            })
            .map_err(authority_error)
    }
    /// # Errors
    /// Alias CAS uses the original same-owner Ready rules in the SAME envelope.
    pub fn set_template_alias(
        &self,
        owner: u64,
        name: &str,
        target: &str,
        expected: Option<&str>,
    ) -> Result<TemplateView, PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut next = current.clone();
                next.metadata = current
                    .metadata
                    .set_alias(owner, name, target, expected)
                    .map_err(to_authority)?;
                let view = next
                    .metadata
                    .template(owner, target)
                    .map_err(to_authority)?;
                Ok((next, view))
            })
            .map_err(authority_error)
    }
    /// # Errors
    /// Missing/foreign aliases are not found; deletion never removes a template.
    pub fn delete_template_alias(&self, owner: u64, name: &str) -> Result<(), PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut next = current.clone();
                next.metadata = current
                    .metadata
                    .delete_alias(owner, name)
                    .map_err(to_authority)?;
                Ok((next, ()))
            })
            .map_err(authority_error)
    }
    /// Attach the global validation identity and create outbox in ONE CAS.
    /// External artifact/cache I/O must already have completed outside the lock.
    /// # Errors
    /// No duplicate validation, changed template, quota or unknown replacement.
    pub fn create_validation(
        &self,
        candidate: &str,
        parameters: &CreateParameters,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut record = current
                    .metadata
                    .registry
                    .record(candidate)
                    .ok_or(AuthorityError::Decision(DecisionError::NotFound))?
                    .clone();
                if record.validation.is_some() || record.value.state != PublicationState::Checking {
                    return Err(DecisionError::Conflict.into());
                }
                let binding = parameters
                    .binding_at(now_ms)
                    .ok_or(DecisionError::Invalid)?;
                let tenant = current
                    .metadata
                    .validation_tenant(&record, &binding)
                    .map_err(to_authority)?;
                let submission = LifecycleSubmission::Create {
                    key: current.center.next_sdk_operation_key(&tenant)?,
                    parameters: parameters.clone(),
                };
                let (center, request) =
                    current
                        .center
                        .accept_lifecycle(&tenant, &submission, now_ms)?;
                if !RegistryMetadata::request_fits(&request) {
                    return Err(DecisionError::Invalid.into());
                }
                record.validation = Some(ValidationLink {
                    create: request.clone(),
                    local: None,
                    terminal: None,
                    settlement: None,
                });
                let metadata = current.metadata.replace(record).map_err(to_authority)?;
                Ok((Envelope { center, metadata }, request))
            })
            .map_err(authority_error)
    }
    /// Bind only a mapping read from the authenticated original host journal.
    /// This does not attest activation and cannot publish Ready.
    /// # Errors
    /// Exact global identity is mandatory; a known local mapping never changes.
    pub fn bind_local_validation(
        &self,
        candidate: &str,
        identity: &AcceptedLifecycleIntent,
        local: &LocalValidationBinding,
    ) -> Result<(), PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut record = current
                    .metadata
                    .registry
                    .record(candidate)
                    .ok_or(AuthorityError::Decision(DecisionError::NotFound))?
                    .clone();
                let link = record
                    .validation
                    .as_mut()
                    .ok_or(AuthorityError::Decision(DecisionError::Conflict))?;
                if link.create != *identity
                    || link.local.as_ref().is_some_and(|known| known != local)
                {
                    return Err(DecisionError::Conflict.into());
                }
                link.local = Some(local.clone());
                record.value.validation_sandbox = Some(local.sandbox.0);
                let mut next = current.clone();
                next.metadata = current.metadata.replace(record).map_err(to_authority)?;
                Ok((next, ()))
            })
            .map_err(authority_error)
    }
    /// Settle evidence obtained through a future authenticated certificate
    /// port. Callers must bind it to the host's original local mapping, never
    /// accept a client/guest certificate. This pure assembly is not that port.
    /// # Errors
    /// Requires the current exact Cleaned fact AND the original local evidence;
    /// stale/wrong/oversized certificates leave the publication Checking.
    pub fn settle_validation(
        &self,
        candidate: &str,
        terminal: &TerminalLifecycleObservation,
        certificate: ValidationCertificate,
    ) -> Result<(), PortError> {
        self.settle(candidate, terminal, Some(certificate), None)
    }
    /// # Errors
    /// Exact authenticated evidence and the fresh original lifecycle must match;
    /// local mapping, certificate and terminal settlement commit in ONE CAS.
    pub fn settle_evidence(
        &self,
        request: &ValidationRequest,
        evidence: &ValidationEvidence,
    ) -> Result<(), PortError> {
        request
            .validate(&request.create.request.binding.node)
            .map_err(|_| PortError::Conflict)?;
        evidence
            .validate_for(&request.create, &request.terminal, &request.publication)
            .map_err(|_| PortError::Conflict)?;
        self.settle(
            &request.publication.candidate_id,
            &request.terminal,
            evidence
                .admitted()
                .map(|(_, certificate)| certificate.clone()),
            Some((request, evidence)),
        )
    }
    fn settle(
        &self,
        candidate: &str,
        terminal: &TerminalLifecycleObservation,
        certificate: Option<ValidationCertificate>,
        evidence: Option<(&ValidationRequest, &ValidationEvidence)>,
    ) -> Result<(), PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut record = current
                    .metadata
                    .registry
                    .record(candidate)
                    .ok_or(AuthorityError::Decision(DecisionError::NotFound))?
                    .clone();
                if record.value.state != PublicationState::Checking {
                    return Err(DecisionError::Conflict.into());
                }
                if let Some((request, observed)) = evidence {
                    if record.revision != request.revision
                        || record.initial_publication() != request.publication
                    {
                        return Err(DecisionError::Conflict.into());
                    }
                    let link = record
                        .validation
                        .as_mut()
                        .ok_or(AuthorityError::Decision(DecisionError::Conflict))?;
                    let local = observed.admitted().map(|(local, _)| local);
                    if link.create != observed.create
                        || link
                            .local
                            .as_ref()
                            .is_some_and(|known| Some(known) != local)
                    {
                        return Err(DecisionError::Conflict.into());
                    }
                    link.local = local.cloned();
                }
                let link = record
                    .validation
                    .as_mut()
                    .ok_or(AuthorityError::Decision(DecisionError::Conflict))?;
                if link.local.is_some() != certificate.is_some()
                    || (certificate.is_none() && evidence.is_none())
                {
                    return Err(DecisionError::Conflict.into());
                }
                let sandbox = current
                    .center
                    .sandboxes()
                    .iter()
                    .find(|sandbox| {
                        sandbox
                            .operations
                            .first()
                            .is_some_and(|first| first.intent() == &link.create)
                    })
                    .ok_or(AuthorityError::Decision(DecisionError::Conflict))?;
                let original_create = sandbox.operations[0].intent();
                let last = sandbox
                    .operations
                    .last()
                    .ok_or(AuthorityError::Decision(DecisionError::Conflict))?;
                let cleaned = last
                    .terminal()
                    .ok_or(AuthorityError::Decision(DecisionError::Conflict))?;
                if cleaned != terminal
                    || super::publication::terminal_request(original_create, cleaned).as_ref()
                        != Some(last.intent())
                    || (certificate.is_none()
                        && (link.local.is_some()
                            || sandbox.terminal_confirmation.as_ref() != Some(cleaned)))
                    || evidence.is_some_and(|(_, observed)| observed.cleaned != *cleaned)
                {
                    return Err(DecisionError::Conflict.into());
                }
                link.terminal = Some(terminal.request.clone());
                link.settlement = Some(ValidationSettlement {
                    cleaned: cleaned.clone(),
                    admission: if certificate.is_some() {
                        ValidationAdmission::Admitted
                    } else {
                        ValidationAdmission::NotAdmitted
                    },
                });
                finish_publication(&mut record.value, certificate);
                let mut next = current.clone();
                next.metadata = current.metadata.replace(record).map_err(to_authority)?;
                if !next.metadata.is_valid_for(&next.center) {
                    return Err(DecisionError::Conflict.into());
                }
                Ok((next, ()))
            })
            .map_err(authority_error)
    }
    /// # Errors
    /// A global or local validation responsibility forbids pre-start rejection.
    pub fn reject_unattached(
        &self,
        candidate: &str,
        reason: PublicationFailure,
    ) -> Result<(), PortError> {
        let mut authority = self
            .0
            .authority
            .lock()
            .map_err(|_| PortError::OutcomeUnknown)?;
        authority.snapshot_envelope().map_err(authority_error)?;
        authority
            .decide(|current| {
                let mut record = current
                    .metadata
                    .registry
                    .record(candidate)
                    .ok_or(AuthorityError::Decision(DecisionError::NotFound))?
                    .clone();
                if record.validation.is_some() {
                    return Err(DecisionError::Conflict.into());
                }
                record.value =
                    sandproof_controller_service::template_registry::state::reject_unattached(
                        &record.value,
                        reason,
                    )
                    .map_err(|_| AuthorityError::Decision(DecisionError::Conflict))?;
                let mut next = current.clone();
                next.metadata = current.metadata.replace(record).map_err(to_authority)?;
                Ok((next, ()))
            })
            .map_err(authority_error)
    }
}
fn finish_publication(value: &mut Publication, certificate: Option<ValidationCertificate>) {
    value.checked = certificate
        .as_ref()
        .is_some_and(|certificate| certificate.activation.is_some());
    value.state = if value.checked {
        PublicationState::Ready
    } else {
        PublicationState::Failed
    };
    value.failure = (!value.checked).then_some(if certificate.is_some() {
        PublicationFailure::Interrupted
    } else {
        PublicationFailure::ValidationRejected
    });
    value.validation_sandbox = None;
    value.validation_certificate = certificate;
}
pub(super) fn to_authority(error: PortError) -> AuthorityError {
    match error {
        PortError::OutcomeUnknown => AuthorityError::RecoveryRequired,
        PortError::NotFound => DecisionError::NotFound.into(),
        PortError::QuotaExceeded => DecisionError::Capacity.into(),
        PortError::Conflict => DecisionError::Conflict.into(),
        _ => DecisionError::Invalid.into(),
    }
}
impl AuthorityPort for SharedBusinessAuthority {
    fn frozen_lifecycle_authority(&self) -> Option<Self> {
        Some(self.clone())
    }

    fn revoke_training_branch(
        &mut self,
        owner: &TenantId,
        sandbox: &SandboxId,
    ) -> Result<(), PortError> {
        self.revoke_branch(owner, sandbox)
    }

    fn accept_lifecycle_resume_observation(
        &mut self,
        observation: &sandproof_protocol::lifecycle::ResumeObservation,
    ) -> Result<(), AuthorityError> {
        self.commit_resume_observation(observation)
    }
    fn accept_lifecycle_create_refusal(
        &mut self,
        observation: &sandproof_protocol::lifecycle::CreateObservation,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        self.0
            .authority
            .lock()
            .map_err(|_| AuthorityError::RecoveryRequired)?
            .accept_lifecycle_create_refusal(observation)
    }
    fn destroy_bound_create(
        &mut self,
        original: &AcceptedLifecycleIntent,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        self.accept_bound_destroy(original)
    }
    fn expire_current(&mut self, now_ms: u64) -> Result<(), AuthorityError> {
        self.0
            .authority
            .lock()
            .map_err(|_| AuthorityError::RecoveryRequired)?
            .terminate_expired(now_ms)
    }
    fn accept_lifecycle_unload_observation(
        &mut self,
        observation: &sandproof_protocol::lifecycle::UnloadObservation,
        now_ms: u64,
    ) -> Result<(), AuthorityError> {
        self.commit_unload_observation(observation, now_ms)
    }
    fn accept_lifecycle_terminal_observation(
        &mut self,
        result: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        now_ms: u64,
    ) -> Result<(), AuthorityError> {
        let result = result.clone();
        self.decide_batch(move |current| {
            let center = current
                .center
                .accept_lifecycle_terminal_observation(&result, now_ms)?;
            let mut metadata = current.metadata.with_center(&center);
            let settled = metadata.checkpoints.as_mut().map_or(Ok(false), |ledger| {
                ledger
                    .settle_restore_carrier_exit(&center, &result, now_ms)
                    .map(|restore| {
                        let claimed = ledger.retain_claimed_restore_exit(&center, &result);
                        let save = ledger.retain_save_source_exit(&center, &result);
                        restore || claimed || save
                    })
            })?;
            if !settled && center == current.center {
                return Ok(BatchDecision::NoWrite(()));
            }
            Ok(BatchDecision::Commit(Envelope { center, metadata }, ()))
        })
    }

    fn renew_current(
        &mut self,
        owner: &TenantId,
        sandbox: &SandboxId,
        timeout_secs: u64,
        extend_only: bool,
        now_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::AcceptedLifecycleIntent, AuthorityError> {
        self.accept_sdk_followup(owner, sandbox, Some((timeout_secs, extend_only)), now_ms)
    }
    fn destroy_current(
        &mut self,
        owner: &TenantId,
        sandbox: &SandboxId,
    ) -> Result<sandproof_protocol::lifecycle::AcceptedLifecycleIntent, AuthorityError> {
        self.accept_sdk_followup(owner, sandbox, None, 0)
    }
    fn create_current(
        &mut self,
        owner: &TenantId,
        parameters: &sandproof_protocol::lifecycle::CreateParameters,
        policy: crate::LifecyclePolicy,
        now_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::AcceptedLifecycleIntent, PortError> {
        self.accept_sdk_create(owner, parameters, policy, move || Ok(now_ms))
    }
    fn lifecycle_dispatch_batch(
        &mut self,
    ) -> Result<Vec<sandproof_protocol::lifecycle::AcceptedLifecycleIntent>, AuthorityError> {
        Ok(self.0.snapshot()?.center.pending_lifecycle())
    }
    fn accept_lifecycle_create_observation(
        &mut self,
        observation: &sandproof_protocol::lifecycle::CreateObservation,
    ) -> Result<(), AuthorityError> {
        let observation = observation.clone();
        self.decide_batch(move |current| {
            let center = current
                .center
                .accept_lifecycle_create_observation(&observation)?;
            if center == current.center {
                return Ok(BatchDecision::NoWrite(()));
            }
            Ok(BatchDecision::Commit(current.with_center(center), ()))
        })
    }
    fn confirm_lifecycle_renewal(
        &mut self,
        acknowledgement: &sandproof_protocol::lifecycle::ConfirmedRenewal,
    ) -> Result<(), AuthorityError> {
        self.0
            .authority
            .lock()
            .map_err(|_| AuthorityError::RecoveryRequired)?
            .confirm_lifecycle_renewal(acknowledgement)
    }
    fn snapshot(&mut self) -> Result<CenterState, AuthorityError> {
        Ok(self.0.snapshot()?.center)
    }
    fn renewal_observation_snapshot(
        &mut self,
    ) -> Result<(CenterState, Option<crate::RenewalCheckpointView>), AuthorityError> {
        let envelope = self.0.snapshot()?;
        let checkpoint =
            envelope
                .metadata
                .checkpoints
                .as_ref()
                .map(|ledger| crate::RenewalCheckpointView {
                    fences: ledger.route_fences(),
                    routes: envelope.metadata.current_restore_routes(&envelope.center),
                });
        Ok((envelope.center, checkpoint))
    }
    fn public_snapshot(&mut self) -> Result<crate::PublicSnapshot, AuthorityError> {
        let value = self.0.snapshot()?;
        let hidden_sandboxes = value.metadata.private_sandboxes();
        let templates = value
            .metadata
            .projection_templates()
            .map_err(to_authority)?;
        Ok(crate::PublicSnapshot {
            branch_routes: value.metadata.branch_batches.as_ref().map_or_else(
                Vec::new,
                crate::branch_batch::BranchBatchLedger::active_routes,
            ),
            checkpoint_fences: value
                .metadata
                .checkpoints
                .as_ref()
                .map_or_else(Vec::new, crate::checkpoint::CheckpointLedger::route_fences),
            restored_routes: value.metadata.current_restore_routes(&value.center),
            state: value.center,
            hidden_sandboxes,
            templates,
        })
    }
    fn confirm_terminal(
        &mut self,
        response: &sandproof_protocol::lifecycle::ConfirmedLifecycleResult,
    ) -> Result<(), AuthorityError> {
        self.confirm_terminal_batched(response)
    }
    fn begin_drain(&mut self, node: &NodeIdentity) -> Result<(), AuthorityError> {
        self.0
            .authority
            .lock()
            .map_err(|_| AuthorityError::RecoveryRequired)?
            .begin_drain(node)
    }
    fn begin_close(
        &mut self,
        terminal: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        now_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::LifecycleWindowClose, AuthorityError> {
        self.begin_business_close(terminal, now_ms)
    }
    fn close_batch(
        &mut self,
        now_ms: u64,
    ) -> Result<Vec<sandproof_protocol::lifecycle::LifecycleWindowClose>, AuthorityError> {
        let state = self.0.snapshot()?.center;
        Ok(state
            .pending_closes()
            .into_iter()
            .filter(|close| {
                let binding = &close.terminal.request.request.binding;
                state
                    .lifecycle_session(&binding.key.owner, &binding.session)
                    .is_some_and(|record| record.result_retention_elapsed(now_ms))
            })
            .collect())
    }
    fn apply_close_ack(
        &mut self,
        ack: &sandproof_protocol::lifecycle::ClosedLifecycleWindow,
        now_ms: u64,
    ) -> Result<(), AuthorityError> {
        self.apply_business_close_ack(ack, now_ms)
    }
    fn recover(&mut self) -> Result<(), AuthorityError> {
        self.0
            .authority
            .lock()
            .map_err(|_| AuthorityError::RecoveryRequired)?
            .recover()
    }
}
