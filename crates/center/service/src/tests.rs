//! The storage/host substitutes inject faults around the SAME pure center
//! transitions. These tests do not claim Redis, TLS or KVM acceptance.
mod host;
mod late_observation;
mod query_snapshot;
mod retired_destroy;
mod session_wait;
use host::Host;
#[test]
fn physical_observation_has_bounded_freshness_and_clock_skew() {
    let policy = super::NodeObservationPolicy {
        health_window_ms: 1000,
        max_clock_skew_ms: 10,
    };
    assert!(
        policy
            .validate(std::time::Duration::from_millis(100))
            .is_ok()
    );
    assert_eq!(policy.healthy_until(100, 200, 90), Some(1100));
    assert_eq!(policy.healthy_until(100, 200, 210), Some(1100));
    assert_eq!(policy.healthy_until(100, 200, 89), None);
    assert_eq!(policy.healthy_until(100, 200, 211), None);
    assert_eq!(policy.healthy_until(100, 1100, 1100), None);
    assert_eq!(policy.healthy_until(200, 100, 150), None);
    assert_eq!(policy.healthy_until(u64::MAX - 5, u64::MAX, u64::MAX), None);
    assert!(policy.validate(std::time::Duration::from_secs(1)).is_err());
}
use super::*;
use sandproof_api::{ControllerPort, CreateRequest, ListQuery, PortError};
use sandproof_center_core::{
    AvailableTemplate, Bounds, CenterState, LifecycleSubmission, LifecycleWindow, NodeMode,
    NodeRegistration, TenantBudget,
};
use sandproof_center_store::authority::AuthorityError;
use sandproof_controller_service::{
    application::{Clock, ConnectCommand, CreateCommand},
    templates::ResourceShape,
};
use sandproof_protocol::internal::{
    NodeIdentity,
    lifecycle::{CreateBinding, Resources},
};
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CenterIdentity, ClosedLifecycleWindow, ConfirmedLifecycleResult,
    ConfirmedRenewal, CreateObservation, CreateRefusalReason, CurrentCreateReadiness,
    CurrentReadyFacts, LifecycleOperation, LifecycleWindowClose, RecordedLifecycleIntent,
    RenewalConfirmation, SessionId, TerminalLifecycleObservation, TerminalStatus,
};
use sandproof_protocol::{SandboxId, TenantId};
use std::{
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
    time::Duration,
};

#[derive(Clone)]
struct TestClock(Arc<AtomicU64>);
impl Clock for TestClock {
    fn now_ms(&self) -> Result<i64, PortError> {
        i64::try_from(self.0.load(Ordering::SeqCst)).map_err(|_| PortError::Busy)
    }
}
#[derive(Clone)]
struct Templates {
    bound_reads: Arc<AtomicU64>,
}
fn template() -> PublicTemplate {
    PublicTemplate::from_binding(
        sandproof_controller_service::templates::TemplateBinding {
            guest: None,
            template_id: "base".into(),
            revision: "r1".into(),
            owner: None,
            kernel: sandproof_controller_service::templates::TemplateArtifact {
                path: "/protected/kernel".into(),
                sha256: "1".repeat(64),
                size_bytes: 4096,
            },
            rootfs: sandproof_controller_service::templates::TemplateArtifact {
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
    .unwrap()
}
impl TemplateProvider for Templates {
    fn resolve(&self, _: &TenantId, name: &str) -> Result<PublicTemplate, PortError> {
        if name == "base" || name == "alias" {
            Ok(template())
        } else {
            Err(PortError::NotFound)
        }
    }
    fn bound(
        &self,
        revision: &sandproof_protocol::ResourceId,
        digest: &[u8; 32],
    ) -> Result<PublicTemplate, PortError> {
        self.bound_reads.fetch_add(1, Ordering::SeqCst);
        let value = template();
        if value.revision == *revision && value.digest == *digest {
            Ok(value)
        } else {
            Err(PortError::Busy)
        }
    }
    fn publish(
        &self,
        _: &dyn crate::CommittedDriver,
        _: &str,
        _: &str,
    ) -> Result<sandproof_api::PublicationView, PortError> {
        Err(PortError::NotFound)
    }
    fn publication(&self, _: &str, _: &str) -> Result<sandproof_api::PublicationView, PortError> {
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
fn resources(count: u64) -> Resources {
    let shape = template().resources;
    Resources {
        instances: count,
        cpu: count,
        memory_bytes: shape.host_memory_bytes * count,
        disk_bytes: shape.disk_bytes * count,
    }
}
fn state() -> CenterState {
    let identity = NodeIdentity {
        deployment_id: "deployment".try_into().unwrap(),
        node_id: "host".try_into().unwrap(),
        node_generation: 1.try_into().unwrap(),
    };
    let center = CenterIdentity {
        deployment: identity.deployment_id.clone(),
        center: "center".try_into().unwrap(),
    };
    CenterState::new(
        identity.deployment_id.clone(),
        Bounds {
            max_nodes: 1,
            max_templates_per_node: 1,
            max_sandboxes: 8,
            operations_per_sandbox: 8,
            max_options_bytes: 4096,
            result_retention_ms: RESULT_RETENTION_MS,
            platform: resources(8),
        },
        vec![NodeRegistration {
            retention_slots: 8,
            role: sandproof_center_core::NodeRole::Runtime,
            identity,
            limit: resources(8),
            mode: NodeMode::Accepting,
            healthy_until_ms: u64::MAX,
            free: resources(8),
            free_execution_slots: None,
            templates: vec![AvailableTemplate {
                revision: template().revision,
                digest: template().digest,
            }],
            protocol_version: 2,
        }],
        vec![
            TenantBudget {
                tenant: "1".try_into().unwrap(),
                limit: resources(8),
            },
            TenantBudget {
                tenant: "2".try_into().unwrap(),
                limit: resources(8),
            },
        ],
        center,
        ["1", "2"]
            .into_iter()
            .map(|owner| LifecycleWindow {
                owner: owner.try_into().unwrap(),
                window: 9.try_into().unwrap(),
            })
            .collect(),
    )
    .unwrap()
}
struct MemoryAuthority {
    state: CenterState,
    clock: TestClock,
    hidden_sandboxes: Vec<SandboxId>,
    query_templates: Vec<PublicTemplate>,
    unreadable: Arc<AtomicBool>,
    unknown_create: Arc<AtomicBool>,
    projection_steps: std::collections::VecDeque<ProjectionStep>,
    projection_reads: u64,
    renewal_views: std::collections::VecDeque<RenewalCheckpointView>,
    fence_after_stale: bool,
    retirement_step: Option<retired_destroy::RetirementStep>,
}
const RESULT_RETENTION_MS: u64 = 100;
impl MemoryAuthority {
    fn accept_current_followup(
        &mut self,
        owner: &TenantId,
        sandbox: &SandboxId,
        renewal: Option<(u64, bool)>,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        self.snapshot()?;
        if self.hidden_sandboxes.contains(sandbox) {
            return Err(sandproof_center_core::DecisionError::NotFound.into());
        }
        let session = SessionId::from_protocol_id(sandbox.clone());
        let record = self
            .state
            .lifecycle_session(owner, &session)
            .ok_or(sandproof_center_core::DecisionError::NotFound)?;
        let prior = record
            .operations()
            .last()
            .ok_or(sandproof_center_core::DecisionError::Invalid)?
            .intent();
        if renewal.is_none() && record.terminating() {
            return Ok(prior.clone());
        }
        let key = self.state.next_sdk_operation_key(owner)?;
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
        let (next, intent) = self.state.accept_lifecycle(owner, &submission, now_ms)?;
        self.state = next;
        Ok(intent)
    }
}
enum ProjectionStep {
    Health(u64),
    SharedFault,
    CompleteAfter(Duration),
}
fn consume_reply_budget(budget: Duration) {
    let (_sender, receiver) = std::sync::mpsc::sync_channel::<()>(0);
    assert_eq!(
        receiver.recv_timeout(budget),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    );
}
impl AuthorityPort for MemoryAuthority {
    fn create_current(
        &mut self,
        owner: &TenantId,
        parameters: &sandproof_protocol::lifecycle::CreateParameters,
        _: crate::LifecyclePolicy,
        now_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::AcceptedLifecycleIntent, PortError> {
        self.snapshot()
            .map_err(crate::application::authority_error)?;
        let key = self
            .state
            .next_sdk_operation_key(owner)
            .map_err(|error| crate::application::authority_error(error.into()))?;
        let submission = sandproof_center_core::LifecycleSubmission::Create {
            key,
            parameters: parameters.clone(),
        };
        let (state, intent) = self
            .state
            .accept_lifecycle(owner, &submission, now_ms)
            .map_err(|error| crate::application::authority_error(error.into()))?;
        self.state = state;
        if self.unknown_create.load(Ordering::SeqCst) {
            self.unreadable.store(true, Ordering::SeqCst);
            return Err(PortError::OutcomeUnknown);
        }
        Ok(intent)
    }
    fn snapshot(&mut self) -> Result<CenterState, AuthorityError> {
        self.retire_at_checkpoint(retired_destroy::Checkpoint::RetiredSnapshot)?;
        if self.unreadable.load(Ordering::SeqCst) {
            return Err(AuthorityError::RecoveryRequired);
        }
        Ok(self.state.clone())
    }
    fn renewal_observation_snapshot(
        &mut self,
    ) -> Result<(CenterState, Option<crate::RenewalCheckpointView>), AuthorityError> {
        Ok((self.snapshot()?, self.renewal_views.pop_front()))
    }
    fn public_snapshot(&mut self) -> Result<PublicSnapshot, AuthorityError> {
        self.projection_reads += 1;
        match self.projection_steps.pop_front() {
            Some(ProjectionStep::Health(healthy_until)) => {
                let node = &self.state.nodes()[0];
                self.state = self
                    .state
                    .refresh_node(&node.identity, healthy_until, node.free)?;
            }
            Some(ProjectionStep::SharedFault) => self.unreadable.store(true, Ordering::SeqCst),
            Some(ProjectionStep::CompleteAfter(budget)) => consume_reply_budget(budget),
            None => {}
        }
        Ok(PublicSnapshot {
            branch_routes: Vec::new(),
            checkpoint_fences: Vec::new(),
            restored_routes: Vec::new(),
            state: self.snapshot()?,
            hidden_sandboxes: self.hidden_sandboxes.clone(),
            templates: self.query_templates.clone(),
        })
    }
    fn expire_current(&mut self, now_ms: u64) -> Result<(), AuthorityError> {
        self.snapshot()?;
        self.state = self.state.terminate_expired(now_ms)?;
        Ok(())
    }
    fn renew_current(
        &mut self,
        tenant: &TenantId,
        sandbox: &SandboxId,
        timeout_secs: u64,
        extend_only: bool,
        now_ms: u64,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        self.accept_current_followup(tenant, sandbox, Some((timeout_secs, extend_only)), now_ms)
    }
    fn destroy_current(
        &mut self,
        tenant: &TenantId,
        sandbox: &SandboxId,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        let request = self.accept_current_followup(tenant, sandbox, None, 0)?;
        self.retire_at_checkpoint(retired_destroy::Checkpoint::AfterDestroyAccepted)?;
        Ok(request)
    }
    fn accept_lifecycle_create_refusal(
        &mut self,
        observation: &CreateObservation,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        self.snapshot()?;
        let (next, destroy) = self.state.accept_lifecycle_create_refusal(observation)?;
        self.state = next;
        Ok(destroy)
    }
    fn accept_lifecycle_create_observation(
        &mut self,
        observation: &CreateObservation,
    ) -> Result<(), AuthorityError> {
        self.snapshot()?;
        match self.state.accept_lifecycle_create_observation(observation) {
            Ok(next) => {
                self.state = next;
                Ok(())
            }
            Err(error) => {
                if self.fence_after_stale && error == sandproof_center_core::DecisionError::Stale {
                    self.unreadable.store(true, Ordering::SeqCst);
                }
                Err(error.into())
            }
        }
    }
    fn accept_lifecycle_terminal_observation(
        &mut self,
        response: &TerminalLifecycleObservation,
        now_ms: u64,
    ) -> Result<(), AuthorityError> {
        self.retire_at_checkpoint(retired_destroy::Checkpoint::BeforeTerminalApply)?;
        self.snapshot()?;
        match self
            .state
            .accept_lifecycle_terminal_observation(response, now_ms)
        {
            Ok(next) => self.state = next,
            Err(error) => {
                if error == sandproof_center_core::DecisionError::Stale && self.fence_after_stale {
                    self.unreadable.store(true, Ordering::SeqCst);
                }
                return Err(error.into());
            }
        }
        Ok(())
    }
    fn destroy_bound_create(
        &mut self,
        original: &AcceptedLifecycleIntent,
    ) -> Result<AcceptedLifecycleIntent, AuthorityError> {
        self.snapshot()?;
        let owner = &original.request.binding.key.owner;
        let session = &original.request.binding.session;
        let record = self
            .state
            .lifecycle_session(owner, session)
            .ok_or(sandproof_center_core::DecisionError::NotFound)?;
        if record
            .operations()
            .first()
            .map(sandproof_center_core::LifecycleOperationRecord::intent)
            != Some(original)
        {
            return Err(sandproof_center_core::DecisionError::Stale.into());
        }
        let current = record.operations().last().unwrap().intent();
        if record.terminating() {
            return Ok(current.clone());
        }
        let submission = LifecycleSubmission::Destroy {
            key: self.state.next_sdk_operation_key(owner)?,
            session: session.clone(),
            expected_version: current.accepted_version,
        };
        let (next, intent) = self.state.accept_lifecycle(owner, &submission, 0)?;
        self.state = next;
        Ok(intent)
    }
    fn confirm_lifecycle_renewal(&mut self, ack: &ConfirmedRenewal) -> Result<(), AuthorityError> {
        self.snapshot()?;
        self.state = self.state.confirm_lifecycle_renewal(ack)?;
        Ok(())
    }
    fn confirm_terminal(
        &mut self,
        response: &ConfirmedLifecycleResult,
    ) -> Result<(), AuthorityError> {
        self.retire_at_checkpoint(retired_destroy::Checkpoint::BeforeConfirmationCommit)?;
        self.snapshot()?;
        self.state = self.state.confirm_terminal(response)?;
        Ok(())
    }
    fn begin_drain(&mut self, node: &NodeIdentity) -> Result<(), AuthorityError> {
        self.snapshot()?;
        self.state = self.state.begin_drain(node)?;
        Ok(())
    }
    fn begin_close(
        &mut self,
        terminal: &TerminalLifecycleObservation,
        now_ms: u64,
    ) -> Result<LifecycleWindowClose, AuthorityError> {
        self.snapshot()?;
        let (state, request) = self.state.begin_close(terminal, now_ms)?;
        self.state = state;
        Ok(request)
    }
    fn close_batch(&mut self, _now_ms: u64) -> Result<Vec<LifecycleWindowClose>, AuthorityError> {
        Ok(self.snapshot()?.pending_closes())
    }
    fn apply_close_ack(
        &mut self,
        ack: &ClosedLifecycleWindow,
        now_ms: u64,
    ) -> Result<(), AuthorityError> {
        self.snapshot()?;
        self.state = self.state.apply_close_ack(ack, now_ms)?;
        Ok(())
    }
    fn recover(&mut self) -> Result<(), AuthorityError> {
        self.unreadable.store(false, Ordering::SeqCst);
        Ok(())
    }
}
struct NetworkGate {
    entered: std::sync::mpsc::SyncSender<()>,
    release: std::sync::mpsc::Receiver<()>,
}
fn create_binding(intent: &AcceptedLifecycleIntent) -> &CreateBinding {
    let LifecycleOperation::Create { create, .. } = &intent.request.operation else {
        panic!("original Create required")
    };
    create
}
fn ready_observation(
    original: &AcceptedLifecycleIntent,
    current: &AcceptedLifecycleIntent,
    now: u64,
) -> CreateObservation {
    let create = create_binding(original);
    // Fixture creates sample this exact configured duration at admission.
    let started_at_ms = create.startup_deadline_ms - config().startup_timeout_secs * 1000;
    CreateObservation {
        request: original.clone(),
        current_request: current.clone(),
        historical_create_succeeded: true,
        readiness: CurrentCreateReadiness::Observed {
            facts: CurrentReadyFacts {
                started_at_ms,
                end_at_ms: started_at_ms + create.timeout_ms,
                max_end_at_ms: started_at_ms + create.max_lifetime_ms,
                startup_deadline_ms: create.startup_deadline_ms,
                observed_at_ms: now,
            },
        },
    }
}
fn advance_retention(f: &Fixture) {
    f.clock.0.fetch_add(RESULT_RETENTION_MS, Ordering::SeqCst);
}
#[test]
fn confirmation_uses_remaining_attempt_budget_without_resetting_original_wait() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    f.host.unknown_confirmation.store(true, Ordering::SeqCst);
    f.app.kill("1", &session.sandbox_id).unwrap();
    let state = f.app.snapshot().unwrap();
    let result = state.sandboxes()[0]
        .operations()
        .last()
        .unwrap()
        .terminal()
        .unwrap();
    assert!(
        f.app.snapshot().unwrap().sandboxes()[0]
            .terminal_confirmation
            .is_none()
    );
    f.host.unknown_confirmation.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    assert_eq!(
        f.app.snapshot().unwrap().sandboxes()[0]
            .terminal_confirmation
            .as_ref(),
        Some(result)
    );
    assert!(
        f.host
            .confirmation_budgets
            .lock()
            .unwrap()
            .iter()
            .all(|budget| *budget < f.app.config.reply_timeout)
    );
}
struct UnavailableClock;
impl Clock for UnavailableClock {
    fn now_ms(&self) -> Result<i64, PortError> {
        Err(PortError::OutcomeUnknown)
    }
}

#[test]
fn nonpositive_timeout_persists_original_destroy_when_clock_is_unavailable() {
    for seconds in [-1, 0] {
        let mut f = fixture();
        let session = f.app.create("1", command()).unwrap();
        let calls = f.host.calls.load(Ordering::SeqCst);
        let app = Arc::try_unwrap(f.app).ok().expect("one application owner");
        f.app = Arc::new(app.with_clock(Arc::new(UnavailableClock)));
        assert_eq!(
            f.app.set_timeout("1", &session.sandbox_id, 1),
            Err(PortError::OutcomeUnknown)
        );
        assert_eq!(f.app.snapshot().unwrap().identity_frontiers(), (1, 1));
        assert_eq!(f.app.set_timeout("1", &session.sandbox_id, seconds), Ok(()));
        let state = f.app.snapshot().unwrap();
        assert_eq!(state.identity_frontiers(), (1, 2));
        assert_eq!(state.reserved(None, None), Some(resources(1)));
        let record = &state.sandboxes()[0];
        assert!(record.terminating());
        assert!(!record.released());
        assert_eq!(
            record.operations().last().unwrap().acceptance_time(),
            sandproof_center_core::AcceptanceTime::Unsampled
        );
        assert_eq!(f.host.calls.load(Ordering::SeqCst), calls);
        assert_eq!(f.app.set_timeout("1", &session.sandbox_id, seconds), Ok(()));
        assert_eq!(f.app.snapshot().unwrap(), state);
    }
}

fn config() -> CenterConfig {
    CenterConfig {
        domain: "example.invalid".into(),
        max_timeout_secs: 300,
        max_lifetime_secs: 600,
        startup_timeout_secs: 180,
        reply_timeout: Duration::from_millis(20),
        poll_interval: Duration::from_millis(1),
        public_ipv4_enabled: false,
    }
}

#[test]
fn durable_confirmation_keeps_repeated_renewals_bounded_and_lost_ack_is_retried() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    for _ in 0..20 {
        f.app.set_timeout("1", &session.sandbox_id, 200).unwrap();
        assert_eq!(
            f.app.snapshot().unwrap().sandboxes()[0].operations().len(),
            2
        );
    }
    f.host.unknown_confirmation.store(true, Ordering::SeqCst);
    f.app.set_timeout("1", &session.sandbox_id, 100).unwrap();
    let retained = f.app.snapshot().unwrap();
    assert_eq!(retained.sandboxes()[0].operations().len(), 3);
    assert_eq!(
        retained.sandboxes()[0]
            .current_running()
            .map(|facts| facts.end_at_ms),
        Some(101_000)
    );
    assert_eq!(
        retained.pending_lifecycle(),
        vec![
            retained.sandboxes()[0]
                .operations()
                .last()
                .unwrap()
                .intent()
                .clone()
        ]
    );
    f.host.unknown_confirmation.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    let compacted = f.app.snapshot().unwrap();
    assert_eq!(compacted.sandboxes()[0].operations().len(), 2);
    assert_eq!(
        compacted.sandboxes()[0]
            .current_running()
            .map(|facts| facts.end_at_ms),
        Some(101_000)
    );
    assert!(f.app.resolve_data_route(&session.envd_access_token).is_ok());
    f.app.kill("1", &session.sandbox_id).unwrap();
}

#[test]
fn terminal_confirmation_without_compaction_retries_before_close_dispatch() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    let node = f
        .host
        .last
        .lock()
        .unwrap()
        .as_ref()
        .unwrap()
        .request
        .binding
        .node
        .clone();
    f.host.unknown_confirmation.store(true, Ordering::SeqCst);
    f.app.kill("1", &session.sandbox_id).unwrap();
    let terminal = f.app.snapshot().unwrap();
    let record = &terminal.sandboxes()[0];
    assert_eq!(record.operations().len(), 2);
    assert!(record.unconfirmed_sdk_renewal().is_none());
    assert!(record.terminal_confirmation.is_none());
    let cleaned = record
        .operations()
        .last()
        .unwrap()
        .terminal()
        .unwrap()
        .clone();
    assert_eq!(f.app.begin_close(&cleaned), Err(PortError::Conflict));
    assert!(f.host.close_requests.lock().unwrap().is_empty());
    f.host.unknown_confirmation.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    let confirmed = f.app.snapshot().unwrap();
    assert_eq!(
        confirmed.sandboxes()[0].terminal_confirmation.as_ref(),
        confirmed.sandboxes()[0]
            .operations()
            .last()
            .unwrap()
            .terminal()
    );
    f.host.unknown_close.store(true, Ordering::SeqCst);
    advance_retention(&f);
    let close = f.app.begin_close(&cleaned).unwrap();
    assert!(f.host.close_requests.lock().unwrap().is_empty()); // decision committed before detached I/O
    f.app.reconcile_once().unwrap();
    assert_eq!(
        f.app.snapshot().unwrap().pending_closes(),
        vec![close.clone()]
    );
    f.host.unknown_close.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    let reopened = f.app.snapshot().unwrap();
    assert!(reopened.sandboxes().is_empty());
    assert_eq!(
        reopened
            .lane(&node, cleaned.request.retention.slot)
            .unwrap()
            .current()
            .unwrap()
            .get(),
        2
    );
    assert_eq!(
        *f.host.close_requests.lock().unwrap(),
        vec![close.clone(), close]
    );
}

#[test]
fn refused_create_keeps_original_destroy_until_exact_terminal_confirmation() {
    let f = fixture();
    f.host.capacity_refusal.store(true, Ordering::SeqCst);
    f.host.unknown_confirmation.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::QuotaExceeded));
    let snapshot = f.app.snapshot().unwrap();
    let record = &snapshot.sandboxes()[0];
    assert_eq!(record.operations().len(), 2);
    assert_eq!(
        record.operations()[0].create_refusal(),
        Some(CreateRefusalReason::Capacity)
    );
    let terminal = record
        .operations()
        .last()
        .unwrap()
        .terminal()
        .unwrap()
        .clone();
    assert!(record.terminal_confirmation.is_none());
    assert_eq!(f.app.begin_close(&terminal), Err(PortError::Conflict));
    f.host.unknown_confirmation.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    let snapshot = f.app.snapshot().unwrap();
    assert_eq!(
        snapshot.sandboxes()[0].terminal_confirmation,
        Some(terminal.clone())
    );
    assert!(f.app.begin_close(&terminal).is_err());
    advance_retention(&f);
    assert!(f.app.begin_close(&terminal).is_ok());
}

#[test]
fn terminal_lane_retirement_retries_exact_close_without_rotating_empty_successors() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    let original = f.host.last.lock().unwrap().clone().unwrap();
    f.app.retire_terminal_history_once().unwrap();
    assert!(f.host.close_requests.lock().unwrap().is_empty());
    f.host.unknown_confirmation.store(true, Ordering::SeqCst);
    f.app.kill("1", &session.sandbox_id).unwrap();
    f.app.retire_terminal_history_once().unwrap();
    assert!(f.host.close_requests.lock().unwrap().is_empty());
    f.host.unknown_confirmation.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    f.host.unknown_close.store(true, Ordering::SeqCst);
    advance_retention(&f);
    f.app.retire_terminal_history_once().unwrap();
    let pending = f.app.snapshot().unwrap().pending_closes();
    assert_eq!(pending.len(), 1);
    assert_eq!(
        pending[0].terminal.request.request.binding.node,
        original.request.binding.node
    );
    assert_eq!(
        pending[0].terminal.request.retention.window,
        original.retention.window
    );
    f.host.unknown_close.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    let successor = f.app.snapshot().unwrap();
    assert!(successor.sandboxes().is_empty());
    assert_eq!(
        successor
            .lane(&original.request.binding.node, original.retention.slot)
            .unwrap()
            .current()
            .unwrap()
            .get(),
        2
    );
    let requests = f.host.close_requests.lock().unwrap().clone();
    assert_eq!(requests, vec![pending[0].clone(), pending[0].clone()]);
    f.app.retire_terminal_history_once().unwrap();
    assert_eq!(*f.host.close_requests.lock().unwrap(), requests);
    let next = f.app.create("1", command()).unwrap();
    assert_ne!(next.sandbox_id, session.sandbox_id);
    assert_eq!(
        f.host
            .last
            .lock()
            .unwrap()
            .as_ref()
            .unwrap()
            .retention
            .window
            .get(),
        2
    );
}

#[test]
fn background_retirement_keeps_a_live_sibling_and_its_original_data_token() {
    let f = fixture();
    let survivor = f.app.create("1", command()).unwrap();
    let original = f.app.snapshot().unwrap().sandboxes()[0].clone();
    let original_view = f.app.get("1", &survivor.sandbox_id).unwrap();
    for round in 1..=8 {
        let peer = f.app.create("1", command()).unwrap();
        let request = f.host.last.lock().unwrap().clone().unwrap();
        assert_eq!(request.retention.window.get(), round);
        assert_ne!(
            request.retention.slot,
            original.operations()[0].intent().retention.slot
        );
        f.app.kill("1", &peer.sandbox_id).unwrap();
        f.host.unknown_close.store(true, Ordering::SeqCst);
        advance_retention(&f);
        f.app.retire_terminal_history_once().unwrap();
        let pending = f.app.snapshot().unwrap().pending_closes();
        assert_eq!(pending.len(), 1);
        assert_eq!(
            pending[0]
                .terminal
                .request
                .request
                .binding
                .session
                .as_protocol_id()
                .as_str(),
            peer.sandbox_id
        );
        assert!(
            f.app
                .resolve_data_route(&survivor.envd_access_token)
                .is_ok()
        );
        f.host.unknown_close.store(false, Ordering::SeqCst);
        f.app.reconcile_once().unwrap();
        let snapshot = f.app.snapshot().unwrap();
        assert_eq!(snapshot.sandboxes(), std::slice::from_ref(&original));
        assert_eq!(f.app.get("1", &survivor.sandbox_id).unwrap(), original_view);
        assert!(
            f.app
                .resolve_data_route(&survivor.envd_access_token)
                .is_ok()
        );
    }
}

#[test]
fn durable_capacity_refusal_is_429_after_original_destroy_cleanup() {
    let f = fixture();
    f.host.capacity_refusal.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::QuotaExceeded));
    let snapshot = f.app.snapshot().unwrap();
    let record = &snapshot.sandboxes()[0];
    assert_eq!(record.operations().len(), 2);
    assert_eq!(
        record.operations()[0].create_refusal(),
        Some(CreateRefusalReason::Capacity)
    );
    let terminal = record.operations()[1].terminal().unwrap();
    assert_eq!(terminal.status, TerminalStatus::Cleaned);
    assert_eq!(record.terminal_confirmation.as_ref(), Some(terminal));
    assert_eq!(snapshot.reserved(None, None), Some(Resources::ZERO));
    f.app.retire_terminal_history_once().unwrap();
    assert_eq!(f.app.snapshot().unwrap().sandboxes().len(), 1);
    advance_retention(&f);
    f.app.retire_terminal_history_once().unwrap();
    assert!(f.app.snapshot().unwrap().sandboxes().is_empty());
    assert_eq!(f.host.calls.load(Ordering::SeqCst), 2);
}

type App = CenterApplication<MemoryAuthority, Host, Templates>;
struct Fixture {
    app: Arc<App>,
    clock: TestClock,
    host: Host,
    unreadable: Arc<AtomicBool>,
    unknown_create: Arc<AtomicBool>,
}
fn fixture() -> Fixture {
    let unreadable = Arc::new(AtomicBool::new(false));
    let unknown_create = Arc::new(AtomicBool::new(false));
    let host = Host::default();
    let clock = host.clock.clone();
    let app = Arc::new(
        CenterApplication::new(
            MemoryAuthority {
                state: state(),
                clock: clock.clone(),
                hidden_sandboxes: Vec::new(),
                query_templates: vec![template()],
                unreadable: Arc::clone(&unreadable),
                unknown_create: Arc::clone(&unknown_create),
                projection_steps: std::collections::VecDeque::new(),
                projection_reads: 0,
                renewal_views: std::collections::VecDeque::new(),
                fence_after_stale: false,
                retirement_step: None,
            },
            host.clone(),
            Templates {
                bound_reads: Arc::new(AtomicU64::new(0)),
            },
            config(),
            &[13; 32],
        )
        .unwrap()
        .with_clock(Arc::new(clock.clone()))
        .with_lifecycle_observation_policy(NodeObservationPolicy {
            health_window_ms: 1000,
            max_clock_skew_ms: 10,
        })
        .unwrap(),
    );
    Fixture {
        app,
        clock,
        host,
        unreadable,
        unknown_create,
    }
}
fn command() -> CreateCommand {
    CreateCommand {
        template_id: "base".into(),
        timeout: None,
        allow_internet_access: Some(false),
        network: None,
        metadata: Some(std::collections::BTreeMap::from([(
            "group".into(),
            "blue".into(),
        )])),
        env_vars: Some(std::collections::BTreeMap::from([(
            "VALUE".into(),
            "x".into(),
        )])),
        idle_policy: None,
    }
}

#[test]
fn private_validation_cannot_issue_public_tokens_or_receive_user_management() {
    let f = fixture();
    let hidden = f.app.create("1", command()).unwrap();
    let visible = f.app.create("1", command()).unwrap();
    f.app.authority.lock().unwrap().hidden_sandboxes =
        vec![hidden.sandbox_id.as_str().try_into().unwrap()];
    let calls = f.host.calls.load(Ordering::SeqCst);
    assert_eq!(f.app.get("1", &hidden.sandbox_id), Err(PortError::NotFound));
    assert_eq!(
        f.app.session_attempt("1", &hidden.sandbox_id),
        Err(PortError::NotFound)
    );
    assert_eq!(
        f.app.resolve_data_route(&hidden.envd_access_token),
        Err(PortError::NotFound)
    );
    assert_eq!(
        f.app
            .connect("1", &hidden.sandbox_id, ConnectCommand { timeout: None }),
        Err(PortError::NotFound)
    );
    assert_eq!(
        f.app.set_timeout("1", &hidden.sandbox_id, 10),
        Err(PortError::NotFound)
    );
    assert_eq!(
        f.app.kill("1", &hidden.sandbox_id),
        Err(PortError::NotFound)
    );
    assert_eq!(f.host.calls.load(Ordering::SeqCst), calls);
    let page = f
        .app
        .list(
            "1",
            sandproof_controller_service::application::ListSelection::default(),
        )
        .unwrap();
    assert_eq!(page.items.len(), 1);
    assert_eq!(page.items[0].sandbox_id, visible.sandbox_id);
    assert_eq!(page.total_running, Some(1));
    assert!(f.app.resolve_data_route(&visible.envd_access_token).is_ok());
    assert_eq!(f.app.snapshot().unwrap().sandboxes().len(), 2);
    assert_eq!(
        f.app.snapshot().unwrap().reserved(None, None),
        Some(resources(2))
    );
    // Hiding is NOT cleanup. The trusted internal driver still sees the SAME
    // record and can commit its original Destroy; no public bypass is added.
    let original = f.app.snapshot().unwrap().sandboxes()[0].operations()[0]
        .intent()
        .clone();
    let destroy = f
        .app
        .authority
        .lock()
        .unwrap()
        .destroy_bound_create(&original)
        .unwrap();
    assert!(f.app.wait_current_terminal(&destroy).is_ok());
    assert_eq!(
        f.app.snapshot().unwrap().reserved(None, None),
        Some(resources(1))
    );
}

#[test]
fn public_create_get_list_reuse_original_options_and_sdk_pagination() {
    let f = fixture();
    let mut request = command();
    request.template_id = "alias".into();
    let session = f.app.create("1", request).unwrap();
    assert_eq!(session.template_id, "base");
    assert_eq!(session.sandbox_id, "sandbox-1");
    let wire = f.host.last.lock().unwrap().clone().unwrap();
    let options: sandproof_controller_service::CreateOptions =
        serde_json::from_slice(&create_binding(&wire).options).unwrap();
    assert!(
        options.template.is_none(),
        "local host paths are never center input"
    );
    assert_eq!(options.env_vars["VALUE"], "x");
    let port = CenterPort::new(Arc::clone(&f.app));
    let detail = port.get("1", &session.sandbox_id).unwrap();
    assert_eq!(detail.info.metadata["group"], "blue");
    assert_eq!(detail.envd_access_token, session.envd_access_token);
    let page = port
        .list(
            "1",
            ListQuery {
                metadata: Some("group=blue".into()),
                ..ListQuery::default()
            },
        )
        .unwrap();
    assert_eq!(page.total_running, Some(1));
    assert_eq!(page.items[0].sandbox_id, session.sandbox_id);
    assert!(
        port.list("2", ListQuery::default())
            .unwrap()
            .items
            .is_empty()
    );
    assert_eq!(port.get("2", &session.sandbox_id), Err(PortError::NotFound));
}

#[test]
fn connect_defaults_extend_only_after_host_confirmation_and_keep_public_token() {
    let f = fixture();
    let mut request = command();
    request.timeout = Some(10);
    let original = f.app.create("1", request).unwrap();
    f.clock.0.store(2000, Ordering::SeqCst);
    let renewed = f
        .app
        .connect("1", &original.sandbox_id, ConnectCommand::default())
        .unwrap();
    assert_eq!(renewed.envd_access_token, original.envd_access_token);
    assert_eq!(
        f.app.get("1", &original.sandbox_id).unwrap().info.end_at_ms,
        302_000
    );
    f.app
        .connect(
            "1",
            &original.sandbox_id,
            ConnectCommand { timeout: Some(1) },
        )
        .unwrap();
    assert_eq!(
        f.app.get("1", &original.sandbox_id).unwrap().info.end_at_ms,
        302_000
    );
    assert_eq!(
        f.app
            .resolve_data_route(&original.envd_access_token)
            .unwrap()
            .identity
            .accepted_version,
        3
    );
}

#[test]
fn stale_node_health_refuses_connect_and_positive_timeout_before_new_intent_or_dispatch() {
    for healthy_until in [0, 999, 1000] {
        let f = fixture();
        let session = f.app.create("1", command()).unwrap();
        {
            let mut authority = f.app.authority.lock().unwrap();
            let node = authority.state.nodes()[0].identity.clone();
            authority.state = authority
                .state
                .refresh_node(&node, healthy_until, Resources::ZERO)
                .unwrap();
        }
        let original = f.app.snapshot().unwrap();
        assert_eq!(
            f.app
                .connect("1", &session.sandbox_id, ConnectCommand::default()),
            Err(PortError::Busy)
        );
        assert_eq!(
            f.app.set_timeout("1", &session.sandbox_id, 100),
            Err(PortError::Busy)
        );
        assert_eq!(f.app.snapshot().unwrap(), original);
        assert_eq!(f.host.calls.load(Ordering::SeqCst), 1);
        // A failed time/health observation must not prevent exact cleanup.
        f.app.kill("1", &session.sandbox_id).unwrap();
        assert_eq!(
            f.app.snapshot().unwrap().reserved(None, None),
            Some(Resources::ZERO)
        );
    }
}

#[test]
fn unhealthy_node_still_accepts_nonpositive_expiry_and_reconciles_original_destroy() {
    for seconds in [0, -1, i64::MIN] {
        let f = fixture();
        let session = f.app.create("1", command()).unwrap();
        {
            let mut authority = f.app.authority.lock().unwrap();
            let node = authority.state.nodes()[0].identity.clone();
            authority.state = authority
                .state
                .refresh_node(&node, 0, Resources::ZERO)
                .unwrap();
        }
        f.app
            .set_timeout("1", &session.sandbox_id, seconds)
            .unwrap();
        assert!(f.app.snapshot().unwrap().sandboxes()[0].terminating());
        assert_eq!(f.host.calls.load(Ordering::SeqCst), 1);
        assert_eq!(
            f.app.snapshot().unwrap().reserved(None, None),
            Some(resources(1))
        );
        f.app.reconcile_once().unwrap();
        assert_eq!(
            f.app.snapshot().unwrap().reserved(None, None),
            Some(Resources::ZERO)
        );
        assert_eq!(f.host.calls.load(Ordering::SeqCst), 2);
    }
}

#[test]
fn set_timeout_can_shorten_and_large_seconds_cap_without_overflow() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    f.app.set_timeout("1", &session.sandbox_id, 2).unwrap();
    assert_eq!(
        f.app.get("1", &session.sandbox_id).unwrap().info.end_at_ms,
        3000
    );
    f.app
        .set_timeout("1", &session.sandbox_id, i64::MAX)
        .unwrap();
    assert_eq!(
        f.app.get("1", &session.sandbox_id).unwrap().info.end_at_ms,
        601_000
    );
}

#[test]
fn nonpositive_expiry_closes_global_routes_but_holds_quota_until_exact_cleanup() {
    for seconds in [0, -1, i64::MIN] {
        let f = fixture();
        let session = f.app.create("1", command()).unwrap();
        f.app
            .set_timeout("1", &session.sandbox_id, seconds)
            .unwrap();
        assert_eq!(
            f.app.resolve_data_route(&session.envd_access_token),
            Err(PortError::NotFound)
        );
        assert_eq!(
            f.app.snapshot().unwrap().reserved(None, None),
            Some(resources(1))
        );
        assert_eq!(
            f.host.calls.load(Ordering::SeqCst),
            1,
            "expiry is not a fake synchronous stop"
        );
        f.app.reconcile_once().unwrap();
        assert_eq!(
            f.app.snapshot().unwrap().reserved(None, None),
            Some(Resources::ZERO)
        );
    }
}

#[test]
fn host_transport_failure_after_admission_is_unknown_and_retains_original_identity() {
    let f = fixture();
    f.host.unknown.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::OutcomeUnknown));
    let original = f.app.snapshot().unwrap().pending_lifecycle()[0].clone();
    assert_eq!(
        original.request.binding.session.as_protocol_id().as_str(),
        "sandbox-1"
    );
    f.host.unknown.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    assert_eq!(f.host.last.lock().unwrap().as_ref().unwrap(), &original);
    assert_eq!(f.app.snapshot().unwrap().sandboxes().len(), 1);
}

#[test]
fn transient_host_budget_refusal_retries_only_the_original_durable_intent() {
    let f = fixture();
    f.host.transient_unknown.store(2, Ordering::SeqCst);
    let session = f.app.create("1", command()).unwrap();
    assert_eq!(f.host.calls.load(Ordering::SeqCst), 3);
    let state = f.app.snapshot().unwrap();
    assert_eq!(state.sandboxes().len(), 1);
    assert_eq!(state.sandboxes()[0].operations().len(), 1);
    let request = state.sandboxes()[0].operations()[0].intent();
    assert_eq!(
        request.request.binding.session.as_protocol_id().as_str(),
        session.sandbox_id
    );
    assert_eq!(request.request.binding.key.sequence.get(), 1);
    assert_eq!(f.host.last.lock().unwrap().as_ref(), Some(request));
}

#[test]
fn unknown_redis_commit_prevents_dispatch_and_cached_read_authorization() {
    let f = fixture();
    f.unknown_create.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::OutcomeUnknown));
    assert_eq!(f.host.calls.load(Ordering::SeqCst), 0);
    assert_eq!(f.app.snapshot(), Err(PortError::OutcomeUnknown));
    f.unknown_create.store(false, Ordering::SeqCst);
    f.app.recover_authority().unwrap();
    f.app.reconcile_once().unwrap();
    assert_eq!(f.app.snapshot().unwrap().sandboxes().len(), 1);
    assert_eq!(
        f.host
            .last
            .lock()
            .unwrap()
            .as_ref()
            .unwrap()
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str(),
        "sandbox-1"
    );
}

#[test]
fn fresh_authority_is_required_for_every_token_and_query() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    assert!(f.app.resolve_data_route(&session.envd_access_token).is_ok());
    f.unreadable.store(true, Ordering::SeqCst);
    assert_eq!(
        f.app.resolve_data_route(&session.envd_access_token),
        Err(PortError::OutcomeUnknown)
    );
    assert_eq!(
        f.app.get("1", &session.sandbox_id),
        Err(PortError::OutcomeUnknown)
    );
    assert_eq!(
        f.app.list(
            "1",
            sandproof_controller_service::application::ListSelection::default()
        ),
        Err(PortError::OutcomeUnknown)
    );
}

#[test]
fn public_tokens_are_instance_bound_and_do_not_route_after_kill_or_expiry() {
    let f = fixture();
    let first = f.app.create("1", command()).unwrap();
    let second = f.app.create("2", command()).unwrap();
    assert_ne!(first.envd_access_token, second.envd_access_token);
    assert_eq!(
        f.app
            .resolve_data_route(&first.envd_access_token)
            .unwrap()
            .identity
            .operation
            .owner
            .as_str(),
        "1"
    );
    let mut bad = first.envd_access_token.clone();
    bad.replace_range(..1, if bad.starts_with('a') { "b" } else { "a" });
    assert_eq!(f.app.resolve_data_route(&bad), Err(PortError::NotFound));
    f.app.kill("1", &first.sandbox_id).unwrap();
    assert_eq!(
        f.app.resolve_data_route(&first.envd_access_token),
        Err(PortError::NotFound)
    );
    assert!(f.app.resolve_data_route(&second.envd_access_token).is_ok());
    f.clock.0.store(301_000, Ordering::SeqCst);
    assert_eq!(
        f.app.resolve_data_route(&second.envd_access_token),
        Err(PortError::NotFound)
    );
}

#[test]
fn malformed_options_and_lifetime_refusals_do_not_allocate_or_contact_host() {
    let f = fixture();
    for timeout in [Some(0), Some(-1), Some(301)] {
        let mut input = command();
        input.timeout = timeout;
        assert_eq!(f.app.create("1", input), Err(PortError::Invalid));
    }
    let mut input = command();
    input
        .env_vars
        .as_mut()
        .unwrap()
        .insert("A=B".into(), "x".into());
    assert_eq!(f.app.create("1", input), Err(PortError::Invalid));
    let mut input = command();
    input
        .metadata
        .as_mut()
        .unwrap()
        .insert("_sandproof_internal".into(), "x".into());
    assert_eq!(f.app.create("1", input), Err(PortError::Invalid));
    let mut input = command();
    input.template_id = "other".into();
    assert_eq!(f.app.create("1", input), Err(PortError::NotFound));
    assert_eq!(f.host.calls.load(Ordering::SeqCst), 0);
    assert_eq!(
        f.app.create("1", command()).unwrap().sandbox_id,
        "sandbox-1"
    );
}

#[test]
fn recorded_receipt_timeout_is_not_success_and_original_pending_survives() {
    let f = fixture();
    f.host.recorded.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::OutcomeUnknown));
    assert_eq!(f.app.snapshot().unwrap().pending_lifecycle().len(), 1);
    assert_eq!(f.app.get("1", "sandbox-1"), Err(PortError::NotFound));
}

#[test]
fn public_adapter_rejects_invalid_list_before_authority_access() {
    let f = fixture();
    f.unreadable.store(true, Ordering::SeqCst);
    let port = CenterPort::new(Arc::clone(&f.app));
    assert_eq!(
        port.list(
            "1",
            ListQuery {
                limit: Some(0),
                ..ListQuery::default()
            }
        ),
        Err(PortError::Invalid)
    );
    assert_eq!(
        port.create(
            "1",
            CreateRequest {
                template_id: "base".into(),
                timeout: Some(-1),
                allow_internet_access: Some(false),
                network: None,
                metadata: None,
                env_vars: None,
                idle_policy: None,
            }
        ),
        Err(PortError::Invalid)
    );
}

#[test]
fn startup_timeout_creates_destroy_intent_without_guessing_absence() {
    let f = fixture();
    f.host.unknown.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::OutcomeUnknown));
    let original = f.app.snapshot().unwrap().pending_lifecycle()[0].clone();
    f.clock.0.store(
        create_binding(&original).startup_deadline_ms,
        Ordering::SeqCst,
    );
    assert_eq!(f.app.reconcile_once(), Ok(0));
    let terminating = f.app.snapshot().unwrap().pending_lifecycle()[0].clone();
    assert_eq!(
        terminating.request.operation,
        LifecycleOperation::Destroy {}
    );
    assert_eq!(
        terminating.request.binding.session.as_protocol_id(),
        original.request.binding.session.as_protocol_id()
    );
    assert_eq!(
        f.app.snapshot().unwrap().sandboxes()[0].operations()[0].intent(),
        &original
    );
    assert_eq!(
        f.app.snapshot().unwrap().reserved(None, None),
        Some(resources(1))
    );
    f.host.unknown.store(false, Ordering::SeqCst);
    f.app.reconcile_once().unwrap();
    assert_eq!(
        f.app.snapshot().unwrap().reserved(None, None),
        Some(Resources::ZERO)
    );
}

#[test]
fn background_shared_storage_failure_is_reported_not_counted_as_host_unknown() {
    let f = fixture();
    f.host.unknown.store(true, Ordering::SeqCst);
    assert_eq!(f.app.create("1", command()), Err(PortError::OutcomeUnknown));
    f.host.unknown.store(false, Ordering::SeqCst);
    *f.host.fence_after_send.lock().unwrap() = Some(Arc::clone(&f.unreadable));
    assert_eq!(f.app.reconcile_once(), Err(PortError::OutcomeUnknown));
    assert_eq!(f.app.snapshot(), Err(PortError::OutcomeUnknown));
}

#[test]
fn slow_network_does_not_hold_center_decision_lock_and_late_ready_cannot_revive_destroy() {
    let mut f = fixture();
    Arc::get_mut(&mut f.app).unwrap().config.reply_timeout = Duration::from_secs(2);
    let (entered_tx, entered_rx) = std::sync::mpsc::sync_channel(1);
    let (release_tx, release_rx) = std::sync::mpsc::sync_channel(1);
    *f.host.gate.lock().unwrap() = Some(NetworkGate {
        entered: entered_tx,
        release: release_rx,
    });
    let app = Arc::clone(&f.app);
    let creator = std::thread::spawn(move || app.create("1", command()));
    entered_rx.recv_timeout(Duration::from_secs(2)).unwrap();
    // NetworkGate has released its own mutex. A destroy can commit and finish
    // while the prior create request is demonstrably still awaiting a reply.
    f.app.kill("1", "sandbox-1").unwrap();
    release_tx.send(()).unwrap();
    assert_eq!(creator.join().unwrap(), Err(PortError::OutcomeUnknown));
    assert!(f.app.snapshot().unwrap().sandboxes()[0].released());
    assert_eq!(f.app.get("1", "sandbox-1"), Err(PortError::NotFound));
}

#[test]
fn public_template_projection_is_cryptographically_bound_to_original_description() {
    let original = template();
    let mut changed = original.clone();
    changed.envd_version = "unrelated".into();
    assert!(!changed.is_valid());
    let mut changed = original.clone();
    changed.template_id = "fake-base".into();
    assert!(!changed.is_valid());
    assert!(original.is_valid());
    assert_eq!(original.digest(), template().digest());
}

#[test]
fn data_token_is_stable_on_same_deployment_restart_but_not_another_key_or_node_generation() {
    let f = fixture();
    let session = f.app.create("1", command()).unwrap();
    let identity = f
        .app
        .resolve_data_route(&session.envd_access_token)
        .unwrap()
        .identity;
    let same = crate::token::Tokens::new(&[13; 32]).unwrap();
    assert_eq!(same.issue(&identity).unwrap(), session.envd_access_token);
    let other = crate::token::Tokens::new(&[14; 32]).unwrap();
    assert!(!other.verify(&identity, &session.envd_access_token));
    let mut new_generation = identity.clone();
    new_generation.node.node_generation =
        new_generation.node.node_generation.checked_next().unwrap();
    assert!(!same.verify(&new_generation, &session.envd_access_token));
    assert!(crate::token::Tokens::new(&[13; 31]).is_err());
    for invalid in ["", "xx", &"g".repeat(64), &"0".repeat(66)] {
        assert!(!same.verify(&identity, invalid));
    }
}

#[test]
fn poll_pause_wakes_immediately_on_notify_lifecycle_state_changed() {
    let mut f = fixture();
    let app = Arc::get_mut(&mut f.app).unwrap();
    app.config.poll_interval = Duration::from_secs(5);
    app.config.reply_timeout = Duration::from_secs(5);
    let waiter_app = Arc::clone(&f.app);
    let started = std::time::Instant::now();
    let waiter = std::thread::spawn(move || {
        let deadline = std::time::Instant::now() + Duration::from_secs(5);
        waiter_app.poll_pause(deadline);
    });
    std::thread::sleep(Duration::from_millis(15));
    f.app.notify_lifecycle_state_changed();
    waiter.join().unwrap();
    assert!(
        started.elapsed() < Duration::from_millis(500),
        "poll_pause did not wake on notify_lifecycle_state_changed (elapsed={:?})",
        started.elapsed()
    );
}

#[derive(Clone)]
struct IdleObsHost {
    inner: Host,
    resume_obs: Arc<Mutex<Option<sandproof_protocol::lifecycle::ResumeObservation>>>,
}

impl HostPort for IdleObsHost {
    fn record_lifecycle(
        &self,
        intent: &AcceptedLifecycleIntent,
        budget: Duration,
    ) -> Result<RecordedLifecycleIntent, PortError> {
        self.inner.record_lifecycle(intent, budget)
    }
    fn observe_lifecycle_create(
        &self,
        original: &AcceptedLifecycleIntent,
        budget: Duration,
    ) -> Result<CreateObservation, PortError> {
        self.inner.observe_lifecycle_create(original, budget)
    }
    fn observe_lifecycle_resume(
        &self,
        _origin: &AcceptedLifecycleIntent,
        _budget: Duration,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, PortError> {
        self.resume_obs
            .lock()
            .unwrap()
            .clone()
            .ok_or(PortError::NotFound)
    }
    fn observe_lifecycle_terminal(
        &self,
        intent: &AcceptedLifecycleIntent,
        budget: Duration,
    ) -> Result<TerminalLifecycleObservation, PortError> {
        self.inner.observe_lifecycle_terminal(intent, budget)
    }
    fn confirm_lifecycle_terminal(
        &self,
        result: &TerminalLifecycleObservation,
        budget: Duration,
    ) -> Result<ConfirmedLifecycleResult, PortError> {
        self.inner.confirm_lifecycle_terminal(result, budget)
    }
    fn confirm_lifecycle_renewal(
        &self,
        result: &RenewalConfirmation,
        budget: Duration,
    ) -> Result<ConfirmedRenewal, PortError> {
        self.inner.confirm_lifecycle_renewal(result, budget)
    }
    fn close_lifecycle_window(
        &self,
        request: &LifecycleWindowClose,
        budget: Duration,
    ) -> Result<ClosedLifecycleWindow, PortError> {
        self.inner.close_lifecycle_window(request, budget)
    }
}

fn apply_unload_observation_to_state(
    state: &CenterState,
    owner: &TenantId,
    session_id: &SessionId,
    expected_version: u64,
    prior: &CurrentReadyFacts,
    now: u64,
    digest_byte: u8,
) -> (CenterState, AcceptedLifecycleIntent) {
    use sandproof_protocol::lifecycle::{
        ContentDigest, UnloadObservation, UnloadOutcome, UnloadedFacts,
    };

    let (unloading, u_intent) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Unload {
                key: state.next_sdk_operation_key(owner).unwrap(),
                session: session_id.clone(),
                expected_version,
            },
            now,
        )
        .unwrap();
    let LifecycleOperation::Unload {
        source_incarnation,
        capture,
    } = u_intent.request.operation
    else {
        unreachable!();
    };
    let unloaded = unloading
        .accept_lifecycle_unload_observation(
            &UnloadObservation {
                request: u_intent.clone(),
                outcome: UnloadOutcome::Unloaded {
                    facts: UnloadedFacts {
                        source_incarnation,
                        capture,
                        manifest_digest: ContentDigest::from_sha256([digest_byte; 32]),
                        material_bytes: 512,
                        started_at_ms: prior.started_at_ms,
                        end_at_ms: prior.end_at_ms,
                        max_end_at_ms: prior.max_end_at_ms,
                        startup_deadline_ms: prior.startup_deadline_ms,
                    },
                },
            },
            now,
        )
        .unwrap();
    (unloaded, u_intent)
}

fn apply_resume_observation_to_state(
    state: &CenterState,
    owner: &TenantId,
    session_id: &SessionId,
    expected_version: u64,
    prior: &CurrentReadyFacts,
    now: u64,
) -> (CenterState, AcceptedLifecycleIntent) {
    use sandproof_protocol::lifecycle::{CurrentResumeReadiness, ResumeObservation};

    let (resuming, r_intent) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Resume {
                key: state.next_sdk_operation_key(owner).unwrap(),
                session: session_id.clone(),
                expected_version,
            },
            now,
        )
        .unwrap();
    let running = resuming
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: r_intent.clone(),
            current_request: r_intent.clone(),
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    observed_at_ms: now,
                    ..prior.clone()
                },
            },
        })
        .unwrap();
    (running, r_intent)
}

fn idle_obs_app() -> (
    CenterApplication<MemoryAuthority, IdleObsHost, Templates>,
    IdleObsHost,
    TestClock,
) {
    let clock = TestClock(Arc::new(AtomicU64::new(1000)));
    let inner = Host {
        clock: clock.clone(),
        ..Host::default()
    };
    let host = IdleObsHost {
        inner,
        resume_obs: Arc::new(Mutex::new(None)),
    };
    let authority = MemoryAuthority {
        state: state(),
        clock: clock.clone(),
        hidden_sandboxes: Vec::new(),
        query_templates: vec![template()],
        unreadable: Arc::new(AtomicBool::new(false)),
        unknown_create: Arc::new(AtomicBool::new(false)),
        projection_steps: std::collections::VecDeque::new(),
        projection_reads: 0,
        renewal_views: std::collections::VecDeque::new(),
        fence_after_stale: false,
        retirement_step: None,
    };
    let app = CenterApplication::new(
        authority,
        host.clone(),
        Templates {
            bound_reads: Arc::new(AtomicU64::new(0)),
        },
        config(),
        &[7; 32],
    )
    .unwrap()
    .with_clock(Arc::new(clock.clone()))
    .with_lifecycle_observation_policy(NodeObservationPolicy {
        health_window_ms: 5_000,
        max_clock_skew_ms: 100,
    })
    .unwrap();
    (app, host, clock)
}

#[test]
fn idle_target_returns_current_intent_and_observes_after_renew_and_continued() {
    use sandproof_protocol::lifecycle::{UnloadObservation, UnloadOutcome};

    let owner: TenantId = "1".try_into().unwrap();
    let (app, host, clock) = idle_obs_app();
    let session = app.create("1", command()).unwrap();
    let session_id: SessionId = session.sandbox_id.as_str().try_into().unwrap();
    app.connect("1", &session.sandbox_id, ConnectCommand::default())
        .unwrap();
    let snap = app.snapshot().unwrap();
    let record = snap.lifecycle_session(&owner, &session_id).unwrap();
    let last_renew = record.operations().last().unwrap().intent().clone();
    let (target_owner, target_intent, expected_version, is_resumed) =
        crate::lifecycle::idle_candidate_target(record).unwrap();
    assert_eq!(target_owner, owner);
    assert_eq!(target_intent, last_renew);
    assert!(!is_resumed);
    let obs = app
        .current_create_observation_before(&target_intent, app.reply_deadline().unwrap())
        .unwrap();
    assert_eq!(obs.current_request, last_renew);

    let prior = record.last_running().unwrap().clone();
    let now = clock.0.load(Ordering::SeqCst);
    let (after_cont, cont_intent) = {
        let mut guard = app.authority.lock().unwrap();
        let (unloading, u_intent) = guard
            .state
            .accept_lifecycle(
                &owner,
                &LifecycleSubmission::Unload {
                    key: guard.state.next_sdk_operation_key(&owner).unwrap(),
                    session: session_id.clone(),
                    expected_version,
                },
                now,
            )
            .unwrap();
        let after = unloading
            .accept_lifecycle_unload_observation(
                &UnloadObservation {
                    request: u_intent.clone(),
                    outcome: UnloadOutcome::OriginalContinued {
                        facts: CurrentReadyFacts {
                            observed_at_ms: now,
                            ..prior
                        },
                    },
                },
                now,
            )
            .unwrap();
        guard.state = after.clone();
        drop(guard);
        host.inner.records.lock().unwrap().push(u_intent.clone());
        (after, u_intent)
    };
    let cont_record = after_cont.lifecycle_session(&owner, &session_id).unwrap();
    let (_, cont_target, _, cont_resumed) =
        crate::lifecycle::idle_candidate_target(cont_record).unwrap();
    assert_eq!(cont_target, cont_intent);
    assert!(!cont_resumed);
    let cont_obs = app
        .current_create_observation_before(&cont_target, app.reply_deadline().unwrap())
        .unwrap();
    assert_eq!(cont_obs.current_request, cont_intent);
}

fn apply_resumed_renew_to_state(
    state: &CenterState,
    owner: &TenantId,
    session_id: &SessionId,
    resumed_intent: &AcceptedLifecycleIntent,
    expected_version: u64,
    prior: &CurrentReadyFacts,
    now: u64,
) -> (CenterState, AcceptedLifecycleIntent) {
    use sandproof_protocol::lifecycle::{CurrentResumeReadiness, ResumeObservation};

    let (renewing, ren_intent) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Renew {
                key: state.next_sdk_operation_key(owner).unwrap(),
                session: session_id.clone(),
                expected_version,
                timeout_secs: 400,
                extend_only: true,
            },
            now,
        )
        .unwrap();
    let renewed = renewing
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: resumed_intent.clone(),
            current_request: ren_intent.clone(),
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    observed_at_ms: now,
                    end_at_ms: now + 400_000,
                    ..prior.clone()
                },
            },
        })
        .unwrap();
    (renewed, ren_intent)
}

fn resume_obs_for(
    request: &AcceptedLifecycleIntent,
    current_request: &AcceptedLifecycleIntent,
    now: u64,
    end_at_ms: u64,
    prior: &CurrentReadyFacts,
) -> sandproof_protocol::lifecycle::ResumeObservation {
    use sandproof_protocol::lifecycle::{CurrentResumeReadiness, ResumeObservation};

    ResumeObservation {
        request: request.clone(),
        current_request: current_request.clone(),
        readiness: CurrentResumeReadiness::Observed {
            facts: CurrentReadyFacts {
                observed_at_ms: now,
                end_at_ms,
                ..prior.clone()
            },
        },
    }
}

#[test]
fn idle_target_observes_after_resume_and_renew_and_cas_rejects_after_destroy() {
    let owner: TenantId = "1".try_into().unwrap();
    let (app, host, clock) = idle_obs_app();
    let session = app.create("1", command()).unwrap();
    let session_id: SessionId = session.sandbox_id.as_str().try_into().unwrap();
    let now = clock.0.load(Ordering::SeqCst);
    let prior = app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &session_id)
        .unwrap()
        .last_running()
        .unwrap()
        .clone();

    let (resumed_state, resumed_intent) = {
        let mut guard = app.authority.lock().unwrap();
        let (unloaded, u_intent) =
            apply_unload_observation_to_state(&guard.state, &owner, &session_id, 1, &prior, now, 9);
        let (running, r_intent) = apply_resume_observation_to_state(
            &unloaded,
            &owner,
            &session_id,
            u_intent.accepted_version,
            &prior,
            now,
        );
        guard.state = running.clone();
        (running, r_intent)
    };
    let record = resumed_state
        .lifecycle_session(&owner, &session_id)
        .unwrap();
    let (_, res_target, res_ver, is_resumed) =
        crate::lifecycle::idle_candidate_target(record).unwrap();
    assert_eq!(res_target, resumed_intent);
    assert!(is_resumed);
    *host.resume_obs.lock().unwrap() = Some(resume_obs_for(
        &resumed_intent,
        &resumed_intent,
        now,
        prior.end_at_ms,
        &prior,
    ));
    assert_eq!(
        app.current_resume_observation_before(&res_target, app.reply_deadline().unwrap())
            .unwrap()
            .current_request,
        resumed_intent
    );

    let (res_ren_state, res_ren_intent) = {
        let mut guard = app.authority.lock().unwrap();
        let out = apply_resumed_renew_to_state(
            &guard.state,
            &owner,
            &session_id,
            &resumed_intent,
            res_ver,
            &prior,
            now,
        );
        guard.state = out.0.clone();
        out
    };
    let rr_record = res_ren_state
        .lifecycle_session(&owner, &session_id)
        .unwrap();
    let (_, rr_target, rr_ver, rr_is_resumed) =
        crate::lifecycle::idle_candidate_target(rr_record).unwrap();
    assert_eq!(rr_target, res_ren_intent);
    assert!(rr_is_resumed);
    *host.resume_obs.lock().unwrap() = Some(resume_obs_for(
        &resumed_intent,
        &res_ren_intent,
        now,
        now + 400_000,
        &prior,
    ));
    assert_eq!(
        app.current_resume_observation_before(&rr_target, app.reply_deadline().unwrap())
            .unwrap()
            .current_request,
        res_ren_intent
    );
    assert_destroy_blocks_stale_unload(&res_ren_state, &owner, &session_id, rr_ver, now);
}

fn assert_destroy_blocks_stale_unload(
    state: &CenterState,
    owner: &TenantId,
    session_id: &SessionId,
    expected_version: u64,
    now: u64,
) {
    let (after_destroy, _) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Destroy {
                key: state.next_sdk_operation_key(owner).unwrap(),
                session: session_id.clone(),
                expected_version,
            },
            now,
        )
        .unwrap();
    assert!(
        after_destroy
            .accept_lifecycle(
                owner,
                &LifecycleSubmission::Unload {
                    key: after_destroy.next_sdk_operation_key(owner).unwrap(),
                    session: session_id.clone(),
                    expected_version,
                },
                now,
            )
            .is_err()
    );
}

fn cycle_unload_and_resume_in_fixture(
    f: &Fixture,
    owner: &TenantId,
    session_id: &SessionId,
    prior: &CurrentReadyFacts,
    now: u64,
    token: &str,
    round: u8,
) {
    let unload_ver = {
        let mut guard = f.app.authority.lock().unwrap();
        let cur = guard
            .state
            .lifecycle_session(owner, session_id)
            .unwrap()
            .current_version()
            .unwrap();
        let (unloaded, u_intent) = apply_unload_observation_to_state(
            &guard.state,
            owner,
            session_id,
            cur,
            prior,
            now,
            round + 1,
        );
        guard.state = unloaded;
        u_intent.accepted_version
    };
    assert!(matches!(
        f.app.resolve_data_route_or_wake_target(token).unwrap(),
        DataRouteResolution::NeedsGate {
            phase: sandproof_center_core::SessionPhase::Unloaded,
            auto_resume_enabled: true,
            terminal_or_destroyed: false,
            ..
        }
    ));
    {
        let mut guard = f.app.authority.lock().unwrap();
        guard.state = apply_resume_observation_to_state(
            &guard.state,
            owner,
            session_id,
            unload_ver,
            prior,
            now,
        )
        .0;
    }
    match f.app.resolve_data_route_or_wake_target(token).unwrap() {
        DataRouteResolution::Ready {
            route,
            refreshed_token,
        } => {
            assert_eq!(route.identity.incarnation.get(), u64::from(round) + 2);
            assert_eq!(refreshed_token.as_deref(), Some(token));
        }
        DataRouteResolution::NeedsGate { .. } => panic!("expected Ready after Resume"),
    }
}

#[test]
fn resolve_data_route_or_wake_target_keeps_symmetric_token_for_auto_resume() {
    use sandproof_protocol::lifecycle::{IdlePolicy, TimeoutAction};

    let f = fixture();
    let mut cmd = command();
    cmd.idle_policy = Some(IdlePolicy {
        idle_timeout_ms: 10_000,
        on_timeout: TimeoutAction::Pause,
        auto_resume: true,
    });
    let session = f.app.create("1", cmd).unwrap();
    let owner: TenantId = "1".try_into().unwrap();
    let session_id: SessionId = session.sandbox_id.as_str().try_into().unwrap();
    let initial_token = session.envd_access_token.clone();
    let prior = f
        .app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &session_id)
        .unwrap()
        .last_running()
        .unwrap()
        .clone();
    let now = f.clock.0.load(Ordering::SeqCst);

    for round in 0..2u8 {
        cycle_unload_and_resume_in_fixture(
            &f,
            &owner,
            &session_id,
            &prior,
            now,
            &initial_token,
            round,
        );
    }
    assert_eq!(
        f.app
            .get("1", &session.sandbox_id)
            .unwrap()
            .envd_access_token,
        initial_token
    );

    let mut guard = f.app.authority.lock().unwrap();
    let cur = guard
        .state
        .lifecycle_session(&owner, &session_id)
        .unwrap()
        .current_version()
        .unwrap();
    guard.state = guard
        .state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: guard.state.next_sdk_operation_key(&owner).unwrap(),
                session: session_id,
                expected_version: cur,
            },
            now,
        )
        .unwrap()
        .0;
    drop(guard);
    assert!(matches!(
        f.app
            .resolve_data_route_or_wake_target(&initial_token)
            .unwrap(),
        DataRouteResolution::NeedsGate {
            terminal_or_destroyed: true,
            ..
        }
    ));
}

#[test]
fn resolve_data_route_or_wake_target_rejects_old_token_when_auto_resume_disabled() {
    use sandproof_protocol::lifecycle::{IdlePolicy, TimeoutAction};

    let f = fixture();
    let owner: TenantId = "1".try_into().unwrap();
    let now = f.clock.0.load(Ordering::SeqCst);
    let mut no_auto_cmd = command();
    no_auto_cmd.idle_policy = Some(IdlePolicy {
        idle_timeout_ms: 10_000,
        on_timeout: TimeoutAction::Pause,
        auto_resume: false,
    });
    let no_auto = f.app.create("1", no_auto_cmd).unwrap();
    let sid: SessionId = no_auto.sandbox_id.as_str().try_into().unwrap();
    let prior = f
        .app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &sid)
        .unwrap()
        .last_running()
        .unwrap()
        .clone();
    {
        let mut guard = f.app.authority.lock().unwrap();
        let (unloaded, u_intent) =
            apply_unload_observation_to_state(&guard.state, &owner, &sid, 1, &prior, now, 5);
        let (running, _) = apply_resume_observation_to_state(
            &unloaded,
            &owner,
            &sid,
            u_intent.accepted_version,
            &prior,
            now,
        );
        guard.state = running;
    }
    assert_eq!(
        f.app
            .resolve_data_route_or_wake_target(&no_auto.envd_access_token),
        Err(PortError::NotFound)
    );
}

fn setup_unloaded_with_zero_exec_slots(
    unload_at_ms: u64,
) -> (
    Fixture,
    SessionId,
    sandproof_protocol::lifecycle::PublicResumeRequest,
    sandproof_protocol::lifecycle::OperationKey,
) {
    let f = fixture();
    let owner: TenantId = "1".try_into().unwrap();
    f.clock.0.store(unload_at_ms, Ordering::SeqCst);
    let created = f.app.create("1", command()).unwrap();
    let sid: SessionId = created.sandbox_id.as_str().try_into().unwrap();
    let prior = f
        .app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &sid)
        .unwrap()
        .last_running()
        .unwrap()
        .clone();
    let req = {
        let mut guard = f.app.authority.lock().unwrap();
        let (unloaded, u_intent) = apply_unload_observation_to_state(
            &guard.state,
            &owner,
            &sid,
            1,
            &prior,
            unload_at_ms,
            5,
        );
        let node = u_intent.request.binding.node.clone();
        let mut zero_free = resources(8);
        zero_free.instances = 0;
        let refreshed = unloaded
            .refresh_node_capacity(&node, unload_at_ms + 120_000, zero_free, Some(0))
            .unwrap();
        guard.state = refreshed;
        let key = guard.state.next_sdk_operation_key(&owner).unwrap();
        let req = sandproof_protocol::lifecycle::PublicResumeRequest {
            window: key.window,
            sequence: key.sequence,
            expected_version: u_intent.accepted_version,
        };
        (req, key)
    };
    (f, sid, req.0, req.1)
}

fn run_resume_with_retry(
    f: &Fixture,
    sid: &SessionId,
    req: &sandproof_protocol::lifecycle::PublicResumeRequest,
    key: &sandproof_protocol::lifecycle::OperationKey,
) -> Result<sandproof_protocol::lifecycle::PublicAcceptance, PortError> {
    let owner: TenantId = "1".try_into().unwrap();
    f.app.resume_lifecycle_with_retry(
        &owner,
        sid,
        || {
            let now = f.clock.0.load(Ordering::SeqCst);
            let mut guard = f.app.authority.lock().unwrap();
            let (next, intent) = guard
                .state
                .accept_lifecycle(
                    &owner,
                    &LifecycleSubmission::Resume {
                        key: key.clone(),
                        session: sid.clone(),
                        expected_version: req.expected_version,
                    },
                    now,
                )
                .map_err(|error| {
                    crate::application::authority_error(
                        sandproof_center_store::authority::AuthorityError::from(error),
                    )
                })?;
            guard.state = next;
            Ok(intent)
        },
        || f.app.snapshot(),
    )
}

#[test]
fn resume_lifecycle_fails_fast_without_observer_active() {
    let (f, sid, req, key) = setup_unloaded_with_zero_exec_slots(1_000);
    assert!(!f.app.observer_active());
    let started = std::time::Instant::now();
    assert_eq!(
        run_resume_with_retry(&f, &sid, &req, &key),
        Err(PortError::QuotaExceeded)
    );
    assert!(started.elapsed() < Duration::from_millis(200));
}

#[test]
fn resume_lifecycle_fails_fast_on_stale_unload_even_with_observer_active() {
    let (f, sid, req, key) = setup_unloaded_with_zero_exec_slots(1_000);
    f.app.mark_observer_active();
    // Advance clock past RECENT_UNLOAD_GRACE_MS (60_000 ms).
    f.clock.0.store(62_000, Ordering::SeqCst);
    let started = std::time::Instant::now();
    assert_eq!(
        run_resume_with_retry(&f, &sid, &req, &key),
        Err(PortError::QuotaExceeded)
    );
    assert!(started.elapsed() < Duration::from_millis(200));
}

#[test]
fn resume_lifecycle_retries_recently_unloaded_session_until_capacity_refreshes() {
    let (f, sid, req, key) = setup_unloaded_with_zero_exec_slots(1_000);
    f.app.mark_observer_active();
    let app = Arc::clone(&f.app);
    let owner: TenantId = "1".try_into().unwrap();
    let sid_clone = sid.clone();
    let refresher = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(40));
        let mut guard = app.authority.lock().unwrap();
        let node = guard
            .state
            .lifecycle_session(&owner, &sid_clone)
            .unwrap()
            .operations()
            .last()
            .unwrap()
            .intent()
            .request
            .binding
            .node
            .clone();
        let mut one_free = resources(8);
        one_free.instances = 1;
        guard.state = guard
            .state
            .refresh_node_capacity(&node, 61_000, one_free, Some(1))
            .unwrap();
        drop(guard);
        app.notify_lifecycle_state_changed();
    });
    let accepted = run_resume_with_retry(&f, &sid, &req, &key).unwrap();
    refresher.join().unwrap();
    assert_eq!(accepted.accepted_version, 3);
    assert!(f.app.take_force_observation_refresh());
}

#[test]
#[allow(clippy::too_many_lines)]
fn resume_lifecycle_fails_fast_when_another_session_occupies_slot() {
    let f = fixture();
    let owner: TenantId = "1".try_into().unwrap();
    let deployment_id: sandproof_protocol::DeploymentId = "deployment".try_into().unwrap();
    let identity = NodeIdentity {
        deployment_id: deployment_id.clone(),
        node_id: "host".try_into().unwrap(),
        node_generation: 1.try_into().unwrap(),
    };
    let center = CenterIdentity {
        deployment: deployment_id.clone(),
        center: "center".try_into().unwrap(),
    };
    let bounds = Bounds {
        max_nodes: 1,
        max_templates_per_node: 1,
        max_sandboxes: 2,
        operations_per_sandbox: 8,
        max_options_bytes: 4096,
        result_retention_ms: RESULT_RETENTION_MS,
        platform: resources(2),
    };
    let tpl = template();
    let mut node_limit = resources(1);
    node_limit.disk_bytes = resources(2).disk_bytes;
    f.app.authority.lock().unwrap().state = CenterState::new(
        deployment_id,
        bounds,
        vec![NodeRegistration {
            retention_slots: 2,
            role: sandproof_center_core::NodeRole::Runtime,
            identity: identity.clone(),
            limit: node_limit,
            mode: NodeMode::Accepting,
            healthy_until_ms: u64::MAX,
            free: node_limit,
            free_execution_slots: Some(1),
            templates: vec![AvailableTemplate {
                revision: tpl.revision,
                digest: tpl.digest,
            }],
            protocol_version: 2,
        }],
        vec![TenantBudget {
            tenant: owner.clone(),
            limit: resources(2),
        }],
        center,
        vec![LifecycleWindow {
            owner: owner.clone(),
            window: 9.try_into().unwrap(),
        }],
    )
    .unwrap();
    f.clock.0.store(1_000, Ordering::SeqCst);
    let first = f.app.create("1", command()).unwrap();
    let sid: SessionId = first.sandbox_id.as_str().try_into().unwrap();
    let prior = f
        .app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &sid)
        .unwrap()
        .last_running()
        .unwrap()
        .clone();
    {
        let mut guard = f.app.authority.lock().unwrap();
        let (unloaded, _) =
            apply_unload_observation_to_state(&guard.state, &owner, &sid, 1, &prior, 1_000, 5);
        guard.state = unloaded;
    }
    let _second = f.app.create("1", command()).unwrap();
    let (req, key) = {
        let mut guard = f.app.authority.lock().unwrap();
        let mut zero_free = resources(1);
        zero_free.instances = 0;
        zero_free.cpu = 0;
        zero_free.memory_bytes = 0;
        guard.state = guard
            .state
            .refresh_node_capacity(&identity, 61_000, zero_free, Some(0))
            .unwrap();
        let expected_version = guard
            .state
            .lifecycle_session(&owner, &sid)
            .unwrap()
            .current_version()
            .unwrap();
        let key = guard.state.next_sdk_operation_key(&owner).unwrap();
        (
            sandproof_protocol::lifecycle::PublicResumeRequest {
                window: key.window,
                sequence: key.sequence,
                expected_version,
            },
            key,
        )
    };
    f.app.mark_observer_active();
    f.clock.0.store(1_500, Ordering::SeqCst);
    let started = std::time::Instant::now();
    assert_eq!(
        run_resume_with_retry(&f, &sid, &req, &key),
        Err(PortError::QuotaExceeded)
    );
    assert!(started.elapsed() < Duration::from_millis(200));
}

#[test]
fn fork_lifecycle_with_retry_recovers_after_unload_and_releases_admission_permit() {
    let f = fixture();
    let created = f.app.create("1", command()).unwrap();
    let owner: sandproof_protocol::TenantId = "1".try_into().unwrap();
    let sid = sandproof_protocol::lifecycle::SessionId::try_from(created.sandbox_id.as_str())
        .unwrap();
    let identity = f.app.snapshot().unwrap().nodes()[0].identity.clone();
    let prior_intent = f
        .app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &sid)
        .unwrap()
        .operations()[0]
        .intent()
        .clone();
    let prior_running = f
        .app
        .snapshot()
        .unwrap()
        .lifecycle_session(&owner, &sid)
        .unwrap()
        .last_running()
        .unwrap()
        .clone();
    {
        let mut guard = f.app.authority.lock().unwrap();
        let (unloaded, _) = apply_unload_observation_to_state(
            &guard.state,
            &owner,
            &sid,
            1,
            &prior_running,
            1_000,
            5,
        );
        guard.state = unloaded;
        let mut zero_free = resources(1);
        zero_free.instances = 0;
        zero_free.cpu = 0;
        zero_free.memory_bytes = 0;
        guard.state = guard
            .state
            .refresh_node_capacity(&identity, 61_000, zero_free, Some(0))
            .unwrap();
    }
    f.app.mark_observer_active();
    f.clock.0.store(1_500, Ordering::SeqCst);

    let admission = sandproof_api::admission::RequestAdmission::new(
        sandproof_api::admission::RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        },
    )
    .unwrap();
    let lease = admission
        .try_acquire(sandproof_api::admission::RequestClass::Ordinary)
        .unwrap();
    let _guard = sandproof_api::admission::enter_request_lease(Arc::clone(&lease));

    let attempts = std::sync::atomic::AtomicUsize::new(0);
    let permit_observed_free = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let app = &f.app;
    let state_for_snap = f.app.snapshot().unwrap();
    let result = app.fork_lifecycle_with_retry(
        &owner,
        &sid,
        || {
            let n = attempts.fetch_add(1, Ordering::SeqCst);
            if n == 0 {
                let adm = Arc::clone(&admission);
                let app_ref = Arc::clone(&f.app);
                let flag = Arc::clone(&permit_observed_free);
                std::thread::spawn(move || {
                    for _ in 0..20 {
                        if let Some(sibling) =
                            adm.try_acquire(sandproof_api::admission::RequestClass::Ordinary)
                        {
                            flag.store(true, Ordering::SeqCst);
                            drop(sibling);
                            app_ref.notify_lifecycle_state_changed();
                            return;
                        }
                        std::thread::sleep(Duration::from_millis(2));
                    }
                });
                Err(PortError::QuotaExceeded)
            } else {
                Ok(prior_intent.clone())
            }
        },
        || Some(resources(1)),
        || Ok(state_for_snap.clone()),
    );
    assert!(result.is_ok());
    assert!(
        permit_observed_free.load(Ordering::SeqCst),
        "fork_lifecycle_with_retry must release RequestAdmission permit while waiting"
    );
    assert!(attempts.load(Ordering::SeqCst) >= 2);
}
