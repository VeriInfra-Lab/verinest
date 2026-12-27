//! Portable M3 integration tests for idle-pause compaction, transparent
//! singleflight auto-resume, `/health` isolation, and `Destroy` CAS races.
#![cfg(unix)]

#[path = "../../../shared/internal-rpc/tests/support/tls.rs"]
mod tls;
#[path = "../../../shared/protocol/tests/support/lifecycle.rs"]
mod wire;

use axum::{
    Router,
    body::Body,
    http::{HeaderMap, Method, Request, Response, StatusCode, Version},
};
use sandproof_api::{PortError, admission::RequestAdmission, admission::RequestAdmissionLimits};
use sandproof_center_core::{
    AvailableTemplate, Bounds, CenterState, CreateParameters, DecisionError, LifecycleSubmission,
    LifecycleWindow, NodeMode, NodeRegistration, NodeRole, Sandbox, SessionPhase, TenantBudget,
};
use sandproof_center_service::{
    ACCESS_TOKEN_HEADER, DataRoute, DataRouteAuthorizer, DataRouteResolution,
    LIFECYCLE_VERSION_HEADER, RegisteredHost, RegisteredHosts, gateway_router_with_authorizer,
};
use sandproof_controller_service::CreateOptions;
use sandproof_data_transport::TransferLimits;
use sandproof_internal::{
    ClientTls, DataReceiver, InternalClient, InternalServer, LifecycleReceiver, Limits,
    ReceiveError, RegisteredEndpoint, ServerTls, cache::CacheReceiver,
    lifecycle::CenterPeerRegistration, status::StatusReceiver, template::ValidationReceiver,
};
use sandproof_protocol::{
    TenantId,
    lifecycle::{
        AcceptedLifecycleIntent, AuthenticatedCenterContext, CenterIdentity, ContentDigest,
        CreateObservation, CurrentCreateReadiness, CurrentReadyFacts, CurrentResumeReadiness,
        IdlePolicy, IncarnationId, LifecycleAccessIdentity, LifecycleOperation, OperationKey,
        ResumeObservation, SessionId, TerminalLifecycleObservation, TerminalStatus, TimeoutAction,
        UnloadObservation, UnloadOutcome, UnloadedFacts,
    },
};
use std::{
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, AtomicUsize, Ordering},
    },
    time::Duration,
};
use tokio::{
    net::TcpListener,
    sync::{Notify, oneshot},
    task::JoinHandle,
};
use tower::ServiceExt;

const VALID_TOKEN: &str = "m3-auto-resume-valid-token";

fn base_state(operations_per_sandbox: u16) -> CenterState {
    let host = wire::node("host-a");
    let deployment = host.deployment_id.clone();
    CenterState::new(
        deployment.clone(),
        Bounds {
            max_nodes: 1,
            max_templates_per_node: 2,
            max_sandboxes: 2,
            operations_per_sandbox,
            max_options_bytes: 512,
            result_retention_ms: 100,
            platform: wire::resources(2),
        },
        vec![NodeRegistration {
            identity: host,
            retention_slots: 2,
            role: NodeRole::Runtime,
            limit: wire::resources(2),
            mode: NodeMode::Accepting,
            healthy_until_ms: 10_000_000,
            free: wire::resources(2),
            free_execution_slots: Some(2),
            templates: vec![AvailableTemplate {
                revision: wire::binding().template_revision,
                digest: wire::binding().template_digest,
            }],
            protocol_version: sandproof_protocol::internal::INTERNAL_PROTOCOL_VERSION,
        }],
        vec![TenantBudget {
            tenant: "1".try_into().unwrap(),
            limit: wire::resources(2),
        }],
        CenterIdentity {
            deployment,
            center: "center".try_into().unwrap(),
        },
        vec![LifecycleWindow {
            owner: "1".try_into().unwrap(),
            window: 1.try_into().unwrap(),
        }],
    )
    .unwrap()
}

fn idle_create_options(auto_resume: bool) -> Vec<u8> {
    serde_json::to_vec(&CreateOptions {
        idle_policy: Some(IdlePolicy {
            idle_timeout_ms: 10_000,
            on_timeout: TimeoutAction::Pause,
            auto_resume,
        }),
        ..CreateOptions::default()
    })
    .unwrap()
}

fn create_running_sandbox(
    operations_per_sandbox: u16,
    auto_resume: bool,
) -> (CenterState, AcceptedLifecycleIntent, CurrentReadyFacts) {
    let owner: TenantId = "1".try_into().unwrap();
    let initial = base_state(operations_per_sandbox);
    let key = OperationKey {
        deployment: wire::node("host-a").deployment_id,
        owner: owner.clone(),
        window: 1.try_into().unwrap(),
        sequence: 1.try_into().unwrap(),
    };
    let (creating, intent) = initial
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Create {
                key,
                parameters: CreateParameters {
                    template_revision: wire::binding().template_revision,
                    template_digest: wire::binding().template_digest,
                    resources: wire::resources(1),
                    options: idle_create_options(auto_resume),
                    startup_timeout_ms: 500,
                    timeout_ms: 500_000,
                    max_lifetime_ms: 5_000_000,
                },
            },
            100,
        )
        .unwrap();
    let facts = CurrentReadyFacts {
        started_at_ms: 100,
        end_at_ms: 500_100,
        max_end_at_ms: 5_000_100,
        startup_deadline_ms: 600,
        observed_at_ms: 110,
    };
    let running = creating
        .accept_lifecycle_create_observation(&CreateObservation {
            request: intent.clone(),
            current_request: intent.clone(),
            historical_create_succeeded: true,
            readiness: CurrentCreateReadiness::Observed {
                facts: facts.clone(),
            },
        })
        .unwrap();
    (running, intent, facts)
}

fn unload_sandbox_to_unloaded(
    state: &CenterState,
    owner: &TenantId,
    session: &SessionId,
    facts: &CurrentReadyFacts,
    now_ms: u64,
    digest_seed: u8,
) -> (CenterState, AcceptedLifecycleIntent) {
    let expected_version = state
        .lifecycle_session(owner, session)
        .unwrap()
        .current_version()
        .unwrap();
    let (unloading, unload_intent) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Unload {
                key: state.next_sdk_operation_key(owner).unwrap(),
                session: session.clone(),
                expected_version,
            },
            now_ms,
        )
        .unwrap();
    let LifecycleOperation::Unload {
        source_incarnation,
        capture,
    } = unload_intent.request.operation
    else {
        panic!("expected Unload operation");
    };
    let unloaded = unloading
        .accept_lifecycle_unload_observation(
            &UnloadObservation {
                request: unload_intent.clone(),
                outcome: UnloadOutcome::Unloaded {
                    facts: UnloadedFacts {
                        source_incarnation,
                        capture,
                        manifest_digest: ContentDigest::from_sha256([digest_seed; 32]),
                        material_bytes: 4096,
                        started_at_ms: facts.started_at_ms,
                        end_at_ms: facts.end_at_ms,
                        max_end_at_ms: facts.max_end_at_ms,
                        startup_deadline_ms: facts.startup_deadline_ms,
                    },
                },
            },
            now_ms + 5,
        )
        .unwrap();
    (unloaded, unload_intent)
}

fn resume_sandbox_to_running(
    state: &CenterState,
    owner: &TenantId,
    session: &SessionId,
    expected_version: u64,
    facts: &CurrentReadyFacts,
    now_ms: u64,
) -> Result<(CenterState, AcceptedLifecycleIntent), DecisionError> {
    let (resuming, resume_intent) = state.accept_lifecycle(
        owner,
        &LifecycleSubmission::Resume {
            key: state.next_sdk_operation_key(owner)?,
            session: session.clone(),
            expected_version,
        },
        now_ms,
    )?;
    let running = resuming.accept_lifecycle_resume_observation(&ResumeObservation {
        request: resume_intent.clone(),
        current_request: resume_intent.clone(),
        readiness: CurrentResumeReadiness::Observed {
            facts: CurrentReadyFacts {
                observed_at_ms: now_ms + 5,
                ..facts.clone()
            },
        },
    })?;
    Ok((running, resume_intent))
}

fn current_incarnation(record: &Sandbox) -> IncarnationId {
    let origin = record.current_execution_origin().unwrap();
    match origin.request.operation {
        LifecycleOperation::Create {
            target_incarnation, ..
        }
        | LifecycleOperation::Resume {
            target_incarnation, ..
        } => target_incarnation,
        _ => panic!("expected Create or Resume execution origin"),
    }
}

struct TriggerGate {
    entered: Arc<Notify>,
    release: Arc<Notify>,
}

struct CenterStateRoutes {
    state: Mutex<CenterState>,
    owner: TenantId,
    session: SessionId,
    facts: CurrentReadyFacts,
    clock_ms: AtomicU64,
    notify: Arc<Notify>,
    trigger_count: AtomicUsize,
    resolve_gate_count: AtomicUsize,
    trigger_gate: Option<TriggerGate>,
}

impl CenterStateRoutes {
    fn new(
        state: CenterState,
        owner: TenantId,
        session: SessionId,
        facts: CurrentReadyFacts,
        trigger_gate: Option<TriggerGate>,
    ) -> Self {
        Self {
            state: Mutex::new(state),
            owner,
            session,
            facts,
            clock_ms: AtomicU64::new(300),
            notify: Arc::new(Notify::new()),
            trigger_count: AtomicUsize::new(0),
            resolve_gate_count: AtomicUsize::new(0),
            trigger_gate,
        }
    }

    fn route_for(&self, record: &Sandbox) -> DataRoute {
        let origin = record.current_execution_origin().unwrap();
        let accepted_version = record.current_version().unwrap();
        let now_ms = self.clock_ms.load(Ordering::SeqCst);
        DataRoute {
            restored: None,
            branch: None,
            identity: LifecycleAccessIdentity {
                protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
                center: CenterIdentity {
                    deployment: origin.center.deployment.clone(),
                    center: origin.center.center.clone(),
                },
                node: origin.request.binding.node.clone(),
                session: self.session.clone(),
                operation: origin.request.binding.key.clone(),
                accepted_version,
                incarnation: current_incarnation(record),
            },
            authorized_at_ms: now_ms,
            max_end_at_ms: self.facts.max_end_at_ms,
        }
    }
}

impl DataRouteAuthorizer for CenterStateRoutes {
    fn resolve(&self, _: &HeaderMap, _: &str) -> Result<DataRoute, PortError> {
        Err(PortError::NotFound)
    }

    fn resolve_or_wake(
        &self,
        _: &HeaderMap,
        token: &str,
    ) -> Result<DataRouteResolution, PortError> {
        if token != VALID_TOKEN {
            return Err(PortError::NotFound);
        }
        let guard = self.state.lock().unwrap();
        let record = guard
            .lifecycle_session(&self.owner, &self.session)
            .ok_or(PortError::NotFound)?;
        let phase = record.phase();
        let current_version = record.current_version().ok_or(PortError::NotFound)?;
        let terminal_or_destroyed = record.terminating()
            || record.released()
            || matches!(
                phase,
                SessionPhase::StateLost | SessionPhase::Terminating | SessionPhase::Cleaned
            );
        if phase == SessionPhase::Running && !terminal_or_destroyed {
            let route = self.route_for(record);
            return Ok(DataRouteResolution::Ready {
                route: Box::new(route),
                refreshed_token: Some(format!("refreshed-v{current_version}")),
            });
        }
        self.resolve_gate_count.fetch_add(1, Ordering::SeqCst);
        Ok(DataRouteResolution::NeedsGate {
            owner: self.owner.clone(),
            session: self.session.clone(),
            phase,
            auto_resume_enabled: true,
            terminal_or_destroyed,
            current_version,
        })
    }

    fn trigger_auto_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
    ) -> Result<(), PortError> {
        self.trigger_count.fetch_add(1, Ordering::SeqCst);
        if let Some(gate) = &self.trigger_gate {
            gate.entered.notify_waiters();
            tokio::runtime::Handle::current().block_on(gate.release.notified());
        }
        let mut guard = self.state.lock().unwrap();
        let now_ms = self.clock_ms.fetch_add(10, Ordering::SeqCst);
        let record = guard
            .lifecycle_session(owner, session)
            .ok_or(PortError::NotFound)?;
        if record.terminating() || record.phase() != SessionPhase::Unloaded {
            return Err(PortError::Conflict);
        }
        match resume_sandbox_to_running(
            &guard,
            owner,
            session,
            expected_version,
            &self.facts,
            now_ms,
        ) {
            Ok((running, _)) => {
                *guard = running;
                drop(guard);
                self.notify.notify_waiters();
                Ok(())
            }
            Err(DecisionError::Stale | DecisionError::Conflict) => Err(PortError::Conflict),
            Err(DecisionError::NotFound) => Err(PortError::NotFound),
            Err(_) => Err(PortError::Busy),
        }
    }

    fn wait_notify(&self) -> Option<Arc<Notify>> {
        Some(Arc::clone(&self.notify))
    }
}

struct LoopbackHostReceiver {
    received_versions: Arc<Mutex<Vec<u64>>>,
}

impl LifecycleReceiver for LoopbackHostReceiver {
    async fn observe_resume(
        &self,
        _: AcceptedLifecycleIntent,
        _: AuthenticatedCenterContext,
    ) -> Result<ResumeObservation, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}

impl DataReceiver for LoopbackHostReceiver {
    async fn receive_data(
        &self,
        identity: LifecycleAccessIdentity,
        _context: AuthenticatedCenterContext,
        _request: Request<Body>,
    ) -> Response<Body> {
        self.received_versions
            .lock()
            .unwrap()
            .push(identity.accepted_version);
        Response::builder()
            .status(StatusCode::OK)
            .body(Body::from("ok"))
            .unwrap()
    }
}

impl ValidationReceiver for LoopbackHostReceiver {
    async fn validation_evidence(
        &self,
        _: sandproof_internal::template::ValidationRequest,
        _: AuthenticatedCenterContext,
    ) -> Result<sandproof_internal::template::ValidationEvidence, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}

impl CacheReceiver for LoopbackHostReceiver {
    async fn cache_template(
        &self,
        _: sandproof_internal::cache::CacheRequest,
    ) -> Result<sandproof_internal::cache::CacheAvailability, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}

impl StatusReceiver for LoopbackHostReceiver {
    async fn status(
        &self,
        _: sandproof_internal::status::StatusRequest,
    ) -> Result<sandproof_internal::status::HostStatus, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}

fn test_limits() -> TransferLimits {
    TransferLimits {
        file_upload_bytes: 65_536,
        file_download_bytes: 65_536,
        command_input_bytes: 65_536,
        rpc_request_bytes: 65_536,
        rpc_response_bytes: 65_536,
        max_transfers: 32,
        max_transfers_per_vm: 16,
        control_reserve: 1,
        request_idle_seconds: 5,
        file_idle_seconds: 5,
        write_idle_seconds: 5,
    }
}

fn test_admission() -> Arc<RequestAdmission> {
    RequestAdmission::new(RequestAdmissionLimits {
        max_pending_requests: 32,
        control_reserve: 1,
    })
    .unwrap()
}

async fn start_loopback_mtls_host() -> (
    RegisteredHosts,
    Arc<Mutex<Vec<u64>>>,
    oneshot::Sender<()>,
    JoinHandle<()>,
) {
    let certs = tls::certificates();
    let server_tls = ServerTls::new(
        certs.host.material(),
        vec![certs.ca.der().clone()],
        vec![certs.center.pin()],
    )
    .unwrap();
    let node = wire::node("host-a");
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop_tx, stop_rx) = oneshot::channel::<()>();
    let center_id = CenterIdentity {
        deployment: node.deployment_id.clone(),
        center: "center".try_into().unwrap(),
    };
    let received_versions = Arc::new(Mutex::new(Vec::new()));
    let server = InternalServer::new(
        server_tls,
        node.clone(),
        Limits::new(32, Duration::from_secs(2), Duration::from_secs(5)).unwrap(),
        LoopbackHostReceiver {
            received_versions: Arc::clone(&received_versions),
        },
    )
    .with_center_peer(
        CenterPeerRegistration::new(center_id, node.clone(), vec![certs.center.pin()]).unwrap(),
    )
    .unwrap();
    let server_task = tokio::spawn(async move {
        let _ = server.serve(listener, stop_rx).await;
    });
    let client_tls = ClientTls::new(
        certs.center.material(),
        vec![certs.ca.der().clone()],
        vec![certs.host.pin()],
    )
    .unwrap();
    let client = InternalClient::new(
        client_tls,
        RegisteredEndpoint::new(addr, "host.test".into(), node.clone()).unwrap(),
        Limits::new(32, Duration::from_secs(2), Duration::from_secs(5)).unwrap(),
    );
    let hosts = RegisteredHosts::new(
        vec![RegisteredHost {
            identity: node,
            client,
        }],
        tokio::runtime::Handle::current(),
    )
    .unwrap();
    (hosts, received_versions, stop_tx, server_task)
}

fn dummy_hosts() -> RegisteredHosts {
    let certs = tls::certificates();
    let client_tls = ClientTls::new(
        certs.center.material(),
        vec![certs.ca.der().clone()],
        vec![certs.host.pin()],
    )
    .unwrap();
    let node = wire::node("host-a");
    let client = InternalClient::new(
        client_tls,
        RegisteredEndpoint::new(
            "127.0.0.1:9".parse().unwrap(),
            "host.test".into(),
            node.clone(),
        )
        .unwrap(),
        Limits::new(16, Duration::from_secs(1), Duration::from_secs(1)).unwrap(),
    );
    RegisteredHosts::new(
        vec![RegisteredHost {
            identity: node,
            client,
        }],
        tokio::runtime::Handle::current(),
    )
    .unwrap()
}

fn build_data_request(idx: usize) -> Request<Body> {
    if idx.is_multiple_of(2) {
        Request::builder()
            .version(Version::HTTP_11)
            .method(Method::POST)
            .uri("/process.Process/Start")
            .header("x-access-token", VALID_TOKEN)
            .header("content-type", "application/json")
            .body(Body::from(r#"{"cmd":"echo ok"}"#))
            .unwrap()
    } else {
        Request::builder()
            .version(Version::HTTP_11)
            .method(Method::GET)
            .uri("/files?path=/tmp/x")
            .header("x-access-token", VALID_TOKEN)
            .body(Body::empty())
            .unwrap()
    }
}

fn build_gateway(routes: Arc<CenterStateRoutes>, hosts: RegisteredHosts) -> Router {
    gateway_router_with_authorizer(
        routes as Arc<dyn DataRouteAuthorizer>,
        hosts,
        test_admission(),
        test_limits(),
    )
    .unwrap()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn ten_way_singleflight_auto_resume_forwards_and_followup_unload_succeeds() {
    let owner: TenantId = "1".try_into().unwrap();
    let (running, create_intent, facts) = create_running_sandbox(8, true);
    let session = create_intent.request.binding.session;
    let (unloaded, _) = unload_sandbox_to_unloaded(&running, &owner, &session, &facts, 200, 1);

    let (hosts, received_versions, stop_tx, server_task) = start_loopback_mtls_host().await;
    let leader_entered = Arc::new(Notify::new());
    let release_leader = Arc::new(Notify::new());
    let routes = Arc::new(CenterStateRoutes::new(
        unloaded,
        owner.clone(),
        session.clone(),
        facts,
        Some(TriggerGate {
            entered: Arc::clone(&leader_entered),
            release: Arc::clone(&release_leader),
        }),
    ));
    let gateway = build_gateway(Arc::clone(&routes), hosts);

    let barrier = Arc::new(tokio::sync::Barrier::new(10));
    let mut tasks = Vec::with_capacity(10);
    for idx in 0..10 {
        let app = gateway.clone();
        let barrier = Arc::clone(&barrier);
        tasks.push(tokio::spawn(async move {
            barrier.wait().await;
            app.oneshot(build_data_request(idx)).await.unwrap()
        }));
    }
    while routes.resolve_gate_count.load(Ordering::SeqCst) < 10
        || routes.trigger_count.load(Ordering::SeqCst) < 1
    {
        tokio::task::yield_now().await;
    }
    tokio::time::sleep(Duration::from_millis(20)).await;
    assert_eq!(routes.trigger_count.load(Ordering::SeqCst), 1);
    release_leader.notify_one();

    let mut returned_version = None;
    for task in tasks {
        let resp = task.await.unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let ver_header = resp
            .headers()
            .get(LIFECYCLE_VERSION_HEADER)
            .and_then(|v| v.to_str().ok())
            .unwrap();
        assert_eq!(ver_header, "3");
        assert_eq!(
            resp.headers()
                .get(ACCESS_TOKEN_HEADER)
                .and_then(|v| v.to_str().ok()),
            Some("refreshed-v3")
        );
        returned_version = Some(ver_header.parse::<u64>().unwrap());
    }
    assert_eq!(routes.trigger_count.load(Ordering::SeqCst), 1);
    assert_eq!(received_versions.lock().unwrap().as_slice(), &[3; 10]);

    let synced_version = returned_version.unwrap();
    let after_resume = routes.state.lock().unwrap().clone();
    let (unloading, unload_intent) = after_resume
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: after_resume.next_sdk_operation_key(&owner).unwrap(),
                session: session.clone(),
                expected_version: synced_version,
            },
            400,
        )
        .unwrap();
    assert_eq!(unload_intent.accepted_version, 4);
    let (terminating, _) = unloading
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: unloading.next_sdk_operation_key(&owner).unwrap(),
                session,
                expected_version: unload_intent.accepted_version,
            },
            410,
        )
        .unwrap();
    assert!(terminating.is_valid());

    let _ = stop_tx.send(());
    let _ = server_task.await;
}

fn verify_sixteen_idle_resume_rounds_and_destroy(operations_per_sandbox: u16) {
    let owner: TenantId = "1".try_into().unwrap();
    let (mut state, create_intent, facts) = create_running_sandbox(operations_per_sandbox, true);
    state = state.with_host_cycle_compaction(true);
    let session = create_intent.request.binding.session;
    let mut prev_version = create_intent.accepted_version;
    let mut now_ms = 200u64;

    for round in 1..=16u64 {
        let seed = u8::try_from(round).unwrap();
        let (unloaded, unload_intent) =
            unload_sandbox_to_unloaded(&state, &owner, &session, &facts, now_ms, seed);
        assert!(unload_intent.accepted_version > prev_version);
        prev_version = unload_intent.accepted_version;
        assert!(
            unloaded
                .lifecycle_session(&owner, &session)
                .unwrap()
                .operations()
                .len()
                < usize::from(operations_per_sandbox),
            "non-destroy ops must preserve reserved Destroy slot (round={round})"
        );

        let (running, resume_intent) = resume_sandbox_to_running(
            &unloaded,
            &owner,
            &session,
            unload_intent.accepted_version,
            &facts,
            now_ms + 10,
        )
        .unwrap();
        assert!(resume_intent.accepted_version > prev_version);
        prev_version = resume_intent.accepted_version;
        let sandbox = running.lifecycle_session(&owner, &session).unwrap();
        assert!(sandbox.operations().len() < usize::from(operations_per_sandbox));
        assert!(running.is_valid());
        state = running;
        now_ms += 30;
    }

    let sandbox = state.lifecycle_session(&owner, &session).unwrap();
    assert!(sandbox.compacted_cycle_through.is_some());
    assert_eq!(prev_version, 33);

    let (terminating, destroy_intent) = state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: state.next_sdk_operation_key(&owner).unwrap(),
                session: session.clone(),
                expected_version: prev_version,
            },
            now_ms,
        )
        .unwrap();
    assert!(
        terminating
            .lifecycle_session(&owner, &session)
            .unwrap()
            .operations()
            .len()
            <= usize::from(operations_per_sandbox)
    );
    let cleaned = terminating
        .accept_lifecycle_terminal_observation(
            &TerminalLifecycleObservation {
                request: destroy_intent,
                status: TerminalStatus::Cleaned,
            },
            now_ms + 5,
        )
        .unwrap();
    assert!(cleaned.is_valid());
    assert!(
        cleaned
            .lifecycle_session(&owner, &session)
            .unwrap()
            .released()
    );
}

#[test]
fn sixteen_idle_unload_auto_resume_rounds_preserve_destroy_slot() {
    verify_sixteen_idle_resume_rounds_and_destroy(8);
    verify_sixteen_idle_resume_rounds_and_destroy(5);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn concurrent_destroy_cas_race_during_auto_resume_returns_401_without_zombie_resume() {
    let owner: TenantId = "1".try_into().unwrap();
    let (running, create_intent, facts) = create_running_sandbox(8, true);
    let session = create_intent.request.binding.session;
    let (unloaded, unload_intent) =
        unload_sandbox_to_unloaded(&running, &owner, &session, &facts, 200, 7);

    let leader_entered = Arc::new(Notify::new());
    let release_leader = Arc::new(Notify::new());
    let routes = Arc::new(CenterStateRoutes::new(
        unloaded,
        owner.clone(),
        session.clone(),
        facts,
        Some(TriggerGate {
            entered: Arc::clone(&leader_entered),
            release: Arc::clone(&release_leader),
        }),
    ));
    let gateway = build_gateway(Arc::clone(&routes), dummy_hosts());

    let leader_app = gateway.clone();
    let leader_task =
        tokio::spawn(async move { leader_app.oneshot(build_data_request(0)).await.unwrap() });
    leader_entered.notified().await;

    let mut follower_tasks = Vec::with_capacity(5);
    for idx in 1..=5 {
        let app = gateway.clone();
        follower_tasks.push(tokio::spawn(async move {
            app.oneshot(build_data_request(idx)).await.unwrap()
        }));
    }
    while routes.resolve_gate_count.load(Ordering::SeqCst) < 6 {
        tokio::task::yield_now().await;
    }
    tokio::time::sleep(Duration::from_millis(20)).await;

    {
        let mut guard = routes.state.lock().unwrap();
        let (terminating, destroy_intent) = guard
            .accept_lifecycle(
                &owner,
                &LifecycleSubmission::Destroy {
                    key: guard.next_sdk_operation_key(&owner).unwrap(),
                    session: session.clone(),
                    expected_version: unload_intent.accepted_version,
                },
                320,
            )
            .unwrap();
        assert_eq!(destroy_intent.accepted_version, 3);
        *guard = terminating;
    }
    release_leader.notify_waiters();

    assert_eq!(
        leader_task.await.unwrap().status(),
        StatusCode::UNAUTHORIZED
    );
    for task in follower_tasks {
        assert_eq!(task.await.unwrap().status(), StatusCode::UNAUTHORIZED);
    }
    assert_eq!(routes.trigger_count.load(Ordering::SeqCst), 1);

    let final_state = routes.state.lock().unwrap();
    let sandbox = final_state.lifecycle_session(&owner, &session).unwrap();
    assert!(sandbox.terminating());
    assert_eq!(sandbox.operations().len(), 3);
}

#[tokio::test]
async fn health_probe_on_unloaded_sandbox_never_triggers_auto_resume() {
    let owner: TenantId = "1".try_into().unwrap();
    let (running, create_intent, facts) = create_running_sandbox(8, true);
    let session = create_intent.request.binding.session;
    let (unloaded, _) = unload_sandbox_to_unloaded(&running, &owner, &session, &facts, 200, 9);

    let routes = Arc::new(CenterStateRoutes::new(
        unloaded,
        owner.clone(),
        session.clone(),
        facts,
        None,
    ));
    let gateway = build_gateway(Arc::clone(&routes), dummy_hosts());

    for (path, expected_status) in [
        ("/health", StatusCode::UNAUTHORIZED),
        ("/health/", StatusCode::NOT_FOUND),
    ] {
        let req = Request::builder()
            .version(Version::HTTP_11)
            .method(Method::GET)
            .uri(path)
            .header("x-access-token", VALID_TOKEN)
            .body(Body::empty())
            .unwrap();
        let resp = gateway.clone().oneshot(req).await.unwrap();
        assert_eq!(resp.status(), expected_status, "path={path}");
    }
    assert_eq!(routes.trigger_count.load(Ordering::SeqCst), 0);
    assert_eq!(
        routes
            .state
            .lock()
            .unwrap()
            .lifecycle_session(&owner, &session)
            .unwrap()
            .phase(),
        SessionPhase::Unloaded
    );
}
