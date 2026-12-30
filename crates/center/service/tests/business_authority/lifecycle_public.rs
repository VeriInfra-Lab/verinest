//! Original Redis business envelope; cache observations are controlled inputs.
//! No VM/Ready/Unloaded or manager-process acceptance is claimed by this fixture.
use super::*;
use sandproof_center_service::LifecyclePolicy;
use sandproof_protocol::lifecycle::{CreateParameters, PublicCreateRequest, PublicSessionPhase};
use std::{
    net::SocketAddrV4,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
};

#[path = "lifecycle_window_replay.rs"]
mod expired_window;

fn policy() -> LifecyclePolicy {
    LifecyclePolicy {
        max_timeout_secs: 5,
        max_lifetime_secs: 5,
        startup_timeout_secs: 1,
        public_ipv4_enabled: false,
    }
}
pub(super) fn request() -> PublicCreateRequest {
    let template =
        PublicTemplate::from_binding(descriptor("base", None), "base-r1".try_into().unwrap())
            .unwrap();
    PublicCreateRequest {
        window: 1.try_into().unwrap(),
        sequence: 1.try_into().unwrap(),
        parameters: CreateParameters {
            template_revision: template.revision().clone(),
            template_digest: template.digest(),
            resources: resources(1),
            options: serde_json::to_vec(&CreateOptions {
                networking: Some(CreateNetworking {
                    allow_internet_access: Some(false),
                    network: None,
                }),
                ..CreateOptions::default()
            })
            .unwrap(),
            startup_timeout_ms: 1000,
            timeout_ms: 5000,
            max_lifetime_ms: 5000,
        },
        idle_policy: None,
    }
}
pub(super) fn setup(fixture: &Engine, proxy: &reply_loss::ReplyLoss) -> SharedBusinessAuthority {
    setup_with_operation_limit(
        fixture,
        proxy.address,
        envelope().center.bounds().operations_per_sandbox,
    )
}

pub(super) fn setup_with_health_check_ttl(
    fixture: &Engine,
    proxy: &reply_loss::ReplyLoss,
    ttl: std::time::Duration,
) -> SharedBusinessAuthority {
    setup_with_options(
        fixture,
        proxy.address,
        envelope().center.bounds().operations_per_sandbox,
        ttl,
    )
}

pub(super) fn setup_with_operation_limit(
    fixture: &Engine,
    address: SocketAddrV4,
    operations_per_sandbox: u16,
) -> SharedBusinessAuthority {
    setup_with_options(
        fixture,
        address,
        operations_per_sandbox,
        sandproof_center_store::DEFAULT_HEALTH_CHECK_TTL,
    )
}

fn setup_with_options(
    fixture: &Engine,
    address: SocketAddrV4,
    operations_per_sandbox: u16,
    health_check_ttl: std::time::Duration,
) -> SharedBusinessAuthority {
    let mut state = envelope();
    let mut bounds = state.center.bounds().clone();
    bounds.operations_per_sandbox = operations_per_sandbox;
    // A registered second owner exercises cross-tenant refusal, independently
    // of the earlier rejection of an unregistered request-window domain.
    state.center = CenterState::new(
        state.center.deployment().clone(),
        bounds,
        state.center.nodes().to_vec(),
        ["8", "9"]
            .into_iter()
            .map(|id| TenantBudget {
                tenant: id.try_into().unwrap(),
                limit: resources(2),
            })
            .collect(),
        state.center.center_identity().clone(),
        ["8", "9"]
            .into_iter()
            .map(|id| sandproof_center_core::LifecycleWindow {
                owner: id.try_into().unwrap(),
                window: 1.try_into().unwrap(),
            })
            .collect(),
    )
    .unwrap();
    let (ledger, _) = RedisLedger::initialize(
        engine::endpoint(address),
        Engine::config(state.required_block_bytes())
            .with_health_check_ttl(health_check_ttl)
            .unwrap(),
        fixture.lease(),
        &state,
    )
    .unwrap();
    let business = SharedBusinessAuthority::new(CenterAuthority::attach(ledger).unwrap());
    let p = request().parameters;
    let cache = sandproof_internal::cache::CacheRequest {
        node: wire::node("host-a"),
        revision: p.template_revision,
        digest: p.template_digest,
        descriptor: descriptor("base", None),
    };
    business
        .register_cache(
            &cache,
            &sandproof_internal::cache::CacheAvailability {
                node: cache.node.clone(),
                revision: cache.revision.clone(),
                digest: cache.digest,
            },
        )
        .unwrap();
    business
}

// BusinessEnvelope/RegistryMetadata intentionally have no PartialEq. Keep
// direct equality for ALL CenterState fields, including private lifecycle
// state, rather than replacing that check with a JSON projection. For metadata
// compare the complete durable representation and assert all five actual
// RegistryMetadata fields are present; neither type has a serde skip/custom
// serializer. Also independently check the original protected registration.
pub(super) fn assert_same_business_state(
    actual: &BusinessEnvelope<RegistryMetadata>,
    expected: &BusinessEnvelope<RegistryMetadata>,
) {
    assert_eq!(actual.center, expected.center);
    assert!(actual.metadata.registration_matches(&expected.metadata));
    let metadata = serde_json::to_value(&actual.metadata).unwrap();
    let mut fields: Vec<_> = metadata
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    fields.sort_unstable();
    assert_eq!(
        fields,
        [
            "budget",
            "catalog",
            "private_builds",
            "registrations",
            "registry"
        ]
    );
    assert_eq!(metadata, serde_json::to_value(&expected.metadata).unwrap());
}

#[test]
fn public_replay_preserves_full_relative_parameters_without_reading_new_clock() {
    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let business = setup(&fixture, &proxy);
    let owner = "8".try_into().unwrap();
    let request = request();
    let reads = Arc::new(AtomicUsize::new(0));
    let reads_bg = Arc::clone(&reads);
    let first = business
        .accept_public_create(&owner, &request, policy(), move || {
            reads_bg.fetch_add(1, Ordering::SeqCst);
            Ok(100)
        })
        .unwrap();
    assert_eq!(reads.load(Ordering::SeqCst), 1);
    let mut lowered = policy();
    lowered.max_timeout_secs = 1;
    lowered.max_lifetime_secs = 1;
    assert_eq!(
        business.accept_public_create(&owner, &request, lowered, || panic!(
            "replay must not read current clock"
        )),
        Ok(first.clone())
    );
    let mut changed = request.clone();
    changed.parameters.timeout_ms -= 1;
    assert_eq!(
        business.accept_public_create(&owner, &changed, policy(), || panic!(
            "full-input conflict precedes current clock"
        )),
        Err(PortError::Conflict)
    );
    let view = business
        .query_public_lifecycle(&owner, &first.request.binding.session)
        .unwrap();
    assert_eq!(view.phase, PublicSessionPhase::Creating);
    assert_eq!(view.operation, first.request.binding.key);
    assert_eq!(view.current_version, 1);
    assert_eq!(
        business.query_public_lifecycle(&"9".try_into().unwrap(), &view.session),
        Err(PortError::NotFound)
    );
    assert_eq!(business.snapshot().unwrap().center.sandboxes().len(), 1);
}

#[test]
fn protected_template_shape_options_and_lifetime_are_checked_before_commit() {
    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let business = setup(&fixture, &proxy);
    let owner = "8".try_into().unwrap();
    let before = serde_json::to_value(business.snapshot().unwrap()).unwrap();
    for (mut request, error) in [
        (
            {
                let mut r = request();
                r.parameters.resources.cpu += 1;
                r
            },
            PortError::Invalid,
        ),
        (
            {
                let mut r = request();
                r.parameters.template_digest[0] ^= 1;
                r
            },
            PortError::NotFound,
        ),
        (
            {
                let mut r = request();
                r.parameters.max_lifetime_ms = 6000;
                r
            },
            PortError::Invalid,
        ),
        (
            {
                let mut r = request();
                r.parameters.options = vec![255];
                r
            },
            PortError::Invalid,
        ),
    ] {
        request.sequence = 2.try_into().unwrap();
        assert_eq!(
            business.accept_public_create(&owner, &request, policy(), || panic!(
                "invalid protected input precedes current clock"
            )),
            Err(error)
        );
        assert_eq!(
            serde_json::to_value(business.snapshot().unwrap()).unwrap(),
            before
        );
    }
}

#[test]
fn unknown_public_commit_fences_query_then_recovers_original_key_and_deadline() {
    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let business = setup(&fixture, &proxy);
    let owner = "8".try_into().unwrap();
    let request = request();
    proxy.lose_after(1);
    assert_eq!(
        business.accept_public_create(&owner, &request, policy(), || Ok(100)),
        Err(PortError::OutcomeUnknown)
    );
    let session = sandproof_protocol::lifecycle::SessionId::try_from("sandbox-1").unwrap();
    assert_eq!(
        business.query_public_lifecycle(&owner, &session),
        Err(PortError::OutcomeUnknown)
    );
    AuthorityPort::recover(&mut business.clone()).unwrap();
    let intent = business
        .accept_public_create(&owner, &request, policy(), || {
            panic!("recovered original key must not allocate a new deadline")
        })
        .unwrap();
    assert_eq!(intent.request.binding.session, session);
    assert_eq!(business.snapshot().unwrap().center.sandboxes().len(), 1);
    let sandproof_protocol::lifecycle::LifecycleOperation::Create { create, .. } =
        intent.request.operation
    else {
        panic!("expected original create")
    };
    assert_eq!(create.startup_deadline_ms, 1100);
}

pub(super) const OWNER_KEY: &str = "lifecycle-http-owner-fixture-only-key-0001";
pub(super) const OTHER_KEY: &str = "lifecycle-http-other-fixture-only-key-0002";
pub(super) fn public_credentials() -> Vec<sandproof_api::ApiCredential> {
    vec![
        sandproof_api::ApiCredential {
            tenant: "8".into(),
            secret: OWNER_KEY.into(),
        },
        sandproof_api::ApiCredential {
            tenant: "9".into(),
            secret: OTHER_KEY.into(),
        },
    ]
}
pub(super) async fn send_public(
    router: &axum::Router,
    method: &str,
    path: &str,
    secret: &str,
    value: Option<&serde_json::Value>,
) -> axum::response::Response {
    use axum::{body::Body, http::Request};
    use tower::ServiceExt;
    let mut builder = Request::builder()
        .method(method)
        .uri(path)
        .header("x-api-key", secret);
    let body = if let Some(value) = value {
        builder = builder.header("content-type", "application/json");
        Body::from(serde_json::to_vec(value).unwrap())
    } else {
        Body::empty()
    };
    router
        .clone()
        .oneshot(builder.body(body).unwrap())
        .await
        .unwrap()
}
pub(super) async fn read_public<T: serde::de::DeserializeOwned>(
    response: axum::response::Response,
) -> T {
    serde_json::from_slice(
        &axum::body::to_bytes(response.into_body(), 4096)
            .await
            .unwrap(),
    )
    .unwrap()
}
async fn assert_public_views<P: sandproof_api::ControllerPort>(
    router: &axum::Router,
    port: std::sync::Arc<P>,
    accepted: &sandproof_protocol::lifecycle::PublicAcceptance,
) {
    use axum::http::StatusCode;
    use sandproof_protocol::lifecycle::PublicSessionView;
    let path = format!(
        "/sandproof/lifecycle/sessions/{}",
        accepted.session.as_protocol_id().as_str()
    );
    let response = send_public(router, "GET", &path, OWNER_KEY, None).await;
    assert_eq!(response.status(), StatusCode::OK);
    let view: PublicSessionView = read_public(response).await;
    assert_eq!(view.session, accepted.session);
    assert_eq!(view.operation, accepted.key);
    assert_eq!(view.phase, PublicSessionPhase::Creating);
    assert_eq!(
        send_public(router, "GET", &path, OTHER_KEY, None)
            .await
            .status(),
        StatusCode::NOT_FOUND
    );
    // A v3 durable acceptance cannot become a legacy session/credential or
    // physical Running claim through the old public projection.
    let legacy = sandproof_api::router(port, public_credentials()).unwrap();
    let path = format!("/sandboxes/{}", accepted.session.as_protocol_id().as_str());
    assert_eq!(
        send_public(&legacy, "GET", &path, OWNER_KEY, None)
            .await
            .status(),
        StatusCode::NOT_FOUND
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn actual_public_http_port_commits_only_authenticated_full_input_and_replays() {
    use axum::http::StatusCode;
    use sandproof_api::admission::RequestAdmission;
    use sandproof_center_service::CenterPort;
    use sandproof_protocol::lifecycle::PublicAcceptance;
    use std::sync::Arc;
    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let business = setup(&fixture, &proxy);
    let (_, application, _) = templates::application(&business, false);
    let port = Arc::new(CenterPort::new(Arc::new(application)));
    let router = sandproof_api::lifecycle::router_with_admission(
        port.clone(),
        public_credentials(),
        Arc::new(RequestAdmission::default()),
    )
    .unwrap();
    let input = request();
    let value = serde_json::to_value(&input).unwrap();
    let path = "/sandproof/lifecycle/create";
    let before = business.snapshot().unwrap();
    assert_eq!(
        send_public(&router, "POST", path, "wrong", Some(&value))
            .await
            .status(),
        StatusCode::UNAUTHORIZED
    );
    let mut forged = value.clone();
    forged["owner"] = "9".into();
    assert_eq!(
        send_public(&router, "POST", path, OWNER_KEY, Some(&forged))
            .await
            .status(),
        StatusCode::BAD_REQUEST
    );
    assert_same_business_state(&business.snapshot().unwrap(), &before);
    let response = send_public(&router, "POST", path, OWNER_KEY, Some(&value)).await;
    assert_eq!(response.status(), StatusCode::ACCEPTED);
    let accepted: PublicAcceptance = read_public(response).await;
    assert_eq!(accepted.key.owner.as_str(), "8");
    assert_eq!(accepted.key.deployment, engine::deployment());
    assert_eq!(accepted.key.window, input.window);
    assert_eq!(accepted.key.sequence, input.sequence);
    let saved = business.snapshot().unwrap();
    assert_eq!(saved.center.sandboxes().len(), 1);
    assert_eq!(saved.center.pending_lifecycle().len(), 1);
    let response = send_public(&router, "POST", path, OWNER_KEY, Some(&value)).await;
    assert_eq!(response.status(), StatusCode::ACCEPTED);
    assert_eq!(read_public::<PublicAcceptance>(response).await, accepted);
    assert_same_business_state(&business.snapshot().unwrap(), &saved);
    let mut changed = value;
    changed["parameters"]["timeout_ms"] = 4999.into();
    assert_eq!(
        send_public(&router, "POST", path, OWNER_KEY, Some(&changed))
            .await
            .status(),
        StatusCode::CONFLICT
    );
    assert_same_business_state(&business.snapshot().unwrap(), &saved);
    assert_public_views(&router, port, &accepted).await;
}

#[derive(Clone, Default)]
struct IdleMockHost {
    create_obs_calls: std::sync::Arc<AtomicUsize>,
    resume_obs_calls: std::sync::Arc<AtomicUsize>,
    records: std::sync::Arc<
        std::sync::Mutex<Vec<sandproof_protocol::lifecycle::AcceptedLifecycleIntent>>,
    >,
    next_create_obs:
        std::sync::Arc<std::sync::Mutex<Option<sandproof_protocol::lifecycle::CreateObservation>>>,
    next_resume_obs:
        std::sync::Arc<std::sync::Mutex<Option<sandproof_protocol::lifecycle::ResumeObservation>>>,
}

impl sandproof_center_service::HostPort for IdleMockHost {
    fn record_lifecycle(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::RecordedLifecycleIntent, PortError> {
        self.records.lock().unwrap().push(intent.clone());
        Ok(sandproof_protocol::lifecycle::RecordedLifecycleIntent {
            intent: intent.clone(),
            current_session_version: intent.accepted_version,
            current: true,
            terminal: false,
        })
    }
    fn observe_lifecycle_create(
        &self,
        _: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, PortError> {
        self.create_obs_calls.fetch_add(1, Ordering::SeqCst);
        self.next_create_obs
            .lock()
            .unwrap()
            .clone()
            .ok_or(PortError::NotFound)
    }
    fn observe_lifecycle_resume(
        &self,
        _: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, PortError> {
        self.resume_obs_calls.fetch_add(1, Ordering::SeqCst);
        self.next_resume_obs
            .lock()
            .unwrap()
            .clone()
            .ok_or(PortError::NotFound)
    }
    fn observe_lifecycle_terminal(
        &self,
        _: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::TerminalLifecycleObservation, PortError> {
        Err(PortError::NotFound)
    }
    fn confirm_lifecycle_terminal(
        &self,
        _: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::ConfirmedLifecycleResult, PortError> {
        Err(PortError::NotFound)
    }
    fn confirm_lifecycle_renewal(
        &self,
        _: &sandproof_protocol::lifecycle::RenewalConfirmation,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::ConfirmedRenewal, PortError> {
        Err(PortError::NotFound)
    }
    fn close_lifecycle_window(
        &self,
        _: &sandproof_protocol::lifecycle::LifecycleWindowClose,
        _: std::time::Duration,
    ) -> Result<sandproof_protocol::lifecycle::ClosedLifecycleWindow, PortError> {
        Err(PortError::NotFound)
    }
}

struct FixedTestClock(std::sync::Arc<std::sync::atomic::AtomicU64>);
impl sandproof_controller_service::application::Clock for FixedTestClock {
    fn now_ms(&self) -> Result<i64, PortError> {
        i64::try_from(self.0.load(Ordering::SeqCst)).map_err(|_| PortError::Busy)
    }
}

fn setup_idle_test_app(
    business: &SharedBusinessAuthority,
    host: IdleMockHost,
    clock_ms: std::sync::Arc<std::sync::atomic::AtomicU64>,
) -> sandproof_center_service::CenterApplication<
    SharedBusinessAuthority,
    IdleMockHost,
    impl sandproof_center_service::TemplateProvider,
> {
    use sandproof_center_service::{CenterApplication, NodeObservationPolicy};
    use std::time::Duration;

    CenterApplication::new(
        business.clone(),
        host,
        templates::template_provider(business),
        sandproof_center_service::CenterConfig {
            domain: "sandbox.test".into(),
            max_timeout_secs: 300,
            max_lifetime_secs: 300,
            startup_timeout_secs: 1,
            reply_timeout: Duration::from_secs(1),
            poll_interval: Duration::from_millis(10),
            public_ipv4_enabled: false,
        },
        &[19; 32],
    )
    .unwrap()
    .with_clock(std::sync::Arc::new(FixedTestClock(clock_ms)))
    .with_lifecycle_observation_policy(NodeObservationPolicy {
        health_window_ms: 5_000,
        max_clock_skew_ms: 100,
    })
    .unwrap()
}

fn create_idle_running_session(
    business: &SharedBusinessAuthority,
    owner: &sandproof_protocol::TenantId,
) -> (
    sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    sandproof_protocol::lifecycle::CurrentReadyFacts,
) {
    use sandproof_protocol::lifecycle::{
        CreateObservation, CurrentCreateReadiness, CurrentReadyFacts, IdlePolicy, TimeoutAction,
    };

    let mut create_req = request();
    create_req.idle_policy = Some(IdlePolicy {
        idle_timeout_ms: 1_000,
        on_timeout: TimeoutAction::Pause,
        auto_resume: true,
    });
    let create_intent = business
        .accept_public_create(owner, &create_req, policy(), || Ok(100))
        .unwrap();
    let facts = CurrentReadyFacts {
        started_at_ms: 100,
        end_at_ms: 5_100,
        max_end_at_ms: 5_100,
        startup_deadline_ms: 1_100,
        observed_at_ms: 100,
    };
    let mut auth = business.clone();
    auth.accept_lifecycle_create_observation(&CreateObservation {
        request: create_intent.clone(),
        current_request: create_intent.clone(),
        historical_create_succeeded: true,
        readiness: CurrentCreateReadiness::Observed {
            facts: facts.clone(),
        },
    })
    .unwrap();
    (create_intent, facts)
}

fn complete_unload_and_auto_resume(
    business: &SharedBusinessAuthority,
    owner: &sandproof_protocol::TenantId,
    session: &sandproof_protocol::lifecycle::SessionId,
    stale_version: u64,
    unload_intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    facts: &sandproof_protocol::lifecycle::CurrentReadyFacts,
) -> sandproof_protocol::lifecycle::AcceptedLifecycleIntent {
    use sandproof_protocol::lifecycle::{
        ContentDigest, CurrentReadyFacts, CurrentResumeReadiness, LifecycleOperation,
        ResumeObservation, UnloadObservation, UnloadOutcome, UnloadedFacts,
    };

    let LifecycleOperation::Unload {
        source_incarnation,
        capture,
    } = unload_intent.request.operation
    else {
        panic!("expected Unload");
    };
    let mut auth = business.clone();
    auth.accept_lifecycle_unload_observation(
        &UnloadObservation {
            request: unload_intent.clone(),
            outcome: UnloadOutcome::Unloaded {
                facts: UnloadedFacts {
                    source_incarnation,
                    capture,
                    manifest_digest: ContentDigest::from_sha256([3; 32]),
                    material_bytes: 256,
                    started_at_ms: facts.started_at_ms,
                    end_at_ms: facts.end_at_ms,
                    max_end_at_ms: facts.max_end_at_ms,
                    startup_deadline_ms: facts.startup_deadline_ms,
                },
            },
        },
        160,
    )
    .unwrap();
    assert!(
        business
            .accept_internal_auto_resume(owner, session, stale_version, 170)
            .is_err()
    );
    let resume_intent = business
        .accept_internal_auto_resume(owner, session, unload_intent.accepted_version, 170)
        .unwrap();
    auth.accept_lifecycle_resume_observation(&ResumeObservation {
        request: resume_intent.clone(),
        current_request: resume_intent.clone(),
        readiness: CurrentResumeReadiness::Observed {
            facts: CurrentReadyFacts {
                observed_at_ms: 170,
                ..facts.clone()
            },
        },
    })
    .unwrap();
    resume_intent
}

fn assert_idle_action_and_auto_resume_guards(
    business: &SharedBusinessAuthority,
    owner: &sandproof_protocol::TenantId,
    session: &sandproof_protocol::lifecycle::SessionId,
    create_intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    facts: &sandproof_protocol::lifecycle::CurrentReadyFacts,
) {
    use sandproof_protocol::lifecycle::{CreateObservation, CurrentCreateReadiness, TimeoutAction};

    assert_eq!(
        business.accept_internal_idle_action(
            owner,
            session,
            create_intent.accepted_version,
            TimeoutAction::Destroy,
            None,
            None,
            200,
        ),
        Err(PortError::Conflict)
    );
    let obs_at_create = CreateObservation {
        request: create_intent.clone(),
        current_request: create_intent.clone(),
        historical_create_succeeded: true,
        readiness: CurrentCreateReadiness::Observed {
            facts: facts.clone(),
        },
    };
    assert!(
        business
            .accept_internal_idle_action(
                owner,
                session,
                create_intent.accepted_version,
                TimeoutAction::Pause,
                Some(&obs_at_create),
                None,
                facts.max_end_at_ms,
            )
            .is_err()
    );
    assert_eq!(
        business.accept_internal_auto_resume(owner, session, create_intent.accepted_version, 200),
        Err(PortError::Conflict)
    );
}

#[allow(clippy::too_many_arguments)]
fn assert_resumed_idle_candidate_triggers_unload(
    app: &sandproof_center_service::CenterApplication<
        SharedBusinessAuthority,
        IdleMockHost,
        impl sandproof_center_service::TemplateProvider,
    >,
    business: &SharedBusinessAuthority,
    host: &IdleMockHost,
    clock_ms: &std::sync::atomic::AtomicU64,
    node: &sandproof_protocol::internal::NodeIdentity,
    owner: &sandproof_protocol::TenantId,
    session: &sandproof_protocol::lifecycle::SessionId,
    resume_intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    facts: &sandproof_protocol::lifecycle::CurrentReadyFacts,
) {
    use sandproof_internal::status::HostIdleCandidate;
    use sandproof_protocol::lifecycle::{
        CurrentReadyFacts, CurrentResumeReadiness, LifecycleOperation, ResumeObservation,
        TimeoutAction,
    };

    clock_ms.store(175, Ordering::SeqCst);
    *host.next_resume_obs.lock().unwrap() = Some(ResumeObservation {
        request: resume_intent.clone(),
        current_request: resume_intent.clone(),
        readiness: CurrentResumeReadiness::Observed {
            facts: CurrentReadyFacts {
                observed_at_ms: 175,
                ..facts.clone()
            },
        },
    });
    app.process_idle_candidates(
        node,
        &[HostIdleCandidate {
            session: session.clone(),
            action: TimeoutAction::Pause,
            last_activity_ms: 100,
            active_user_leases: 0,
        }],
    );
    assert_eq!(host.resume_obs_calls.load(Ordering::SeqCst), 1);
    let second_unload = business
        .snapshot()
        .unwrap()
        .center
        .lifecycle_session(owner, session)
        .unwrap()
        .operations()
        .last()
        .unwrap()
        .intent()
        .clone();
    assert!(matches!(
        second_unload.request.operation,
        LifecycleOperation::Unload { .. }
    ));
}

#[test]
fn idle_auto_pause_and_auto_resume_end_to_end_on_shared_business_authority() {
    use sandproof_internal::status::HostIdleCandidate;
    use sandproof_protocol::TenantId;
    use sandproof_protocol::lifecycle::{
        CreateObservation, CurrentCreateReadiness, CurrentReadyFacts, TimeoutAction,
    };
    use std::sync::{Arc, atomic::AtomicU64};

    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let business = setup_with_operation_limit(&fixture, proxy.address, 8);
    let owner: TenantId = "8".try_into().unwrap();
    let node = business.snapshot().unwrap().center.nodes()[0]
        .identity
        .clone();
    let (create_intent, facts) = create_idle_running_session(&business, &owner);
    let session = create_intent.request.binding.session.clone();
    assert_idle_action_and_auto_resume_guards(&business, &owner, &session, &create_intent, &facts);

    let mut auth = business.clone();
    let ren_intent = auth
        .renew_current(&owner, session.as_protocol_id(), 5, true, 150)
        .unwrap();
    let ren_obs = CreateObservation {
        request: create_intent.clone(),
        current_request: ren_intent,
        historical_create_succeeded: true,
        readiness: CurrentCreateReadiness::Observed {
            facts: CurrentReadyFacts {
                observed_at_ms: 150,
                ..facts.clone()
            },
        },
    };
    auth.accept_lifecycle_create_observation(&ren_obs).unwrap();
    let host = IdleMockHost::default();
    *host.next_create_obs.lock().unwrap() = Some(ren_obs);
    let clock_ms = Arc::new(AtomicU64::new(150));
    let app = setup_idle_test_app(&business, host.clone(), Arc::clone(&clock_ms));

    app.process_idle_candidates(
        &node,
        &[HostIdleCandidate {
            session: session.clone(),
            action: TimeoutAction::Pause,
            last_activity_ms: 0,
            active_user_leases: 0,
        }],
    );
    assert_eq!(host.create_obs_calls.load(Ordering::SeqCst), 0);

    let cand = HostIdleCandidate {
        session: session.clone(),
        action: TimeoutAction::Pause,
        last_activity_ms: 100,
        active_user_leases: 0,
    };
    app.process_idle_candidates(&node, &[cand.clone(), cand]);
    assert_eq!(host.create_obs_calls.load(Ordering::SeqCst), 1);
    let unload_intent = business
        .snapshot()
        .unwrap()
        .center
        .lifecycle_session(&owner, &session)
        .unwrap()
        .operations()
        .last()
        .unwrap()
        .intent()
        .clone();
    let resume_intent = complete_unload_and_auto_resume(
        &business,
        &owner,
        &session,
        create_intent.accepted_version,
        &unload_intent,
        &facts,
    );
    assert_resumed_idle_candidate_triggers_unload(
        &app,
        &business,
        &host,
        &clock_ms,
        &node,
        &owner,
        &session,
        &resume_intent,
        &facts,
    );
}
