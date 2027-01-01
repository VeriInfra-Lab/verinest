//! Actual TLS/HTTP stream boundary, not VM or local authorization evidence.
use axum::{
    body::Body,
    http::{Request, Response, StatusCode},
};
use http_body_util::BodyExt;
use hyper::body::{Bytes, Frame};
use sandproof_controller_service::application::branching::{
    BRANCH_DATA_SELECTOR_HEADER, BranchAccessIdentity, BranchAccessSelector, BranchBatchIdentity,
    BranchControlAction, BranchControlReply, BranchControlRequest, BranchControlStatus,
    BranchTarget,
};
use sandproof_internal::{
    CacheReceiver, CertificatePin, ClientTls, DataReceiver, InternalClient, InternalServer,
    LifecycleReceiver, Limits, ProtectedHttp, ProtectedServer, ReceiveError, RegisteredEndpoint,
    ServerTls, TransportError,
    cache::{CacheAvailability, CacheRequest},
    status::{HostStatus, StatusReceiver, StatusRequest},
};
use sandproof_protocol::internal::{DATA_PATH_PREFIX, NodeIdentity, lifecycle::Resources};
use sandproof_protocol::lifecycle::{
    AuthenticatedCenterContext, CenterIdentity, LifecycleAccessIdentity, OperationKey,
};
use std::{
    io,
    net::SocketAddr,
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll},
    time::Duration,
};
use tokio::{
    net::TcpListener,
    sync::{mpsc, oneshot},
};
#[path = "support/tls.rs"]
mod tls;
use tls::Certificates;
#[cfg(unix)]
#[path = "support/python_relay.rs"]
mod python_relay;
#[path = "../../protocol/tests/support/lifecycle.rs"]
mod wire;

struct Frames(mpsc::Receiver<Result<Frame<Bytes>, io::Error>>);
impl hyper::body::Body for Frames {
    type Data = Bytes;
    type Error = io::Error;
    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, io::Error>>> {
        self.0.poll_recv(cx)
    }
}
type Sender = mpsc::Sender<Result<Frame<Bytes>, io::Error>>;
struct Streams(Arc<Mutex<Vec<Sender>>>);
impl sandproof_internal::ValidationReceiver for Streams {
    async fn validation_evidence(
        &self,
        _: sandproof_internal::template::ValidationRequest,
        _: AuthenticatedCenterContext,
    ) -> Result<sandproof_internal::template::ValidationEvidence, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}
impl CacheReceiver for Streams {
    async fn cache_template(&self, _: CacheRequest) -> Result<CacheAvailability, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}
impl StatusReceiver for Streams {
    async fn status(&self, request: StatusRequest) -> Result<HostStatus, ReceiveError> {
        Ok(HostStatus {
            node: request.node,
            retention_slots: 2,
            observed_at_ms: 1234,
            free: Resources::ZERO,
            free_execution_slots: 1,
            idle_candidates: Vec::new(),
        })
    }
}
impl LifecycleReceiver for Streams {
    async fn branch_control(
        &self,
        request: BranchControlRequest,
        context: AuthenticatedCenterContext,
    ) -> Result<BranchControlReply, ReceiveError> {
        assert!(request.valid_for(&context));
        assert_eq!(request.parent, identity());
        Ok(BranchControlReply {
            original: request,
            status: BranchControlStatus::Ready {},
        })
    }

    async fn observe_resume(
        &self,
        _: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        _: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, ReceiveError> {
        Err(ReceiveError::Unavailable)
    }
}
impl DataReceiver for Streams {
    async fn receive_data(
        &self,
        identity: LifecycleAccessIdentity,
        context: AuthenticatedCenterContext,
        request: Request<Body>,
    ) -> Response<Body> {
        assert_eq!(identity, self::identity());
        assert_eq!(context.center(), &center());
        assert_eq!(context.expected_node(), &wire::node("host-a"));
        assert_eq!(request.uri(), "/process.Process/Start?fixture=1");
        for secret in [
            "x-api-key",
            "x-access-token",
            "x-sandproof-control-identity",
            BRANCH_DATA_SELECTOR_HEADER,
        ] {
            assert!(!request.headers().contains_key(secret));
        }
        let (sender, receiver) = mpsc::channel(1);
        self.0.lock().unwrap().push(sender);
        Response::new(Body::new(Frames(receiver)))
    }

    async fn receive_branch_data(
        &self,
        access: BranchAccessIdentity,
        context: AuthenticatedCenterContext,
        request: Request<Body>,
    ) -> Response<Body> {
        assert_eq!(access, branch_identity());
        assert!(access.valid_for(&context));
        assert_eq!(request.uri(), "/process.Process/Start?fixture=1");
        for name in [
            "x-api-key",
            "x-access-token",
            "x-sandproof-control-identity",
            BRANCH_DATA_SELECTOR_HEADER,
        ] {
            assert!(!request.headers().contains_key(name));
        }
        if request.headers().contains_key("connect-protocol-version") {
            for name in ["e2b-sandbox-id", "e2b-sandbox-port"] {
                assert!(!request.headers().contains_key(name));
            }
            for (name, value) in SDK_START_RPC_HEADERS {
                assert_eq!(request.headers()[name], value);
            }
            assert_eq!(
                request.into_body().collect().await.unwrap().to_bytes(),
                sdk_start_frame()
            );
        }
        Response::new(Body::from("exact branch route"))
    }
}

struct Fixture {
    client: InternalClient,
    senders: Arc<Mutex<Vec<Sender>>>,
    stop: oneshot::Sender<()>,
    task: tokio::task::JoinHandle<Result<(), TransportError>>,
    certificates: tls::Certificates,
    address: std::net::SocketAddr,
}
impl Fixture {
    async fn new() -> Self {
        let certs = tls::certificates();
        let limits = Limits::new(3, Duration::from_secs(1), Duration::from_secs(2)).unwrap();
        let senders = Arc::new(Mutex::new(Vec::new()));
        let server = InternalServer::new(
            ServerTls::new(
                certs.host.material(),
                vec![certs.ca.der().clone()],
                vec![certs.center.pin()],
            )
            .unwrap(),
            wire::node("host-a"),
            limits,
            Streams(Arc::clone(&senders)),
        )
        .with_center_peer(
            sandproof_internal::lifecycle::CenterPeerRegistration::new(
                center(),
                wire::node("host-a"),
                vec![certs.center.pin()],
            )
            .unwrap(),
        )
        .unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let client = InternalClient::new(
            ClientTls::new(
                certs.center.material(),
                vec![certs.ca.der().clone()],
                vec![certs.host.pin()],
            )
            .unwrap(),
            RegisteredEndpoint::new(
                listener.local_addr().unwrap(),
                "host.test".into(),
                wire::node("host-a"),
            )
            .unwrap(),
            limits,
        );
        let address = listener.local_addr().unwrap();
        let (stop, shutdown) = oneshot::channel();
        let task = tokio::spawn(async move { server.serve(listener, shutdown).await });
        Self {
            client,
            senders,
            stop,
            task,
            certificates: certs,
            address,
        }
    }
    async fn stop(self) {
        self.stop.send(()).unwrap();
        self.task.await.unwrap().unwrap();
    }
}
fn data_request() -> Request<Body> {
    Request::builder()
        .method("POST")
        .uri("/process.Process/Start?fixture=1")
        .header("x-api-key", "never-forward-public-key")
        .header("x-access-token", "never-forward-center-token")
        .header(BRANCH_DATA_SELECTOR_HEADER, "never-forward-caller-selector")
        .header(
            BRANCH_DATA_SELECTOR_HEADER,
            "never-forward-duplicate-selector",
        )
        .header(
            "x-sandproof-control-identity",
            "never-forward-caller-identity",
        )
        .body(Body::empty())
        .unwrap()
}
fn center() -> CenterIdentity {
    CenterIdentity {
        deployment: wire::node("host-a").deployment_id,
        center: "center".try_into().unwrap(),
    }
}
fn identity() -> LifecycleAccessIdentity {
    let node = wire::node("host-a");
    LifecycleAccessIdentity {
        protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
        center: center(),
        operation: OperationKey {
            deployment: node.deployment_id.clone(),
            owner: "tenant-a".try_into().unwrap(),
            window: 1.try_into().unwrap(),
            sequence: 1.try_into().unwrap(),
        },
        node,
        session: "sandbox-1".try_into().unwrap(),
        accepted_version: 1,
        incarnation: 1.try_into().unwrap(),
    }
}
fn branch_identity() -> BranchAccessIdentity {
    let parent = identity();
    let mut operation = parent.operation.clone();
    operation.sequence = 2.try_into().unwrap();
    BranchAccessIdentity {
        selector: BranchAccessSelector {
            batch: BranchBatchIdentity {
                parent: parent.session.clone(),
                incarnation: parent.incarnation,
                checkpoint: "checkpoint".try_into().unwrap(),
                batch: "batch".try_into().unwrap(),
            },
            operation,
            branch: "branch".try_into().unwrap(),
        },
        parent,
    }
}

#[tokio::test]
async fn branch_stream_only_forwards_protected_typed_selector() {
    let f = Fixture::new().await;
    let exact = branch_identity();
    let mut foreign_owner = exact.clone();
    foreign_owner.selector.operation.owner = "tenant-b".try_into().unwrap();
    let mut stale_incarnation = exact.clone();
    stale_incarnation.selector.batch.incarnation = 2.try_into().unwrap();
    for mismatched in [foreign_owner, stale_incarnation] {
        assert!(matches!(
            f.client
                .stream_branch_data(&mismatched, data_request(), Arc::new(()), max_deadline())
                .await,
            Err(TransportError::Rejected)
        ));
    }
    let response = f
        .client
        .stream_branch_data(&exact, data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert_eq!(response.status(), StatusCode::OK);
    assert_eq!(
        response.into_body().collect().await.unwrap().to_bytes(),
        Bytes::from_static(b"exact branch route")
    );
    assert!(f.senders.lock().unwrap().is_empty());
    idle_client(&f.client).await;
    f.stop().await;
}

const SDK_START_RPC_HEADERS: [(&str, &str); 7] = [
    ("authorization", "Basic cm9vdDo="),
    ("connect-accept-encoding", ""),
    ("connect-content-encoding", "identity"),
    ("connect-protocol-version", "1"),
    ("connect-timeout-ms", "15000"),
    ("content-type", "application/connect+json"),
    ("keepalive-ping-interval", "30"),
];

fn sdk_start_frame() -> Bytes {
    let json = br#"{"process":{"cmd":"/bin/bash","args":["-l","-c","printf fixture"]}}"#;
    let mut frame = vec![0];
    frame.extend_from_slice(&u32::try_from(json.len()).unwrap().to_be_bytes());
    frame.extend_from_slice(json);
    Bytes::from(frame)
}

fn sdk_start_request() -> Request<Body> {
    // The pinned SDK has 15 HTTP fields on the wire. The internal hop strips
    // its public bearer, then adds both identities and Connection: close.
    let mut builder = Request::builder()
        .method("POST")
        .uri("/process.Process/Start?fixture=1")
        .header("accept", "*/*")
        .header("accept-encoding", "gzip, br")
        .header("e2b-sandbox-id", "branch")
        .header("e2b-sandbox-port", "49983")
        .header("host", "center.test")
        .header("transfer-encoding", "chunked")
        .header("user-agent", "e2b-python")
        .header("x-access-token", "public-branch-token");
    for (name, value) in SDK_START_RPC_HEADERS {
        builder = builder.header(name, value);
    }
    builder.body(Body::from(sdk_start_frame())).unwrap()
}

#[tokio::test]
async fn branch_start_preserves_original_sdk_rpc_under_the_internal_header_bound() {
    let f = Fixture::new().await;
    let response = f
        .client
        .stream_branch_data(
            &branch_identity(),
            sdk_start_request(),
            Arc::new(()),
            max_deadline(),
        )
        .await
        .unwrap();
    assert_eq!(response.status(), StatusCode::OK);
    assert_eq!(
        response.into_body().collect().await.unwrap().to_bytes(),
        Bytes::from_static(b"exact branch route")
    );
    idle_client(&f.client).await;

    let mut excess = sdk_start_request();
    for name in ["x-extra-one", "x-extra-two", "x-extra-three"] {
        excess.headers_mut().insert(name, "extra".parse().unwrap());
    }
    let response = f
        .client
        .stream_branch_data(&branch_identity(), excess, Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert_eq!(
        response.status(),
        StatusCode::REQUEST_HEADER_FIELDS_TOO_LARGE
    );
    response.into_body().collect().await.unwrap();
    idle_client(&f.client).await;
    f.stop().await;
}

struct ParentOnlyPaths;
impl ProtectedHttp for ParentOnlyPaths {
    async fn respond(
        &self,
        _: CertificatePin,
        request: Request<hyper::body::Incoming>,
        _: tokio::sync::watch::Sender<bool>,
    ) -> Result<Response<Body>, std::convert::Infallible> {
        // Preserve the deployed parent path recognizer from before branching.
        let response = if request.uri().path().starts_with(DATA_PATH_PREFIX) {
            Response::new(Body::from("parent"))
        } else {
            sandproof_data_transport::response(StatusCode::NOT_FOUND)
        };
        Ok(response)
    }
}

#[tokio::test]
async fn legacy_host_with_matching_tls_cannot_treat_branch_stream_as_parent_data() {
    let certs = tls::certificates();
    let limits = Limits::new(3, Duration::from_secs(1), Duration::from_secs(2)).unwrap();
    let server = ProtectedServer::new(
        ServerTls::new(
            certs.host.material(),
            vec![certs.ca.der().clone()],
            vec![certs.center.pin()],
        )
        .unwrap(),
        limits,
        ParentOnlyPaths,
    );
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        RegisteredEndpoint::new(
            listener.local_addr().unwrap(),
            "host.test".into(),
            wire::node("host-a"),
        )
        .unwrap(),
        limits,
    );
    let (stop, shutdown) = oneshot::channel();
    let task = tokio::spawn(async move { server.serve(listener, shutdown).await });
    let parent = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert_eq!(parent.status(), StatusCode::OK);
    assert_eq!(
        parent.into_body().collect().await.unwrap().to_bytes(),
        "parent"
    );
    let branch = client
        .stream_branch_data(
            &branch_identity(),
            data_request(),
            Arc::new(()),
            max_deadline(),
        )
        .await
        .unwrap();
    assert_eq!(branch.status(), StatusCode::NOT_FOUND);
    assert!(
        branch
            .into_body()
            .collect()
            .await
            .unwrap()
            .to_bytes()
            .is_empty()
    );
    idle_client(&client).await;
    stop.send(()).unwrap();
    task.await.unwrap().unwrap();
}

fn max_deadline() -> tokio::time::Instant {
    tokio::time::Instant::now() + Duration::from_mins(1)
}
async fn idle_client(client: &InternalClient) {
    tokio::time::timeout(Duration::from_secs(2), async {
        while client.active_calls() != 0 {
            tokio::task::yield_now().await;
        }
    })
    .await
    .unwrap();
}

/// The same real stream body stays open after its first frame. The relay must
/// forward that frame before EOF, then release the actual Host connection when
/// the caller cancels. No command/VM or local data authorization is simulated.
#[cfg(unix)]
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn original_stream_crosses_python_relay_before_eof_and_cancels_backend() {
    let f = Fixture::new().await;
    let mut relay = python_relay::PythonRelay::start_streaming(
        &f.certificates,
        f.address,
        &wire::node("host-a"),
    );
    let client = InternalClient::new(
        ClientTls::new(
            f.certificates.center.material(),
            vec![f.certificates.ca.der().clone()],
            vec![f.certificates.host.pin()],
        )
        .unwrap(),
        RegisteredEndpoint::new(relay.address, "host.test".into(), wire::node("host-a")).unwrap(),
        Limits::new(3, Duration::from_secs(1), Duration::from_secs(2)).unwrap(),
    );
    let mut response = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    let sender = f.senders.lock().unwrap()[0].clone();
    sender
        .send(Ok(Frame::data(Bytes::from_static(b"started without EOF"))))
        .await
        .unwrap();
    let frame = tokio::time::timeout(Duration::from_secs(2), response.body_mut().frame())
        .await
        .unwrap()
        .unwrap()
        .unwrap()
        .into_data()
        .unwrap();
    assert_eq!(frame, "started without EOF");
    assert!(!sender.is_closed());
    assert_eq!(client.active_calls(), 1);
    drop(response);
    idle_client(&client).await;
    tokio::time::timeout(Duration::from_secs(2), sender.closed())
        .await
        .unwrap();
    relay.stop();
    f.stop().await;
}

/// Normal completion must survive the relay's TLS close, not just first-frame
/// forwarding and caller cancellation. The original client must observe EOF.
#[cfg(unix)]
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn original_stream_completes_through_python_relay_without_truncated_http() {
    let f = Fixture::new().await;
    let mut relay = python_relay::PythonRelay::start_streaming(
        &f.certificates,
        f.address,
        &wire::node("host-a"),
    );
    let client = InternalClient::new(
        ClientTls::new(
            f.certificates.center.material(),
            vec![f.certificates.ca.der().clone()],
            vec![f.certificates.host.pin()],
        )
        .unwrap(),
        RegisteredEndpoint::new(relay.address, "host.test".into(), wire::node("host-a")).unwrap(),
        Limits::new(3, Duration::from_secs(1), Duration::from_secs(2)).unwrap(),
    );
    let response = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    let sender = f.senders.lock().unwrap().pop().unwrap();
    sender
        .send(Ok(Frame::data(Bytes::from_static(b"started"))))
        .await
        .unwrap();
    sender
        .send(Ok(Frame::data(Bytes::from_static(b"finished"))))
        .await
        .unwrap();
    drop(sender);
    let collected = tokio::time::timeout(Duration::from_secs(2), response.into_body().collect())
        .await
        .expect("original body deadline")
        .expect("complete response must not become an HTTP truncation");
    assert_eq!(collected.to_bytes(), "startedfinished");
    idle_client(&client).await;
    relay.stop();
    f.stop().await;
}

#[tokio::test]
async fn command_stream_survives_management_deadline_and_keeps_bounded_socket_leases() {
    let f = Fixture::new().await;
    let lease = Arc::new(());
    let mut response = f
        .client
        .stream_data(&identity(), data_request(), lease.clone(), max_deadline())
        .await
        .unwrap();
    assert_eq!(response.status(), StatusCode::OK);
    assert_eq!(f.client.active_calls(), 1);
    assert_eq!(Arc::strong_count(&lease), 3); // external, response and actual socket
    tokio::time::pause();
    tokio::time::advance(Duration::from_secs(20)).await;
    tokio::time::resume();
    let sender = f.senders.lock().unwrap()[0].clone();
    sender
        .send(Ok(Frame::data(Bytes::from_static(b"late guest output"))))
        .await
        .unwrap();
    assert_eq!(
        response
            .body_mut()
            .frame()
            .await
            .unwrap()
            .unwrap()
            .into_data()
            .unwrap(),
        "late guest output"
    );
    // A long stream does not make management unavailable when a slot is reserved.
    f.client.status().await.unwrap();
    let response2 = f
        .client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    let response3 = f
        .client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert!(matches!(
        f.client
            .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
            .await,
        Err(TransportError::Overloaded)
    ));
    assert_eq!(f.senders.lock().unwrap().len(), 3);
    drop((response, response2, response3));
    idle_client(&f.client).await;
    assert_eq!(Arc::strong_count(&lease), 1);
    f.stop().await;
}

#[tokio::test]
async fn foreign_binding_and_absolute_url_refuse_before_any_socket_or_receiver() {
    let f = Fixture::new().await;
    let mut identity = identity();
    identity.node.node_generation = 2.try_into().unwrap();
    assert!(matches!(
        f.client
            .stream_data(&identity, data_request(), Arc::new(()), max_deadline())
            .await,
        Err(TransportError::Rejected)
    ));
    let mut request = data_request();
    *request.uri_mut() = "http://attacker.invalid/process.Process/Start"
        .parse()
        .unwrap();
    assert!(matches!(
        f.client
            .stream_data(&self::identity(), request, Arc::new(()), max_deadline())
            .await,
        Err(TransportError::Rejected)
    ));
    assert_eq!(f.client.active_calls(), 0);
    assert!(f.senders.lock().unwrap().is_empty());
    f.stop().await;
}

#[tokio::test]
async fn valid_center_certificate_cannot_select_another_registered_node() {
    let f = Fixture::new().await;
    // Deliberately misconfigured trusted client passes its local node check.
    // The ACTUAL server must reject the full foreign binding after mTLS.
    let client = InternalClient::new(
        ClientTls::new(
            f.certificates.center.material(),
            vec![f.certificates.ca.der().clone()],
            vec![f.certificates.host.pin()],
        )
        .unwrap(),
        RegisteredEndpoint::new(f.address, "host.test".into(), wire::node("other-host")).unwrap(),
        Limits::new(2, Duration::from_secs(1), Duration::from_secs(2)).unwrap(),
    );
    let mut identity = identity();
    identity.node = wire::node("other-host");
    let response = client
        .stream_data(&identity, data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert_eq!(response.status(), StatusCode::CONFLICT);
    drop(response);
    idle_client(&client).await;
    assert!(f.senders.lock().unwrap().is_empty());
    f.stop().await;
}

#[tokio::test]
async fn verified_sender_cannot_replace_the_protected_center_or_accepted_version() {
    let f = Fixture::new().await;
    let mut foreign = identity();
    foreign.center.center = "other-center".try_into().unwrap();
    let mut zero = identity();
    zero.accepted_version = 0;
    for identity in [foreign, zero] {
        let response = f
            .client
            .stream_data(&identity, data_request(), Arc::new(()), max_deadline())
            .await
            .unwrap();
        assert_eq!(response.status(), StatusCode::CONFLICT);
        drop(response);
        idle_client(&f.client).await;
        assert!(f.senders.lock().unwrap().is_empty());
    }
    f.stop().await;
}

#[tokio::test]
async fn silent_return_black_hole_fails_at_original_maximum_lifetime_without_eof_success() {
    let f = Fixture::new().await;
    let lease = Arc::new(());
    let deadline = tokio::time::Instant::now() + Duration::from_secs(30);
    let mut response = f
        .client
        .stream_data(&identity(), data_request(), lease.clone(), deadline)
        .await
        .unwrap();
    // The remote stream intentionally never sends a frame, EOF or cancellation.
    // No writes are pending, so write-idle cannot detect this return black hole.
    assert_eq!(f.senders.lock().unwrap().len(), 1);
    tokio::time::pause();
    tokio::time::advance(Duration::from_secs(31)).await;
    let frame = response.body_mut().frame().await;
    assert!(
        frame.is_some_and(|frame| frame.is_err()),
        "expiry must be an error, not successful EOF"
    );
    assert!(response.body_mut().frame().await.is_none());
    tokio::time::resume();
    drop(response);
    idle_client(&f.client).await;
    assert_eq!(Arc::strong_count(&lease), 1);
    f.stop().await;
}

#[tokio::test]
async fn branch_control_authenticates_the_exact_plan_and_checks_its_status() {
    let fixture = Fixture::new().await;
    let access = branch_identity();
    let request = BranchControlRequest {
        parent: access.parent,
        operation: access.selector.operation,
        batch: access.selector.batch,
        targets: vec![BranchTarget {
            sandbox: access.selector.branch,
            port: 31_000_u16.try_into().unwrap(),
        }],
        action: BranchControlAction::Start {},
    };
    let reply = fixture.client.branch_control(&request).await.unwrap();
    assert_eq!(reply.status, BranchControlStatus::Ready {});
    assert!(reply.matches(&request));

    let mut invalid = request.clone();
    invalid.batch.incarnation = 99_u64.try_into().unwrap();
    assert_eq!(
        fixture.client.branch_control(&invalid).await,
        Err(TransportError::Rejected)
    );

    let mut release = request;
    release.action = BranchControlAction::Release { branch: None };
    // The controlled receiver deliberately returns Ready for the release. A
    // signed peer's wrong result is not a cleanup receipt.
    assert!(fixture.client.branch_control(&release).await.is_err());
    fixture.stop().await;
}

#[tokio::test]
async fn streaming_keep_alive_reuses_clean_eof_and_rearms_request_timeout_on_next_request() {
    use sandproof_internal::{CertificatePin, ProtectedHttp, ProtectedServer};
    use std::convert::Infallible;
    use tokio::sync::watch;

    struct TwoPhaseHandler {
        calls: Arc<std::sync::atomic::AtomicUsize>,
    }

    impl ProtectedHttp for TwoPhaseHandler {
        async fn respond(
            &self,
            _peer: CertificatePin,
            _request: Request<hyper::body::Incoming>,
            streaming: watch::Sender<bool>,
        ) -> Result<hyper::Response<Body>, Infallible> {
            let n = self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            if n == 0 {
                // Request 1: streaming response that outlives request_timeout (200ms).
                let _ = streaming.send(true);
                tokio::time::sleep(Duration::from_millis(320)).await;
                Ok(hyper::Response::builder()
                    .status(StatusCode::OK)
                    .body(Body::from("stream-ok"))
                    .unwrap())
            } else {
                // Request 2: non-streaming request that stalls past request_timeout (200ms).
                tokio::time::sleep(Duration::from_millis(600)).await;
                Ok(hyper::Response::builder()
                    .status(StatusCode::OK)
                    .body(Body::from("should-have-timed-out"))
                    .unwrap())
            }
        }
    }

    let certs = tls::certificates();
    let limits = Limits::new(4, Duration::from_millis(200), Duration::from_millis(200)).unwrap();
    let server = ProtectedServer::new(
        ServerTls::new(
            certs.host.material(),
            vec![certs.ca.der().clone()],
            vec![certs.center.pin()],
        )
        .unwrap(),
        limits,
        TwoPhaseHandler {
            calls: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
        },
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop_tx, stop_rx) = tokio::sync::oneshot::channel();
    let task = tokio::spawn(async move { server.serve(listener, stop_rx).await });

    let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), wire::node("host-a")).unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        endpoint,
        limits,
    );

    // Request 1 succeeds even though duration (320ms) > request_timeout (200ms)
    // because streaming suspended req_deadline.
    let resp1 = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .expect("streaming request 1 should succeed past short request_timeout");
    assert_eq!(resp1.status(), StatusCode::OK);
    let body1 = resp1.into_body().collect().await.unwrap().to_bytes();
    assert_eq!(body1, Bytes::from_static(b"stream-ok"));

    // Give the background recycle task a moment to check the connection into stream_pool.
    tokio::time::sleep(Duration::from_millis(30)).await;
    assert_eq!(
        client.pooled_stream_connections(),
        1,
        "clean EOF keep-alive streaming connection should be pooled"
    );

    // Request 2 reuses the pooled connection, does NOT set streaming=true, and stalls.
    // The server MUST have re-armed request_timeout (200ms) and cut the request off.
    let started = std::time::Instant::now();
    let req2 = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await;
    assert!(
        req2.is_err(),
        "non-streaming request 2 after streaming must hit re-armed request_timeout"
    );
    assert!(
        started.elapsed() < Duration::from_millis(500),
        "request 2 should time out near 200ms, not hang for 600ms"
    );

    let _ = stop_tx.send(());
    let _ = task.await;
}

#[tokio::test]
#[allow(clippy::too_many_lines)]
async fn streaming_keep_alive_closes_dirty_and_rejected_streams() {
    use sandproof_internal::{CertificatePin, ProtectedHttp, ProtectedServer};
    use std::convert::Infallible;
    use tokio::sync::watch;

    struct ModeHandler {
        mode: Arc<std::sync::atomic::AtomicU8>,
    }

    impl ProtectedHttp for ModeHandler {
        async fn respond(
            &self,
            _peer: CertificatePin,
            _request: Request<hyper::body::Incoming>,
            streaming: watch::Sender<bool>,
        ) -> Result<hyper::Response<Body>, Infallible> {
            let _ = streaming.send(true);
            let mode = self.mode.load(std::sync::atomic::Ordering::SeqCst);
            let resp = match mode {
                // 0: chunked response body (client drops early before EOF)
                0 => {
                    let (tx, rx) = mpsc::channel(2);
                    let _ = tx.send(Ok(Frame::data(Bytes::from_static(b"first")))).await;
                    tokio::spawn(async move {
                        tokio::time::sleep(Duration::from_secs(5)).await;
                        drop(tx);
                    });
                    hyper::Response::builder()
                        .status(StatusCode::OK)
                        .body(Body::new(Frames(rx)))
                        .unwrap()
                }
                // 1: Connection: close
                1 => hyper::Response::builder()
                    .status(StatusCode::OK)
                    .header(hyper::header::CONNECTION, "close")
                    .body(Body::from("bye"))
                    .unwrap(),
                // 2: 401
                2 => hyper::Response::builder()
                    .status(StatusCode::UNAUTHORIZED)
                    .body(Body::empty())
                    .unwrap(),
                // 3: 413
                3 => hyper::Response::builder()
                    .status(StatusCode::PAYLOAD_TOO_LARGE)
                    .body(Body::empty())
                    .unwrap(),
                // 4: 429
                _ => hyper::Response::builder()
                    .status(StatusCode::TOO_MANY_REQUESTS)
                    .body(Body::empty())
                    .unwrap(),
            };
            Ok(resp)
        }
    }

    let certs = tls::certificates();
    let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(2)).unwrap();
    let mode = Arc::new(std::sync::atomic::AtomicU8::new(0));
    let server = ProtectedServer::new(
        ServerTls::new(
            certs.host.material(),
            vec![certs.ca.der().clone()],
            vec![certs.center.pin()],
        )
        .unwrap(),
        limits,
        ModeHandler {
            mode: Arc::clone(&mode),
        },
    );
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop_tx, stop_rx) = tokio::sync::oneshot::channel();
    let task = tokio::spawn(async move { server.serve(listener, stop_rx).await });

    let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), wire::node("host-a")).unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        endpoint,
        limits,
    );

    // Case 0: drop body before EOF -> must NOT pool.
    mode.store(0, std::sync::atomic::Ordering::SeqCst);
    let resp0 = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    drop(resp0);
    tokio::time::sleep(Duration::from_millis(30)).await;
    assert_eq!(
        client.pooled_stream_connections(),
        0,
        "dropped incomplete stream must close"
    );

    // Cases 1..=4: Connection: close, 401, 413, 429 -> must NOT pool even after reading body to EOF.
    for case in 1u8..=4u8 {
        mode.store(case, std::sync::atomic::Ordering::SeqCst);
        let resp = client
            .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
            .await
            .unwrap();
        let _ = resp.into_body().collect().await;
        tokio::time::sleep(Duration::from_millis(30)).await;
        assert_eq!(
            client.pooled_stream_connections(),
            0,
            "case {case} must never return connection to stream pool"
        );
    }

    let _ = stop_tx.send(());
    let _ = task.await;
}

#[tokio::test]
async fn sixty_four_long_streams_never_starve_control_probe() {
    let certs = tls::certificates();
    let limits = Limits::new(64, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
    assert_eq!(limits.max_connections(), 64);
    assert_eq!(limits.control_connections(), 16);
    let senders = Arc::new(Mutex::new(Vec::new()));
    let server = InternalServer::new(
        ServerTls::new(
            certs.host.material(),
            vec![certs.ca.der().clone()],
            vec![certs.center.pin()],
        )
        .unwrap(),
        wire::node("host-a"),
        limits,
        Streams(Arc::clone(&senders)),
    )
    .with_center_peer(
        sandproof_internal::lifecycle::CenterPeerRegistration::new(
            center(),
            wire::node("host-a"),
            vec![certs.center.pin()],
        )
        .unwrap(),
    )
    .unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let address = listener.local_addr().unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        RegisteredEndpoint::new(address, "host.test".into(), wire::node("host-a")).unwrap(),
        limits,
    );
    let (stop, shutdown) = oneshot::channel();
    let task = tokio::spawn(async move { server.serve(listener, shutdown).await });

    // Saturate all 64 stream_data slots simultaneously.
    let mut responses = Vec::with_capacity(64);
    for _ in 0..64 {
        let resp = client
            .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
            .await
            .expect("all 64 stream_data slots must be usable");
        responses.push(resp);
    }
    assert_eq!(client.active_stream_calls(), 64);
    assert_eq!(client.active_control_calls(), 0);

    // 65th stream_data must fail closed with Overloaded.
    assert!(matches!(
        client
            .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
            .await,
        Err(TransportError::Overloaded)
    ));

    // Control status RPC must still succeed immediately with zero starvation!
    client
        .status()
        .await
        .expect("control RPC must never be starved by 64 long streams");

    drop(responses);
    idle_client(&client).await;
    stop.send(()).unwrap();
    task.await.unwrap().unwrap();
}

struct RestartTestReply {
    label: &'static str,
    calls: Arc<std::sync::atomic::AtomicUsize>,
}

impl sandproof_internal::ProtectedHttp for RestartTestReply {
    async fn respond(
        &self,
        _peer: sandproof_internal::CertificatePin,
        request: Request<hyper::body::Incoming>,
        _streaming: tokio::sync::watch::Sender<bool>,
    ) -> Result<hyper::Response<Body>, std::convert::Infallible> {
        assert_eq!(request.method(), hyper::Method::POST);
        let _ = request.into_body().collect().await;
        self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Ok(hyper::Response::builder()
            .status(StatusCode::OK)
            .body(Body::from(self.label))
            .unwrap())
    }
}

#[tokio::test]
async fn first_post_succeeds_after_server_abrupt_kill_and_restart_on_same_port() {
    use sandproof_internal::ProtectedServer;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let certs = tls::certificates();
    let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
    let make_server = |label, calls| {
        ProtectedServer::new(
            ServerTls::new(
                certs.host.material(),
                vec![certs.ca.der().clone()],
                vec![certs.center.pin()],
            )
            .unwrap(),
            limits,
            RestartTestReply { label, calls },
        )
    };

    // Generation 1 server on an ephemeral port.
    let gen1_calls = Arc::new(AtomicUsize::new(0));
    let listener1 = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener1.local_addr().unwrap();
    let (_stop1_tx, stop1_rx) = oneshot::channel::<()>();
    let server1 = make_server("gen1-ok", Arc::clone(&gen1_calls));
    let task1 = tokio::spawn(async move { server1.serve(listener1, stop1_rx).await });

    let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), wire::node("host-a")).unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        endpoint,
        limits,
    );

    // Warm up 2 concurrent streaming POSTs so 2 keep-alive connections enter stream_pool.
    let id = identity();
    let (r1, r2) = tokio::join!(
        client.stream_data(&id, data_request(), Arc::new(()), max_deadline()),
        client.stream_data(&id, data_request(), Arc::new(()), max_deadline()),
    );
    for resp in [r1.unwrap(), r2.unwrap()] {
        assert_eq!(resp.status(), StatusCode::OK);
        assert_eq!(
            resp.into_body().collect().await.unwrap().to_bytes(),
            Bytes::from_static(b"gen1-ok")
        );
    }
    tokio::time::sleep(Duration::from_millis(30)).await;
    assert_eq!(client.pooled_stream_connections(), 2);
    assert_eq!(gen1_calls.load(Ordering::SeqCst), 2);

    // Abruptly kill Generation 1 (simulating SIGKILL: drops accepted TCP sockets
    // without HTTP shutdown) and restart Generation 2 on the exact same port.
    task1.abort();
    let _ = task1.await;
    // Brief pause so kernel delivers FIN/RST to idle pooled sockets and frees the port.
    tokio::time::sleep(Duration::from_millis(30)).await;

    let gen2_calls = Arc::new(AtomicUsize::new(0));
    let listener2 = TcpListener::bind(addr).await.unwrap();
    let (stop2_tx, stop2_rx) = oneshot::channel::<()>();
    let server2 = make_server("gen2-ok", Arc::clone(&gen2_calls));
    let task2 = tokio::spawn(async move { server2.serve(listener2, stop2_rx).await });

    // The VERY FIRST POST after kill+restart must succeed with 200 OK (never 502)
    // and execute exactly once on the new server.
    let resp = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .expect("1st POST after abrupt server restart must detect dead pooled sockets and succeed");
    assert_eq!(resp.status(), StatusCode::OK);
    assert_eq!(
        resp.into_body().collect().await.unwrap().to_bytes(),
        Bytes::from_static(b"gen2-ok")
    );
    assert_eq!(gen2_calls.load(Ordering::SeqCst), 1);

    // Subsequent POST reuses the freshly pooled Generation 2 connection.
    tokio::time::sleep(Duration::from_millis(30)).await;
    assert_eq!(client.pooled_stream_connections(), 1);
    let resp2 = client
        .stream_data(&identity(), data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert_eq!(resp2.status(), StatusCode::OK);
    assert_eq!(
        resp2.into_body().collect().await.unwrap().to_bytes(),
        Bytes::from_static(b"gen2-ok")
    );
    assert_eq!(gen2_calls.load(Ordering::SeqCst), 2);

    let _ = stop2_tx.send(());
    let _ = task2.await;
}

#[tokio::test]
async fn connect_failure_evicts_stale_idle_stream_pool_before_restart() {
    use sandproof_internal::ProtectedServer;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let certs = tls::certificates();
    let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
    let make_server = |label, calls| {
        ProtectedServer::new(
            ServerTls::new(
                certs.host.material(),
                vec![certs.ca.der().clone()],
                vec![certs.center.pin()],
            )
            .unwrap(),
            limits,
            RestartTestReply { label, calls },
        )
    };

    let gen1_calls = Arc::new(AtomicUsize::new(0));
    let listener1 = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener1.local_addr().unwrap();
    let (_stop1_tx, stop1_rx) = oneshot::channel::<()>();
    let task1 = tokio::spawn({
        let server1 = make_server("gen1-ok", Arc::clone(&gen1_calls));
        async move { server1.serve(listener1, stop1_rx).await }
    });

    let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), wire::node("host-a")).unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        endpoint,
        limits,
    );

    // Warm 2 streaming keep-alive connections while control pool stays empty.
    let id = identity();
    let (r1, r2) = tokio::join!(
        client.stream_data(&id, data_request(), Arc::new(()), max_deadline()),
        client.stream_data(&id, data_request(), Arc::new(()), max_deadline()),
    );
    for resp in [r1.unwrap(), r2.unwrap()] {
        assert_eq!(resp.status(), StatusCode::OK);
        let _ = resp.into_body().collect().await.unwrap();
    }
    tokio::time::sleep(Duration::from_millis(30)).await;
    assert_eq!(client.pooled_connections(), 0);
    assert_eq!(client.pooled_stream_connections(), 2);

    // Kill Generation 1 without restarting yet; a control `status()` call hits
    // `connect_http1()` ECONNREFUSED and MUST evict the idle stream pool too.
    task1.abort();
    let _ = task1.await;
    tokio::time::sleep(Duration::from_millis(30)).await;

    let status_err = client.status().await.unwrap_err();
    assert_eq!(status_err, TransportError::Communication);
    assert_eq!(
        client.pooled_stream_connections(),
        0,
        "connect_http1 failure must evict stale idle stream connections immediately"
    );

    // Restart Generation 2 on the same port and assert 1st POST succeeds cleanly.
    let gen2_calls = Arc::new(AtomicUsize::new(0));
    let listener2 = TcpListener::bind(addr).await.unwrap();
    let (stop2_tx, stop2_rx) = oneshot::channel::<()>();
    let task2 = tokio::spawn({
        let server2 = make_server("gen2-ok", Arc::clone(&gen2_calls));
        async move { server2.serve(listener2, stop2_rx).await }
    });
    let resp = client
        .stream_data(&id, data_request(), Arc::new(()), max_deadline())
        .await
        .expect("1st POST after restart must succeed with 200 OK");
    assert_eq!(resp.status(), StatusCode::OK);
    assert_eq!(
        resp.into_body().collect().await.unwrap().to_bytes(),
        Bytes::from_static(b"gen2-ok")
    );
    assert_eq!(gen2_calls.load(Ordering::SeqCst), 1);

    let _ = stop2_tx.send(());
    let _ = task2.await;
}

struct DisconnectOnSecondPost {
    calls: Arc<std::sync::atomic::AtomicUsize>,
}

impl sandproof_internal::ProtectedHttp for DisconnectOnSecondPost {
    async fn respond(
        &self,
        _peer: sandproof_internal::CertificatePin,
        request: Request<hyper::body::Incoming>,
        _streaming: tokio::sync::watch::Sender<bool>,
    ) -> Result<hyper::Response<Body>, std::convert::Infallible> {
        let _ = request.into_body().collect().await;
        let call = self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
        if call == 1 {
            return Ok(hyper::Response::builder()
                .status(StatusCode::OK)
                .body(Body::from("warm-ok"))
                .unwrap());
        }
        // Hold past ProtectedServer's short request_timeout so the live server
        // drops ONLY this connection mid-request (after receiving the POST).
        tokio::time::sleep(Duration::from_secs(2)).await;
        Ok(hyper::Response::builder()
            .status(StatusCode::OK)
            .body(Body::from("too-late"))
            .unwrap())
    }
}

#[tokio::test]
async fn mid_request_disconnect_never_retries_post_zero_double_execution() {
    use sandproof_internal::ProtectedServer;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let certs = tls::certificates();
    let server_limits =
        Limits::new(4, Duration::from_millis(200), Duration::from_millis(250)).unwrap();
    let client_limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
    let calls = Arc::new(AtomicUsize::new(0));
    let server = ProtectedServer::new(
        ServerTls::new(
            certs.host.material(),
            vec![certs.ca.der().clone()],
            vec![certs.center.pin()],
        )
        .unwrap(),
        server_limits,
        DisconnectOnSecondPost {
            calls: Arc::clone(&calls),
        },
    );
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop_tx, stop_rx) = oneshot::channel::<()>();
    let task = tokio::spawn(async move { server.serve(listener, stop_rx).await });

    let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), wire::node("host-a")).unwrap();
    let client = InternalClient::new(
        ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap(),
        endpoint,
        client_limits,
    );

    // 1st POST warms the stream pool.
    let id = identity();
    let resp1 = client
        .stream_data(&id, data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap();
    assert_eq!(resp1.status(), StatusCode::OK);
    let _ = resp1.into_body().collect().await.unwrap();
    tokio::time::sleep(Duration::from_millis(30)).await;
    assert_eq!(client.pooled_stream_connections(), 1);
    assert_eq!(calls.load(Ordering::SeqCst), 1);

    // 2nd POST reuses the pooled connection, reaches the live server (calls -> 2),
    // and the live server drops the socket mid-request before sending headers.
    // InternalClient MUST NOT retry (zero double-execution risk!).
    let err = client
        .stream_data(&id, data_request(), Arc::new(()), max_deadline())
        .await
        .unwrap_err();
    assert_eq!(err, TransportError::Communication);
    tokio::time::sleep(Duration::from_millis(50)).await;
    assert_eq!(
        calls.load(Ordering::SeqCst),
        2,
        "mid-request disconnect after POST transmission must never retry on a live server"
    );
    assert_eq!(client.pooled_stream_connections(), 0);

    let _ = stop_tx.send(());
    let _ = task.await;
}
