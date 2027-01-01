//! Fail-closed native envd gateway. The user sees neither the VM network namespace
//! nor a host port: each request first checks the durable core authority.

use std::{
    io,
    pin::Pin,
    sync::Arc,
    task::{Context, Poll},
    time::Duration,
};

use axum::{
    body::Body,
    http::{Request, Response, StatusCode},
};
use hyper::client::conn::http1;
use hyper_util::rt::TokioIo;
use sandproof_api::admission::{RequestAdmission, RequestClass, RequestLease};
use sandproof_controller_service::application::branching::{
    BranchAccessIdentity, HostBranchAuthorizationError, HostBranchObservation,
};
use sandproof_controller_service::application::fault::{FaultContext, FaultRecord, FaultStage};
use sandproof_controller_service::application::{
    ApplicationError as PortError, ControllerApplication, ControllerHost, DataAccessPort,
    DataAuthorization, DataKind, DataPermit, HostBranchPermit, TrackedRelayChild,
};
use sandproof_protocol::lifecycle::{AuthenticatedCenterContext, LifecycleAccessIdentity};
use tokio::{
    io::{AsyncRead, AsyncWrite, ReadBuf},
    process::{ChildStdin, ChildStdout},
};

mod activity;
mod admission;
mod drain;
mod gate_wait;
mod pre_dispatch;
#[cfg(all(target_os = "linux", debug_assertions))]
pub(crate) use drain::test_unload_busy;
#[cfg(target_os = "linux")]
mod relay_stdio;
pub use activity::{
    ActivityLeaseGuard, IdleTransitionDecision, SandboxActivityTracker, current_unix_ms,
    decide_idle_action,
};
pub use admission::Gateway;
#[cfg(test)]
use gate_wait::launch_data_route;
use gate_wait::{Authorization, GateWait, authorize_data, launch_authorized};
use sandproof_data_transport::{
    BodyWorkOwner, WriteIdle, access_token, control_request, forward_request, hold_response,
    prepare_body, request_kind, response, until_revoked,
};
#[cfg(all(target_os = "linux", test, feature = "sdk-contract-tests"))]
use sandproof_data_transport::{FILE_REQUEST_LIMIT, RESPONSE_LIMIT};
pub use sandproof_data_transport::{GatewayListener, TransferLimits};
#[cfg(target_os = "linux")]
use {
    sandproof_controller_service::application::branching::BranchRelayPort,
    sandproof_data_transport::tunnel,
    std::{
        error::Error,
        net::{Ipv4Addr, SocketAddr, SocketAddrV4},
    },
};

#[cfg(target_os = "linux")]
const ENVD_ADDRESS: SocketAddrV4 = SocketAddrV4::new(GUEST_ADDRESS, 49_983);
#[cfg(target_os = "linux")]
const GUEST_ADDRESS: Ipv4Addr = Ipv4Addr::new(172, 16, 0, 2);

struct StdioTunnel {
    read: ChildStdout,
    write: ChildStdin,
}

impl AsyncRead for StdioTunnel {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        Pin::new(&mut self.read).poll_read(cx, buf)
    }
}

impl AsyncWrite for StdioTunnel {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.write).poll_write(cx, buf)
    }
    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.write).poll_flush(cx)
    }
    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.write).poll_shutdown(cx)
    }
}

/// SDK data requests carry only the sandbox's envd bearer token. It is
/// resolved to one running sandbox, and the core checks effective Exec or
/// FileRead/FileWrite permission before launching a namespace-local relay.
pub async fn handle<P: DataAccessPort>(
    port: Arc<P>,
    gateway: Option<Arc<Gateway>>,
    request: Request<Body>,
) -> Response<Body> {
    let (kind, file_request) = match request_kind(&request) {
        Ok(kind) => kind,
        Err(status) => return response(status),
    };
    let token = match access_token(request.headers()) {
        Ok(token) => token,
        Err(status) => return response(status),
    };
    let authorization_port = Arc::clone(&port);
    handle_prepared(
        move |permit, control| port.spawn_data_relay(permit, control),
        gateway,
        request,
        (kind, file_request),
        move |kind, _| {
            authorization_port
                .data_permit(&token, kind)
                .map(|permit| (permit, None))
                .map_err(Into::into)
        },
    )
    .await
}

/// Complete authenticated binding, never a public SDK token or guessed VM ID.
struct NativeDataPort<H: ControllerHost> {
    application: Arc<ControllerApplication<H>>,
    identity: LifecycleAccessIdentity,
    context: AuthenticatedCenterContext,
}
impl<H: ControllerHost> NativeDataPort<H> {
    fn data_permit(&self, kind: DataKind) -> Result<(DataPermit, Option<String>), PortError> {
        self.application
            .lifecycle_data_authorization(&self.identity, &self.context, kind)
            .map(|(permit, secret)| (permit, Some(secret)))
    }
}

/// Unified relay transport returned by authorization+launch: either a fast
/// persistent `relay-mux` Unix stream (0 `fork/execve`, 0 `fsync`) or a
/// per-request spawned `relay` child process.
pub(crate) enum RelayHandle {
    #[cfg(unix)]
    Mux(std::os::unix::net::UnixStream),
    Child(TrackedRelayChild),
}

/// `InternalServer` invokes this only AFTER mTLS and complete node/header checks.
/// The native application checks full durable current identity again. Only the
/// original guest credential is forwarded; it never returns to the center.
pub async fn handle_internal<H: ControllerHost + Send + 'static>(
    application: Arc<ControllerApplication<H>>,
    gateway: Arc<Gateway>,
    identity: LifecycleAccessIdentity,
    context: AuthenticatedCenterContext,
    request: Request<Body>,
) -> Response<Body> {
    let selection = match request_kind(&request) {
        Ok(kind) => kind,
        Err(status) => return response(status),
    };
    let session_id = identity.session.as_protocol_id().as_str().to_owned();
    let port = NativeDataPort {
        application: Arc::clone(&application),
        identity,
        context,
    };
    handle_prepared_for_session_relay(
        move |permit, control| {
            #[cfg(unix)]
            {
                if let Some(stream) = application.connect_data_relay_mux(permit, control)? {
                    return Ok(RelayHandle::Mux(stream));
                }
            }
            application
                .spawn_data_relay(permit, control)
                .map(RelayHandle::Child)
        },
        Some(gateway),
        Some(session_id),
        request,
        selection,
        move |kind, _| port.data_permit(kind).map_err(Into::into),
    )
    .await
}

/// Native branch requests have their own closed authorization path. Both
/// kinds of data still share the same host transfer and relay ownership.
pub(crate) async fn handle_internal_branch<H: ControllerHost + Send + 'static>(
    application: Arc<ControllerApplication<H>>,
    gateway: Arc<Gateway>,
    identity: BranchAccessIdentity,
    context: AuthenticatedCenterContext,
    request: Request<Body>,
) -> Response<Body> {
    let selection = match request_kind(&request) {
        Ok(kind) => kind,
        Err(status) => return response(status),
    };
    let session_id = identity.parent.session.as_protocol_id().as_str().to_owned();
    let authorization = Arc::clone(&application);
    handle_prepared_for_session(
        move |permit: &HostBranchPermit, control| {
            application.spawn_host_branch_data_relay(permit, control)
        },
        Some(gateway),
        Some(session_id),
        request,
        selection,
        move |kind, original| {
            authorization
                .lifecycle_branch_data_authorization_after_observe(
                    &identity, &context, kind, original,
                )
                .map(|(permit, token)| (permit, Some(token)))
        },
    )
    .await
}

async fn handle_prepared<P: DataAuthorization>(
    launch: impl Fn(&P, bool) -> Result<TrackedRelayChild, PortError> + Send + Sync + 'static,
    gateway: Option<Arc<Gateway>>,
    request: Request<Body>,
    selection: (DataKind, bool),
    authorize: impl Fn(DataKind, Option<&Arc<HostBranchObservation>>) -> Authorization<P>
    + Send
    + Sync
    + 'static,
) -> Response<Body> {
    handle_prepared_for_session_relay(
        move |permit, control| launch(permit, control).map(RelayHandle::Child),
        gateway,
        None,
        request,
        selection,
        authorize,
    )
    .await
}

async fn handle_prepared_for_session<P: DataAuthorization>(
    launch: impl Fn(&P, bool) -> Result<TrackedRelayChild, PortError> + Send + Sync + 'static,
    gateway: Option<Arc<Gateway>>,
    session_id: Option<String>,
    request: Request<Body>,
    selection: (DataKind, bool),
    authorize: impl Fn(DataKind, Option<&Arc<HostBranchObservation>>) -> Authorization<P>
    + Send
    + Sync
    + 'static,
) -> Response<Body> {
    handle_prepared_for_session_relay(
        move |permit, control| launch(permit, control).map(RelayHandle::Child),
        gateway,
        session_id,
        request,
        selection,
        authorize,
    )
    .await
}

#[allow(clippy::too_many_lines)]
async fn handle_prepared_for_session_relay<P: DataAuthorization>(
    launch: impl Fn(&P, bool) -> Result<RelayHandle, PortError> + Send + Sync + 'static,
    gateway: Option<Arc<Gateway>>,
    session_id: Option<String>,
    mut request: Request<Body>,
    (kind, file_request): (DataKind, bool),
    authorize: impl Fn(DataKind, Option<&Arc<HostBranchObservation>>) -> Authorization<P>
    + Send
    + Sync
    + 'static,
) -> Response<Body> {
    let control = control_request(&request);
    let is_user_activity = request.uri().path().trim_end_matches('/') != "/health";
    let request_lease = match admit_request(gateway.as_deref(), control) {
        Ok(lease) => lease,
        Err(StatusCode::TOO_MANY_REQUESTS) => {
            return admission_limit_429("host request admission limit reached");
        }
        Err(status) => return response(status),
    };
    let limits = gateway.as_ref().map(|gateway| &gateway.limits);
    let gate_idle = limits.map(|limits| Duration::from_secs(limits.request_idle_seconds));
    let authorize = Arc::new(authorize);
    let (mut permit, guest_credential) = match authorize_data(
        &request_lease,
        kind,
        &authorize,
        &mut GateWait::new(gate_idle),
        true,
    )
    .await
    {
        Ok(grant) => grant,
        Err(StatusCode::TOO_MANY_REQUESTS) => {
            return admission_limit_429("host data authorization limit reached");
        }
        Err(status) => return response(status),
    };
    if let Some(secret) = &guest_credential
        && replace_guest_credential(&mut request, secret).is_err()
    {
        return response(StatusCode::UNAUTHORIZED);
    }
    let destination = permit.target();
    let lease = match &gateway {
        Some(gateway) => match gateway.acquire((destination.vm.0, destination.generation), control)
        {
            Ok(lease) => Some(lease),
            Err(StatusCode::TOO_MANY_REQUESTS) => {
                return admission_limit_429("host transfer concurrency limit reached");
            }
            Err(status) => return response(status),
        },
        None => None,
    };
    let activity_lease = match (&gateway, session_id.as_deref()) {
        (Some(gateway), Some(session_id)) if is_user_activity => Some(Arc::new(
            gateway.activity().begin_user_lease_for_generation(
                session_id,
                destination.generation,
                activity::current_unix_ms(),
            ),
        )),
        _ => None,
    };
    request.extensions_mut().insert(BodyWorkOwner::new((
        lease.clone(),
        activity_lease.clone(),
        request_lease.clone(),
    )));
    let request = match until_revoked(
        permit.revocation(),
        prepare_body(request, file_request, limits),
    )
    .await
    {
        Some(Ok(request)) => request,
        Some(Err(rejection)) => return rejection,
        None => return response(StatusCode::UNAUTHORIZED),
    };
    let (permit, handle) = match launch_authorized(
        &Arc::new(launch),
        permit,
        (kind, control, guest_credential.as_deref()),
        &request_lease,
        &authorize,
        GateWait::new(gate_idle),
    )
    .await
    {
        Ok(value) => value,
        Err(StatusCode::TOO_MANY_REQUESTS) => {
            return admission_limit_429("host relay quota limit reached");
        }
        Err(status) => return response(status),
    };
    match handle {
        RelayHandle::Child(child) => {
            forward_via_relay_with_activity(
                permit,
                drain::RelayProcess::new(child),
                request,
                limits,
                lease,
                activity_lease,
            )
            .await
        }
        #[cfg(unix)]
        RelayHandle::Mux(stream) => {
            forward_via_mux_with_activity(permit, stream, request, limits, lease, activity_lease)
                .await
        }
    }
}

#[cfg(unix)]
fn log_gateway_502(transport: &'static str, stage: &'static str, path: &str, detail: &str) {
    use std::io::Write as _;
    let _ = writeln!(
        std::io::stderr().lock(),
        "host_data_gateway_502 transport={transport} stage={stage} path={path} detail={detail}"
    );
}

#[cfg(unix)]
async fn forward_via_mux_with_activity(
    mut permit: impl DataAuthorization,
    stream: std::os::unix::net::UnixStream,
    request: Request<Body>,
    limits: Option<&TransferLimits>,
    lease: Option<Arc<admission::Lease>>,
    activity_lease: Option<Arc<ActivityLeaseGuard>>,
) -> Response<Body> {
    let request_path = request.uri().path().to_owned();
    let stream = match stream
        .set_nonblocking(true)
        .and_then(|()| tokio::net::UnixStream::from_std(stream))
    {
        Ok(stream) => stream,
        Err(err) => {
            log_gateway_502("mux", "unix_from_std", &request_path, &err.to_string());
            return response(StatusCode::BAD_GATEWAY);
        }
    };
    let tunnel = WriteIdle::new(
        stream,
        limits.map(|limits| Duration::from_secs(limits.write_idle_seconds)),
    );
    let mut builder = http1::Builder::new();
    if limits.is_some() {
        builder.max_buf_size(64 * 1024);
    }
    let handshake =
        until_revoked(permit.revocation(), builder.handshake(TokioIo::new(tunnel))).await;
    let (mut sender, connection) = match handshake {
        Some(Ok(pair)) => pair,
        None => return response(StatusCode::UNAUTHORIZED),
        Some(Err(err)) => {
            log_gateway_502("mux", "http1_handshake", &request_path, &err.to_string());
            return response(StatusCode::BAD_GATEWAY);
        }
    };
    let connection_lease = lease.clone();
    let connection_activity_lease = activity_lease.clone();
    let mut connection_revocation = permit.revocation().clone();
    let drain = permit.drain().clone();
    tokio::spawn(async move {
        let _ = until_revoked(&mut connection_revocation, connection).await;
        drop(connection_lease);
        drop(connection_activity_lease);
        drop(drain);
    });
    let response = until_revoked(
        permit.revocation(),
        forward_request(&mut sender, request, limits),
    )
    .await
    .unwrap_or_else(|| response(StatusCode::UNAUTHORIZED));
    if response.status() == StatusCode::BAD_GATEWAY {
        log_gateway_502(
            "mux",
            "forward_request",
            &request_path,
            "upstream_transport_or_protocol_error",
        );
    }
    let response = drain::DrainBody::wrap(response, permit.drain().clone());
    match (lease, activity_lease) {
        (Some(lease), Some(activity_lease)) => {
            hold_response(response, Arc::new((lease, activity_lease)))
        }
        (Some(lease), None) => hold_response(response, lease),
        (None, Some(activity_lease)) => hold_response(response, activity_lease),
        (None, None) => response,
    }
}

#[cfg(test)]
async fn forward_via_relay(
    permit: impl DataAuthorization,
    child: drain::RelayProcess,
    request: Request<Body>,
    limits: Option<&TransferLimits>,
    lease: Option<Arc<admission::Lease>>,
) -> Response<Body> {
    forward_via_relay_with_activity(permit, child, request, limits, lease, None).await
}

async fn forward_via_relay_with_activity(
    mut permit: impl DataAuthorization,
    mut child: drain::RelayProcess,
    request: Request<Body>,
    limits: Option<&TransferLimits>,
    lease: Option<Arc<admission::Lease>>,
    activity_lease: Option<Arc<ActivityLeaseGuard>>,
) -> Response<Body> {
    let request_path = request.uri().path().to_owned();
    let mut relay_exit = drain::RelayExit::new(permit.drain().clone());
    let Ok((read, write)) = child.take_pipes() else {
        #[cfg(unix)]
        log_gateway_502("relay", "take_pipes", &request_path, "missing_stdio_pipes");
        return response(StatusCode::BAD_GATEWAY);
    };
    let tunnel = StdioTunnel { read, write };
    let tunnel = WriteIdle::new(
        tunnel,
        limits.map(|limits| Duration::from_secs(limits.write_idle_seconds)),
    );
    let mut builder = http1::Builder::new();
    if limits.is_some() {
        builder.max_buf_size(64 * 1024);
    }
    let handshake =
        until_revoked(permit.revocation(), builder.handshake(TokioIo::new(tunnel))).await;
    let (mut sender, connection) = match handshake {
        Some(Ok(pair)) => pair,
        None => {
            relay_exit.stop(&mut child).await;
            return response(StatusCode::UNAUTHORIZED);
        }
        Some(Err(err)) => {
            #[cfg(unix)]
            log_gateway_502("relay", "http1_handshake", &request_path, &err.to_string());
            relay_exit.stop(&mut child).await;
            return response(StatusCode::BAD_GATEWAY);
        }
    };
    let connection_lease = lease.clone();
    let connection_activity_lease = activity_lease.clone();
    let mut connection_revocation = permit.revocation().clone();
    tokio::spawn(async move {
        let revoked = until_revoked(&mut connection_revocation, connection)
            .await
            .is_none();
        #[cfg(debug_assertions)]
        if revoked {
            relay_exit.wait_test_revocation_gate(&child).await;
        }
        #[cfg(not(debug_assertions))]
        let _ = revoked;
        relay_exit.stop(&mut child).await;
        drop(connection_lease);
        drop(connection_activity_lease);
    });
    let response = until_revoked(
        permit.revocation(),
        forward_request(&mut sender, request, limits),
    )
    .await
    .unwrap_or_else(|| response(StatusCode::UNAUTHORIZED));
    #[cfg(unix)]
    if response.status() == StatusCode::BAD_GATEWAY {
        log_gateway_502(
            "relay",
            "forward_request",
            &request_path,
            "upstream_transport_or_protocol_error",
        );
    }
    let response = drain::DrainBody::wrap(response, permit.drain().clone());
    match (lease, activity_lease) {
        (Some(lease), Some(activity_lease)) => {
            hold_response(response, Arc::new((lease, activity_lease)))
        }
        (Some(lease), None) => hold_response(response, lease),
        (None, Some(activity_lease)) => hold_response(response, activity_lease),
        (None, None) => response,
    }
}

fn replace_guest_credential(request: &mut Request<Body>, secret: &str) -> Result<(), ()> {
    let value = axum::http::HeaderValue::from_str(secret).map_err(|_| ())?;
    request.headers_mut().insert("x-access-token", value);
    Ok(())
}

fn admission_limit_429(message: &str) -> Response<Body> {
    let body = serde_json::json!({
        "code": 429,
        "reason": "request_admission_limit",
        "message": message,
    });
    let bytes = serde_json::to_vec(&body).unwrap_or_else(|_| {
        br#"{"code":429,"reason":"request_admission_limit","message":"host request admission limit reached"}"#.to_vec()
    });
    let mut resp = Response::new(Body::from(bytes));
    *resp.status_mut() = StatusCode::TOO_MANY_REQUESTS;
    resp.headers_mut().insert(
        axum::http::header::CONTENT_TYPE,
        axum::http::HeaderValue::from_static("application/json"),
    );
    resp
}

fn admit_request(
    gateway: Option<&Gateway>,
    control: bool,
) -> Result<Arc<RequestLease>, StatusCode> {
    // Even a syntactically valid unknown token consumes a pre-auth slot.
    // Production shares this budget with management and reconciliation;
    // standalone transport fixtures are finite too.
    static STANDALONE_REQUESTS: std::sync::OnceLock<Arc<RequestAdmission>> =
        std::sync::OnceLock::new();
    let requests = gateway.map_or_else(
        || STANDALONE_REQUESTS.get_or_init(|| Arc::new(RequestAdmission::default())),
        |gateway| &gateway.requests,
    );
    let class = if control {
        RequestClass::Control
    } else {
        RequestClass::Ordinary
    };
    requests
        .try_acquire(class)
        .ok_or(StatusCode::TOO_MANY_REQUESTS)
}

/// One process per trusted, namespace-selected data connection. It transports
/// bytes only; no user-controlled target address or host path is accepted.
///
/// # Errors
/// Fails when envd is unreachable or the caller disconnects.
#[cfg(target_os = "linux")]
pub async fn relay() -> Result<(), Box<dyn Error>> {
    relay_to(ENVD_ADDRESS).await
}

/// The trusted relay worker connects only to a reserved branch listener in
/// the already chosen VM namespace. Native admission must independently
/// select that namespace and bind this port to the ready branch.
/// # Errors
/// Fails when the planned listener or client is unavailable.
#[cfg(target_os = "linux")]
pub async fn relay_branch(port: BranchRelayPort) -> Result<(), Box<dyn Error>> {
    relay_to(SocketAddrV4::new(GUEST_ADDRESS, port.get())).await
}

#[cfg(unix)]
const MAX_RELAY_MUX_CONNECTIONS: usize = 64;
#[cfg(unix)]
const MAX_RELAY_MUX_PATH_BYTES: usize = 100;

/// Persistent per-VM netns relay multiplexer. Binds a `0o600` Unix domain socket
/// inside the VM netns, prints `READY\n` to stdout, and relays each concurrent
/// accepted Unix connection bidirectionally to `ENVD_ADDRESS` using pure safe
#[cfg(unix)]
fn watch_reader_eof_to_shutdown<R: io::Read + Send + 'static>(
    mut reader: R,
) -> io::Result<tokio::sync::oneshot::Receiver<()>> {
    let (tx, rx) = tokio::sync::oneshot::channel();
    // Use a dedicated OS thread rather than tokio::io::stdin()/spawn_blocking
    // so runtime shutdown never hangs if relay_mux exits early on an error.
    std::thread::Builder::new()
        .name("relay-mux-stdin-eof".into())
        .spawn(move || {
            let mut buf = [0_u8; 64];
            loop {
                match reader.read(&mut buf) {
                    Ok(0) => break,
                    Ok(_) => {}
                    Err(err) if err.kind() == io::ErrorKind::Interrupted => {}
                    Err(_) => break,
                }
            }
            let _ = tx.send(());
        })?;
    Ok(rx)
}

/// Persistent per-VM netns TCP multiplexer (`sandproof-host relay-mux <sock_path>`).
///
/// Binds a `0o600` Unix domain socket at `sock_path`, prints `READY\n` to stdout,
/// and forwards each accepted Unix stream to `172.16.0.2:49983` inside pure
/// Tokio (zero `unsafe`). Exits cleanly when stdin hits EOF (parent death or
/// explicit teardown) and unlinks `sock_path` only if it still owns the inode.
///
/// # Errors
/// Fails if `sock_path` is invalid, binding/chmod fails, or stdout write fails.
#[cfg(unix)]
pub async fn relay_mux(sock_path: std::path::PathBuf) -> Result<(), Box<dyn std::error::Error>> {
    #[cfg(target_os = "linux")]
    let target = std::net::SocketAddr::from(ENVD_ADDRESS);
    #[cfg(not(target_os = "linux"))]
    let target = std::net::SocketAddr::from(([172, 16, 0, 2], 49_983));
    let shutdown = watch_reader_eof_to_shutdown(io::stdin())?;
    relay_mux_to(sock_path, target, MAX_RELAY_MUX_CONNECTIONS, Some(shutdown))
        .await
        .map_err(|err| err as Box<dyn std::error::Error>)
}

#[cfg(unix)]
struct SocketUnlinkGuard {
    path: std::path::PathBuf,
    dev: u64,
    ino: u64,
}

#[cfg(unix)]
impl Drop for SocketUnlinkGuard {
    fn drop(&mut self) {
        use std::os::unix::fs::MetadataExt as _;

        if let Ok(cur) = std::fs::symlink_metadata(&self.path)
            && cur.dev() == self.dev
            && cur.ino() == self.ino
        {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

#[cfg(unix)]
const RELAY_MUX_CONNECT_BACKOFF_MS: [u64; 8] = [5, 10, 20, 40, 80, 100, 100, 150];

#[cfg(unix)]
fn is_transient_relay_connect_error(err: &io::Error) -> bool {
    matches!(
        err.kind(),
        io::ErrorKind::ConnectionRefused
            | io::ErrorKind::HostUnreachable
            | io::ErrorKind::NetworkUnreachable
            | io::ErrorKind::AddrNotAvailable
            | io::ErrorKind::TimedOut
            | io::ErrorKind::Interrupted
            | io::ErrorKind::WouldBlock
    )
}

#[cfg(unix)]
async fn connect_relay_mux_target(
    target: std::net::SocketAddr,
) -> Result<tokio::net::TcpStream, (usize, io::Error)> {
    let mut attempt = 0usize;
    loop {
        attempt += 1;
        match tokio::net::TcpStream::connect(target).await {
            Ok(stream) => return Ok(stream),
            Err(err) => {
                let Some(&delay_ms) = RELAY_MUX_CONNECT_BACKOFF_MS.get(attempt - 1) else {
                    return Err((attempt, err));
                };
                if !is_transient_relay_connect_error(&err) {
                    return Err((attempt, err));
                }
                tokio::time::sleep(Duration::from_millis(delay_ms)).await;
            }
        }
    }
}

#[cfg(unix)]
async fn relay_mux_connection(
    mut unix_stream: tokio::net::UnixStream,
    target: std::net::SocketAddr,
    permit: tokio::sync::OwnedSemaphorePermit,
) {
    use std::io::Write as _;

    let _permit = permit;
    match connect_relay_mux_target(target).await {
        Ok(mut tcp_stream) => {
            let _ = tcp_stream.set_nodelay(true);
            let _ = tokio::io::copy_bidirectional(&mut unix_stream, &mut tcp_stream).await;
        }
        Err((attempts, err)) => {
            let _ = writeln!(
                io::stderr().lock(),
                "relay_mux_connect_failed target={target} attempts={attempts} kind={:?} err={err}",
                err.kind()
            );
        }
    }
}

#[cfg(unix)]
async fn relay_mux_to(
    sock_path: std::path::PathBuf,
    target: std::net::SocketAddr,
    max_connections: usize,
    shutdown: Option<tokio::sync::oneshot::Receiver<()>>,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    use std::io::Write as _;
    use std::os::unix::fs::{DirBuilderExt, PermissionsExt};

    let raw = sock_path
        .to_str()
        .ok_or("relay-mux socket path is not UTF-8")?;
    if !sock_path.is_absolute() || raw.len() > MAX_RELAY_MUX_PATH_BYTES || raw.contains('\0') {
        return Err("relay-mux requires an absolute UTF-8 socket path <= 100 bytes".into());
    }
    let parent = sock_path
        .parent()
        .ok_or("relay-mux socket parent missing")?;
    match std::fs::symlink_metadata(parent) {
        Ok(meta) => {
            use std::os::unix::fs::MetadataExt as _;
            if !meta.is_dir() {
                return Err("relay-mux socket parent is not a directory".into());
            }
            if (meta.mode() & 0o077) != 0 {
                return Err("relay-mux socket parent has untrusted group/other permissions".into());
            }
            #[cfg(target_os = "linux")]
            {
                let self_uid = std::fs::metadata("/proc/self")?.uid();
                if meta.uid() != self_uid {
                    return Err("relay-mux socket parent owner mismatch".into());
                }
            }
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            std::fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(parent)?;
        }
        Err(err) => return Err(err.into()),
    }
    let mut shutdown = shutdown;
    if shutdown.as_mut().is_some_and(|rx| {
        !matches!(
            rx.try_recv(),
            Err(tokio::sync::oneshot::error::TryRecvError::Empty)
        )
    }) {
        return Ok(());
    }
    match std::fs::symlink_metadata(&sock_path) {
        Ok(meta) if meta.is_dir() => {
            return Err("relay-mux socket path is a directory".into());
        }
        Ok(_) => {
            std::fs::remove_file(&sock_path)?;
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err.into()),
    }
    let listener = tokio::net::UnixListener::bind(&sock_path)?;
    let sock_meta = std::fs::symlink_metadata(&sock_path)?;
    let _unlink = {
        use std::os::unix::fs::MetadataExt as _;
        SocketUnlinkGuard {
            path: sock_path.clone(),
            dev: sock_meta.dev(),
            ino: sock_meta.ino(),
        }
    };
    std::fs::set_permissions(&sock_path, std::fs::Permissions::from_mode(0o600))?;
    {
        let mut stdout = io::stdout().lock();
        writeln!(stdout, "READY")?;
        stdout.flush()?;
    }
    let semaphore = Arc::new(tokio::sync::Semaphore::new(max_connections.max(1)));
    loop {
        let accepted = match shutdown.as_mut() {
            Some(rx) => tokio::select! {
                biased;
                _ = rx => break,
                res = listener.accept() => res?,
            },
            None => listener.accept().await?,
        };
        let (unix_stream, _) = accepted;
        let Ok(permit) = Arc::clone(&semaphore).try_acquire_owned() else {
            let _ = writeln!(
                io::stderr().lock(),
                "relay_mux_connection_limit_reached target={target} max_connections={max_connections}"
            );
            drop(unix_stream);
            continue;
        };
        tokio::spawn(relay_mux_connection(unix_stream, target, permit));
    }
    drop(listener);
    Ok(())
}

#[cfg(all(unix, test))]
mod relay_mux_tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    #[tokio::test]
    async fn relay_mux_binds_0600_socket_relays_concurrently_and_unlinks() {
        let echo_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let echo_addr = echo_listener.local_addr().unwrap();
        let echo_task = tokio::spawn(async move {
            for _ in 0..4 {
                let (mut socket, _) = echo_listener.accept().await.unwrap();
                tokio::spawn(async move {
                    let mut buf = [0_u8; 64];
                    let n = socket.read(&mut buf).await.unwrap();
                    socket.write_all(&buf[..n]).await.unwrap();
                    let _ = socket.shutdown().await;
                });
            }
        });

        let sock_path =
            std::env::temp_dir().join(format!("sp-rmux-test-{}.sock", std::process::id()));
        let _ = std::fs::remove_file(&sock_path);
        let (shutdown_tx, shutdown_rx) = tokio::sync::oneshot::channel();
        let server_path = sock_path.clone();
        let server_task = tokio::spawn(async move {
            relay_mux_to(server_path, echo_addr, 8, Some(shutdown_rx)).await
        });

        for _ in 0..300 {
            if sock_path.exists() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert!(sock_path.exists(), "relay-mux socket was not created");
        let mode = std::fs::symlink_metadata(&sock_path)
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600);

        let mut handles = Vec::new();
        for i in 0..4 {
            let p = sock_path.clone();
            handles.push(tokio::spawn(async move {
                let mut stream = tokio::net::UnixStream::connect(&p).await.unwrap();
                let msg = format!("ping-{i}");
                stream.write_all(msg.as_bytes()).await.unwrap();
                stream.shutdown().await.unwrap();
                let mut out = String::new();
                stream.read_to_string(&mut out).await.unwrap();
                assert_eq!(out, msg);
            }));
        }
        for h in handles {
            h.await.unwrap();
        }
        echo_task.await.unwrap();
        let _ = shutdown_tx.send(());
        server_task.await.unwrap().unwrap();
        assert!(!sock_path.exists(), "relay-mux socket must unlink on exit");
    }

    #[tokio::test]
    async fn relay_mux_rejects_untrusted_mode_and_symlink_parent_dir() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let echo_addr: std::net::SocketAddr = "127.0.0.1:49983".parse().unwrap();

        // 0o777 parent directory must be rejected.
        let wide_dir = dir.path().join("wide");
        std::fs::create_dir(&wide_dir).unwrap();
        std::fs::set_permissions(&wide_dir, std::fs::Permissions::from_mode(0o777)).unwrap();
        let err = relay_mux_to(wide_dir.join("m.s"), echo_addr, 4, None)
            .await
            .expect_err("0o777 parent dir must fail closed");
        assert!(err.to_string().contains("untrusted"), "got {err}");

        // Symlink parent directory must be rejected.
        let real_dir = dir.path().join("real");
        std::fs::create_dir(&real_dir).unwrap();
        std::fs::set_permissions(&real_dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        let link_dir = dir.path().join("link");
        std::os::unix::fs::symlink(&real_dir, &link_dir).unwrap();
        let err = relay_mux_to(link_dir.join("m.s"), echo_addr, 4, None)
            .await
            .expect_err("symlink parent dir must fail closed");
        assert!(err.to_string().contains("not a directory"), "got {err}");
    }

    #[tokio::test]
    async fn watch_reader_eof_triggers_relay_mux_shutdown_and_unlinks_socket() {
        let echo_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let echo_addr = echo_listener.local_addr().unwrap();
        let echo_task = tokio::spawn(async move {
            let (mut socket, _) = echo_listener.accept().await.unwrap();
            let mut buf = [0_u8; 32];
            let n = socket.read(&mut buf).await.unwrap();
            socket.write_all(&buf[..n]).await.unwrap();
            let _ = socket.shutdown().await;
        });

        let dir = tempfile::tempdir().unwrap();
        std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        let sock_path = dir.path().join("eof.s");

        let (read_half, write_half) = std::os::unix::net::UnixStream::pair().unwrap();
        let shutdown_rx = watch_reader_eof_to_shutdown(read_half).unwrap();

        let server_path = sock_path.clone();
        let server_task = tokio::spawn(async move {
            relay_mux_to(server_path, echo_addr, 4, Some(shutdown_rx)).await
        });

        for _ in 0..300 {
            if sock_path.exists() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert!(sock_path.exists(), "relay-mux socket was not created");

        let mut stream = tokio::net::UnixStream::connect(&sock_path).await.unwrap();
        stream.write_all(b"alive").await.unwrap();
        stream.shutdown().await.unwrap();
        let mut out = String::new();
        stream.read_to_string(&mut out).await.unwrap();
        assert_eq!(out, "alive");
        echo_task.await.unwrap();

        // Closing the parent stdin writer triggers EOF -> clean exit + unlink.
        drop(write_half);
        tokio::time::timeout(Duration::from_secs(3), server_task)
            .await
            .expect("relay_mux_to did not exit promptly after reader EOF")
            .unwrap()
            .unwrap();
        assert!(
            !sock_path.exists(),
            "relay-mux socket must unlink on EOF exit"
        );
    }

    #[test]
    fn socket_unlink_guard_preserves_replaced_inode_and_unlinks_own_inode() {
        use std::os::unix::fs::MetadataExt as _;

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("guard.s");
        std::fs::write(&path, b"first").unwrap();
        let first_meta = std::fs::symlink_metadata(&path).unwrap();

        let guard = SocketUnlinkGuard {
            path: path.clone(),
            dev: first_meta.dev(),
            ino: first_meta.ino(),
        };
        drop(guard);
        assert!(!path.exists(), "guard must unlink its own inode");

        std::fs::write(&path, b"old").unwrap();
        let old_meta = std::fs::symlink_metadata(&path).unwrap();
        let guard_stale = SocketUnlinkGuard {
            path: path.clone(),
            dev: old_meta.dev(),
            ino: old_meta.ino(),
        };
        let replacement = dir.path().join("new.s");
        std::fs::write(&replacement, b"new").unwrap();
        std::fs::rename(&replacement, &path).unwrap();
        drop(guard_stale);
        assert!(
            path.exists(),
            "guard must not unlink a replaced inode at the same path"
        );
        assert_eq!(std::fs::read(&path).unwrap(), b"new");
    }

    #[tokio::test]
    async fn relay_mux_pre_triggered_shutdown_does_not_unlink_existing_socket() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        let sock_path = dir.path().join("existing.s");
        std::fs::write(&sock_path, b"keep-me").unwrap();

        let (shutdown_tx, shutdown_rx) = tokio::sync::oneshot::channel();
        let _ = shutdown_tx.send(());
        let echo_addr: std::net::SocketAddr = "127.0.0.1:49983".parse().unwrap();
        relay_mux_to(sock_path.clone(), echo_addr, 4, Some(shutdown_rx))
            .await
            .unwrap();
        assert!(sock_path.exists(), "pre-triggered shutdown must not unlink");
        assert_eq!(std::fs::read(&sock_path).unwrap(), b"keep-me");
    }

    #[tokio::test]
    async fn relay_mux_retries_transient_connect_refused_until_listener_ready() {
        // Reserve a free ephemeral port and drop the listener so initial
        // `TcpStream::connect` calls immediately hit `ConnectionRefused`.
        let reserved = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let delayed_addr = reserved.local_addr().unwrap();
        drop(reserved);

        let dir = tempfile::tempdir().unwrap();
        std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        let sock_path = dir.path().join("delayed.s");
        let (shutdown_tx, shutdown_rx) = tokio::sync::oneshot::channel();
        let server_path = sock_path.clone();
        let server_task = tokio::spawn(async move {
            relay_mux_to(server_path, delayed_addr, 4, Some(shutdown_rx)).await
        });

        for _ in 0..300 {
            if sock_path.exists() {
                break;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert!(sock_path.exists(), "relay-mux socket was not created");

        // Start the TCP echo listener ~60ms AFTER the Unix client connects.
        let delayed_echo = tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(60)).await;
            let listener = tokio::net::TcpListener::bind(delayed_addr).await.unwrap();
            let (mut socket, _) = listener.accept().await.unwrap();
            let mut buf = [0_u8; 64];
            let n = socket.read(&mut buf).await.unwrap();
            socket.write_all(&buf[..n]).await.unwrap();
            let _ = socket.shutdown().await;
        });

        // Immediately connect as the very 1st client while TCP target is still refusing.
        let mut stream = tokio::net::UnixStream::connect(&sock_path).await.unwrap();
        stream.write_all(b"first-after-restart").await.unwrap();
        stream.shutdown().await.unwrap();
        let mut out = String::new();
        stream.read_to_string(&mut out).await.unwrap();
        assert_eq!(
            out, "first-after-restart",
            "1st relay-mux connection must succeed across transient 60ms ConnectionRefused"
        );

        delayed_echo.await.unwrap();
        let _ = shutdown_tx.send(());
        server_task.await.unwrap().unwrap();
    }
}

#[cfg(target_os = "linux")]
async fn relay_to(address: SocketAddrV4) -> Result<(), Box<dyn Error>> {
    use std::os::fd::AsFd;
    // Tokio's generic stdin starts a non-cancelable blocking read. Dropping
    // that future after guest EOF would still block runtime shutdown and keep
    // stdout open. These are the original anonymous pipes from the host;
    // checked nonblocking registration neither spawns a reader nor accepts TTYs.
    let (input, output) = relay_stdio::pipes(
        std::io::stdin().as_fd().try_clone_to_owned()?,
        std::io::stdout().as_fd().try_clone_to_owned()?,
    )?;
    let stream = tokio::net::TcpStream::connect(SocketAddr::from(address)).await?;
    let (reader, writer) = stream.into_split();
    tunnel::relay(input, output, reader, writer).await?;
    Ok(())
}

#[cfg(test)]
mod admission_429_tests {
    use super::*;
    use sandproof_api::admission::RequestAdmissionLimits;

    struct UnusedPort;

    impl DataAuthorization for UnusedPort {
        fn target(&self) -> sandproof_controller_service::application::DataTarget {
            unreachable!()
        }
        fn revocation(&mut self) -> &mut tokio::sync::watch::Receiver<bool> {
            unreachable!()
        }
        fn drain(&self) -> &sandproof_controller_service::application::DataLease {
            unreachable!()
        }
    }

    impl DataAccessPort for UnusedPort {
        type Permit = UnusedPort;
        fn data_permit(&self, _: &str, _: DataKind) -> Result<Self::Permit, PortError> {
            unreachable!()
        }
        fn spawn_data_relay(
            &self,
            _: &Self::Permit,
            _: bool,
        ) -> Result<TrackedRelayChild, PortError> {
            unreachable!()
        }
    }

    #[tokio::test]
    async fn host_data_gateway_429_returns_structured_json() {
        let requests = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let held = requests.try_acquire(RequestClass::Ordinary).unwrap();
        let gateway = Arc::new(Gateway::with_admission(fixture_limits(), requests).unwrap());
        let request = Request::builder()
            .method(axum::http::Method::POST)
            .uri("/process.Process/Start")
            .header("x-access-token", "test-token")
            .body(Body::empty())
            .unwrap();
        let resp = handle(Arc::new(UnusedPort), Some(gateway), request).await;
        drop(held);

        assert_eq!(resp.status(), StatusCode::TOO_MANY_REQUESTS);
        assert_eq!(
            resp.headers()
                .get(axum::http::header::CONTENT_TYPE)
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        let bytes = http_body_util::BodyExt::collect(resp.into_body())
            .await
            .unwrap()
            .to_bytes();
        let body: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(body["code"], 429);
        assert_eq!(body["reason"], "request_admission_limit");
        assert!(body["message"].as_str().is_some_and(|m| !m.is_empty()));
    }
}

#[cfg(test)]
mod port_tests;

#[cfg(all(target_os = "linux", test, feature = "sdk-contract-tests"))]
mod sdk_tests;

#[cfg(test)]
fn fixture_limits() -> TransferLimits {
    // Test data only; formal deployment still supplies and validates all limits.
    TransferLimits {
        file_upload_bytes: 64 * 1024 * 1024,
        file_download_bytes: 96 * 1024 * 1024,
        command_input_bytes: sandproof_data_transport::PROCESS_REQUEST_LIMIT,
        rpc_request_bytes: 64 * 1024,
        rpc_response_bytes: 1024 * 1024,
        max_transfers: 8,
        max_transfers_per_vm: 4,
        control_reserve: 1,
        request_idle_seconds: 5,
        file_idle_seconds: 10,
        write_idle_seconds: 5,
    }
}

#[cfg(unix)]
pub(crate) struct RestoredRequest {
    pub root: std::path::PathBuf,
    pub identity: LifecycleAccessIdentity,
    pub route: sandproof_protocol::checkpoint::restore::RestoreRouteIdentity,
    pub context: AuthenticatedCenterContext,
}

#[cfg(unix)]
pub(crate) async fn handle_internal_restored<H: ControllerHost + Send + 'static>(
    application: Arc<ControllerApplication<H>>,
    gateway: Arc<Gateway>,
    RestoredRequest {
        root,
        identity,
        route,
        context,
    }: RestoredRequest,
    request: Request<Body>,
    verify: crate::facade::RestoreCarrierCheck<H>,
) -> Response<Body> {
    let selection = match request_kind(&request) {
        Ok(kind) => kind,
        Err(status) => return response(status),
    };
    let session_id = identity.session.as_protocol_id().as_str().to_owned();
    let authorization = Arc::clone(&application);
    handle_prepared_for_session(
        move |permit, control| application.spawn_restored_data_relay(permit, control, verify),
        Some(gateway),
        Some(session_id),
        request,
        selection,
        move |kind, _| {
            authorization
                .lifecycle_restored_data_authorization(
                    &root, &identity, &route, &context, kind, verify,
                )
                .map(|(permit, token)| (permit, Some(token)))
                .map_err(Into::into)
        },
    )
    .await
}
