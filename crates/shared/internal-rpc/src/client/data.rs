//! Stream original envd HTTP through one registered, pinned mTLS connection.
//! No lifecycle retry, response buffering, arbitrary URL or fresh VM is allowed.
use super::{
    Arc, Bytes, HTTP_HEADER_BUFFER_BYTES, HTTP_MAX_HEADERS, InternalClient, Request, TcpStream,
    TlsConnector, TokioIo, TransportError, http1, timeout,
};
use axum::body::Body;
use sandproof_controller_service::application::branching::{
    BRANCH_DATA_PATH_PREFIX, BRANCH_DATA_SELECTOR_HEADER, BranchAccessIdentity,
    BranchAccessSelector,
};
use sandproof_data_transport::WriteIdle;
use sandproof_protocol::checkpoint::restore::RestoreRouteIdentity;
use sandproof_protocol::internal::{DATA_IDENTITY_BYTES, DATA_IDENTITY_HEADER, DATA_PATH_PREFIX};
use sandproof_protocol::lifecycle::LifecycleAccessIdentity;
use std::{
    future::Future,
    io,
    pin::Pin,
    sync::atomic::{AtomicBool, Ordering},
    task::{Context, Poll},
};
use tokio::sync::{OwnedSemaphorePermit, oneshot};
use tokio::time::{Instant, Sleep, sleep_until, timeout_at};

enum DataSelection<'a> {
    Original,
    Branch(&'a BranchAccessSelector),
    Restored(&'a RestoreRouteIdentity),
}

impl DataSelection<'_> {
    fn prefix_and_selector(&self) -> Result<(&'static str, Option<Vec<u8>>), TransportError> {
        let (prefix, encoded) = match self {
            Self::Original => return Ok((DATA_PATH_PREFIX, None)),
            Self::Branch(route) => (BRANCH_DATA_PATH_PREFIX, serde_json::to_vec(route)),
            Self::Restored(route) => (
                crate::checkpoint_restore::RESTORED_DATA_PATH,
                serde_json::to_vec(route),
            ),
        };
        Ok((prefix, Some(encoded.map_err(|_| TransportError::Rejected)?)))
    }
}

/// Tracks whether an outbound streaming request body finished cleanly at
/// `Poll::Ready(None)` with no error or early drop.
struct TrackedRequestBody {
    inner: Body,
    clean_eof: Arc<AtomicBool>,
    aborted: Arc<AtomicBool>,
    finished: bool,
}

impl TrackedRequestBody {
    fn new(inner: Body) -> (Self, Arc<AtomicBool>, Arc<AtomicBool>) {
        let already_empty = hyper::body::Body::is_end_stream(&inner)
            || hyper::body::Body::size_hint(&inner).exact() == Some(0);
        let clean_eof = Arc::new(AtomicBool::new(already_empty));
        let aborted = Arc::new(AtomicBool::new(false));
        (
            Self {
                inner,
                clean_eof: Arc::clone(&clean_eof),
                aborted: Arc::clone(&aborted),
                finished: already_empty,
            },
            clean_eof,
            aborted,
        )
    }
}

impl hyper::body::Body for TrackedRequestBody {
    type Data = Bytes;
    type Error = axum::Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<hyper::body::Frame<Bytes>, Self::Error>>> {
        let frame = Pin::new(&mut self.inner).poll_frame(cx);
        match &frame {
            Poll::Ready(None) => {
                self.finished = true;
                self.clean_eof.store(true, Ordering::Release);
            }
            Poll::Ready(Some(Ok(_))) if self.inner.is_end_stream() => {
                self.finished = true;
                self.clean_eof.store(true, Ordering::Release);
            }
            Poll::Ready(Some(Err(_))) => {
                self.finished = true;
                self.aborted.store(true, Ordering::Release);
            }
            _ => {}
        }
        frame
    }

    fn is_end_stream(&self) -> bool {
        self.inner.is_end_stream()
    }

    fn size_hint(&self) -> hyper::body::SizeHint {
        self.inner.size_hint()
    }
}

impl Drop for TrackedRequestBody {
    fn drop(&mut self) {
        if !self.finished {
            self.aborted.store(true, Ordering::Release);
        }
    }
}

/// Body and connection independently retain capacity. Dropping the response
/// before clean EOF cancels the socket; on clean EOF with a clean request body
/// and keep-alive-eligible response, the healthy connection is returned to the
/// bounded streaming pool.
struct StreamLease {
    _permit: Arc<OwnedSemaphorePermit>,
    _route: Arc<dyn Send + Sync>,
    stop: Option<oneshot::Sender<()>>,
    sender: Option<http1::SendRequest<Body>>,
    recycle_tx: Option<oneshot::Sender<http1::SendRequest<Body>>>,
    poolable: bool,
    req_clean_eof: Arc<AtomicBool>,
    req_aborted: Arc<AtomicBool>,
}

impl StreamLease {
    fn finish_clean(&mut self) {
        let can_recycle = self.poolable
            && self.req_clean_eof.load(Ordering::Acquire)
            && !self.req_aborted.load(Ordering::Acquire);
        if can_recycle
            && let (Some(sender), Some(tx)) = (self.sender.take(), self.recycle_tx.take())
        {
            let _ = tx.send(sender);
            // Keep `stop` un-sent by dropping it only after recycle completes:
            // wait: dropping `stop` closes the oneshot receiver, so the task
            // prioritizes `recycle_rx` (biased!) before observing `shutdown`.
            self.stop.take();
        } else {
            self.abort();
        }
    }

    fn abort(&mut self) {
        self.sender.take();
        self.recycle_tx.take();
        if let Some(stop) = self.stop.take() {
            let _ = stop.send(());
        }
    }
}

impl Drop for StreamLease {
    fn drop(&mut self) {
        self.abort();
    }
}

struct LeasedBody {
    inner: Body,
    lease: Option<StreamLease>,
    deadline: Pin<Box<Sleep>>,
}
impl hyper::body::Body for LeasedBody {
    type Data = Bytes;
    type Error = axum::Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<hyper::body::Frame<Bytes>, Self::Error>>> {
        if self.lease.is_none() {
            return Poll::Ready(None);
        }
        if self.deadline.as_mut().poll(cx).is_ready() {
            if let Some(mut lease) = self.lease.take() {
                lease.abort();
            }
            return Poll::Ready(Some(Err(axum::Error::new(io::Error::new(
                io::ErrorKind::TimedOut,
                "original sandbox maximum lifetime reached",
            )))));
        }
        let frame = Pin::new(&mut self.inner).poll_frame(cx);
        match &frame {
            Poll::Ready(None) => {
                if let Some(mut lease) = self.lease.take() {
                    lease.finish_clean();
                }
            }
            Poll::Ready(Some(Err(_))) => {
                if let Some(mut lease) = self.lease.take() {
                    lease.abort();
                }
            }
            _ => {}
        }
        frame
    }
}

impl InternalClient {
    /// Forward one already center-authorized SDK data request. The host still
    /// checks its ORIGINAL local current identity/permissions/lifetime. Only
    /// the protected endpoint and the original origin-form envd URI are used.
    /// The short RPC deadline covers connection/authentication, not a command
    /// stream's duration; original host idle and revocation rules remain active.
    /// `max_deadline` is derived from the fresh authority's original fixed
    /// maximum lifetime, not a renewed short deadline. It bounds a read-only
    /// black hole even when the host's cancellation cannot traverse the network.
    /// # Errors
    /// Invalid identity/URI, bounded overload, authentication and connection
    /// failures reject without fallback or a fresh lifecycle operation.
    pub async fn stream_data(
        &self,
        identity: &LifecycleAccessIdentity,
        request: Request<Body>,
        route_lease: Arc<dyn Send + Sync>,
        max_deadline: Instant,
    ) -> Result<hyper::Response<Body>, TransportError> {
        self.stream_data_using(
            identity,
            DataSelection::Original,
            request,
            route_lease,
            max_deadline,
        )
        .await
    }

    /// Forward an already center-authorized branch stream over the same pinned
    /// host transport. The receiver must resolve the original local branch.
    /// # Errors
    /// Mismatched bindings, invalid request framing and transport failure refuse.
    pub async fn stream_branch_data(
        &self,
        identity: &BranchAccessIdentity,
        request: Request<Body>,
        route_lease: Arc<dyn Send + Sync>,
        max_deadline: Instant,
    ) -> Result<hyper::Response<Body>, TransportError> {
        if !identity.selector.matches_parent(&identity.parent) {
            return Err(TransportError::Rejected);
        }
        self.stream_data_using(
            &identity.parent,
            DataSelection::Branch(&identity.selector),
            request,
            route_lease,
            max_deadline,
        )
        .await
    }

    /// # Errors
    /// Refuses a route for a different carrier or unverified transport.
    pub async fn stream_restored_data(
        &self,
        parent: &LifecycleAccessIdentity,
        route: &RestoreRouteIdentity,
        request: Request<Body>,
        route_lease: Arc<dyn Send + Sync>,
        max_deadline: Instant,
    ) -> Result<hyper::Response<Body>, TransportError> {
        if !route.matches_parent(parent) {
            return Err(TransportError::Rejected);
        }
        self.stream_data_using(
            parent,
            DataSelection::Restored(route),
            request,
            route_lease,
            max_deadline,
        )
        .await
    }

    async fn stream_data_using(
        &self,
        identity: &LifecycleAccessIdentity,
        selection: DataSelection<'_>,
        mut request: Request<Body>,
        route_lease: Arc<dyn Send + Sync>,
        max_deadline: Instant,
    ) -> Result<hyper::Response<Body>, TransportError> {
        if max_deadline <= Instant::now() {
            return Err(TransportError::Deadline);
        }
        if identity.node != self.endpoint.node {
            return Err(TransportError::Rejected);
        }
        if request.uri().scheme().is_some() || request.uri().authority().is_some() {
            return Err(TransportError::Rejected);
        }
        let identity = serde_json::to_vec(identity).map_err(|_| TransportError::Rejected)?;
        if identity.len() > DATA_IDENTITY_BYTES {
            return Err(TransportError::Rejected);
        }
        let path = request
            .uri()
            .path_and_query()
            .map_or("/", |path| path.as_str());
        if !path.starts_with('/') || path.len() > 4096 {
            return Err(TransportError::Rejected);
        }
        let (prefix, selector) = selection.prefix_and_selector()?;
        *request.uri_mut() = format!("{prefix}{path}")
            .parse()
            .map_err(|_| TransportError::Rejected)?;
        request.headers_mut().insert(
            DATA_IDENTITY_HEADER,
            identity.try_into().map_err(|_| TransportError::Rejected)?,
        );
        request.headers_mut().remove(BRANCH_DATA_SELECTOR_HEADER);
        if let Some(encoded) = selector {
            // The authenticated branch selector already fixes the sandbox and
            // port. Public SDK routing hints are irrelevant to this hop.
            request.headers_mut().remove("e2b-sandbox-id");
            request.headers_mut().remove("e2b-sandbox-port");
            if encoded.len() > DATA_IDENTITY_BYTES {
                return Err(TransportError::Rejected);
            }
            request.headers_mut().insert(
                BRANCH_DATA_SELECTOR_HEADER,
                encoded.try_into().map_err(|_| TransportError::Rejected)?,
            );
        }
        request.headers_mut().remove("x-api-key");
        request.headers_mut().remove("x-access-token");
        request.headers_mut().insert(
            hyper::header::HOST,
            self.endpoint
                .server_name
                .to_str()
                .as_ref()
                .try_into()
                .map_err(|_| TransportError::Configuration)?,
        );
        request.headers_mut().remove(hyper::header::CONNECTION);
        self.stream_request(request, route_lease, max_deadline)
            .await
    }

    /// Shared pinned streaming transport; callers authorize their own fixed
    /// endpoint and protocol before entering. Not an arbitrary public proxy.
    pub(crate) async fn stream_request(
        &self,
        mut request: Request<Body>,
        route_lease: Arc<dyn Send + Sync>,
        max_deadline: Instant,
    ) -> Result<hyper::Response<Body>, TransportError> {
        if max_deadline <= Instant::now() {
            eprintln!(
                "[sandproof-internal-rpc] stream_request_err from_pool=false stage=deadline_precheck err={:?}",
                TransportError::Deadline
            );
            return Err(TransportError::Deadline);
        }
        request.headers_mut().insert(
            hyper::header::HOST,
            self.endpoint
                .server_name
                .to_str()
                .as_ref()
                .try_into()
                .map_err(|_| TransportError::Configuration)?,
        );
        request.headers_mut().remove(hyper::header::CONNECTION);
        let permit = Arc::new(
            Arc::clone(&self.stream_calls)
                .try_acquire_owned()
                .map_err(|_| TransportError::Overloaded)?,
        );
        let initial_pooled = self.checkout_stream_connection().await;
        self.send_stream_request_inner(request, permit, route_lease, max_deadline, initial_pooled)
            .await
    }

    async fn send_stream_request_inner(
        &self,
        request: Request<Body>,
        permit: Arc<OwnedSemaphorePermit>,
        route_lease: Arc<dyn Send + Sync>,
        max_deadline: Instant,
        mut initial_pooled: Option<(
            super::StreamHttp1Sender,
            super::StreamHttp1Connection,
            super::SocketProbeHandle,
        )>,
    ) -> Result<hyper::Response<Body>, TransportError> {
        let (parts, body) = request.into_parts();
        let req_already_empty = hyper::body::Body::size_hint(&body).exact() == Some(0);
        let (tracked_body, req_clean_eof, req_aborted) = TrackedRequestBody::new(body);
        if req_already_empty {
            req_clean_eof.store(true, Ordering::Release);
        }
        let mut request = Request::from_parts(parts, Body::new(tracked_body));

        loop {
            let (mut sender, connection, probe, from_pool) =
                if let Some((sender, connection, probe)) = initial_pooled.take() {
                    (sender, connection, probe, true)
                } else {
                    let (sender, connection, probe) =
                        self.dial_fresh_stream_connection(max_deadline).await?;
                    (sender, connection, probe, false)
                };

            let (stop, recycle_tx) = spawn_stream_connection_driver(
                connection,
                probe,
                Arc::clone(&self.stream_pool),
                Arc::clone(&permit),
                Arc::clone(&route_lease),
                max_deadline,
            );

            let response = match timeout_at(max_deadline, sender.try_send_request(request)).await {
                Ok(Ok(response)) => response,
                Ok(Err(mut err)) => {
                    let _ = stop.send(());
                    self.evict_all_idle_connections();
                    if from_pool && let Some(unsent_request) = err.take_message() {
                        // Hyper only returns `Some(unsent_request)` when the pooled
                        // connection closed BEFORE the dispatcher popped the request
                        // to write any bytes -> mathematically zero double-execution risk.
                        request = unsent_request;
                        continue;
                    }
                    eprintln!(
                        "[sandproof-internal-rpc] stream_request_err from_pool={from_pool} stage=send_request err={:?}",
                        err.into_error()
                    );
                    return Err(TransportError::Communication);
                }
                Err(_) => {
                    let _ = stop.send(());
                    self.evict_all_idle_connections();
                    eprintln!(
                        "[sandproof-internal-rpc] stream_request_err from_pool={from_pool} stage=send_request_timeout err={:?}",
                        TransportError::Deadline
                    );
                    return Err(TransportError::Deadline);
                }
            };
            let status = response.status();
            let reject_pool = !status.is_success();
            let poolable = !reject_pool
                && !super::response_requests_close(response.version(), response.headers());
            let lease = StreamLease {
                _permit: permit,
                _route: route_lease,
                stop: Some(stop),
                sender: if poolable { Some(sender) } else { None },
                // Keep `recycle_tx` alive until response EOF or drop so the
                // background connection task never exits early on `Connection: close`.
                recycle_tx: Some(recycle_tx),
                poolable,
                req_clean_eof,
                req_aborted,
            };
            return Ok(response.map(|body| {
                Body::new(LeasedBody {
                    inner: Body::new(body),
                    lease: Some(lease),
                    deadline: Box::pin(sleep_until(max_deadline)),
                })
            }));
        }
    }

    async fn dial_fresh_stream_connection(
        &self,
        max_deadline: Instant,
    ) -> Result<
        (
            super::StreamHttp1Sender,
            super::StreamHttp1Connection,
            super::SocketProbeHandle,
        ),
        TransportError,
    > {
        if max_deadline <= Instant::now() {
            eprintln!(
                "[sandproof-internal-rpc] stream_request_err from_pool=false stage=deadline_before_connect err={:?}",
                TransportError::Deadline
            );
            return Err(TransportError::Deadline);
        }
        self.trim_stream_pool_for_new_connection().await;
        let connection_deadline = max_deadline.min(Instant::now() + self.limits.request_timeout);
        match timeout_at(connection_deadline, self.data_connection()).await {
            Ok(Ok(conn)) => Ok(conn),
            Ok(Err(err)) => {
                self.evict_all_idle_connections();
                eprintln!(
                    "[sandproof-internal-rpc] stream_request_err from_pool=false stage=data_connection err={err:?}"
                );
                Err(err)
            }
            Err(_) => {
                self.evict_all_idle_connections();
                eprintln!(
                    "[sandproof-internal-rpc] stream_request_err from_pool=false stage=data_connection_timeout err={:?}",
                    TransportError::Deadline
                );
                Err(TransportError::Deadline)
            }
        }
    }

    async fn checkout_stream_connection(
        &self,
    ) -> Option<(
        super::StreamHttp1Sender,
        super::StreamHttp1Connection,
        super::SocketProbeHandle,
    )> {
        loop {
            let entry = {
                let mut guard = self.stream_pool.idle.lock().ok()?;
                super::StreamConnectionPool::evict_expired(
                    &mut guard,
                    Instant::now(),
                    self.stream_pool.idle_timeout,
                );
                guard.pop_back()
            };
            let mut entry = entry?;
            if entry.probe.probe() == super::SocketProbe::Dead {
                // Peer abruptly closed or reset a pooled streaming socket
                // (e.g. host SIGKILL + restart); drop every stale idle socket
                // before opening a fresh connection with zero double-execution risk.
                self.evict_all_idle_connections();
                return None;
            }
            if is_stream_connection_alive(&mut entry.sender, &mut entry.connection, &entry.probe)
                .await
            {
                return Some((entry.sender, entry.connection, entry.probe));
            }
            if entry.probe.probe() != super::SocketProbe::IdleAlive {
                self.evict_all_idle_connections();
                return None;
            }
        }
    }

    async fn data_connection(
        &self,
    ) -> Result<
        (
            super::StreamHttp1Sender,
            super::StreamHttp1Connection,
            super::SocketProbeHandle,
        ),
        TransportError,
    > {
        let socket = TcpStream::connect(self.endpoint.address)
            .await
            .map_err(|_| TransportError::Communication)?;
        let _ = socket.set_nodelay(true);
        let probe = super::SocketProbeHandle::from_tcp(&socket)?;
        let stream = timeout(
            self.limits.handshake_timeout,
            TlsConnector::from(Arc::clone(&self.tls.config))
                .connect(self.endpoint.server_name.clone(), socket),
        )
        .await
        .map_err(|_| TransportError::Deadline)?
        .map_err(|_| TransportError::Authentication)?;
        self.tls
            .verify_peer(stream.get_ref().1.peer_certificates())?;
        if stream.get_ref().1.alpn_protocol() != Some(b"http/1.1") {
            return Err(TransportError::Authentication);
        }
        let (sender, connection) = http1::Builder::new()
            .max_headers(HTTP_MAX_HEADERS)
            .max_buf_size(HTTP_HEADER_BUFFER_BYTES)
            .handshake(TokioIo::new(WriteIdle::new(
                stream,
                Some(self.limits.request_timeout),
            )))
            .await
            .map_err(|_| TransportError::Communication)?;
        Ok((sender, Box::pin(connection), probe))
    }
}

fn spawn_stream_connection_driver(
    connection: super::StreamHttp1Connection,
    probe: super::SocketProbeHandle,
    pool_ref: Arc<super::StreamConnectionPool>,
    permit: Arc<OwnedSemaphorePermit>,
    route_lease: Arc<dyn Send + Sync>,
    max_deadline: Instant,
) -> (
    oneshot::Sender<()>,
    oneshot::Sender<http1::SendRequest<Body>>,
) {
    let (stop, mut shutdown) = oneshot::channel::<()>();
    let (recycle_tx, mut recycle_rx) = oneshot::channel::<http1::SendRequest<Body>>();
    tokio::spawn(async move {
        let _permit = permit;
        let _route = route_lease;
        let mut connection_slot = Some(connection);
        let mut probe = Some(probe);
        loop {
            tokio::select! {
                biased;
                recycled = &mut recycle_rx => {
                    if let Ok(mut sender) = recycled
                        && let Some(mut connection) = connection_slot.take()
                        && let Some(probe_ref) = probe.as_ref()
                        && is_stream_connection_alive(&mut sender, &mut connection, probe_ref).await
                        && pool_ref.max_size > 0
                        && let Ok(mut guard) = pool_ref.idle.lock()
                    {
                        let now = Instant::now();
                        super::StreamConnectionPool::evict_expired(
                            &mut guard,
                            now,
                            pool_ref.idle_timeout,
                        );
                        while guard.len() >= pool_ref.max_size {
                            guard.pop_front();
                        }
                        if let Some(probe) = probe.take() {
                            guard.push_back(super::PooledStreamConnection {
                                sender,
                                connection,
                                probe,
                                last_used: now,
                            });
                        }
                    }
                    break;
                }
                _ = &mut shutdown => break,
                () = async {
                    if let Some(conn) = connection_slot.as_mut() {
                        let _ = conn.await;
                    }
                }, if connection_slot.is_some() => {
                    // Drop the completed `Connection` immediately so Hyper closes
                    // `Receiver<Envelope>` and wakes `try_send_request` with
                    // `Some(unsent_request)` on clean idle EOF instead of hanging
                    // until `max_deadline`, while keeping this task alive until
                    // `recycle_rx`/`shutdown` finishes draining any `Connection: close` body.
                    connection_slot.take();
                    probe.take();
                }
                () = sleep_until(max_deadline) => break,
            }
        }
        // Any unrecycled/errored/timed-out/cancelled connection is dropped
        // before releasing the call permit.
    });
    (stop, recycle_tx)
}

async fn is_stream_connection_alive(
    sender: &mut super::StreamHttp1Sender,
    connection: &mut super::StreamHttp1Connection,
    probe: &super::SocketProbeHandle,
) -> bool {
    match probe.probe() {
        super::SocketProbe::Dead => return false,
        super::SocketProbe::Readable => {
            for _ in 0..4 {
                tokio::select! {
                    biased;
                    _ = &mut *connection => return false,
                    () = tokio::task::yield_now() => {}
                }
                match probe.probe() {
                    super::SocketProbe::IdleAlive => break,
                    super::SocketProbe::Dead => return false,
                    super::SocketProbe::Readable => {}
                }
            }
            if probe.probe() != super::SocketProbe::IdleAlive {
                return false;
            }
        }
        super::SocketProbe::IdleAlive => {}
    }
    tokio::select! {
        biased;
        _ = connection => false,
        res = sender.ready() => res.is_ok(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CertificatePin, ClientTls, Limits, ProtectedHttp, ProtectedServer, RegisteredEndpoint,
        ServerTls, TlsIdentity,
    };
    use http_body_util::BodyExt;
    use rcgen::{
        BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, Issuer,
        KeyPair, KeyUsagePurpose,
    };
    use rustls::pki_types::PrivatePkcs8KeyDer;
    use sandproof_protocol::internal::NodeIdentity;
    use std::{
        convert::Infallible,
        sync::atomic::{AtomicUsize, Ordering},
        time::Duration,
    };
    use tokio::{net::TcpListener, sync::watch};

    struct StaticOk {
        label: &'static str,
        calls: Arc<AtomicUsize>,
    }

    impl ProtectedHttp for StaticOk {
        async fn respond(
            &self,
            _peer: CertificatePin,
            request: Request<hyper::body::Incoming>,
            _streaming: watch::Sender<bool>,
        ) -> Result<hyper::Response<Body>, Infallible> {
            assert_eq!(request.method(), hyper::Method::POST);
            let _ = request.into_body().collect().await;
            self.calls.fetch_add(1, Ordering::SeqCst);
            Ok(hyper::Response::builder()
                .status(hyper::StatusCode::OK)
                .body(Body::from(self.label))
                .unwrap())
        }
    }

    struct TestTlsPair {
        server: ServerTls,
        client: ClientTls,
    }

    fn test_tls_pair() -> TestTlsPair {
        let mut ca_params = CertificateParams::new(Vec::<String>::new()).unwrap();
        ca_params
            .distinguished_name
            .push(DnType::CommonName, "Data Test CA");
        ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        ca_params.key_usages = vec![
            KeyUsagePurpose::KeyCertSign,
            KeyUsagePurpose::DigitalSignature,
        ];
        let ca_key = KeyPair::generate().unwrap();
        let ca = ca_params.self_signed(&ca_key).unwrap();
        let issuer = Issuer::new(ca_params, ca_key);

        let issue = |name: &str, eku: ExtendedKeyUsagePurpose| {
            let mut params = CertificateParams::new(vec![name.to_owned()]).unwrap();
            params.distinguished_name.push(DnType::CommonName, name);
            params.use_authority_key_identifier_extension = true;
            params.extended_key_usages = vec![eku];
            params.key_usages = vec![KeyUsagePurpose::DigitalSignature];
            let key = KeyPair::generate().unwrap();
            let cert = params.signed_by(&key, &issuer).unwrap();
            let pin = CertificatePin::from_certificate(cert.der());
            let mat = TlsIdentity {
                chain: vec![cert.der().clone()],
                private_key: PrivatePkcs8KeyDer::from(key.serialize_der()).into(),
            };
            (mat, pin)
        };
        let (center_mat, center_pin) = issue("center.test", ExtendedKeyUsagePurpose::ClientAuth);
        let (host_mat, host_pin) = issue("host.test", ExtendedKeyUsagePurpose::ServerAuth);
        TestTlsPair {
            server: ServerTls::new(host_mat, vec![ca.der().clone()], vec![center_pin]).unwrap(),
            client: ClientTls::new(center_mat, vec![ca.der().clone()], vec![host_pin]).unwrap(),
        }
    }

    fn test_node() -> NodeIdentity {
        NodeIdentity {
            deployment_id: "dep-1".try_into().unwrap(),
            node_id: "host-a".try_into().unwrap(),
            node_generation: 1.try_into().unwrap(),
        }
    }

    fn post_request() -> Request<Body> {
        Request::builder()
            .method(hyper::Method::POST)
            .uri("/internal/data/v1/process.Process/Start")
            .header(hyper::header::HOST, "host.test")
            .body(Body::from("payload"))
            .unwrap()
    }

    #[tokio::test]
    async fn driver_drops_finished_connection_so_try_send_recovers_unsent_without_hanging() {
        let tls = test_tls_pair();
        let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
        let calls = Arc::new(AtomicUsize::new(0));
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let (stop_tx, stop_rx) = oneshot::channel::<()>();
        let server = ProtectedServer::new(
            tls.server.clone(),
            limits,
            StaticOk {
                label: "gen1-ok",
                calls: Arc::clone(&calls),
            },
        );
        let server_task = tokio::spawn(async move { server.serve(listener, stop_rx).await });

        let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), test_node()).unwrap();
        let client = InternalClient::new(tls.client, endpoint, limits);
        let long_deadline = Instant::now() + Duration::from_secs(30);

        // Warm one keep-alive connection and check it out while still alive.
        let resp = client
            .stream_request(post_request(), Arc::new(()), long_deadline)
            .await
            .unwrap();
        assert_eq!(resp.status(), hyper::StatusCode::OK);
        let _ = resp.into_body().collect().await.unwrap();
        tokio::time::sleep(Duration::from_millis(30)).await;
        let (mut sender, connection, probe) = client.checkout_stream_connection().await.unwrap();

        let permit = Arc::new(
            Arc::clone(&client.stream_calls)
                .try_acquire_owned()
                .unwrap(),
        );
        let (_stop, _recycle_tx) = spawn_stream_connection_driver(
            connection,
            probe,
            Arc::clone(&client.stream_pool),
            permit,
            Arc::new(()),
            long_deadline,
        );

        // Clean server shutdown delivers clean idle EOF -> Connection::poll
        // returns Poll::Ready(Ok(())). Wait briefly so driver completes BEFORE
        // try_send_request is invoked (the exact race that previously deadlocked).
        let _ = stop_tx.send(());
        let _ = server_task.await;
        tokio::time::sleep(Duration::from_millis(30)).await;

        let outcome = tokio::time::timeout(
            Duration::from_millis(500),
            sender.try_send_request(post_request()),
        )
        .await
        .expect("try_send_request must not hang until 30s max_deadline on clean idle EOF");
        let mut try_err = outcome.expect_err("closed idle connection must return TrySendError");
        assert!(
            try_err.take_message().is_some(),
            "clean idle EOF before dispatch must return unsent request for safe single redial"
        );
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[tokio::test]
    async fn stream_request_recovers_unsent_pooled_post_on_idle_eof_without_double_exec() {
        let tls = test_tls_pair();
        let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();

        let gen1_calls = Arc::new(AtomicUsize::new(0));
        let listener1 = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener1.local_addr().unwrap();
        let (stop1_tx, stop1_rx) = oneshot::channel::<()>();
        let server1 = ProtectedServer::new(
            tls.server.clone(),
            limits,
            StaticOk {
                label: "gen1-ok",
                calls: Arc::clone(&gen1_calls),
            },
        );
        let task1 = tokio::spawn(async move { server1.serve(listener1, stop1_rx).await });

        let endpoint = RegisteredEndpoint::new(addr, "host.test".into(), test_node()).unwrap();
        let client = InternalClient::new(tls.client, endpoint, limits);
        let long_deadline = Instant::now() + Duration::from_secs(30);

        // Warm one keep-alive connection to Gen-1, then pop it as `initial_pooled`
        // (simulating the race where checkout succeeded just before Gen-1 closed).
        let warm = client
            .stream_request(post_request(), Arc::new(()), long_deadline)
            .await
            .unwrap();
        assert_eq!(warm.status(), hyper::StatusCode::OK);
        let _ = warm.into_body().collect().await.unwrap();
        tokio::time::sleep(Duration::from_millis(30)).await;
        let initial_pooled = client.checkout_stream_connection().await.unwrap();

        // Shut down Gen-1 cleanly (clean EOF / FIN) and start Gen-2 on the same port.
        let _ = stop1_tx.send(());
        let _ = task1.await;
        tokio::time::sleep(Duration::from_millis(30)).await;

        let gen2_calls = Arc::new(AtomicUsize::new(0));
        let listener2 = TcpListener::bind(addr).await.unwrap();
        let (stop2_tx, stop2_rx) = oneshot::channel::<()>();
        let server2 = ProtectedServer::new(
            tls.server,
            limits,
            StaticOk {
                label: "gen2-ok",
                calls: Arc::clone(&gen2_calls),
            },
        );
        let task2 = tokio::spawn(async move { server2.serve(listener2, stop2_rx).await });

        // Production send loop must hit `from_pool && take_message().is_some()`,
        // recover in < 1.5s (never hanging 30s), redial Gen-2 once -> 200 OK.
        let permit = Arc::new(
            Arc::clone(&client.stream_calls)
                .try_acquire_owned()
                .unwrap(),
        );
        let resp = tokio::time::timeout(
            Duration::from_millis(1500),
            client.send_stream_request_inner(
                post_request(),
                permit,
                Arc::new(()),
                long_deadline,
                Some(initial_pooled),
            ),
        )
        .await
        .expect("send_stream_request_inner must recover promptly instead of hanging 30s")
        .expect("unsent pooled POST on clean EOF must succeed on fresh Gen-2 connection");
        assert_eq!(resp.status(), hyper::StatusCode::OK);
        assert_eq!(
            resp.into_body().collect().await.unwrap().to_bytes(),
            Bytes::from_static(b"gen2-ok")
        );
        assert_eq!(gen1_calls.load(Ordering::SeqCst), 1);
        assert_eq!(gen2_calls.load(Ordering::SeqCst), 1);

        let _ = stop2_tx.send(());
        let _ = task2.await;
    }
}
