use crate::template::{
    VALIDATION_PATH, VALIDATION_REQUEST_BODY_BYTES, VALIDATION_RESPONSE_BODY_BYTES,
    ValidationEvidence, ValidationRequest,
};
use crate::{ClientTls, HTTP_HEADER_BUFFER_BYTES, HTTP_MAX_HEADERS, Limits, TransportError};
use http_body_util::{BodyExt, Full, Limited};
use hyper::{Request, body::Bytes, client::conn::http1};
use hyper_util::rt::TokioIo;
use rustls::pki_types::ServerName;
use sandproof_protocol::internal::NodeIdentity;
use std::{
    collections::VecDeque,
    net::SocketAddr,
    pin::Pin,
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::{
    net::TcpStream,
    sync::Semaphore,
    time::{Instant, timeout},
};
use tokio_rustls::TlsConnector;

mod branch_resume_cleanup;
mod branching;
mod cache;
mod checkpoint_preparation;
mod checkpoint_restore;
mod checkpoint_retirement;
mod data;
mod frozen_lifecycle;
mod lifecycle;
mod status;

/// Fixed protected registration; no URL, redirect, resolver or user target.
#[derive(Clone)]
pub struct RegisteredEndpoint {
    address: SocketAddr,
    server_name: ServerName<'static>,
    node: NodeIdentity,
}

impl RegisteredEndpoint {
    /// # Errors
    /// Rejects unusable addresses, IP-as-certificate-name and malformed names.
    pub fn new(
        address: SocketAddr,
        server_name: String,
        node: NodeIdentity,
    ) -> Result<Self, TransportError> {
        let server_name =
            ServerName::try_from(server_name).map_err(|_| TransportError::Configuration)?;
        if address.port() == 0
            || address.ip().is_unspecified()
            || address.ip().is_multicast()
            || !matches!(server_name, ServerName::DnsName(_))
        {
            return Err(TransportError::Configuration);
        }
        Ok(Self {
            address,
            server_name,
            node,
        })
    }
}

const DEFAULT_CLIENT_IDLE_TIMEOUT: Duration = Duration::from_secs(15);

type ClientTlsStream = tokio_rustls::client::TlsStream<TcpStream>;
type Http1Sender = http1::SendRequest<Full<Bytes>>;
type Http1Connection = Pin<Box<http1::Connection<TokioIo<ClientTlsStream>, Full<Bytes>>>>;
type StreamHttp1Sender = http1::SendRequest<axum::body::Body>;
type StreamHttp1Connection = Pin<
    Box<
        http1::Connection<
            TokioIo<sandproof_data_transport::WriteIdle<ClientTlsStream>>,
            axum::body::Body,
        >,
    >,
>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SocketProbe {
    IdleAlive,
    Readable,
    Dead,
}

pub(super) struct SocketProbeHandle {
    #[cfg(unix)]
    fd: std::os::fd::OwnedFd,
}

impl SocketProbeHandle {
    pub(super) fn from_tcp(socket: &TcpStream) -> Result<Self, TransportError> {
        #[cfg(unix)]
        {
            use std::os::fd::AsFd as _;
            let fd = socket
                .as_fd()
                .try_clone_to_owned()
                .map_err(|_| TransportError::Communication)?;
            Ok(Self { fd })
        }
        #[cfg(not(unix))]
        {
            let _ = socket;
            Ok(Self {})
        }
    }

    pub(super) fn probe(&self) -> SocketProbe {
        #[cfg(unix)]
        {
            if !matches!(rustix::net::sockopt::socket_error(&self.fd), Ok(Ok(()))) {
                return SocketProbe::Dead;
            }
            let mut byte = [0u8; 1];
            match rustix::net::recv(
                &self.fd,
                &mut byte,
                rustix::net::RecvFlags::PEEK | rustix::net::RecvFlags::DONTWAIT,
            ) {
                Ok((_, 0)) => SocketProbe::Dead,
                Ok((_, _)) => SocketProbe::Readable,
                Err(rustix::io::Errno::AGAIN | rustix::io::Errno::INTR) => SocketProbe::IdleAlive,
                Err(_) => SocketProbe::Dead,
            }
        }
        #[cfg(not(unix))]
        {
            SocketProbe::IdleAlive
        }
    }
}

struct PooledConnection {
    sender: Http1Sender,
    connection: Http1Connection,
    probe: SocketProbeHandle,
    last_used: Instant,
}

struct PooledStreamConnection {
    sender: StreamHttp1Sender,
    connection: StreamHttp1Connection,
    probe: SocketProbeHandle,
    last_used: Instant,
}

struct StreamConnectionPool {
    max_size: usize,
    idle_timeout: Duration,
    idle: Mutex<VecDeque<PooledStreamConnection>>,
}

impl StreamConnectionPool {
    fn new(limits: Limits) -> Self {
        let max_size = limits.max_connections;
        let idle_timeout = limits
            .request_timeout
            .saturating_sub(Duration::from_millis(250))
            .max(Duration::from_millis(50))
            .min(DEFAULT_CLIENT_IDLE_TIMEOUT);
        Self {
            max_size,
            idle_timeout,
            idle: Mutex::new(VecDeque::with_capacity(max_size.min(256))),
        }
    }

    fn evict_expired(guard: &mut VecDeque<PooledStreamConnection>, now: Instant, ttl: Duration) {
        while let Some(front) = guard.front() {
            if now.saturating_duration_since(front.last_used) >= ttl {
                guard.pop_front();
            } else {
                break;
            }
        }
    }
}

struct ConnectionPool {
    max_size: usize,
    idle_timeout: Duration,
    idle: Mutex<VecDeque<PooledConnection>>,
}

impl ConnectionPool {
    fn new(limits: Limits) -> Self {
        let max_size = limits.control_connections();
        // Evict slightly ahead of the server's keep-alive header timeout to avoid
        // picking a connection that the peer is simultaneously closing.
        let idle_timeout = limits
            .request_timeout
            .saturating_sub(Duration::from_millis(250))
            .max(Duration::from_millis(50))
            .min(DEFAULT_CLIENT_IDLE_TIMEOUT);
        Self {
            max_size,
            idle_timeout,
            idle: Mutex::new(VecDeque::with_capacity(max_size.min(256))),
        }
    }

    fn evict_expired(guard: &mut VecDeque<PooledConnection>, now: Instant, ttl: Duration) {
        while let Some(front) = guard.front() {
            if now.saturating_duration_since(front.last_used) >= ttl {
                guard.pop_front();
            } else {
                break;
            }
        }
    }
}

/// Bounded per-endpoint mTLS HTTP/1.1 keep-alive connection pool. No retry queue,
/// response map, or detached background driver to leak.
/// Clones share the same total outstanding-call budget and connection pool.
#[derive(Clone)]
pub struct InternalClient {
    tls: ClientTls,
    endpoint: RegisteredEndpoint,
    limits: Limits,
    calls: Arc<Semaphore>,
    stream_calls: Arc<Semaphore>,
    pool: Arc<ConnectionPool>,
    stream_pool: Arc<StreamConnectionPool>,
}

impl InternalClient {
    #[must_use]
    pub fn new(tls: ClientTls, endpoint: RegisteredEndpoint, limits: Limits) -> Self {
        let (calls, stream_calls) = if limits.shared_single_slot() {
            let shared = Arc::new(Semaphore::new(1));
            (Arc::clone(&shared), shared)
        } else {
            (
                Arc::new(Semaphore::new(limits.control_connections())),
                Arc::new(Semaphore::new(limits.max_connections)),
            )
        };
        Self {
            tls,
            endpoint,
            limits,
            calls,
            stream_calls,
            pool: Arc::new(ConnectionPool::new(limits)),
            stream_pool: Arc::new(StreamConnectionPool::new(limits)),
        }
    }

    #[must_use]
    pub fn active_calls(&self) -> usize {
        if Arc::ptr_eq(&self.calls, &self.stream_calls) {
            1usize.saturating_sub(self.calls.available_permits())
        } else {
            self.active_control_calls()
                .saturating_add(self.active_stream_calls())
        }
    }

    #[must_use]
    pub fn active_control_calls(&self) -> usize {
        self.limits
            .control_connections()
            .saturating_sub(self.calls.available_permits())
    }

    #[must_use]
    pub fn active_stream_calls(&self) -> usize {
        self.limits
            .max_connections
            .saturating_sub(self.stream_calls.available_permits())
    }

    #[must_use]
    pub fn pooled_connections(&self) -> usize {
        self.pool.idle.lock().map_or(0, |mut guard| {
            ConnectionPool::evict_expired(&mut guard, Instant::now(), self.pool.idle_timeout);
            guard.len()
        })
    }

    #[must_use]
    pub fn pooled_stream_connections(&self) -> usize {
        self.stream_pool.idle.lock().map_or(0, |mut guard| {
            StreamConnectionPool::evict_expired(
                &mut guard,
                Instant::now(),
                self.stream_pool.idle_timeout,
            );
            guard.len()
        })
    }

    /// The exact protected endpoint identity, never a public target selector.
    #[must_use]
    pub const fn node_identity(&self) -> &NodeIdentity {
        &self.endpoint.node
    }

    pub(crate) async fn trim_pool_for_new_connection(&self) {
        let max_idle = self
            .limits
            .control_connections()
            .saturating_sub(self.active_control_calls());
        let mut dropped = false;
        if let Ok(mut guard) = self.pool.idle.lock() {
            while guard.len() > max_idle && guard.pop_front().is_some() {
                dropped = true;
            }
        }
        if dropped {
            tokio::task::yield_now().await;
            tokio::task::yield_now().await;
        }
    }

    pub(crate) async fn trim_stream_pool_for_new_connection(&self) {
        let max_idle = self
            .limits
            .max_connections
            .saturating_sub(self.active_stream_calls());
        let mut dropped = false;
        if let Ok(mut guard) = self.stream_pool.idle.lock() {
            while guard.len() > max_idle && guard.pop_front().is_some() {
                dropped = true;
            }
        }
        if dropped {
            tokio::task::yield_now().await;
            tokio::task::yield_now().await;
        }
    }

    pub(crate) fn evict_all_idle_connections(&self) {
        let evicted_control = self
            .pool
            .idle
            .lock()
            .map(|mut guard| std::mem::take(&mut *guard))
            .ok();
        let evicted_stream = self
            .stream_pool
            .idle
            .lock()
            .map(|mut guard| std::mem::take(&mut *guard))
            .ok();
        drop(evicted_control);
        drop(evicted_stream);
    }

    async fn connect_http1(
        &self,
    ) -> Result<(Http1Sender, Http1Connection, SocketProbeHandle), TransportError> {
        self.trim_pool_for_new_connection().await;
        let socket = TcpStream::connect(self.endpoint.address)
            .await
            .map_err(|_| TransportError::Communication)?;
        let _ = socket.set_nodelay(true);
        let probe = SocketProbeHandle::from_tcp(&socket)?;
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
            .handshake(TokioIo::new(stream))
            .await
            .map_err(|_| TransportError::Communication)?;
        Ok((sender, Box::pin(connection), probe))
    }

    pub(super) async fn connect_http1_or_evict(
        &self,
    ) -> Result<(Http1Sender, Http1Connection, SocketProbeHandle), TransportError> {
        match self.connect_http1().await {
            Ok(conn) => Ok(conn),
            Err(err) => {
                self.evict_all_idle_connections();
                Err(err)
            }
        }
    }

    async fn checkout_connection(
        &self,
    ) -> Option<(Http1Sender, Http1Connection, SocketProbeHandle)> {
        loop {
            let entry = {
                let mut guard = self.pool.idle.lock().ok()?;
                ConnectionPool::evict_expired(&mut guard, Instant::now(), self.pool.idle_timeout);
                guard.pop_back()
            };
            let mut entry = entry?;
            if entry.probe.probe() == SocketProbe::Dead {
                self.evict_all_idle_connections();
                return None;
            }
            if is_connection_alive(&mut entry.sender, &mut entry.connection, &entry.probe).await {
                return Some((entry.sender, entry.connection, entry.probe));
            }
            if entry.probe.probe() != SocketProbe::IdleAlive {
                self.evict_all_idle_connections();
                return None;
            }
        }
    }

    fn checkin_connection(
        &self,
        sender: Http1Sender,
        connection: Http1Connection,
        probe: SocketProbeHandle,
    ) {
        if self.pool.max_size == 0 {
            return;
        }
        if let Ok(mut guard) = self.pool.idle.lock() {
            let now = Instant::now();
            ConnectionPool::evict_expired(&mut guard, now, self.pool.idle_timeout);
            while guard.len() >= self.pool.max_size {
                guard.pop_front();
            }
            guard.push_back(PooledConnection {
                sender,
                connection,
                probe,
                last_used: now,
            });
        }
    }

    async fn exchange_bytes(
        &self,
        path: &'static str,
        encoded: Vec<u8>,
        request_limit: usize,
        response_limit: usize,
    ) -> Result<Bytes, TransportError> {
        if encoded.len() > request_limit {
            return Err(TransportError::Rejected);
        }
        let http_request = Request::post(path)
            .header(
                hyper::header::HOST,
                self.endpoint.server_name.to_str().as_ref(),
            )
            .header(hyper::header::CONTENT_TYPE, "application/json")
            .body(Full::new(Bytes::from(encoded)))
            .map_err(|_| TransportError::Configuration)?;
        self.exchange_http1_request(http_request, response_limit)
            .await
    }

    pub(super) async fn exchange_http1_request(
        &self,
        mut http_request: Request<Full<Bytes>>,
        response_limit: usize,
    ) -> Result<Bytes, TransportError> {
        enum AttemptError {
            Unsent(Box<Request<Full<Bytes>>>),
            Fatal(TransportError),
        }

        let mut allow_pool = true;
        loop {
            let (mut sender, connection, probe, from_pool) = if allow_pool
                && let Some((sender, connection, probe)) = self.checkout_connection().await
            {
                (sender, connection, probe, true)
            } else {
                let (sender, connection, probe) = self.connect_http1_or_evict().await?;
                (sender, connection, probe, false)
            };
            let mut connection_slot = Some(connection);
            let mut peer_closed = false;
            let mut conn_done = false;
            let mut conn_failed = false;
            let attempt = {
                let exchange = async {
                    let response = match sender.try_send_request(http_request).await {
                        Ok(response) => response,
                        Err(mut err) => {
                            if from_pool && let Some(unsent) = err.take_message() {
                                return Err(AttemptError::Unsent(Box::new(unsent)));
                            }
                            return Err(AttemptError::Fatal(TransportError::Communication));
                        }
                    };
                    read_json_response(response, response_limit, &mut peer_closed)
                        .await
                        .map_err(AttemptError::Fatal)
                };
                tokio::pin!(exchange);
                tokio::select! {
                    biased;
                    result = &mut exchange => result,
                    result = async {
                        if let Some(conn) = connection_slot.as_mut() {
                            conn.await
                        } else {
                            std::future::pending().await
                        }
                    } => {
                        conn_done = true;
                        conn_failed = result.is_err();
                        // Drop the finished connection immediately so hyper releases
                        // any unsent Envelope back to `try_send_request`.
                        connection_slot.take();
                        exchange.as_mut().await
                    }
                }
            };
            match attempt {
                Err(AttemptError::Unsent(unsent)) => {
                    self.evict_all_idle_connections();
                    http_request = *unsent;
                    allow_pool = false;
                }
                Ok(bytes) if !conn_failed => {
                    if !peer_closed
                        && !conn_done
                        && let Some(mut connection) = connection_slot
                        && is_connection_alive(&mut sender, &mut connection, &probe).await
                    {
                        self.checkin_connection(sender, connection, probe);
                    }
                    return Ok(bytes);
                }
                Ok(_) => {
                    self.evict_all_idle_connections();
                    return Err(TransportError::Communication);
                }
                Err(AttemptError::Fatal(err)) => {
                    if matches!(
                        err,
                        TransportError::Communication | TransportError::Deadline
                    ) || conn_failed
                    {
                        self.evict_all_idle_connections();
                    }
                    return Err(err);
                }
            }
            // Any errored, closed, timed-out, or cancelled TLS stream is dropped before permit return.
        }
    }

    /// Obtain exact original engineering evidence, never a guest success report.
    /// # Errors
    /// Unknown/rejected/oversized responses leave publication unsettled.
    pub async fn validation_evidence(
        &self,
        request: &ValidationRequest,
    ) -> Result<ValidationEvidence, TransportError> {
        request
            .validate(&self.endpoint.node)
            .map_err(|_| TransportError::Rejected)?;
        let _permit = self
            .calls
            .try_acquire()
            .map_err(|_| TransportError::Overloaded)?;
        let work = async {
            let encoded = request.encoded().map_err(|_| TransportError::Rejected)?;
            let body = self
                .exchange_bytes(
                    VALIDATION_PATH,
                    encoded,
                    VALIDATION_REQUEST_BODY_BYTES,
                    VALIDATION_RESPONSE_BODY_BYTES,
                )
                .await?;
            let result: ValidationEvidence =
                serde_json::from_slice(&body).map_err(|_| TransportError::InvalidResponse)?;
            result
                .validate_for(&request.create, &request.terminal, &request.publication)
                .map_err(|_| TransportError::InvalidResponse)?;
            Ok(result)
        };
        timeout(self.limits.request_timeout, work)
            .await
            .map_err(|_| TransportError::Deadline)?
    }
}

async fn read_json_response(
    response: hyper::Response<hyper::body::Incoming>,
    response_limit: usize,
    peer_closed: &mut bool,
) -> Result<Bytes, TransportError> {
    if response.status() != hyper::StatusCode::OK {
        return Err(TransportError::Rejected);
    }
    if response
        .headers()
        .get(hyper::header::CONTENT_TYPE)
        .map(hyper::header::HeaderValue::as_bytes)
        != Some(b"application/json")
        || response
            .headers()
            .contains_key(hyper::header::CONTENT_ENCODING)
    {
        return Err(TransportError::InvalidResponse);
    }
    *peer_closed = response_requests_close(response.version(), response.headers());
    let body = Limited::new(response.into_body(), response_limit)
        .collect()
        .await
        .map_err(|_| TransportError::InvalidResponse)?;
    Ok(body.to_bytes())
}

async fn is_connection_alive(
    sender: &mut Http1Sender,
    connection: &mut Http1Connection,
    probe: &SocketProbeHandle,
) -> bool {
    match probe.probe() {
        SocketProbe::Dead => return false,
        SocketProbe::Readable => {
            // Drain any buffered TLS record (e.g. close_notify or TLS 1.3
            // NewSessionTicket) before deciding whether the connection is alive.
            for _ in 0..4 {
                tokio::select! {
                    biased;
                    _ = &mut *connection => return false,
                    () = tokio::task::yield_now() => {}
                }
                match probe.probe() {
                    SocketProbe::IdleAlive => break,
                    SocketProbe::Dead => return false,
                    SocketProbe::Readable => {}
                }
            }
            if probe.probe() != SocketProbe::IdleAlive {
                return false;
            }
        }
        SocketProbe::IdleAlive => {}
    }
    tokio::select! {
        biased;
        _ = connection => false,
        res = sender.ready() => res.is_ok(),
    }
}

fn response_requests_close(version: hyper::Version, headers: &hyper::HeaderMap) -> bool {
    let mut has_close = false;
    let mut has_keep_alive = false;
    for value in headers.get_all(hyper::header::CONNECTION) {
        if let Ok(text) = value.to_str() {
            for token in text.split(',') {
                let token = token.trim();
                if token.eq_ignore_ascii_case("close") {
                    has_close = true;
                } else if token.eq_ignore_ascii_case("keep-alive") {
                    has_keep_alive = true;
                }
            }
        }
    }
    if has_close {
        return true;
    }
    version == hyper::Version::HTTP_10 && !has_keep_alive
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pools_scale_above_legacy_64_cap() {
        let limits = Limits::new(128, Duration::from_secs(1), Duration::from_secs(5))
            .unwrap()
            .with_control_connections(80)
            .unwrap();
        let control_pool = ConnectionPool::new(limits);
        let stream_pool = StreamConnectionPool::new(limits);
        assert_eq!(control_pool.max_size, 80);
        assert_eq!(stream_pool.max_size, 128);
    }
}
