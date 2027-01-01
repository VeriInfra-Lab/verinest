//! The original bounded TLS/HTTP accept loop, shared by host and artifact roles.
use crate::{
    CertificatePin, HTTP_HEADER_BUFFER_BYTES, HTTP_MAX_HEADERS, Limits, ServerTls, TransportError,
};
use axum::body::Body;
use hyper::{Request, Response, body::Incoming, server::conn::http1, service::service_fn};
use hyper_util::rt::{TokioIo, TokioTimer};
use sandproof_data_transport::WriteIdle;
use std::{convert::Infallible, sync::Arc};
use tokio::{
    net::TcpListener,
    sync::{Semaphore, oneshot, watch},
    task::JoinSet,
    time::timeout,
};
use tokio_rustls::TlsAcceptor;

/// Called only after chain/role-pin authentication. The exact peer pin is
/// supplied by TLS, not by a request header or descriptor.
pub trait ProtectedHttp: Send + Sync + 'static {
    fn respond(
        &self,
        peer: CertificatePin,
        request: Request<Incoming>,
        streaming: watch::Sender<bool>,
    ) -> impl std::future::Future<Output = Result<Response<Body>, Infallible>> + Send;
}

pub struct ProtectedServer<H> {
    tls: ServerTls,
    limits: Limits,
    connections: Arc<Semaphore>,
    stream_connections: Arc<Semaphore>,
    total_connections: usize,
    handler: Arc<H>,
}
impl<H> Clone for ProtectedServer<H> {
    fn clone(&self) -> Self {
        Self {
            tls: self.tls.clone(),
            limits: self.limits,
            connections: Arc::clone(&self.connections),
            stream_connections: Arc::clone(&self.stream_connections),
            total_connections: self.total_connections,
            handler: Arc::clone(&self.handler),
        }
    }
}
impl<H: ProtectedHttp> ProtectedServer<H> {
    #[must_use]
    pub fn new(tls: ServerTls, limits: Limits, handler: H) -> Self {
        let total_connections = if limits.shared_single_slot() {
            1
        } else {
            limits
                .max_connections
                .saturating_add(limits.control_connections())
        };
        Self {
            tls,
            limits,
            connections: Arc::new(Semaphore::new(total_connections)),
            stream_connections: Arc::new(Semaphore::new(limits.max_connections)),
            total_connections,
            handler: Arc::new(handler),
        }
    }
    pub(crate) fn from_parts(
        tls: ServerTls,
        limits: Limits,
        connections: Arc<Semaphore>,
        handler: H,
    ) -> Self {
        let total_connections = connections.available_permits();
        Self {
            tls,
            limits,
            connections,
            stream_connections: Arc::new(Semaphore::new(limits.max_connections)),
            total_connections,
            handler: Arc::new(handler),
        }
    }
    #[must_use]
    pub fn active_connections(&self) -> usize {
        self.total_connections
            .saturating_sub(self.connections.available_permits())
    }
    /// No waiting semaphore queue, including before TLS/header parsing. A
    /// qualified streaming handler must install its own total/idle deadline
    /// before switching the original short request deadline off. Shutdown
    /// drops and joins connection tasks, not accepted durable application work.
    /// # Errors
    /// Listener failure returns a communication error without replacing state.
    pub async fn serve(
        &self,
        listener: TcpListener,
        mut shutdown: oneshot::Receiver<()>,
    ) -> Result<(), TransportError> {
        let mut tasks = JoinSet::new();
        let result = loop {
            tokio::select! {
                biased;
                _ = &mut shutdown => break Ok(()),
                Some(joined) = tasks.join_next(), if !tasks.is_empty() => {
                    if let Ok(Err(
                        err @ (TransportError::Deadline
                        | TransportError::Overloaded
                        | TransportError::Authentication),
                    )) = joined
                    {
                        eprintln!("[sandproof-internal-rpc] protected_server_conn_err err={err:?}");
                    }
                },
                accepted = listener.accept() => {
                    let Ok((socket, _)) = accepted else { break Err(TransportError::Communication); };
                    let Ok(permit) = Arc::clone(&self.connections).try_acquire_owned() else {
                        eprintln!("[sandproof-internal-rpc] protected_server_accept_overloaded");
                        drop(socket);
                        continue;
                    };
                    let _ = socket.set_nodelay(true);
                    let tls = self.tls.clone();
                    let limits = self.limits;
                    let stream_connections = Arc::clone(&self.stream_connections);
                    let handler = Arc::clone(&self.handler);
                    tasks.spawn(serve_accepted_connection(
                        socket,
                        permit,
                        tls,
                        limits,
                        stream_connections,
                        handler,
                    ));
                }
            }
        };
        tasks.abort_all();
        while tasks.join_next().await.is_some() {}
        result
    }
}

async fn serve_accepted_connection<H: ProtectedHttp>(
    socket: tokio::net::TcpStream,
    _permit: tokio::sync::OwnedSemaphorePermit,
    tls: ServerTls,
    limits: Limits,
    stream_connections: Arc<Semaphore>,
    handler: Arc<H>,
) -> Result<(), TransportError> {
    let mut stream_permit = None;
    let (streaming, mut stream_status) = watch::channel(false);
    let (req_deadline_tx, mut req_deadline_rx) =
        watch::channel(Some(tokio::time::Instant::now() + limits.request_timeout));
    let work = async {
        let stream = timeout(
            limits.handshake_timeout,
            TlsAcceptor::from(Arc::clone(&tls.config)).accept(socket),
        )
        .await
        .map_err(|_| TransportError::Deadline)?
        .map_err(|_| TransportError::Authentication)?;
        let peer = tls.peer_pin(stream.get_ref().1.peer_certificates())?;
        if stream.get_ref().1.alpn_protocol() != Some(b"http/1.1") {
            return Err(TransportError::Authentication);
        }
        let first_request = Arc::new(std::sync::atomic::AtomicBool::new(true));
        let service = service_fn(move |request| {
            let handler = Arc::clone(&handler);
            let streaming = streaming.clone();
            let streaming_reset = streaming.clone();
            let req_deadline_tx = req_deadline_tx.clone();
            let first_request = Arc::clone(&first_request);
            async move {
                // Reset streaming flag and re-arm the short request deadline
                // at the entry of EVERY subsequent request (including after
                // a prior streaming request on the same kept-alive connection),
                // while preserving the original accept-time deadline for the
                // first request.
                let is_first = first_request.swap(false, std::sync::atomic::Ordering::Relaxed);
                let _ = streaming_reset.send_if_modified(|flag| {
                    let was = *flag;
                    *flag = false;
                    was
                });
                if !is_first {
                    let _ = req_deadline_tx
                        .send(Some(tokio::time::Instant::now() + limits.request_timeout));
                }
                let response = handler.respond(peer, request, streaming).await;
                wrap_streaming_response(response, streaming_reset, req_deadline_tx)
            }
        });
        let idle_timeout = limits
            .request_timeout
            .min(std::time::Duration::from_mins(1));
        http1::Builder::new()
            .keep_alive(true)
            .max_headers(HTTP_MAX_HEADERS)
            .max_buf_size(HTTP_HEADER_BUFFER_BYTES)
            .timer(TokioTimer::new())
            .header_read_timeout(idle_timeout)
            .serve_connection(
                TokioIo::new(WriteIdle::new(stream, Some(limits.request_timeout))),
                service,
            )
            .await
            .map_err(|_| TransportError::Communication)
    };
    tokio::pin!(work);
    loop {
        let is_streaming = *stream_status.borrow_and_update();
        if is_streaming && stream_permit.is_none() {
            let Ok(permit) = Arc::clone(&stream_connections).try_acquire_owned() else {
                break Err(TransportError::Overloaded);
            };
            stream_permit = Some(permit);
        } else if !is_streaming {
            stream_permit = None;
        }
        let current_deadline = if is_streaming {
            None
        } else {
            *req_deadline_rx.borrow_and_update()
        };
        let sleep_fut = async {
            match current_deadline {
                Some(at) => tokio::time::sleep_until(at).await,
                None => std::future::pending().await,
            }
        };
        tokio::select! {
            biased;
            result = &mut work => break result,
            Ok(()) = stream_status.changed() => {},
            Ok(()) = req_deadline_rx.changed() => {},
            () = sleep_fut => break Err(TransportError::Deadline),
        }
    }
}

/// Immediately clears `streaming = false` (releasing the connection's
/// `stream_connections` semaphore permit) and disarms the prior request deadline
/// as soon as a streaming response body finishes or drops on a kept-alive connection.
fn wrap_streaming_response(
    response: Result<Response<Body>, Infallible>,
    streaming: watch::Sender<bool>,
    req_deadline_tx: watch::Sender<Option<tokio::time::Instant>>,
) -> Result<Response<Body>, Infallible> {
    if !*streaming.borrow() {
        let _ = req_deadline_tx.send(None);
        return response;
    }
    match response {
        Ok(resp) if hyper::body::Body::is_end_stream(resp.body()) => {
            let _ = req_deadline_tx.send(None);
            let _ = streaming.send_if_modified(|flag| {
                let was = *flag;
                *flag = false;
                was
            });
            Ok(resp)
        }
        Ok(resp) => Ok(resp.map(|body| {
            Body::new(ResetStreamingOnDrop {
                inner: body,
                streaming,
                req_deadline_tx,
                active: true,
            })
        })),
        Err(infallible) => match infallible {},
    }
}

struct ResetStreamingOnDrop {
    inner: Body,
    streaming: watch::Sender<bool>,
    req_deadline_tx: watch::Sender<Option<tokio::time::Instant>>,
    active: bool,
}

impl ResetStreamingOnDrop {
    fn reset(&mut self) {
        if self.active {
            self.active = false;
            let _ = self.req_deadline_tx.send(None);
            let _ = self.streaming.send_if_modified(|flag| {
                let was = *flag;
                *flag = false;
                was
            });
        }
    }
}

impl hyper::body::Body for ResetStreamingOnDrop {
    type Data = hyper::body::Bytes;
    type Error = axum::Error;

    fn poll_frame(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<Option<Result<hyper::body::Frame<Self::Data>, Self::Error>>> {
        let poll = std::pin::Pin::new(&mut self.inner).poll_frame(cx);
        if matches!(poll, std::task::Poll::Ready(None | Some(Err(_)))) {
            self.reset();
        }
        poll
    }

    fn is_end_stream(&self) -> bool {
        self.inner.is_end_stream()
    }

    fn size_hint(&self) -> hyper::body::SizeHint {
        self.inner.size_hint()
    }
}

impl Drop for ResetStreamingOnDrop {
    fn drop(&mut self) {
        self.reset();
    }
}

#[cfg(test)]
mod reset_streaming_tests {
    use super::*;
    use http_body_util::BodyExt;

    #[tokio::test]
    async fn reset_streaming_on_drop_clears_flag_on_stream_end_and_early_drop() {
        // 1) Normal stream end clears streaming=false immediately.
        let (stream_tx, stream_rx) = watch::channel(true);
        let (deadline_tx, deadline_rx) = watch::channel(Some(tokio::time::Instant::now()));
        let wrapped = Body::new(ResetStreamingOnDrop {
            inner: Body::from("chunk"),
            streaming: stream_tx,
            req_deadline_tx: deadline_tx,
            active: true,
        });
        assert!(*stream_rx.borrow());
        let bytes = wrapped.collect().await.unwrap().to_bytes();
        assert_eq!(bytes.as_ref(), b"chunk");
        assert!(
            !*stream_rx.borrow(),
            "streaming flag must reset to false as soon as response body finishes"
        );
        assert!(deadline_rx.borrow().is_none());

        // 2) Early drop before reading all frames also resets streaming=false immediately.
        let (drop_stream_send, drop_stream_watch) = watch::channel(true);
        let (drop_deadline_send, drop_deadline_watch) =
            watch::channel(Some(tokio::time::Instant::now()));
        let wrapped_drop = Body::new(ResetStreamingOnDrop {
            inner: Body::from("unread"),
            streaming: drop_stream_send,
            req_deadline_tx: drop_deadline_send,
            active: true,
        });
        assert!(*drop_stream_watch.borrow());
        drop(wrapped_drop);
        assert!(
            !*drop_stream_watch.borrow(),
            "streaming flag must reset to false immediately on body drop"
        );
        assert!(drop_deadline_watch.borrow().is_none());
    }
}
