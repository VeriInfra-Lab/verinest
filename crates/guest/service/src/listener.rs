//! Bounded HTTP/1 transport for explicitly supplied guest routes.
//!
//! This does not install a daemon, select routes or authorize requests. The
//! caller supplies an already-bound listener, all limits and a handler. Kernel
//! backlog/socket buffers, handler allocations and blocking work have separate
//! owners and budgets; Hyper's buffer limit is not a process memory bound.
use crate::task_accounting::{self, AsyncTask};
use axum::{body::Body, http::Request, response::Response};
use hyper::{server::conn::http1, service::service_fn};
use hyper_util::rt::{TokioIo, TokioTimer};
use std::{fmt, future::Future, io, sync::Arc, time::Duration};
use tokio::{
    io::{AsyncRead, AsyncWrite},
    net::TcpListener,
    sync::watch,
    task::JoinSet,
    time::Instant,
};

mod read_cap;
mod rejection;
#[cfg(test)]
mod tests;

/// Trusted transport configuration, with no production defaults. `connection_timeout`
/// bounds idle socket inactivity (refreshed on socket read/write progress and paused
/// while a post-body handler or quiet `application/connect+` response stream is active,
/// while still expiring stalled partial request bodies, stalled non-Connect responses,
/// and shutdown drains). Closing transport does not establish that a file effect or
/// command stopped, and never retries it. After an unread body is abandoned, closing
/// discards at most `buffer_bytes` additional raw bytes, using a 1024-byte scratch
/// buffer and at most `header_timeout` more time, still clipped by the active idle
/// deadline.
#[derive(Clone, Copy, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Limits {
    pub connections: usize,
    pub header_count: usize,
    pub buffer_bytes: usize,
    pub header_timeout: Duration,
    pub connection_timeout: Duration,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidLimits;

pub struct Listener {
    limits: Limits,
}

// Pinned Hyper 1.11.1 h1::role::Server::parse retains HeaderIndices (two
// usize pairs) and httparse::Header (str/byte slices), four words each. Check
// their combined scratch arithmetic before any connection can request these
// allocations. This is not a process memory bound or an allocation guarantee;
// dependency upgrades must recheck the parser's storage representation.
const HEADER_SCRATCH_BYTES: usize = 8 * std::mem::size_of::<usize>();

/// Transport observations only, not successful operation receipts. Counters
/// saturate rather than wrap. No request headers, paths or errors are retained.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub admitted: u64,
    pub refused: u64,
    pub completed: u64,
    pub failed: u64,
    pub expired: u64,
    pub peak_connections: usize,
}

impl Listener {
    /// # Errors
    /// Rejects empty budgets, Hyper buffers below its 8192-byte minimum and
    /// deadlines or parser scratch/buffer sizes that cannot be represented.
    /// Header time may not exceed the connection lifetime. Configuration is
    /// checked before accepting sockets, without allocating parser storage.
    pub fn new(limits: Limits) -> Result<Self, InvalidLimits> {
        let now = Instant::now();
        if limits.connections == 0
            || limits.header_count == 0
            || limits
                .header_count
                .checked_mul(HEADER_SCRATCH_BYTES)
                .is_none_or(|bytes| bytes > isize::MAX as usize)
            || limits.buffer_bytes < 8192
            || limits.buffer_bytes > isize::MAX as usize
            || limits.header_timeout.is_zero()
            || limits.connection_timeout.is_zero()
            || limits.header_timeout > limits.connection_timeout
            || now.checked_add(limits.connection_timeout).is_none()
        {
            return Err(InvalidLimits);
        }
        Ok(Self { limits })
    }

    /// Accept with no application wait queue: excess sockets are closed before
    /// spawning a task or reading headers. Finished tasks are reaped before new
    /// admission. HTTP/1 keep-alive is allowed within the original deadline.
    ///
    /// Handler errors close the connection without inventing an HTTP mapping or
    /// exposing their contents; the error remains owned until Hyper finishes.
    /// Body errors likewise cannot become a complete success. On shutdown stop
    /// accepting and drain existing connections under their original deadlines.
    /// Dropping this future aborts transport tasks; separately owned blocking
    /// work must retain its original capacity until it actually ends.
    /// # Errors
    /// Socket acceptance failure. A single connection task panic is counted as
    /// failed and does not stop sibling connections or admission. Existing
    /// transport tasks are aborted on an accept error; effects are never replayed.
    pub async fn serve<H, F, E>(
        self,
        listener: TcpListener,
        handler: H,
        shutdown: impl Future<Output = ()>,
    ) -> io::Result<Report>
    where
        H: Fn(Request<Body>) -> F + Clone + Send + Sync + 'static,
        F: Future<Output = Result<Response, E>> + Send + 'static,
        E: Send + Sync + 'static,
    {
        let mut tasks = JoinSet::new();
        let mut report = Report::default();
        let (stop, stopped) = watch::channel(false);
        tokio::pin!(shutdown);
        loop {
            tokio::select! {
                biased;
                () = &mut shutdown => break,
                Some(result) = tasks.join_next(), if !tasks.is_empty() => {
                    report.record(result.unwrap_or(Outcome::Failed));
                }
                accepted = listener.accept() => {
                    let (socket, _) = accepted?;
                    if tasks.len() >= self.limits.connections {
                        report.refused = report.refused.saturating_add(1);
                        drop(socket);
                        continue;
                    }
                    let deadline = Instant::now()
                        .checked_add(self.limits.connection_timeout)
                        .ok_or_else(|| io::Error::other("unrepresentable connection deadline"))?;
                    report.admitted = report.admitted.saturating_add(1);
                    let handler = handler.clone();
                    let limits = self.limits;
                    tasks.spawn(task_accounting::track(
                        AsyncTask::Connection,
                        connection(socket, handler, limits, deadline, stopped.clone()),
                    ));
                    report.peak_connections = report.peak_connections.max(tasks.len());
                }
            }
        }
        // Release the listening socket now, not after active connections drain.
        drop(listener);
        stop.send_replace(true);
        while let Some(result) = tasks.join_next().await {
            report.record(result.unwrap_or(Outcome::Failed));
        }
        Ok(report)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Completed,
    Failed,
    Expired,
}

struct ActivityIo<I> {
    inner: I,
    idle_timeout: Duration,
    idle_tx: watch::Sender<Instant>,
}

impl<I> ActivityIo<I> {
    fn touch(&self) {
        if let Some(next) = Instant::now().checked_add(self.idle_timeout) {
            self.idle_tx.send_replace(next);
        }
    }
}

impl<I: AsyncRead + Unpin> AsyncRead for ActivityIo<I> {
    fn poll_read(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
        buf: &mut tokio::io::ReadBuf<'_>,
    ) -> std::task::Poll<io::Result<()>> {
        let before = buf.filled().len();
        let poll = std::pin::Pin::new(&mut self.inner).poll_read(cx, buf);
        if matches!(&poll, std::task::Poll::Ready(Ok(()))) && buf.filled().len() > before {
            self.touch();
        }
        poll
    }
}

impl<I: AsyncWrite + Unpin> AsyncWrite for ActivityIo<I> {
    fn poll_write(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
        buf: &[u8],
    ) -> std::task::Poll<io::Result<usize>> {
        let poll = std::pin::Pin::new(&mut self.inner).poll_write(cx, buf);
        if matches!(&poll, std::task::Poll::Ready(Ok(n)) if *n > 0) {
            self.touch();
        }
        poll
    }
    fn poll_flush(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<io::Result<()>> {
        std::pin::Pin::new(&mut self.inner).poll_flush(cx)
    }
    fn poll_shutdown(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<io::Result<()>> {
        std::pin::Pin::new(&mut self.inner).poll_shutdown(cx)
    }
    fn is_write_vectored(&self) -> bool {
        self.inner.is_write_vectored()
    }
    fn poll_write_vectored(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
        bufs: &[io::IoSlice<'_>],
    ) -> std::task::Poll<io::Result<usize>> {
        let poll = std::pin::Pin::new(&mut self.inner).poll_write_vectored(cx, bufs);
        if matches!(&poll, std::task::Poll::Ready(Ok(n)) if *n > 0) {
            self.touch();
        }
        poll
    }
}

#[derive(Clone)]
struct ConnectionActivity {
    active_handlers: Arc<std::sync::atomic::AtomicUsize>,
    open_bodies: Arc<std::sync::atomic::AtomicUsize>,
    waiting_for_stream: Arc<std::sync::atomic::AtomicUsize>,
    changed: Arc<tokio::sync::Notify>,
    idle_timeout: Duration,
    idle_tx: watch::Sender<Instant>,
}

impl ConnectionActivity {
    fn new(idle_timeout: Duration, idle_tx: watch::Sender<Instant>) -> Self {
        Self {
            active_handlers: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
            open_bodies: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
            waiting_for_stream: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
            changed: Arc::new(tokio::sync::Notify::new()),
            idle_timeout,
            idle_tx,
        }
    }

    fn enter_handler(&self) -> ActiveHandlerGuard {
        self.active_handlers
            .fetch_add(1, std::sync::atomic::Ordering::AcqRel);
        ActiveHandlerGuard {
            activity: self.clone(),
        }
    }

    fn refresh_idle(&self) {
        if let Some(next) = Instant::now().checked_add(self.idle_timeout) {
            self.idle_tx.send_replace(next);
        }
    }

    fn should_pause_idle(&self, shutting_down: bool) -> bool {
        let is_active = self
            .active_handlers
            .load(std::sync::atomic::Ordering::Acquire)
            > 0;
        let is_stream_waiting = self
            .waiting_for_stream
            .load(std::sync::atomic::Ordering::Acquire)
            > 0;
        let has_open_body = self.open_bodies.load(std::sync::atomic::Ordering::Acquire) > 0;
        // Only exempt post-body handlers or quiet Connect streams during normal
        // operation so stalled partial request bodies (Slowloris), stalled
        // non-Connect responses, and shutdown drains always expire.
        (is_active || is_stream_waiting) && !has_open_body && !shutting_down
    }
}

struct ActiveHandlerGuard {
    activity: ConnectionActivity,
}

impl Drop for ActiveHandlerGuard {
    fn drop(&mut self) {
        self.activity
            .active_handlers
            .fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
        self.activity.refresh_idle();
        self.activity.changed.notify_one();
    }
}

fn is_connect_stream_response(response: &Response) -> bool {
    !hyper::body::Body::is_end_stream(response.body())
        && response
            .headers()
            .get(axum::http::header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|content_type| content_type.starts_with("application/connect+"))
}

struct ActiveResponseBody {
    inner: Body,
    activity: ConnectionActivity,
    waiting: bool,
}

impl ActiveResponseBody {
    fn new(inner: Body, activity: ConnectionActivity) -> Self {
        Self {
            inner,
            activity,
            waiting: false,
        }
    }

    fn set_waiting(&mut self, next: bool) {
        if self.waiting == next {
            return;
        }
        self.waiting = next;
        if next {
            self.activity
                .waiting_for_stream
                .fetch_add(1, std::sync::atomic::Ordering::AcqRel);
        } else {
            self.activity
                .waiting_for_stream
                .fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
            self.activity.refresh_idle();
        }
        self.activity.changed.notify_one();
    }
}

impl hyper::body::Body for ActiveResponseBody {
    type Data = axum::body::Bytes;
    type Error = axum::Error;

    fn poll_frame(
        mut self: std::pin::Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<Option<Result<hyper::body::Frame<Self::Data>, Self::Error>>> {
        let poll = std::pin::Pin::new(&mut self.inner).poll_frame(cx);
        match &poll {
            std::task::Poll::Pending => self.set_waiting(true),
            std::task::Poll::Ready(_) => self.set_waiting(false),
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

impl Drop for ActiveResponseBody {
    fn drop(&mut self) {
        self.set_waiting(false);
    }
}

async fn connection<I, H, F, E>(
    socket: I,
    handler: H,
    limits: Limits,
    deadline: Instant,
    mut stopped: watch::Receiver<bool>,
) -> Outcome
where
    I: AsyncRead + AsyncWrite + Unpin,
    H: Fn(Request<Body>) -> F,
    F: Future<Output = Result<Response, E>>,
    E: Send + Sync + 'static,
{
    let abandoned = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let observed = Arc::clone(&abandoned);
    let (idle_tx, mut idle_rx) = watch::channel(deadline);
    let activity = ConnectionActivity::new(limits.connection_timeout, idle_tx.clone());
    let activity_svc = activity.clone();
    let mut builder = http1::Builder::new();
    builder
        .timer(TokioTimer::new())
        .max_headers(limits.header_count)
        .max_buf_size(limits.buffer_bytes)
        .header_read_timeout(limits.header_timeout);
    let service = service_fn(move |request: Request<hyper::body::Incoming>| {
        let observed = Arc::clone(&observed);
        let req_activity = activity_svc.clone();
        let guard = req_activity.enter_handler();
        let future = handler(request.map(|body| {
            Body::new(rejection::ObservedBody::new(
                body,
                Arc::clone(&observed),
                Arc::clone(&req_activity.open_bodies),
                Arc::clone(&req_activity.changed),
            ))
        }));
        async move {
            let _active_guard = guard;
            let mut response = future.await.map_err(HandlerFailure)?;
            if is_connect_stream_response(&response) {
                response =
                    response.map(|body| Body::new(ActiveResponseBody::new(body, req_activity)));
            }
            if observed.load(std::sync::atomic::Ordering::Acquire) {
                // Never let unread bytes become another application request.
                response.headers_mut().insert(
                    axum::http::header::CONNECTION,
                    axum::http::HeaderValue::from_static("close"),
                );
            }
            Ok::<_, HandlerFailure<E>>(response)
        }
    });
    // Pinned Hyper's max_buf_size controls requested reserve, not the full
    // BytesMut capacity subsequently offered to poll_read. Buffer reclaim can
    // expose 24 KiB with a 16 KiB budget and make valid uploads fail their frame
    // guard. Cap the original socket read, without enlarging any body budget.
    let socket = ActivityIo {
        inner: socket,
        idle_timeout: limits.connection_timeout,
        idle_tx,
    };
    let socket = read_cap::ReadCap::new(socket, limits.buffer_bytes);
    let socket = rejection::ClosingIo::new(socket, abandoned, limits, idle_rx.clone());
    let connection = builder.serve_connection(TokioIo::new(socket), service);
    tokio::pin!(connection);
    let mut shutting_down = *stopped.borrow();
    if shutting_down {
        connection.as_mut().graceful_shutdown();
    }
    loop {
        let notified = activity.changed.notified();
        tokio::pin!(notified);
        notified.as_mut().enable();
        let pause_idle = activity.should_pause_idle(shutting_down);
        let current_deadline = *idle_rx.borrow_and_update();
        let idle_sleep = async {
            if pause_idle {
                std::future::pending::<()>().await;
            } else {
                tokio::time::sleep_until(current_deadline).await;
            }
        };
        let wait_stop = async {
            if shutting_down {
                std::future::pending::<()>().await;
            } else {
                let _ = stopped.changed().await;
            }
        };
        tokio::select! {
            biased;
            () = wait_stop => {
                shutting_down = true;
                connection.as_mut().graceful_shutdown();
            }
            result = &mut connection => return outcome(&result),
            Ok(()) = idle_rx.changed() => {}
            () = notified => {}
            () = idle_sleep => return Outcome::Expired,
        }
    }
}

fn outcome(result: &Result<(), hyper::Error>) -> Outcome {
    if result.is_ok() {
        Outcome::Completed
    } else {
        Outcome::Failed
    }
}
impl Report {
    fn record(&mut self, outcome: Outcome) {
        let counter = match outcome {
            Outcome::Completed => &mut self.completed,
            Outcome::Failed => &mut self.failed,
            Outcome::Expired => &mut self.expired,
        };
        *counter = counter.saturating_add(1);
    }
}

// Keep the typed failure and any capacity it owns through Hyper's error path,
// while withholding even its Debug representation from transport diagnostics.
struct HandlerFailure<E>(E);
impl<E> fmt::Debug for HandlerFailure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GuestHandlerFailure")
    }
}
impl<E> fmt::Display for HandlerFailure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("guest request failed")
    }
}
impl<E: Send + Sync + 'static> std::error::Error for HandlerFailure<E> {}
