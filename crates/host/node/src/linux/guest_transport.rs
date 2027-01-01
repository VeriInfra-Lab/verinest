//! Synchronous guest transports with exact-child ownership and isolated short-lived `setns`.
use super::{ENVD_URL, LinuxWorker, NodeResult, Process, Stdio, core};
use rustix::fs::{Mode, OFlags, open};
use rustix::thread::{LinkNameSpaceType, move_into_link_name_space};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::os::fd::AsFd;
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant};

const HTTP_IO_TIMEOUT: Duration = Duration::from_secs(5);
const HEALTH_DEADLINE: Duration = Duration::from_secs(30);
const MAX_HEADER_LINE_BYTES: usize = 8 * 1024;
const MAX_HEADERS_BYTES: usize = 64 * 1024;
const MAX_RESPONSE_BODY_BYTES: usize = 16 * 1024 * 1024;
const MAX_INFORMATIONAL_RESPONSES: u8 = 4;

/// Safe, `'static`, zero-`unsafe` per-slot binary mutex backed by `Condvar`.
#[derive(Default)]
pub(super) struct SlotNamespaceLock {
    held: Mutex<bool>,
    released: Condvar,
}

impl SlotNamespaceLock {
    pub(super) fn acquire(self: &Arc<Self>) -> NodeResult<SlotNamespacePermit> {
        let mut held = self
            .held
            .lock()
            .map_err(|_| "slot namespace lock poisoned")?;
        while *held {
            held = self
                .released
                .wait(held)
                .map_err(|_| "slot namespace lock poisoned")?;
        }
        *held = true;
        Ok(SlotNamespacePermit(Arc::clone(self)))
    }
}

pub(super) struct SlotNamespacePermit(Arc<SlotNamespaceLock>);

impl Drop for SlotNamespacePermit {
    fn drop(&mut self) {
        if let Ok(mut held) = self.0.held.lock() {
            *held = false;
            self.0.released.notify_one();
        }
    }
}

/// Holds the shared `RuntimeHelperGuard` alongside an in-process per-slot
/// namespace permit so concurrent `observe_lifecycle_*` RPCs on the same
/// physical slot serialize cleanly instead of colliding on the singleton
/// `inflight` marker file and triggering `DataGateBusy` retry storms.
///
/// Field declaration order ensures `gate` is dropped BEFORE `_permit` releases
/// the slot lock.
pub(super) struct NamespaceGuard {
    gate: sandbox_runtime::RuntimeHelperGuard,
    _permit: SlotNamespacePermit,
}

impl std::ops::Deref for NamespaceGuard {
    type Target = sandbox_runtime::RuntimeHelperGuard;

    fn deref(&self) -> &Self::Target {
        &self.gate
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ActivateStage {
    Health,
    Init,
    FileAccess,
}

#[derive(Debug)]
pub(super) enum ActivateGuestFailure {
    HttpStatus {
        stage: ActivateStage,
        status: String,
    },
    Transport {
        stage: ActivateStage,
        message: String,
    },
}

#[derive(Debug)]
pub(super) struct ActivateGuestTimings {
    pub(super) health_polls: u32,
    pub(super) health_elapsed: Duration,
    pub(super) init_elapsed: Duration,
    pub(super) file_elapsed: Duration,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HttpResponse {
    status_code: u16,
    keep_alive: bool,
}

#[derive(Debug)]
enum HttpReadError {
    PeerClosedBeforeResponse,
    Io(io::Error),
    Malformed(&'static str),
}

impl From<io::Error> for HttpReadError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl HttpReadError {
    fn is_retryable_on_reused(&self) -> bool {
        match self {
            Self::PeerClosedBeforeResponse => true,
            Self::Io(err) => matches!(
                err.kind(),
                io::ErrorKind::UnexpectedEof
                    | io::ErrorKind::ConnectionReset
                    | io::ErrorKind::ConnectionAborted
                    | io::ErrorKind::BrokenPipe
            ),
            Self::Malformed(_) => false,
        }
    }

    fn describe(&self) -> String {
        match self {
            Self::PeerClosedBeforeResponse => "peer closed connection before HTTP response".into(),
            Self::Io(err) => err.to_string(),
            Self::Malformed(msg) => (*msg).to_owned(),
        }
    }
}

struct HttpRequest<'a> {
    method: &'a str,
    path: &'a str,
    host_header: &'a str,
    extra_headers: &'a [(&'a str, &'a str)],
    body: Option<&'a [u8]>,
    keep_alive: bool,
    idempotent: bool,
}

struct KeepAliveConn {
    reader: BufReader<TcpStream>,
}

impl KeepAliveConn {
    fn connect(
        addr: SocketAddr,
        connect_timeout: Duration,
        io_timeout: Duration,
    ) -> Result<Self, HttpReadError> {
        let stream = TcpStream::connect_timeout(&addr, connect_timeout)?;
        stream.set_read_timeout(Some(io_timeout))?;
        stream.set_write_timeout(Some(io_timeout))?;
        stream.set_nodelay(true)?;
        Ok(Self {
            reader: BufReader::new(stream),
        })
    }

    fn send_request(
        &mut self,
        request: &HttpRequest<'_>,
        io_timeout: Duration,
    ) -> Result<HttpResponse, HttpReadError> {
        let (resp, _) = self.send_request_capturing(request, io_timeout, 0)?;
        Ok(resp)
    }

    fn send_request_capturing(
        &mut self,
        request: &HttpRequest<'_>,
        io_timeout: Duration,
        max_capture: usize,
    ) -> Result<(HttpResponse, Vec<u8>), HttpReadError> {
        let connection_value = if request.keep_alive {
            "keep-alive"
        } else {
            "close"
        };
        let mut head = String::with_capacity(256);
        head.push_str(request.method);
        head.push(' ');
        head.push_str(request.path);
        head.push_str(" HTTP/1.1\r\nHost: ");
        head.push_str(request.host_header);
        head.push_str("\r\nConnection: ");
        head.push_str(connection_value);
        head.push_str("\r\n");
        for (name, value) in request.extra_headers {
            head.push_str(name);
            head.push_str(": ");
            head.push_str(value);
            head.push_str("\r\n");
        }
        if let Some(body_bytes) = request.body {
            use std::fmt::Write as _;
            let _ = write!(head, "Content-Length: {}\r\n", body_bytes.len());
        }
        head.push_str("\r\n");

        {
            let stream = self.reader.get_mut();
            stream.set_read_timeout(Some(io_timeout))?;
            stream.set_write_timeout(Some(io_timeout))?;
            stream.write_all(head.as_bytes())?;
            if let Some(body_bytes) = request.body
                && !body_bytes.is_empty()
            {
                stream.write_all(body_bytes)?;
            }
            stream.flush()?;
        }
        read_http_response_capturing(
            &mut self.reader,
            request.method.eq_ignore_ascii_case("HEAD"),
            max_capture,
        )
    }
}

fn validate_header_value(value: &str) -> Result<(), &'static str> {
    if value.is_empty()
        || value.bytes().any(|b| {
            b == b'\r' || b == b'\n' || b == b'\0' || (b < 0x20 && b != b'\t') || b == 0x7f
        })
    {
        return Err("invalid HTTP header value");
    }
    Ok(())
}

fn parse_http_socket_addr(url: &str) -> Result<(SocketAddr, String), &'static str> {
    let authority = url
        .strip_prefix("http://")
        .ok_or("unsupported guest transport URL scheme")?;
    if authority.contains('/') {
        return Err("unexpected path in guest transport base URL");
    }
    let addr: SocketAddr = authority
        .parse()
        .map_err(|_| "invalid guest transport socket address")?;
    Ok((addr, authority.to_owned()))
}

fn read_crlf_line<R: BufRead>(
    reader: &mut R,
    out: &mut String,
    max_bytes: usize,
) -> Result<usize, HttpReadError> {
    let mut raw = Vec::new();
    let count = reader.take(max_bytes as u64).read_until(b'\n', &mut raw)?;
    if count == 0 {
        return Err(HttpReadError::Io(io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "unexpected EOF while reading HTTP line",
        )));
    }
    if !raw.ends_with(b"\n") {
        if raw.len() >= max_bytes {
            return Err(HttpReadError::Malformed("HTTP line exceeds limit"));
        }
        return Err(HttpReadError::Io(io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "truncated HTTP line before newline",
        )));
    }
    raw.pop();
    if raw.last() == Some(&b'\r') {
        raw.pop();
    }
    let line =
        std::str::from_utf8(&raw).map_err(|_| HttpReadError::Malformed("non-UTF-8 HTTP line"))?;
    out.push_str(line);
    Ok(count)
}

fn parse_status_line(line: &str) -> Result<(u16, bool), HttpReadError> {
    let (version_is_1_0, rest) = if let Some(rest) = line.strip_prefix("HTTP/1.1 ") {
        (false, rest)
    } else if let Some(rest) = line.strip_prefix("HTTP/1.0 ") {
        (true, rest)
    } else {
        return Err(HttpReadError::Malformed(
            "unsupported HTTP response version",
        ));
    };
    let code_bytes = rest
        .as_bytes()
        .get(..3)
        .ok_or(HttpReadError::Malformed("missing HTTP status code"))?;
    if !code_bytes.iter().all(u8::is_ascii_digit) {
        return Err(HttpReadError::Malformed("non-numeric HTTP status code"));
    }
    if rest.len() > 3 && rest.as_bytes()[3] != b' ' {
        return Err(HttpReadError::Malformed("malformed HTTP status line"));
    }
    let code_str = std::str::from_utf8(code_bytes)
        .map_err(|_| HttpReadError::Malformed("invalid HTTP status code"))?;
    let status_code = code_str
        .parse::<u16>()
        .map_err(|_| HttpReadError::Malformed("invalid HTTP status code"))?;
    if !(100..=599).contains(&status_code) {
        return Err(HttpReadError::Malformed("HTTP status code out of range"));
    }
    Ok((status_code, version_is_1_0))
}

const MAX_ACTIVATE_RESPONSE_BODY_BYTES: usize = 4096;

fn drain_exact<R: Read>(
    reader: &mut R,
    len: usize,
    mut capture: Option<&mut Vec<u8>>,
    max_capture: usize,
) -> Result<(), HttpReadError> {
    if len > MAX_RESPONSE_BODY_BYTES {
        return Err(HttpReadError::Malformed("HTTP body exceeds limit"));
    }
    if max_capture > 0 && len > max_capture {
        return Err(HttpReadError::Malformed("captured HTTP body exceeds limit"));
    }
    let mut remaining = len;
    let mut scratch = [0_u8; 8192];
    while remaining > 0 {
        let to_read = remaining.min(scratch.len());
        reader.read_exact(&mut scratch[..to_read])?;
        if let Some(buf) = capture.as_deref_mut() {
            buf.extend_from_slice(&scratch[..to_read]);
        }
        remaining -= to_read;
    }
    Ok(())
}

fn drain_until_eof<R: Read>(
    reader: &mut R,
    mut capture: Option<&mut Vec<u8>>,
    max_capture: usize,
) -> Result<(), HttpReadError> {
    let mut total = 0_usize;
    let mut scratch = [0_u8; 8192];
    loop {
        let n = reader.read(&mut scratch)?;
        if n == 0 {
            return Ok(());
        }
        total = total
            .checked_add(n)
            .filter(|&sum| sum <= MAX_RESPONSE_BODY_BYTES)
            .ok_or(HttpReadError::Malformed("HTTP EOF body exceeds limit"))?;
        if max_capture > 0 && total > max_capture {
            return Err(HttpReadError::Malformed(
                "captured HTTP EOF body exceeds limit",
            ));
        }
        if let Some(buf) = capture.as_deref_mut() {
            buf.extend_from_slice(&scratch[..n]);
        }
    }
}

fn drain_chunked_body<R: BufRead>(
    reader: &mut R,
    mut capture: Option<&mut Vec<u8>>,
    max_capture: usize,
) -> Result<(), HttpReadError> {
    let mut total = 0_usize;
    let mut line = String::new();
    let mut scratch = [0_u8; 8192];
    loop {
        line.clear();
        read_crlf_line(reader, &mut line, MAX_HEADER_LINE_BYTES)?;
        let size_part = line.split(';').next().unwrap_or("").trim();
        if size_part.is_empty() {
            return Err(HttpReadError::Malformed("empty HTTP chunk size"));
        }
        let chunk_size = usize::from_str_radix(size_part, 16)
            .map_err(|_| HttpReadError::Malformed("invalid HTTP chunk size"))?;
        if chunk_size == 0 {
            let mut trailer_bytes = 0_usize;
            loop {
                line.clear();
                let n = read_crlf_line(reader, &mut line, MAX_HEADER_LINE_BYTES)?;
                trailer_bytes = trailer_bytes.saturating_add(n);
                if trailer_bytes > MAX_HEADERS_BYTES {
                    return Err(HttpReadError::Malformed("HTTP trailers exceed limit"));
                }
                if line.is_empty() {
                    return Ok(());
                }
            }
        }
        total = total
            .checked_add(chunk_size)
            .filter(|&sum| sum <= MAX_RESPONSE_BODY_BYTES)
            .ok_or(HttpReadError::Malformed("HTTP chunked body exceeds limit"))?;
        if max_capture > 0 && total > max_capture {
            return Err(HttpReadError::Malformed(
                "captured HTTP chunked body exceeds limit",
            ));
        }
        let mut remaining = chunk_size;
        while remaining > 0 {
            let to_read = remaining.min(scratch.len());
            reader.read_exact(&mut scratch[..to_read])?;
            if let Some(buf) = capture.as_deref_mut() {
                buf.extend_from_slice(&scratch[..to_read]);
            }
            remaining -= to_read;
        }
        let mut crlf = [0_u8; 2];
        reader.read_exact(&mut crlf)?;
        if crlf != *b"\r\n" {
            return Err(HttpReadError::Malformed("missing chunk terminating CRLF"));
        }
    }
}

struct ResponseHeaders {
    content_length: Option<usize>,
    is_chunked: bool,
    connection_close: bool,
    connection_keep_alive: bool,
}

fn read_response_headers<R: BufRead>(
    reader: &mut R,
    line: &mut String,
) -> Result<ResponseHeaders, HttpReadError> {
    let mut header_bytes = 0_usize;
    let mut content_length: Option<usize> = None;
    let mut has_transfer_encoding = false;
    let mut is_chunked = false;
    let mut connection_close = false;
    let mut connection_keep_alive = false;

    loop {
        line.clear();
        let n = read_crlf_line(reader, line, MAX_HEADER_LINE_BYTES)?;
        header_bytes = header_bytes.saturating_add(n);
        if header_bytes > MAX_HEADERS_BYTES {
            return Err(HttpReadError::Malformed("HTTP headers exceed limit"));
        }
        if line.is_empty() {
            break;
        }
        let Some((name, raw_value)) = line.split_once(':') else {
            return Err(HttpReadError::Malformed("HTTP header missing colon"));
        };
        let value = raw_value.trim();
        if name.eq_ignore_ascii_case("connection") {
            for token in value.split(',') {
                let token = token.trim();
                if token.eq_ignore_ascii_case("close") {
                    connection_close = true;
                } else if token.eq_ignore_ascii_case("keep-alive") {
                    connection_keep_alive = true;
                }
            }
        } else if name.eq_ignore_ascii_case("content-length") {
            let parsed = value
                .parse::<usize>()
                .map_err(|_| HttpReadError::Malformed("invalid Content-Length"))?;
            if let Some(prev) = content_length
                && prev != parsed
            {
                return Err(HttpReadError::Malformed(
                    "conflicting Content-Length headers",
                ));
            }
            content_length = Some(parsed);
        } else if name.eq_ignore_ascii_case("transfer-encoding") {
            has_transfer_encoding = true;
            if value.is_empty() {
                return Err(HttpReadError::Malformed("unsupported Transfer-Encoding"));
            }
            for encoding in value.split(',') {
                let encoding = encoding.trim();
                if !encoding.eq_ignore_ascii_case("chunked") || is_chunked {
                    return Err(HttpReadError::Malformed("unsupported Transfer-Encoding"));
                }
                is_chunked = true;
            }
        }
    }

    if has_transfer_encoding && content_length.is_some() {
        return Err(HttpReadError::Malformed(
            "conflicting Transfer-Encoding and Content-Length",
        ));
    }

    Ok(ResponseHeaders {
        content_length,
        is_chunked,
        connection_close,
        connection_keep_alive,
    })
}

#[cfg(test)]
fn read_http_response<R: BufRead>(
    reader: &mut R,
    is_head: bool,
) -> Result<HttpResponse, HttpReadError> {
    let (resp, _) = read_http_response_capturing(reader, is_head, 0)?;
    Ok(resp)
}

fn read_http_response_capturing<R: BufRead>(
    reader: &mut R,
    is_head: bool,
    max_capture: usize,
) -> Result<(HttpResponse, Vec<u8>), HttpReadError> {
    let mut line = String::new();
    let mut informational_count: u8 = 0;
    loop {
        line.clear();
        let first_read = read_crlf_line(reader, &mut line, MAX_HEADER_LINE_BYTES);
        if let Err(HttpReadError::Io(ref err)) = first_read
            && err.kind() == io::ErrorKind::UnexpectedEof
            && line.is_empty()
        {
            return Err(HttpReadError::PeerClosedBeforeResponse);
        }
        first_read?;
        let (status_code, version_is_1_0) = parse_status_line(&line)?;
        let headers = read_response_headers(reader, &mut line)?;

        if (100..=199).contains(&status_code) && status_code != 101 {
            informational_count = informational_count.saturating_add(1);
            if informational_count > MAX_INFORMATIONAL_RESPONSES {
                return Err(HttpReadError::Malformed(
                    "too many informational HTTP responses",
                ));
            }
            continue;
        }

        let mut keep_alive = if status_code == 101 || headers.connection_close {
            false
        } else if version_is_1_0 {
            headers.connection_keep_alive
        } else {
            true
        };

        let mut body = Vec::new();
        let capture = (max_capture > 0 && status_code == 200).then_some(&mut body);
        let capture_limit = if capture.is_some() { max_capture } else { 0 };
        let no_body = is_head
            || (100..=199).contains(&status_code)
            || status_code == 204
            || status_code == 304;
        if !no_body {
            if headers.is_chunked {
                drain_chunked_body(reader, capture, capture_limit)?;
            } else if let Some(len) = headers.content_length {
                drain_exact(reader, len, capture, capture_limit)?;
            } else {
                drain_until_eof(reader, capture, capture_limit)?;
                keep_alive = false;
            }
        }

        return Ok((
            HttpResponse {
                status_code,
                keep_alive,
            },
            body,
        ));
    }
}

fn remaining_io_timeout(deadline: Instant) -> Duration {
    deadline
        .saturating_duration_since(Instant::now())
        .min(HTTP_IO_TIMEOUT)
        .max(Duration::from_millis(1))
}

fn activation_backoff_ms(poll_index: u32) -> u64 {
    if poll_index < 40 {
        2
    } else if poll_index < 80 {
        25
    } else {
        100
    }
}

fn generate_activation_nonce() -> Result<String, String> {
    let mut bytes = [0_u8; 16];
    let mut urandom =
        File::open("/dev/urandom").map_err(|err| format!("open /dev/urandom failed: {err}"))?;
    urandom
        .read_exact(&mut bytes)
        .map_err(|err| format!("read /dev/urandom failed: {err}"))?;
    let mut out = String::with_capacity(32);
    for byte in bytes {
        use std::fmt::Write as _;
        let _ = write!(out, "{byte:02x}");
    }
    Ok(out)
}

fn build_activate_body(init_body: &[u8], nonce: &str) -> Result<Vec<u8>, String> {
    let mut value: serde_json::Value = serde_json::from_slice(init_body)
        .map_err(|err| format!("invalid init JSON body: {err}"))?;
    let Some(obj) = value.as_object_mut() else {
        return Err("init JSON body must be an object".to_owned());
    };
    obj.insert(
        "activationNonce".to_owned(),
        serde_json::Value::String(nonce.to_owned()),
    );
    serde_json::to_vec(&value)
        .map_err(|err| format!("failed to serialize activate JSON body: {err}"))
}

fn send_on_keepalive_or_reconnect(
    conn: &mut Option<KeepAliveConn>,
    addr: SocketAddr,
    connect_timeout: Duration,
    io_timeout: Duration,
    request: &HttpRequest<'_>,
) -> Result<HttpResponse, HttpReadError> {
    let (resp, _) = send_on_keepalive_or_reconnect_capturing(
        conn,
        addr,
        connect_timeout,
        io_timeout,
        request,
        0,
    )?;
    Ok(resp)
}

fn send_on_keepalive_or_reconnect_capturing(
    conn: &mut Option<KeepAliveConn>,
    addr: SocketAddr,
    connect_timeout: Duration,
    io_timeout: Duration,
    request: &HttpRequest<'_>,
    max_capture: usize,
) -> Result<(HttpResponse, Vec<u8>), HttpReadError> {
    if let Some(existing) = conn.as_mut() {
        match existing.send_request_capturing(request, io_timeout, max_capture) {
            Ok((resp, body)) => {
                if !resp.keep_alive {
                    *conn = None;
                }
                return Ok((resp, body));
            }
            Err(err) if request.idempotent && err.is_retryable_on_reused() => {
                *conn = None;
            }
            Err(err) => {
                *conn = None;
                return Err(err);
            }
        }
    }

    let mut fresh = KeepAliveConn::connect(addr, connect_timeout, io_timeout)?;
    let (resp, body) = fresh.send_request_capturing(request, io_timeout, max_capture)?;
    if resp.keep_alive {
        *conn = Some(fresh);
    }
    Ok((resp, body))
}

fn poll_guest_health(
    conn: &mut Option<KeepAliveConn>,
    addr: SocketAddr,
    host_header: &str,
    deadline: Instant,
) -> Result<u32, ActivateGuestFailure> {
    let mut poll_index: u32 = 0;
    let mut last_status = String::new();
    let health_request = HttpRequest {
        method: "GET",
        path: "/health",
        host_header,
        extra_headers: &[],
        body: None,
        keep_alive: true,
        idempotent: true,
    };

    loop {
        let timeout = remaining_io_timeout(deadline);
        if let Ok(resp) =
            send_on_keepalive_or_reconnect(conn, addr, timeout, timeout, &health_request)
        {
            last_status = format!("{:03}", resp.status_code);
            if resp.status_code == 204 {
                return Ok(poll_index);
            }
        } else {
            *conn = None;
            last_status.clear();
        }

        if Instant::now() >= deadline {
            return Err(ActivateGuestFailure::HttpStatus {
                stage: ActivateStage::Health,
                status: last_status,
            });
        }
        let backoff_ms = activation_backoff_ms(poll_index);
        poll_index = poll_index.saturating_add(1);
        let sleep_for = Duration::from_millis(backoff_ms)
            .min(deadline.saturating_duration_since(Instant::now()));
        if !sleep_for.is_zero() {
            thread::sleep(sleep_for);
        }
    }
}

fn initial_connect_timeout(poll_index: u32, deadline: Instant) -> Duration {
    let cap = if poll_index < 8 {
        Duration::from_millis(150)
    } else if poll_index < 16 {
        Duration::from_millis(500)
    } else {
        HTTP_IO_TIMEOUT
    };
    deadline
        .saturating_duration_since(Instant::now())
        .min(cap)
        .max(Duration::from_millis(1))
}

fn wait_for_initial_connect(
    addr: SocketAddr,
    deadline: Instant,
) -> Result<(KeepAliveConn, u32), ActivateGuestFailure> {
    let mut poll_index: u32 = 0;
    loop {
        let connect_timeout = initial_connect_timeout(poll_index, deadline);
        let io_timeout = remaining_io_timeout(deadline);
        if let Ok(conn) = KeepAliveConn::connect(addr, connect_timeout, io_timeout) {
            return Ok((conn, poll_index));
        }
        if Instant::now() >= deadline {
            return Err(ActivateGuestFailure::HttpStatus {
                stage: ActivateStage::Health,
                status: String::new(),
            });
        }
        let sleep_for = Duration::from_millis(activation_backoff_ms(poll_index))
            .min(deadline.saturating_duration_since(Instant::now()));
        poll_index = poll_index.saturating_add(1);
        if !sleep_for.is_zero() {
            thread::sleep(sleep_for);
        }
    }
}

enum ActivateFastResult {
    Activated(u32),
    Fallback { polls: u32, health_already_ok: bool },
}

fn verify_activate_response_body(body: &[u8], expected_nonce: &str) -> Result<(), &'static str> {
    if body.is_empty() || body.len() > MAX_ACTIVATE_RESPONSE_BODY_BYTES {
        return Err("guest /activate response body empty or oversized");
    }
    let parsed: serde_json::Value = serde_json::from_slice(body)
        .map_err(|_| "guest /activate response body is not valid JSON")?;
    if parsed.get("status").and_then(serde_json::Value::as_str) != Some("activated") {
        return Err("guest /activate response status is not activated");
    }
    if parsed
        .get("activationNonce")
        .and_then(serde_json::Value::as_str)
        != Some(expected_nonce)
    {
        return Err("guest /activate response nonce mismatch");
    }
    Ok(())
}

fn sanitize_error_snippet(body: &[u8]) -> Option<String> {
    if body.is_empty() {
        return None;
    }
    let slice = &body[..body.len().min(256)];
    let mut out = String::with_capacity(slice.len());
    for &b in slice {
        if (0x20..=0x7e).contains(&b) {
            out.push(b as char);
        } else if matches!(b, b'\n' | b'\r' | b'\t') {
            out.push(' ');
        }
    }
    let trimmed = out.trim();
    (!trimmed.is_empty()).then(|| trimmed.to_owned())
}

#[allow(clippy::too_many_lines)]
fn try_activate_fast_path(
    conn: &mut Option<KeepAliveConn>,
    addr: SocketAddr,
    host_header: &str,
    activate_body: &[u8],
    expected_nonce: &str,
    deadline: Instant,
    mut poll_index: u32,
) -> Result<ActivateFastResult, ActivateGuestFailure> {
    let activate_request = HttpRequest {
        method: "POST",
        path: "/activate",
        host_header,
        extra_headers: &[("Content-Type", "application/json")],
        body: Some(activate_body),
        keep_alive: true,
        idempotent: true,
    };
    let health_probe = HttpRequest {
        method: "GET",
        path: "/health",
        host_header,
        extra_headers: &[],
        body: None,
        keep_alive: true,
        idempotent: true,
    };
    loop {
        let timeout = remaining_io_timeout(deadline);
        match send_on_keepalive_or_reconnect_capturing(
            conn,
            addr,
            timeout,
            timeout,
            &activate_request,
            MAX_ACTIVATE_RESPONSE_BODY_BYTES,
        ) {
            Ok((resp, body)) if resp.status_code == 200 => {
                verify_activate_response_body(&body, expected_nonce).map_err(|message| {
                    ActivateGuestFailure::Transport {
                        stage: ActivateStage::Init,
                        message: message.to_owned(),
                    }
                })?;
                return Ok(ActivateFastResult::Activated(poll_index));
            }
            Ok((resp, body)) if matches!(resp.status_code, 429 | 503) => {
                if Instant::now() >= deadline {
                    if let Some(snippet) = sanitize_error_snippet(&body) {
                        eprintln!(
                            "[sandproof-warn] stage=activate_fast_path status={:03} body={snippet}",
                            resp.status_code
                        );
                    }
                    return Err(ActivateGuestFailure::HttpStatus {
                        stage: ActivateStage::Init,
                        status: format!("{:03}", resp.status_code),
                    });
                }
                let sleep_for = Duration::from_millis(activation_backoff_ms(poll_index))
                    .min(deadline.saturating_duration_since(Instant::now()));
                poll_index = poll_index.saturating_add(1);
                if !sleep_for.is_zero() {
                    thread::sleep(sleep_for);
                }
            }
            Ok((resp, _)) if matches!(resp.status_code, 404 | 401 | 405) => {
                // Legacy Go `envd` returns 404 on uninitialized unknown routes and
                // 401 after Gen-1 init (auth middleware intercepts unknown paths).
                // Legacy `POST /init` + `GET /files` still enforces full MMDS auth.
                if resp.status_code != 404 || !resp.keep_alive {
                    *conn = None;
                }
                return Ok(ActivateFastResult::Fallback {
                    polls: poll_index,
                    health_already_ok: false,
                });
            }
            Ok((resp, body)) => {
                if let Some(snippet) = sanitize_error_snippet(&body) {
                    eprintln!(
                        "[sandproof-warn] stage=activate_fast_path status={:03} body={snippet}",
                        resp.status_code
                    );
                }
                return Err(ActivateGuestFailure::HttpStatus {
                    stage: ActivateStage::Init,
                    status: format!("{:03}", resp.status_code),
                });
            }
            Err(err) if matches!(err, HttpReadError::Malformed(_)) => {
                return Err(ActivateGuestFailure::Transport {
                    stage: ActivateStage::Init,
                    message: err.describe(),
                });
            }
            Err(err) => {
                *conn = None;
                // Legacy Rust `sandproof-guest-service` closes TCP with 0 bytes on
                // unknown routes (`_ => Err(Failure::Route)`). Probe `/health` once:
                // if the guest answers 204, fall back immediately instead of waiting.
                if err.is_retryable_on_reused() {
                    let probe_timeout = remaining_io_timeout(deadline);
                    if let Ok(resp) = send_on_keepalive_or_reconnect(
                        conn,
                        addr,
                        probe_timeout,
                        probe_timeout,
                        &health_probe,
                    ) && resp.status_code == 204
                    {
                        return Ok(ActivateFastResult::Fallback {
                            polls: poll_index,
                            health_already_ok: true,
                        });
                    }
                    *conn = None;
                }
                if Instant::now() >= deadline {
                    return Err(ActivateGuestFailure::Transport {
                        stage: ActivateStage::Init,
                        message: err.describe(),
                    });
                }
                let sleep_for = Duration::from_millis(activation_backoff_ms(poll_index))
                    .min(deadline.saturating_duration_since(Instant::now()));
                poll_index = poll_index.saturating_add(1);
                if !sleep_for.is_zero() {
                    thread::sleep(sleep_for);
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "legacy fallback threads the already-open Keep-Alive connection, deadline and timing baseline"
)]
fn run_legacy_activation_fallback(
    conn: &mut Option<KeepAliveConn>,
    addr: SocketAddr,
    host_header: &str,
    token: &str,
    init_body: &[u8],
    deadline: Instant,
    total_started: Instant,
    base_polls: u32,
    health_already_ok: bool,
    on_after_init: impl FnOnce(),
) -> Result<ActivateGuestTimings, ActivateGuestFailure> {
    let health_polls = if health_already_ok {
        base_polls
    } else {
        base_polls.saturating_add(poll_guest_health(conn, addr, host_header, deadline)?)
    };
    let health_elapsed = total_started.elapsed();

    let init_started = Instant::now();
    let init_request = HttpRequest {
        method: "POST",
        path: "/init",
        host_header,
        extra_headers: &[("Content-Type", "application/json")],
        body: Some(init_body),
        keep_alive: true,
        idempotent: false,
    };
    let timeout = remaining_io_timeout(deadline);
    let init_resp = send_on_keepalive_or_reconnect(conn, addr, timeout, timeout, &init_request)
        .map_err(|err| ActivateGuestFailure::Transport {
            stage: ActivateStage::Init,
            message: err.describe(),
        })?;
    if init_resp.status_code != 204 {
        return Err(ActivateGuestFailure::HttpStatus {
            stage: ActivateStage::Init,
            status: format!("{:03}", init_resp.status_code),
        });
    }
    let init_elapsed = init_started.elapsed();

    on_after_init();

    let file_started = Instant::now();
    let file_headers = [("X-Access-Token", token)];
    let file_request = HttpRequest {
        method: "GET",
        path: "/files?path=%2Fetc%2Fpasswd",
        host_header,
        extra_headers: &file_headers,
        body: None,
        keep_alive: false,
        idempotent: true,
    };
    let timeout = remaining_io_timeout(deadline);
    let file_resp = send_on_keepalive_or_reconnect(conn, addr, timeout, timeout, &file_request)
        .map_err(|err| ActivateGuestFailure::Transport {
            stage: ActivateStage::FileAccess,
            message: err.describe(),
        })?;
    if file_resp.status_code != 200 {
        return Err(ActivateGuestFailure::HttpStatus {
            stage: ActivateStage::FileAccess,
            status: format!("{:03}", file_resp.status_code),
        });
    }
    let file_elapsed = file_started.elapsed();

    Ok(ActivateGuestTimings {
        health_polls,
        health_elapsed,
        init_elapsed,
        file_elapsed,
    })
}

fn run_guest_activation_exchange(
    addr: SocketAddr,
    host_header: &str,
    token: &str,
    total_started: Instant,
    build_init_body: impl FnOnce() -> Result<Vec<u8>, String>,
    on_after_init: impl FnOnce(),
) -> Result<ActivateGuestTimings, ActivateGuestFailure> {
    let deadline = total_started + HEALTH_DEADLINE;
    let (first_conn, initial_polls) = wait_for_initial_connect(addr, deadline)?;
    let connect_elapsed = total_started.elapsed();
    let mut conn = Some(first_conn);

    let init_started = Instant::now();
    let init_body = build_init_body().map_err(|message| ActivateGuestFailure::Transport {
        stage: ActivateStage::Init,
        message,
    })?;
    let nonce = generate_activation_nonce().map_err(|message| ActivateGuestFailure::Transport {
        stage: ActivateStage::Init,
        message,
    })?;
    let activate_body = build_activate_body(&init_body, &nonce).map_err(|message| {
        ActivateGuestFailure::Transport {
            stage: ActivateStage::Init,
            message,
        }
    })?;

    match try_activate_fast_path(
        &mut conn,
        addr,
        host_header,
        &activate_body,
        &nonce,
        deadline,
        initial_polls,
    )? {
        ActivateFastResult::Activated(polls) => {
            let init_elapsed = init_started.elapsed();
            on_after_init();
            Ok(ActivateGuestTimings {
                health_polls: polls,
                health_elapsed: connect_elapsed,
                init_elapsed,
                file_elapsed: Duration::ZERO,
            })
        }
        ActivateFastResult::Fallback {
            polls,
            health_already_ok,
        } => run_legacy_activation_fallback(
            &mut conn,
            addr,
            host_header,
            token,
            &init_body,
            deadline,
            total_started,
            polls,
            health_already_ok,
            on_after_init,
        ),
    }
}

fn run_single_http_request(
    addr: SocketAddr,
    host_header: &str,
    method: &str,
    path: &str,
    extra_headers: &[(&str, &str)],
    body: Option<&[u8]>,
) -> Result<u16, HttpReadError> {
    let mut conn = KeepAliveConn::connect(addr, HTTP_IO_TIMEOUT, HTTP_IO_TIMEOUT)?;
    let resp = conn.send_request(
        &HttpRequest {
            method,
            path,
            host_header,
            extra_headers,
            body,
            keep_alive: false,
            idempotent: method.eq_ignore_ascii_case("GET") || method.eq_ignore_ascii_case("HEAD"),
        },
        HTTP_IO_TIMEOUT,
    )?;
    Ok(resp.status_code)
}

impl LinuxWorker {
    pub(super) fn slot_namespace_lock(
        &self,
        slot_index: u64,
    ) -> NodeResult<Arc<SlotNamespaceLock>> {
        let mut map = self
            .slot_namespace_locks
            .lock()
            .map_err(|_| "slot namespace lock table poisoned")?;
        Ok(Arc::clone(
            map.entry(slot_index)
                .or_insert_with(|| Arc::new(SlotNamespaceLock::default())),
        ))
    }

    fn open_verified_netns(&self, name: &str) -> NodeResult<(NamespaceGuard, File)> {
        let number = name
            .strip_prefix(&format!("vm-{}-", self.config.namespace))
            .ok_or("namespace helper identity")?
            .parse::<u64>()?;
        let vm = core::VmId(number);
        if self.vm_name(vm) != name {
            return Err("namespace helper identity not canonical".into());
        }
        let slot_context = self.original_source_context(&sandproof_protocol::ResourceRef {
            kind: sandproof_protocol::ResourceKind::Vm,
            id: sandproof_protocol::ResourceId::try_from(name.to_owned())?,
        })?;
        if slot_context.binding.vm != vm {
            return Err("namespace helper VM binding mismatch".into());
        }
        let position = slot_context.position;
        let sandbox = slot_context.binding.sandbox;
        let permit = self.slot_namespace_lock(position.0)?.acquire()?;
        let expected_inode = self.runtime(sandbox, vm)?.observe_recorded_network(name)?;
        let context = self.runtime_host_slot(position, vm)?;
        let gate = context.helper_gate.try_acquire_shared(Some(&context))?;
        let guard = NamespaceGuard {
            gate,
            _permit: permit,
        };

        let netns_path = PathBuf::from("/run/netns").join(name);
        sandbox_runtime::check_trusted_path(&netns_path)?;
        let pre_meta = fs::symlink_metadata(&netns_path)?;
        if !pre_meta.is_file() || pre_meta.uid() != 0 {
            return Err("network namespace handle must be a root-owned regular file".into());
        }
        let netns_fd = File::from(open(
            &netns_path,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )?);
        let fd_meta = netns_fd.metadata()?;
        if !fd_meta.is_file()
            || fd_meta.uid() != 0
            || expected_inode == 0
            || fd_meta.ino() != expected_inode
            || (fd_meta.dev(), fd_meta.ino()) != (pre_meta.dev(), pre_meta.ino())
        {
            return Err("network namespace identity mismatch".into());
        }
        Ok((guard, netns_fd))
    }

    pub(super) fn activate_guest_keepalive(
        &self,
        name: &str,
        token: &str,
        total_started: Instant,
        build_init_body: impl FnOnce() -> Result<Vec<u8>, String> + Send + 'static,
        on_after_init: impl FnOnce() + Send + 'static,
    ) -> Result<ActivateGuestTimings, ActivateGuestFailure> {
        validate_header_value(token).map_err(|msg| ActivateGuestFailure::Transport {
            stage: ActivateStage::FileAccess,
            message: msg.to_owned(),
        })?;
        let (addr, host_header) =
            parse_http_socket_addr(ENVD_URL).map_err(|msg| ActivateGuestFailure::Transport {
                stage: ActivateStage::Health,
                message: msg.to_owned(),
            })?;
        let (guard, netns_fd) =
            self.open_verified_netns(name)
                .map_err(|err| ActivateGuestFailure::Transport {
                    stage: ActivateStage::Health,
                    message: err.to_string(),
                })?;
        let token_owned = token.to_owned();
        let handle = thread::spawn(move || {
            move_into_link_name_space(netns_fd.as_fd(), Some(LinkNameSpaceType::Network)).map_err(
                |err| ActivateGuestFailure::Transport {
                    stage: ActivateStage::Health,
                    message: format!("setns into guest network namespace failed: {err}"),
                },
            )?;
            drop(netns_fd);
            run_guest_activation_exchange(
                addr,
                &host_header,
                &token_owned,
                total_started,
                build_init_body,
                on_after_init,
            )
        });
        let joined = handle.join();
        drop(guard);
        joined.unwrap_or_else(|_| {
            Err(ActivateGuestFailure::Transport {
                stage: ActivateStage::Health,
                message: "guest activation thread panicked".into(),
            })
        })
    }

    pub(super) fn namespace_command(&self, name: &str) -> NodeResult<(NamespaceGuard, Process)> {
        let number = name
            .strip_prefix(&format!("vm-{}-", self.config.namespace))
            .ok_or("namespace helper identity")?
            .parse::<u64>()?;
        let vm = core::VmId(number);
        if self.vm_name(vm) != name {
            return Err("namespace helper identity not canonical".into());
        }
        let position = self.physical_slot_for_vm(vm)?;
        let permit = self.slot_namespace_lock(position.0)?.acquire()?;
        let context = self.runtime_host_slot(position, vm)?;
        let guard = context.helper_gate.try_acquire_shared(Some(&context))?;
        let mut command = Process::new("/usr/bin/ip");
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        Ok((
            NamespaceGuard {
                gate: guard,
                _permit: permit,
            },
            command,
        ))
    }

    pub(super) fn spawn_namespace_command(
        &self,
        name: &str,
        guard: &sandbox_runtime::RuntimeHelperGuard,
        command: &mut Process,
    ) -> NodeResult<sandbox_runtime::OwnedChild> {
        let vm = core::VmId(
            name.strip_prefix(&format!("vm-{}-", self.config.namespace))
                .ok_or("namespace helper identity")?
                .parse::<u64>()?,
        );
        let context = self.runtime_host_slot(self.physical_slot_for_vm(vm)?, vm)?;
        let args = command
            .get_args()
            .map(|arg| arg.to_str().ok_or("non-UTF8 namespace helper argument"))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(guard.spawn_tracked(&context, "/usr/bin/ip", &args)?)
    }

    #[expect(
        dead_code,
        reason = "retained for direct guest status checks and tests"
    )]
    pub(super) fn guest_status(
        &self,
        name: &str,
        method: &str,
        path: &str,
        input: Option<&[u8]>,
    ) -> NodeResult<String> {
        validate_header_value(method)?;
        validate_header_value(path)?;
        let (addr, host_header) = parse_http_socket_addr(ENVD_URL)?;
        let (guard, netns_fd) = self.open_verified_netns(name)?;
        let method_owned = method.to_owned();
        let path_owned = path.to_owned();
        let body_owned = input.map(<[u8]>::to_vec);
        let handle = thread::spawn(move || -> Result<u16, HttpReadError> {
            move_into_link_name_space(netns_fd.as_fd(), Some(LinkNameSpaceType::Network))
                .map_err(|err| HttpReadError::Io(io::Error::from(err)))?;
            drop(netns_fd);
            let headers: &[(&str, &str)] = if body_owned.is_some() {
                &[("Content-Type", "application/json")]
            } else {
                &[]
            };
            run_single_http_request(
                addr,
                &host_header,
                &method_owned,
                &path_owned,
                headers,
                body_owned.as_deref(),
            )
        });
        let joined = handle.join();
        drop(guard);
        match joined.map_err(|_| "guest status thread panicked")? {
            Ok(code) => Ok(format!("{code:03}")),
            Err(_) => Ok(String::new()),
        }
    }

    pub(super) fn guest_file_status(&self, name: &str, token: &str) -> NodeResult<String> {
        self.guest_file_status_at(name, ENVD_URL, token)
    }

    pub(super) fn guest_file_status_on(
        &self,
        name: &str,
        port: u16,
        token: &str,
    ) -> NodeResult<String> {
        let (host, _) = ENVD_URL
            .rsplit_once(':')
            .ok_or("invalid trusted guest address")?;
        self.guest_file_status_at(name, &format!("{host}:{port}"), token)
    }

    fn guest_file_status_at(&self, name: &str, url: &str, token: &str) -> NodeResult<String> {
        validate_header_value(token)?;
        let (addr, host_header) = parse_http_socket_addr(url)?;
        let (guard, netns_fd) = self.open_verified_netns(name)?;
        let token_owned = token.to_owned();
        let handle = thread::spawn(move || -> Result<u16, HttpReadError> {
            move_into_link_name_space(netns_fd.as_fd(), Some(LinkNameSpaceType::Network))
                .map_err(|err| HttpReadError::Io(io::Error::from(err)))?;
            drop(netns_fd);
            run_single_http_request(
                addr,
                &host_header,
                "GET",
                "/files?path=%2Fetc%2Fpasswd",
                &[("X-Access-Token", &token_owned)],
                None,
            )
        });
        let joined = handle.join();
        drop(guard);
        let code = joined
            .map_err(|_| "guest file status thread panicked")?
            .map_err(|_| "envd file observation failed")?;
        Ok(format!("{code:03}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    use std::net::TcpListener;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;
    use std::time::Duration;

    fn read_http_request_head(
        reader: &mut BufReader<TcpStream>,
    ) -> (String, Vec<(String, String)>, Option<Vec<u8>>) {
        let mut request_line = String::new();
        read_crlf_line(reader, &mut request_line, MAX_HEADER_LINE_BYTES).unwrap();
        let mut headers = Vec::new();
        let mut content_length = None;
        loop {
            let mut line = String::new();
            read_crlf_line(reader, &mut line, MAX_HEADER_LINE_BYTES).unwrap();
            if line.is_empty() {
                break;
            }
            let (name, value) = line.split_once(':').unwrap();
            let value = value.trim().to_owned();
            if name.eq_ignore_ascii_case("content-length") {
                content_length = Some(value.parse::<usize>().unwrap());
            }
            headers.push((name.to_owned(), value));
        }
        let body = content_length.map(|len| {
            let mut buf = vec![0_u8; len];
            reader.read_exact(&mut buf).unwrap();
            buf
        });
        (request_line, headers, body)
    }

    #[test]
    fn slot_namespace_lock_serializes_same_slot_and_allows_parallel_distinct_slots() {
        let slot0 = Arc::new(SlotNamespaceLock::default());
        let slot1 = Arc::new(SlotNamespaceLock::default());
        let active0 = Arc::new(AtomicUsize::new(0));
        let max_active0 = Arc::new(AtomicUsize::new(0));

        let mut handles = Vec::new();
        for _ in 0..4 {
            let lock = Arc::clone(&slot0);
            let active = Arc::clone(&active0);
            let max_active = Arc::clone(&max_active0);
            handles.push(thread::spawn(move || {
                let _permit = lock.acquire().unwrap();
                let now = active.fetch_add(1, Ordering::SeqCst) + 1;
                max_active.fetch_max(now, Ordering::SeqCst);
                thread::sleep(Duration::from_millis(15));
                active.fetch_sub(1, Ordering::SeqCst);
            }));
        }
        // Distinct slot acquires concurrently without blocking on slot0.
        let p1 = slot1.acquire().unwrap();
        drop(p1);
        for handle in handles {
            handle.join().unwrap();
        }
        assert_eq!(max_active0.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn http_response_parses_204_keepalive_and_close_semantics() {
        let raw = concat!(
            "HTTP/1.1 204 No Content\r\n\r\n",
            "HTTP/1.1 204 No Content\r\nConnection: close\r\n\r\n",
            "HTTP/1.0 204 No Content\r\n\r\n",
            "HTTP/1.0 204 No Content\r\nConnection: keep-alive\r\n\r\n",
        );
        let mut cursor = BufReader::new(Cursor::new(raw.as_bytes()));
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 204,
                keep_alive: true,
            }
        );
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 204,
                keep_alive: false,
            }
        );
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 204,
                keep_alive: false,
            }
        );
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 204,
                keep_alive: true,
            }
        );
    }

    #[test]
    fn http_response_parses_content_length_and_chunked_without_desync() {
        let raw = concat!(
            "HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\nhello world",
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\nX-Trailer: ok\r\n\r\n",
            "HTTP/1.1 204 No Content\r\n\r\n",
        );
        let mut cursor = BufReader::new(Cursor::new(raw.as_bytes()));
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 200,
                keep_alive: true,
            }
        );
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 200,
                keep_alive: true,
            }
        );
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 204,
                keep_alive: true,
            }
        );
    }

    #[test]
    fn http_response_rejects_malformed_and_conflicting_headers() {
        for bad in [
            b"HTTP/2.0 200 OK\r\n\r\n".as_slice(),
            b"HTTP/1.1 999 Weird\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\nContent-Length: 5\r\n\r\nhello",
            b"HTTP/1.1 200 OK\r\nBrokenHeader\r\n\r\n",
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n",
        ] {
            let mut cursor = BufReader::new(Cursor::new(bad));
            assert!(read_http_response(&mut cursor, false).is_err());
        }
    }

    #[test]
    fn token_crlf_and_control_char_validation_rejects_header_injection() {
        for bad in [
            "",
            "tok\r\nX-Injected: evil",
            "tok\nbar",
            "tok\rbar",
            "tok\0bar",
            "tok\x7fbar",
            "tok\x01bar",
        ] {
            assert!(validate_header_value(bad).is_err());
        }
        assert!(validate_header_value("valid_token-0123456789abcdef").is_ok());
    }

    #[test]
    fn localhost_keepalive_activation_uses_single_tcp_connection() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let accept_count = Arc::new(AtomicUsize::new(0));
        let accept_count_srv = Arc::clone(&accept_count);

        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            accept_count_srv.fetch_add(1, Ordering::SeqCst);
            let writer_stream = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);
            let mut writer = writer_stream;

            // 0. Probe POST /activate -> 404 to trigger seamless legacy fallback.
            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /activate HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n")
                .unwrap();
            writer.flush().unwrap();

            // 1. First /health poll returns 503 with Content-Length body.
            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "GET /health HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 503 Service Unavailable\r\nContent-Length: 4\r\n\r\nwait")
                .unwrap();
            writer.flush().unwrap();

            // 2. Second /health poll returns 204.
            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "GET /health HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer.flush().unwrap();

            // 3. POST /init on the same Keep-Alive socket.
            let (line, headers, body) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /init HTTP/1.1");
            assert!(headers.iter().any(|(k, v)| {
                k.eq_ignore_ascii_case("content-type") && v == "application/json"
            }));
            assert_eq!(
                body.as_deref(),
                Some(br#"{"accessToken":"secret-token-123"}"#.as_slice())
            );
            writer
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer.flush().unwrap();

            // 4. GET /files on the same Keep-Alive socket.
            let (line, headers, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "GET /files?path=%2Fetc%2Fpasswd HTTP/1.1");
            assert!(headers.iter().any(|(k, v)| {
                k.eq_ignore_ascii_case("x-access-token") && v == "secret-token-123"
            }));
            writer
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 13\r\nConnection: close\r\n\r\nroot:x:0:0::\n")
                .unwrap();
            writer.flush().unwrap();
        });

        let hook_ran = Arc::new(AtomicUsize::new(0));
        let hook_ran_clone = Arc::clone(&hook_ran);
        let timings = run_guest_activation_exchange(
            addr,
            &host_header,
            "secret-token-123",
            Instant::now(),
            || Ok(br#"{"accessToken":"secret-token-123"}"#.to_vec()),
            move || {
                hook_ran_clone.fetch_add(1, Ordering::SeqCst);
            },
        )
        .unwrap();

        server.join().unwrap();
        assert_eq!(accept_count.load(Ordering::SeqCst), 1);
        assert_eq!(timings.health_polls, 1);
        assert_eq!(hook_ran.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn localhost_keepalive_activation_reconnects_when_server_closes_after_init() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let accept_count = Arc::new(AtomicUsize::new(0));
        let accept_count_srv = Arc::clone(&accept_count);

        let server = thread::spawn(move || {
            // Connection 1: /health -> 204, then /init -> 204 and abrupt close without Connection: close header.
            let (stream1, _) = listener.accept().unwrap();
            accept_count_srv.fetch_add(1, Ordering::SeqCst);
            let mut writer1 = stream1.try_clone().unwrap();
            let mut reader1 = BufReader::new(stream1);

            // 0. Probe POST /activate -> 404 to trigger seamless legacy fallback.
            let (line, _, _) = read_http_request_head(&mut reader1);
            assert_eq!(line, "POST /activate HTTP/1.1");
            writer1
                .write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n")
                .unwrap();
            writer1.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader1);
            assert_eq!(line, "GET /health HTTP/1.1");
            writer1
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer1.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader1);
            assert_eq!(line, "POST /init HTTP/1.1");
            writer1
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer1.flush().unwrap();
            drop(writer1);
            drop(reader1);

            // Connection 2: client seamlessly reconnects for GET /files.
            let (stream2, _) = listener.accept().unwrap();
            accept_count_srv.fetch_add(1, Ordering::SeqCst);
            let mut writer2 = stream2.try_clone().unwrap();
            let mut reader2 = BufReader::new(stream2);

            let (line, headers, _) = read_http_request_head(&mut reader2);
            assert_eq!(line, "GET /files?path=%2Fetc%2Fpasswd HTTP/1.1");
            assert!(headers.iter().any(|(k, v)| {
                k.eq_ignore_ascii_case("x-access-token") && v == "secret-token-123"
            }));
            writer2
                .write_all(
                    b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nroot\r\n0\r\n\r\n",
                )
                .unwrap();
            writer2.flush().unwrap();
        });

        let timings = run_guest_activation_exchange(
            addr,
            &host_header,
            "secret-token-123",
            Instant::now(),
            || Ok(b"{}".to_vec()),
            || {},
        )
        .unwrap();

        server.join().unwrap();
        assert_eq!(accept_count.load(Ordering::SeqCst), 2);
        assert_eq!(timings.health_polls, 0);
    }

    #[test]
    fn localhost_single_file_status_returns_http_code_and_reports_errors() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();

        let server = thread::spawn(move || {
            for status in ["200 OK", "401 Unauthorized"] {
                let (stream, _) = listener.accept().unwrap();
                let mut writer = stream.try_clone().unwrap();
                let mut reader = BufReader::new(stream);
                let (line, headers, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "GET /files?path=%2Fetc%2Fpasswd HTTP/1.1");
                assert!(
                    headers.iter().any(|(k, v)| {
                        k.eq_ignore_ascii_case("x-access-token") && v == "tok-123"
                    })
                );
                let resp =
                    format!("HTTP/1.1 {status}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                writer.write_all(resp.as_bytes()).unwrap();
                writer.flush().unwrap();
            }
        });

        assert_eq!(
            run_single_http_request(
                addr,
                &host_header,
                "GET",
                "/files?path=%2Fetc%2Fpasswd",
                &[("X-Access-Token", "tok-123")],
                None,
            )
            .unwrap(),
            200
        );
        assert_eq!(
            run_single_http_request(
                addr,
                &host_header,
                "GET",
                "/files?path=%2Fetc%2Fpasswd",
                &[("X-Access-Token", "tok-123")],
                None,
            )
            .unwrap(),
            401
        );
        server.join().unwrap();
    }

    #[test]
    fn localhost_keepalive_activation_reports_401_on_file_access_and_reconnects_after_health_close()
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let accept_count = Arc::new(AtomicUsize::new(0));
        let accept_count_srv = Arc::clone(&accept_count);

        let server = thread::spawn(move || {
            // Connection 1: /health returns 204 with Connection: close.
            let (stream1, _) = listener.accept().unwrap();
            accept_count_srv.fetch_add(1, Ordering::SeqCst);
            let mut writer1 = stream1.try_clone().unwrap();
            let mut reader1 = BufReader::new(stream1);
            // 0. Probe POST /activate -> 404 to trigger seamless legacy fallback.
            let (line, _, _) = read_http_request_head(&mut reader1);
            assert_eq!(line, "POST /activate HTTP/1.1");
            writer1
                .write_all(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n")
                .unwrap();
            writer1.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader1);
            assert_eq!(line, "GET /health HTTP/1.1");
            writer1
                .write_all(b"HTTP/1.1 204 No Content\r\nConnection: close\r\n\r\n")
                .unwrap();
            writer1.flush().unwrap();
            drop(writer1);
            drop(reader1);

            // Connection 2: /init -> 204, /files -> 401.
            let (stream2, _) = listener.accept().unwrap();
            accept_count_srv.fetch_add(1, Ordering::SeqCst);
            let mut writer2 = stream2.try_clone().unwrap();
            let mut reader2 = BufReader::new(stream2);
            let (line, _, _) = read_http_request_head(&mut reader2);
            assert_eq!(line, "POST /init HTTP/1.1");
            writer2
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer2.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader2);
            assert_eq!(line, "GET /files?path=%2Fetc%2Fpasswd HTTP/1.1");
            writer2
                .write_all(
                    b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                )
                .unwrap();
            writer2.flush().unwrap();
        });

        let err = run_guest_activation_exchange(
            addr,
            &host_header,
            "secret-token-123",
            Instant::now(),
            || Ok(b"{}".to_vec()),
            || {},
        )
        .unwrap_err();

        server.join().unwrap();
        assert_eq!(accept_count.load(Ordering::SeqCst), 2);
        assert!(matches!(
            err,
            ActivateGuestFailure::HttpStatus {
                stage: ActivateStage::FileAccess,
                ref status,
            } if status == "401"
        ));
    }

    #[test]
    fn localhost_activate_200_completes_in_single_rtt_with_nonce() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let accept_count = Arc::new(AtomicUsize::new(0));
        let accept_count_srv = Arc::clone(&accept_count);

        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            accept_count_srv.fetch_add(1, Ordering::SeqCst);
            let mut writer = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);
            let (line, headers, body) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /activate HTTP/1.1");
            assert!(headers.iter().any(|(k, v)| {
                k.eq_ignore_ascii_case("content-type") && v == "application/json"
            }));
            let payload: serde_json::Value =
                serde_json::from_slice(body.as_deref().unwrap()).unwrap();
            assert_eq!(payload["accessToken"], "secret-token-123");
            let nonce = payload["activationNonce"].as_str().unwrap();
            assert_eq!(nonce.len(), 32);
            assert!(
                nonce
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            );
            let resp_body = format!(r#"{{"status":"activated","activationNonce":"{nonce}"}}"#);
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{resp_body}",
                resp_body.len()
            );
            writer.write_all(resp.as_bytes()).unwrap();
            writer.flush().unwrap();
        });

        let hook_ran = Arc::new(AtomicUsize::new(0));
        let hook_ran_clone = Arc::clone(&hook_ran);
        let timings = run_guest_activation_exchange(
            addr,
            &host_header,
            "secret-token-123",
            Instant::now(),
            || Ok(br#"{"accessToken":"secret-token-123"}"#.to_vec()),
            move || {
                hook_ran_clone.fetch_add(1, Ordering::SeqCst);
            },
        )
        .unwrap();

        server.join().unwrap();
        assert_eq!(accept_count.load(Ordering::SeqCst), 1);
        assert_eq!(hook_ran.load(Ordering::SeqCst), 1);
        assert_eq!(timings.file_elapsed, Duration::ZERO);
    }

    #[test]
    fn http_response_rejects_more_than_four_informational_responses() {
        let mut ok_raw = String::new();
        for _ in 0..4 {
            ok_raw.push_str("HTTP/1.1 100 Continue\r\n\r\n");
        }
        ok_raw.push_str("HTTP/1.1 204 No Content\r\n\r\n");
        let mut cursor = BufReader::new(Cursor::new(ok_raw.as_bytes()));
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap().status_code,
            204
        );

        let mut too_many = String::new();
        for _ in 0..5 {
            too_many.push_str("HTTP/1.1 100 Continue\r\n\r\n");
        }
        too_many.push_str("HTTP/1.1 204 No Content\r\n\r\n");
        let mut cursor = BufReader::new(Cursor::new(too_many.as_bytes()));
        let err = read_http_response(&mut cursor, false).unwrap_err();
        assert!(matches!(
            err,
            HttpReadError::Malformed("too many informational HTTP responses")
        ));
    }

    #[test]
    fn non_idempotent_post_is_never_replayed_on_reused_socket_drop() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let accept_count = Arc::new(AtomicUsize::new(0));
        let post_count = Arc::new(AtomicUsize::new(0));
        let accept_srv = Arc::clone(&accept_count);
        let post_srv = Arc::clone(&post_count);

        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            accept_srv.fetch_add(1, Ordering::SeqCst);
            let mut writer = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);

            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "GET /health HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /init HTTP/1.1");
            post_srv.fetch_add(1, Ordering::SeqCst);
            drop(writer);
            drop(reader);
        });

        let mut conn: Option<KeepAliveConn> = None;
        let get_req = HttpRequest {
            method: "GET",
            path: "/health",
            host_header: &host_header,
            extra_headers: &[],
            body: None,
            keep_alive: true,
            idempotent: true,
        };
        assert_eq!(
            send_on_keepalive_or_reconnect(
                &mut conn,
                addr,
                HTTP_IO_TIMEOUT,
                HTTP_IO_TIMEOUT,
                &get_req
            )
            .unwrap()
            .status_code,
            204
        );
        assert!(conn.is_some());

        let post_req = HttpRequest {
            method: "POST",
            path: "/init",
            host_header: &host_header,
            extra_headers: &[("Content-Type", "application/json")],
            body: Some(b"{}"),
            keep_alive: true,
            idempotent: false,
        };
        let err = send_on_keepalive_or_reconnect(
            &mut conn,
            addr,
            HTTP_IO_TIMEOUT,
            HTTP_IO_TIMEOUT,
            &post_req,
        )
        .unwrap_err();
        assert!(err.is_retryable_on_reused());
        assert!(conn.is_none());

        server.join().unwrap();
        assert_eq!(accept_count.load(Ordering::SeqCst), 1);
        assert_eq!(post_count.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn http_response_enforces_rfc9112_framing_and_101_closes_keepalive() {
        for (raw, expected) in [
            (
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n0\r\n\r\n".as_slice(),
                "conflicting Transfer-Encoding and Content-Length",
            ),
            (
                b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
                "conflicting Transfer-Encoding and Content-Length",
            ),
            (
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\n",
                "unsupported Transfer-Encoding",
            ),
            (
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, chunked\r\n\r\n0\r\n\r\n",
                "unsupported Transfer-Encoding",
            ),
            (
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: \r\n\r\n",
                "unsupported Transfer-Encoding",
            ),
        ] {
            let mut cursor = BufReader::new(Cursor::new(raw));
            let err = read_http_response(&mut cursor, false).unwrap_err();
            assert!(matches!(err, HttpReadError::Malformed(msg) if msg == expected));
        }

        let mut cursor = BufReader::new(Cursor::new(
            b"HTTP/1.1 101 Switching Protocols\r\nConnection: Upgrade\r\n\r\n".as_slice(),
        ));
        assert_eq!(
            read_http_response(&mut cursor, false).unwrap(),
            HttpResponse {
                status_code: 101,
                keep_alive: false,
            }
        );
    }

    #[test]
    fn io_timeout_is_capped_by_remaining_deadline() {
        let short_deadline = Instant::now() + Duration::from_millis(60);
        let capped = remaining_io_timeout(short_deadline);
        assert!(capped <= Duration::from_millis(60));
        assert!(capped >= Duration::from_millis(1));

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let server = thread::spawn(move || {
            let (_stream, _) = listener.accept().unwrap();
            thread::sleep(Duration::from_millis(400));
        });

        let started = Instant::now();
        let mut conn: Option<KeepAliveConn> = None;
        let timeout = remaining_io_timeout(Instant::now() + Duration::from_millis(80));
        let req = HttpRequest {
            method: "GET",
            path: "/health",
            host_header: &host_header,
            extra_headers: &[],
            body: None,
            keep_alive: true,
            idempotent: true,
        };
        let err =
            send_on_keepalive_or_reconnect(&mut conn, addr, timeout, timeout, &req).unwrap_err();
        let elapsed = started.elapsed();
        assert!(elapsed < Duration::from_secs(1), "elapsed={elapsed:?}");
        assert!(matches!(err, HttpReadError::Io(_)));
        server.join().unwrap();
    }

    #[test]
    fn activate_401_from_initialized_legacy_guest_falls_back_to_init_and_files() {
        for reject_init in [false, true] {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let host_header = addr.to_string();
            let server = thread::spawn(move || {
                let (stream, _) = listener.accept().unwrap();
                let mut writer = stream.try_clone().unwrap();
                let mut reader = BufReader::new(stream);
                let (line, _, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "POST /activate HTTP/1.1");
                writer
                    .write_all(b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 0\r\n\r\n")
                    .unwrap();
                writer.flush().unwrap();
                drop(writer);
                drop(reader);

                let (stream, _) = listener.accept().unwrap();
                let mut writer = stream.try_clone().unwrap();
                let mut reader = BufReader::new(stream);
                let (line, _, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "GET /health HTTP/1.1");
                writer
                    .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                    .unwrap();
                writer.flush().unwrap();

                let (line, _, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "POST /init HTTP/1.1");
                if reject_init {
                    writer
                        .write_all(b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 0\r\n\r\n")
                        .unwrap();
                    writer.flush().unwrap();
                    return;
                }
                writer
                    .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                    .unwrap();
                writer.flush().unwrap();

                let (line, _, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "GET /files?path=%2Fetc%2Fpasswd HTTP/1.1");
                writer
                    .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
                    .unwrap();
                writer.flush().unwrap();
            });

            let hook_calls = Arc::new(AtomicUsize::new(0));
            let hook_ref = Arc::clone(&hook_calls);
            let res = run_guest_activation_exchange(
                addr,
                &host_header,
                "tok",
                Instant::now(),
                || Ok(br#"{"accessToken":"tok"}"#.to_vec()),
                move || {
                    hook_ref.fetch_add(1, Ordering::SeqCst);
                },
            );
            server.join().unwrap();
            if reject_init {
                assert!(matches!(
                    res,
                    Err(ActivateGuestFailure::HttpStatus {
                        stage: ActivateStage::Init,
                        ref status
                    }) if status == "401"
                ));
                assert_eq!(hook_calls.load(Ordering::SeqCst), 0);
            } else {
                res.unwrap();
                assert_eq!(hook_calls.load(Ordering::SeqCst), 1);
            }
        }
    }

    #[test]
    fn activate_tcp_close_from_legacy_rust_guest_probes_health_and_falls_back() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let server = thread::spawn(move || {
            // `send_on_keepalive_or_reconnect` retries idempotent POST /activate once
            // on a fresh connection when closed without response.
            for _ in 0..2 {
                let (stream, _) = listener.accept().unwrap();
                let mut reader = BufReader::new(stream);
                let (line, _, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "POST /activate HTTP/1.1");
                drop(reader);
            }
            // Health probe succeeds and is reused directly for POST /init + GET /files.
            let (stream, _) = listener.accept().unwrap();
            let mut writer = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);
            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "GET /health HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /init HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 204 No Content\r\n\r\n")
                .unwrap();
            writer.flush().unwrap();

            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "GET /files?path=%2Fetc%2Fpasswd HTTP/1.1");
            writer
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
                .unwrap();
            writer.flush().unwrap();
        });

        let hook_calls = Arc::new(AtomicUsize::new(0));
        let hook_ref = Arc::clone(&hook_calls);
        let started = Instant::now();
        run_guest_activation_exchange(
            addr,
            &host_header,
            "tok",
            started,
            || Ok(br#"{"accessToken":"tok"}"#.to_vec()),
            move || {
                hook_ref.fetch_add(1, Ordering::SeqCst);
            },
        )
        .unwrap();
        assert!(started.elapsed() < Duration::from_secs(2));
        assert_eq!(hook_calls.load(Ordering::SeqCst), 1);
        server.join().unwrap();
    }

    #[test]
    fn activate_response_body_validation_is_fail_closed() {
        assert!(
            verify_activate_response_body(
                br#"{"status":"activated","activationNonce":"n-123"}"#,
                "n-123"
            )
            .is_ok()
        );
        for bad in [
            &b""[..],
            br"not-json",
            br#"{"status":"pending","activationNonce":"n-123"}"#,
            br#"{"status":"activated","activationNonce":"wrong"}"#,
            br#"{"status":"activated"}"#,
            br#"{"activationNonce":"n-123"}"#,
        ] {
            assert!(verify_activate_response_body(bad, "n-123").is_err());
        }
    }

    #[test]
    fn activate_retries_429_and_503_before_verifying_200_body() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut writer = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);
            for status in ["429 Too Many Requests", "503 Service Unavailable"] {
                let (line, _, _) = read_http_request_head(&mut reader);
                assert_eq!(line, "POST /activate HTTP/1.1");
                let resp = format!("HTTP/1.1 {status}\r\nContent-Length: 0\r\n\r\n");
                writer.write_all(resp.as_bytes()).unwrap();
                writer.flush().unwrap();
            }
            let (line, _, body) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /activate HTTP/1.1");
            let payload: serde_json::Value =
                serde_json::from_slice(body.as_deref().unwrap()).unwrap();
            let nonce = payload["activationNonce"].as_str().unwrap();
            let ok_body = format!(r#"{{"status":"activated","activationNonce":"{nonce}"}}"#);
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{ok_body}",
                ok_body.len()
            );
            writer.write_all(resp.as_bytes()).unwrap();
            writer.flush().unwrap();
        });

        let hook_calls = Arc::new(AtomicUsize::new(0));
        let hook_ref = Arc::clone(&hook_calls);
        run_guest_activation_exchange(
            addr,
            &host_header,
            "tok",
            Instant::now(),
            || Ok(br#"{"accessToken":"tok"}"#.to_vec()),
            move || {
                hook_ref.fetch_add(1, Ordering::SeqCst);
            },
        )
        .unwrap();
        assert_eq!(hook_calls.load(Ordering::SeqCst), 1);
        server.join().unwrap();
    }

    #[test]
    fn activate_rejects_mismatched_nonce_on_200_ok() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let host_header = addr.to_string();
        let server = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut writer = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);
            let (line, _, _) = read_http_request_head(&mut reader);
            assert_eq!(line, "POST /activate HTTP/1.1");
            let bad_body = r#"{"status":"activated","activationNonce":"deadbeef"}"#;
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{bad_body}",
                bad_body.len()
            );
            writer.write_all(resp.as_bytes()).unwrap();
            writer.flush().unwrap();
        });

        let err = run_guest_activation_exchange(
            addr,
            &host_header,
            "tok",
            Instant::now(),
            || Ok(br#"{"accessToken":"tok"}"#.to_vec()),
            || {},
        )
        .unwrap_err();
        assert!(matches!(
            err,
            ActivateGuestFailure::Transport {
                stage: ActivateStage::Init,
                ..
            }
        ));
        server.join().unwrap();
    }

    #[test]
    fn initial_connect_timeout_ramps_progressively_and_respects_deadline() {
        let far = Instant::now() + Duration::from_secs(30);
        assert!(initial_connect_timeout(0, far) <= Duration::from_millis(150));
        assert!(initial_connect_timeout(7, far) <= Duration::from_millis(150));
        let mid = initial_connect_timeout(8, far);
        assert!(mid > Duration::from_millis(150) && mid <= Duration::from_millis(500));
        let mid_end = initial_connect_timeout(15, far);
        assert!(mid_end > Duration::from_millis(150) && mid_end <= Duration::from_millis(500));
        let late = initial_connect_timeout(16, far);
        assert!(late > Duration::from_millis(500) && late <= HTTP_IO_TIMEOUT);

        let near = Instant::now() + Duration::from_millis(20);
        assert!(initial_connect_timeout(0, near) <= Duration::from_millis(20));
        assert!(initial_connect_timeout(20, near) <= Duration::from_millis(20));
    }

    #[test]
    fn build_activate_body_preserves_fork_env_vars_without_clobbering_parent_defaults() {
        let mut overrides = std::collections::BTreeMap::new();
        overrides.insert("CHILD_ENV".into(), "override-value".into());
        let init_json = crate::startup::fork_init_payload_with_reseed(
            "tok-fork",
            &overrides,
            Some(999),
            Some("abcd"),
        );
        let init_bytes = serde_json::to_vec(&init_json).unwrap();
        let activate_bytes = build_activate_body(&init_bytes, "nonce-123").unwrap();
        let parsed: serde_json::Value = serde_json::from_slice(&activate_bytes).unwrap();
        let obj = parsed.as_object().unwrap();
        assert_eq!(obj["accessToken"], "tok-fork");
        assert_eq!(obj["activationNonce"], "nonce-123");
        assert_eq!(obj["envVars"]["CHILD_ENV"], "override-value");
        assert!(!obj.contains_key("defaultUser"));
        assert!(!obj.contains_key("defaultWorkdir"));

        let empty_json = crate::startup::fork_init_payload_with_reseed(
            "tok-fork-empty",
            &std::collections::BTreeMap::new(),
            Some(1000),
            Some("ef01"),
        );
        let empty_bytes =
            build_activate_body(&serde_json::to_vec(&empty_json).unwrap(), "n2").unwrap();
        let empty_parsed: serde_json::Value = serde_json::from_slice(&empty_bytes).unwrap();
        let empty_obj = empty_parsed.as_object().unwrap();
        assert_eq!(empty_obj["accessToken"], "tok-fork-empty");
        assert_eq!(empty_obj["activationNonce"], "n2");
        assert!(!empty_obj.contains_key("envVars"));
        assert!(!empty_obj.contains_key("defaultUser"));
        assert!(!empty_obj.contains_key("defaultWorkdir"));
    }

    #[test]
    fn sanitize_error_snippet_bounds_length_and_strips_control_bytes() {
        assert_eq!(sanitize_error_snippet(b""), None);
        assert_eq!(sanitize_error_snippet(b"\n\r\t  "), None);
        assert_eq!(
            sanitize_error_snippet(b"{\"error\":\"mmds\x07\nunavailable\"}"),
            Some("{\"error\":\"mmds unavailable\"}".to_owned())
        );
        let long = vec![b'a'; 512];
        assert_eq!(sanitize_error_snippet(&long).unwrap().len(), 256);
    }
}
