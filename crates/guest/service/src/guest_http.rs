//! One explicit guest HTTP assembly. Existing command/file admission, error
//! observations and responsibility remain in their original handlers. This does
//! not provision PID state, bind an address or install/enable a daemon.
use crate::{
    AccountSource, MetadataSource, ServiceError, Session, command_http, file_http, file_rpc_http,
    initialization_routes, listener,
    promote_apply::{
        ApplyDiffRequest, PromoteApplyError, apply_verified_manifest_to_contained_root,
        json_error_response, json_ok_response,
    },
};
use axum::{
    Json, Router,
    body::{Body, to_bytes},
    http::{Method, Request, StatusCode},
    response::{IntoResponse, Response},
};
use sandproof_guest_runtime::{branch_ns::ContainedRoot, file_download::date::LocalZone};
use sandproof_protocol::lifecycle::PROMOTE_BODY_BYTES;
use std::{error::Error as _, fmt, future::Future, io, sync::Arc};
use tokio::net::TcpListener;
use tower::ServiceExt;

/// All settings, pools, account sources and VM/PID resources are constructed by
/// the trusted caller. Reusing this assembly preserves the command ID sequence.
pub struct Components<M, S, Z> {
    pub commands: command_http::CommandHttp<M, S>,
    pub files: file_http::FileHttp<M, S, Z>,
    pub filesystem: file_rpc_http::FileRpcHttp<M, S>,
}
pub struct GuestHttp<M, S, Z> {
    inner: Arc<Inner<M, S, Z>>,
}
struct Inner<M, S, Z> {
    session: Session<M>,
    initialization: Router,
    components: Components<M, S, Z>,
}
impl<M, S, Z> Clone for GuestHttp<M, S, Z> {
    fn clone(&self) -> Self {
        Self {
            inner: self.inner.clone(),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SessionMismatch;

/// Original typed failures remain owned until the listener finishes rejecting
/// the connection. No arbitrary contents or request paths enter Debug/logs.
pub enum Failure {
    Route,
    Command(Box<command_http::Failure>),
    Files(Box<file_http::Failure>),
    Filesystem(Box<file_rpc_http::Failure>),
}
impl fmt::Debug for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GuestHttpFailure").finish_non_exhaustive()
    }
}

impl<M: MetadataSource, S: AccountSource, Z: LocalZone + Send + Sync + 'static> GuestHttp<M, S, Z> {
    /// # Errors
    /// Rejects handlers using a different authorization state, even when their
    /// metadata and current token happen to match. No request/effect is started.
    pub fn new(
        session: Session<M>,
        components: Components<M, S, Z>,
    ) -> Result<Self, SessionMismatch> {
        if !components.commands.shares_session(&session)
            || !components.files.shares_session(&session)
            || !components.filesystem.shares_session(&session)
        {
            return Err(SessionMismatch);
        }
        Ok(Self {
            inner: Arc::new(Inner {
                session: session.clone(),
                initialization: initialization_routes(session),
                components,
            }),
        })
    }

    /// Dispatch once without reading, copying or normalizing the request body.
    /// The caller must bound connections/headers before invoking this method;
    /// each selected handler retains its own original admission and deadline.
    /// # Errors
    /// Unknown paths and unchanged component failures. There is deliberately no
    /// invented catch-all HTTP status; serve closes failed connections safely.
    pub async fn handle(&self, request: Request<Body>) -> Result<Response, Failure> {
        let components = &self.inner.components;
        match request.uri().path() {
            "/health" | "/init" => match self.inner.initialization.clone().oneshot(request).await {
                Ok(response) => Ok(response),
                Err(never) => match never {},
            },
            "/activate" => {
                Ok(handle_activate(&self.inner.session, &components.files, request).await)
            }
            "/files" => components
                .files
                .handle(request)
                .await
                .map_err(|e| Failure::Files(Box::new(e))),
            path if path.starts_with("/process.Process/") => components
                .commands
                .handle(request)
                .await
                .map_err(|e| Failure::Command(Box::new(e))),
            path if path.starts_with("/filesystem.Filesystem/") => components
                .filesystem
                .handle(request)
                .await
                .map_err(|e| Failure::Filesystem(Box::new(e))),
            "/promote/apply-diff" => {
                Ok(handle_apply_diff_inner(&self.inner.session, request, None).await)
            }
            _ => Err(Failure::Route),
        }
    }

    /// Use the existing bounded HTTP/1 listener on a caller-bound private guest
    /// socket. Shutdown stops admission and drains transports under their old
    /// deadlines; it neither replays effects nor proves commands/files stopped.
    /// # Errors
    /// Listener acceptance failure; original handler failures stay connection
    /// local and are counted in the returned transport report.
    pub async fn serve(
        self,
        transport: listener::Listener,
        socket: TcpListener,
        shutdown: impl Future<Output = ()>,
    ) -> io::Result<listener::Report> {
        transport
            .serve(
                socket,
                move |request| {
                    let http = self.clone();
                    async move { http.handle(request).await }
                },
                shutdown,
            )
            .await
    }
}

async fn handle_activate<
    M: MetadataSource,
    S: AccountSource,
    Z: LocalZone + Send + Sync + 'static,
>(
    session: &Session<M>,
    files: &file_http::FileHttp<M, S, Z>,
    request: Request<Body>,
) -> Response {
    if *request.method() != Method::POST {
        return activate_json_response(
            StatusCode::METHOD_NOT_ALLOWED,
            serde_json::json!({"message": "method not allowed"}),
        );
    }
    let content_type = request
        .headers()
        .get("content-type")
        .and_then(|value| value.to_str().ok());
    if !content_type.is_some_and(|value| {
        value
            .split(';')
            .next()
            .is_some_and(|mime| mime.trim().eq_ignore_ascii_case("application/json"))
    }) {
        return StatusCode::UNSUPPORTED_MEDIA_TYPE.into_response();
    }
    let Ok(_slot) = session.try_init_slot() else {
        return activate_error_response(ServiceError::ResourceExhausted);
    };
    let limits = session.limits();
    let outcome = tokio::time::timeout(limits.timeout, async {
        let bytes = to_bytes(request.into_body(), limits.body_bytes)
            .await
            .map_err(|error| {
                if error
                    .source()
                    .is_some_and(<dyn std::error::Error>::is::<http_body_util::LengthLimitError>)
                {
                    ServiceError::PayloadTooLarge
                } else {
                    ServiceError::InvalidArgument
                }
            })?;
        session.activate(&bytes).await
    })
    .await
    .unwrap_or(Err(ServiceError::DeadlineExceeded));
    let outcome = match outcome {
        Ok(outcome) => outcome,
        Err(error) => return activate_error_response(error),
    };
    match session.authorize(Some(&outcome.access_token)).await {
        Ok(permit) => drop(permit),
        Err(error) => return activate_error_response(error),
    }
    let encoded_path = percent_encode_unreserved(&outcome.probe_path);
    let Ok(probe_req) = Request::builder()
        .method(Method::GET)
        .uri(format!("/files?path={encoded_path}"))
        .header("x-access-token", outcome.access_token.as_str())
        .body(Body::empty())
    else {
        return activate_json_response(
            StatusCode::INTERNAL_SERVER_ERROR,
            serde_json::json!({"message": "activation probe failed"}),
        );
    };
    match files.handle(probe_req).await {
        Ok(resp) if resp.status() == StatusCode::OK => (
            StatusCode::OK,
            [
                ("cache-control", "no-store"),
                ("x-sandproof-guest-version", env!("CARGO_PKG_VERSION")),
            ],
            Json(serde_json::json!({
                "status": "activated",
                "activationNonce": outcome.activation_nonce,
            })),
        )
            .into_response(),
        Ok(resp) => activate_json_response(
            resp.status(),
            serde_json::json!({"message": "activation probe failed"}),
        ),
        Err(_) => activate_json_response(
            StatusCode::INTERNAL_SERVER_ERROR,
            serde_json::json!({"message": "activation probe failed"}),
        ),
    }
}

fn percent_encode_unreserved(input: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(input.len());
    for byte in input.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.' | b'_' | b'~') {
            out.push(char::from(byte));
        } else {
            let _ = write!(out, "%{byte:02X}");
        }
    }
    out
}

fn activate_json_response(status: StatusCode, body: serde_json::Value) -> Response {
    (status, [("cache-control", "no-store")], Json(body)).into_response()
}

fn activate_error_response(error: ServiceError) -> Response {
    let (status, message) = match error {
        ServiceError::InvalidArgument => {
            (StatusCode::BAD_REQUEST, "invalid initialization request")
        }
        ServiceError::Unauthenticated => (StatusCode::UNAUTHORIZED, "invalid instance credential"),
        ServiceError::ResourceExhausted => (
            StatusCode::TOO_MANY_REQUESTS,
            "initialization capacity exhausted",
        ),
        ServiceError::PayloadTooLarge => (
            StatusCode::PAYLOAD_TOO_LARGE,
            "initialization body too large",
        ),
        ServiceError::Unavailable => (
            StatusCode::SERVICE_UNAVAILABLE,
            "instance metadata unavailable",
        ),
        ServiceError::DeadlineExceeded => (
            StatusCode::GATEWAY_TIMEOUT,
            "initialization deadline exceeded",
        ),
    };
    activate_json_response(status, serde_json::json!({"message": message}))
}

async fn handle_apply_diff_inner<M: MetadataSource>(
    session: &Session<M>,
    request: Request<Body>,
    root_override: Option<ContainedRoot>,
) -> Response {
    let Ok(_permit) = session.authorize_headers(request.headers()).await else {
        return json_error_response(StatusCode::UNAUTHORIZED, "unauthorized", false);
    };
    if *request.method() != Method::POST {
        return json_error_response(StatusCode::METHOD_NOT_ALLOWED, "method not allowed", false);
    }
    let bytes = match to_bytes(request.into_body(), PROMOTE_BODY_BYTES).await {
        Ok(b) => b,
        Err(err) => {
            if err
                .source()
                .is_some_and(<dyn std::error::Error>::is::<http_body_util::LengthLimitError>)
            {
                return json_error_response(
                    StatusCode::PAYLOAD_TOO_LARGE,
                    "apply-diff body too large",
                    false,
                );
            }
            return json_error_response(StatusCode::BAD_REQUEST, "invalid apply-diff body", false);
        }
    };
    let Ok(req) = serde_json::from_slice::<ApplyDiffRequest>(&bytes) else {
        return json_error_response(StatusCode::BAD_REQUEST, "invalid apply-diff JSON", false);
    };
    let res = tokio::task::spawn_blocking(move || {
        let root = match root_override {
            Some(r) => r,
            None => {
                ContainedRoot::open_vm_root_for_promote().map_err(PromoteApplyError::from_branch)?
            }
        };
        apply_verified_manifest_to_contained_root(&root, &req, || true)
    })
    .await;

    match res {
        Ok(Ok(resp)) => json_ok_response(StatusCode::OK, &resp),
        Ok(Err(err)) => err.into_response(),
        Err(_) => json_error_response(
            StatusCode::INTERNAL_SERVER_ERROR,
            "apply-diff worker panicked",
            false,
        ),
    }
}

#[cfg(test)]
pub(crate) async fn handle_apply_diff_with_root<M: MetadataSource>(
    session: &Session<M>,
    request: Request<Body>,
    root: ContainedRoot,
) -> Response {
    handle_apply_diff_inner(session, request, Some(root)).await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        AccountPool, InitLimits, Metadata, ServiceError, file_download, file_encoding, file_query,
        file_requests::{self, FileRequests},
        file_transfer::{
            BatchLimits, DownloadLimits, FileStreams, GzipLimits, HttpBodyLimits, MultipartLimits,
            UploadLimits,
        },
        file_upload,
        files::{FileContextLimits, FileSettings},
        upload_response,
    };
    use sandproof_guest_runtime::{
        Credentials,
        accounts::{Account, AccountError},
        file_download::date::Utc,
        file_mime::{Catalog, CatalogLimits},
        filesystem::{FileLimits, transfer::TransferLimits},
    };
    use sandproof_protocol::lifecycle::{
        ContentDigest, PROMOTE_DIFF_FORMAT_VERSION, PromoteDiffManifest, PromoteDiffOp,
    };
    use sha2::{Digest as _, Sha256, Sha512};
    use std::os::unix::fs::MetadataExt as _;
    use std::os::unix::fs::PermissionsExt as _;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    struct StaticMeta;

    impl MetadataSource for StaticMeta {
        async fn fetch(&self) -> Result<Metadata, ServiceError> {
            Ok(Metadata {
                instance_id: "vm-1".into(),
                template_id: "tpl-1".into(),
                access_token_sha512: Sha512::digest(b"guest-secret").into(),
            })
        }
    }

    struct CountingMeta {
        fetches: Arc<AtomicUsize>,
    }

    impl MetadataSource for CountingMeta {
        async fn fetch(&self) -> Result<Metadata, ServiceError> {
            self.fetches.fetch_add(1, Ordering::SeqCst);
            Ok(Metadata {
                instance_id: "vm-1".into(),
                template_id: "tpl-1".into(),
                access_token_sha512: Sha512::digest(b"guest-secret").into(),
            })
        }
    }

    struct StaticAccounts {
        home: String,
        uid: u32,
        gid: u32,
    }

    impl AccountSource for StaticAccounts {
        fn lookup(&self, name: &str) -> Result<Account, AccountError> {
            Ok(Account {
                name: name.into(),
                home: self.home.clone(),
                credentials: Credentials {
                    uid: self.uid,
                    gid: self.gid,
                    groups: vec![self.gid],
                },
            })
        }
    }

    fn test_file_http_settings(root: &std::path::Path) -> file_http::Settings<Utc> {
        let http_limits = HttpBodyLimits {
            total_bytes: 8192,
            frame_bytes: 8192,
            frames: 64,
            trailer_bytes: 1024,
            trailer_fields: 16,
        };
        file_http::Settings {
            files: FileSettings {
                daemon_workdir: root.to_str().unwrap().into(),
                limits: FileContextLimits {
                    path_bytes: 4096,
                    username_bytes: 64,
                    authorization_bytes: 1024,
                },
            },
            upload: UploadLimits {
                headers: file_upload::HeaderLimits {
                    bytes: 4096,
                    fields: 16,
                },
                encoding: file_encoding::Limits {
                    header_bytes: 4096,
                    items: 16,
                },
                gzip: GzipLimits {
                    http: http_limits,
                    decode: sandproof_guest_runtime::gzip::DecodeLimits {
                        chunk_bytes: 4096,
                        encoded_bytes: 8192,
                        decoded_bytes: 8192,
                        header_bytes: 4096,
                        members: 16,
                    },
                },
                multipart: MultipartLimits {
                    wire: sandproof_guest_runtime::multipart::Limits {
                        chunk_bytes: 4096,
                        boundary_bytes: 256,
                        header_bytes: 4096,
                        header_count: 16,
                        line_bytes: 4096,
                        parts: 16,
                        total_bytes: 8192,
                    },
                    frame_bytes: 8192,
                    frames: 64,
                    trailer_bytes: 1024,
                    trailer_fields: 16,
                },
                batch: BatchLimits {
                    files: 16,
                    total_bytes: 8192,
                    retained_bytes: 8192,
                },
            },
            download: DownloadLimits {
                response: file_download::Limits {
                    request: sandproof_guest_runtime::file_download::Limits {
                        header_bytes: 4096,
                        items: 16,
                    },
                    response_header_bytes: 4096,
                    wire_bytes: 8192,
                },
                encoding: file_encoding::Limits {
                    header_bytes: 4096,
                    items: 16,
                },
                compressed_bytes: 8192,
            },
            upload_response: upload_response::Limits {
                wire_bytes: 8192,
                chunk_bytes: 4096,
            },
            mime: Arc::new(
                Catalog::from_sources(
                    [None; 2],
                    [None; 4],
                    CatalogLimits {
                        input_bytes: 65536,
                        line_bytes: 4096,
                        entries: 1024,
                        retained_bytes: 65536,
                        value_bytes: 4096,
                    },
                )
                .unwrap(),
            ),
            local: Arc::new(Utc),
        }
    }

    fn test_file_http(
        session: Session<CountingMeta>,
        root: &std::path::Path,
    ) -> file_http::FileHttp<CountingMeta, StaticAccounts, Utc> {
        let requests = FileRequests::new(file_requests::Limits {
            in_flight: 1,
            timeout: Duration::from_secs(5),
            query: file_query::QueryLimits {
                raw_bytes: 1024,
                fields: 16,
            },
            authorization: crate::file_authorization::Limits {
                headers: file_upload::HeaderLimits {
                    bytes: 1024,
                    fields: 16,
                },
                query_bytes: 1024,
            },
            rejection: upload_response::Limits {
                wire_bytes: 4096,
                chunk_bytes: 4096,
            },
        })
        .unwrap();
        let metadata = std::fs::metadata(root).unwrap();
        let accounts = AccountPool::new(
            StaticAccounts {
                home: root.to_str().unwrap().into(),
                uid: metadata.uid(),
                gid: metadata.gid(),
            },
            1,
            Duration::from_secs(5),
        )
        .unwrap();
        let streams = FileStreams::new(
            1,
            TransferLimits {
                file: FileLimits {
                    path_bytes: 4096,
                    entries: 16,
                    retained_bytes: 8192,
                    visited: 64,
                    xattr_bytes: 8192,
                    account_bytes: 8192,
                },
                chunk_bytes: 4096,
                total_bytes: 8192,
            },
            Duration::from_secs(5),
        )
        .unwrap();
        file_http::FileHttp::new(
            session,
            requests,
            streams,
            accounts,
            test_file_http_settings(root),
        )
        .unwrap()
    }

    fn counting_session(fetches: Arc<AtomicUsize>) -> Session<CountingMeta> {
        Session::new(
            CountingMeta { fetches },
            InitLimits {
                body_bytes: 4096,
                token_bytes: 128,
                state_bytes: 1024,
                env_entries: 16,
                in_flight: 1,
                timeout: Duration::from_secs(5),
            },
        )
        .unwrap()
    }

    fn activate_post(body: &[u8]) -> Request<Body> {
        Request::post("/activate")
            .header("content-type", "application/json")
            .body(Body::from(body.to_vec()))
            .unwrap()
    }

    async fn initialized_session() -> Session<StaticMeta> {
        let session = Session::new(
            StaticMeta,
            InitLimits {
                body_bytes: 4096,
                token_bytes: 128,
                state_bytes: 1024,
                env_entries: 16,
                in_flight: 1,
                timeout: Duration::from_secs(5),
            },
        )
        .unwrap();
        session
            .initialize(br#"{"accessToken":"guest-secret"}"#)
            .await
            .unwrap();
        session
    }

    fn signed_apply_body(ops: Vec<PromoteDiffOp>) -> Vec<u8> {
        let manifest = PromoteDiffManifest {
            format_version: PROMOTE_DIFF_FORMAT_VERSION,
            ops,
        };
        let digest = ContentDigest::from_sha256(Sha256::digest(manifest.canonical_bytes()).into());
        let diff_bytes = manifest.payload_bytes().unwrap();
        serde_json::to_vec(&ApplyDiffRequest {
            diff_digest: digest,
            diff_bytes,
            manifest,
        })
        .unwrap()
    }

    #[tokio::test]
    async fn apply_diff_rejects_bad_auth_and_non_post() {
        let tmp = tempfile::tempdir().unwrap();
        let root_dir = tmp.path().join("vm_root");
        std::fs::create_dir_all(&root_dir).unwrap();
        let root = ContainedRoot::open(&root_dir).unwrap();
        let session = initialized_session().await;
        let ok_body = signed_apply_body(vec![PromoteDiffOp::CreateDir {
            path: "app".to_owned(),
            mode: 0o750,
        }]);

        let no_tok = Request::post("/promote/apply-diff")
            .body(Body::from(ok_body.clone()))
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, no_tok, root.clone())
                .await
                .status(),
            StatusCode::UNAUTHORIZED
        );

        let bad_tok = Request::post("/promote/apply-diff")
            .header("x-access-token", "wrong-token")
            .body(Body::from(ok_body.clone()))
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, bad_tok, root.clone())
                .await
                .status(),
            StatusCode::UNAUTHORIZED
        );

        let dup_tok = Request::post("/promote/apply-diff")
            .header("x-access-token", "guest-secret")
            .header("x-access-token", "guest-secret")
            .body(Body::from(ok_body))
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, dup_tok, root.clone())
                .await
                .status(),
            StatusCode::UNAUTHORIZED
        );

        let get_req = Request::get("/promote/apply-diff")
            .header("x-access-token", "guest-secret")
            .body(Body::empty())
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, get_req, root)
                .await
                .status(),
            StatusCode::METHOD_NOT_ALLOWED
        );
    }

    #[tokio::test]
    async fn apply_diff_happy_path_preserves_modes_and_deletes() {
        let tmp = tempfile::tempdir().unwrap();
        let root_dir = tmp.path().join("vm_root");
        std::fs::create_dir_all(root_dir.join("stale")).unwrap();
        std::fs::write(root_dir.join("stale/old.txt"), b"old").unwrap();

        let root = ContainedRoot::open(&root_dir).unwrap();
        let session = initialized_session().await;
        let ok_body = signed_apply_body(vec![
            PromoteDiffOp::CreateDir {
                path: "app/sub".to_owned(),
                mode: 0o750,
            },
            PromoteDiffOp::UpsertFile {
                path: "app/sub/data.txt".to_owned(),
                mode: 0o640,
                sha256: Sha256::digest(b"hello vm").into(),
                bytes: b"hello vm".to_vec(),
            },
            PromoteDiffOp::DeletePath {
                path: "stale".to_owned(),
            },
        ]);

        let valid_req = Request::post("/promote/apply-diff")
            .header("x-access-token", "guest-secret")
            .body(Body::from(ok_body))
            .unwrap();
        let resp = handle_apply_diff_with_root(&session, valid_req, root).await;
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(!root_dir.join("stale").exists());
        assert_eq!(
            std::fs::metadata(root_dir.join("app/sub"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o750
        );
        assert_eq!(
            std::fs::metadata(root_dir.join("app/sub/data.txt"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o640
        );
        assert_eq!(
            std::fs::read(root_dir.join("app/sub/data.txt")).unwrap(),
            b"hello vm"
        );
    }

    #[tokio::test]
    async fn apply_diff_rejects_syncjack_vectors() {
        let tmp = tempfile::tempdir().unwrap();
        let root_dir = tmp.path().join("vm_root");
        let outside = tmp.path().join("outside");
        std::fs::create_dir_all(&root_dir).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(outside.join("secret.txt"), b"keep").unwrap();
        std::os::unix::fs::symlink(&outside, root_dir.join("escape")).unwrap();
        std::fs::hard_link(outside.join("secret.txt"), root_dir.join("hard.txt")).unwrap();
        let fifo_status = std::process::Command::new("mkfifo")
            .arg(root_dir.join("trap.fifo"))
            .status()
            .unwrap();
        assert!(fifo_status.success());

        let root = ContainedRoot::open(&root_dir).unwrap();
        let session = initialized_session().await;

        let sym_req = Request::post("/promote/apply-diff")
            .header("x-access-token", "guest-secret")
            .body(Body::from(signed_apply_body(vec![
                PromoteDiffOp::UpsertFile {
                    path: "escape/secret.txt".to_owned(),
                    mode: 0o644,
                    sha256: Sha256::digest(b"pwn").into(),
                    bytes: b"pwn".to_vec(),
                },
            ])))
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, sym_req, root.clone())
                .await
                .status(),
            StatusCode::FORBIDDEN
        );

        let hard_req = Request::post("/promote/apply-diff")
            .header("x-access-token", "guest-secret")
            .body(Body::from(signed_apply_body(vec![
                PromoteDiffOp::UpsertFile {
                    path: "hard.txt".to_owned(),
                    mode: 0o644,
                    sha256: Sha256::digest(b"pwn").into(),
                    bytes: b"pwn".to_vec(),
                },
            ])))
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, hard_req, root.clone())
                .await
                .status(),
            StatusCode::FORBIDDEN
        );
        assert_eq!(std::fs::read(outside.join("secret.txt")).unwrap(), b"keep");

        let fifo_req = Request::post("/promote/apply-diff")
            .header("x-access-token", "guest-secret")
            .body(Body::from(signed_apply_body(vec![
                PromoteDiffOp::DeletePath {
                    path: "trap.fifo".to_owned(),
                },
            ])))
            .unwrap();
        assert_eq!(
            handle_apply_diff_with_root(&session, fifo_req, root)
                .await
                .status(),
            StatusCode::BAD_REQUEST
        );
    }

    #[tokio::test]
    async fn activate_happy_path_and_idempotent_replay_skip_reapply() {
        let tmp = tempfile::tempdir().unwrap();
        let probe = tmp.path().join("probe.txt");
        std::fs::write(&probe, b"ok").unwrap();
        let fetches = Arc::new(AtomicUsize::new(0));
        let session = counting_session(Arc::clone(&fetches));
        let files = test_file_http(session.clone(), tmp.path());

        let body1 = serde_json::to_vec(&serde_json::json!({
            "activationNonce": "nonce_abc-123",
            "probePath": probe.to_str().unwrap(),
            "accessToken": "guest-secret",
            "defaultUser": "tester",
            "defaultWorkdir": "/first"
        }))
        .unwrap();
        let resp1 = handle_activate(&session, &files, activate_post(&body1)).await;
        assert_eq!(resp1.status(), StatusCode::OK);
        assert_eq!(
            resp1
                .headers()
                .get("x-sandproof-guest-version")
                .and_then(|v| v.to_str().ok()),
            Some(env!("CARGO_PKG_VERSION"))
        );
        let json1: serde_json::Value =
            serde_json::from_slice(&to_bytes(resp1.into_body(), 4096).await.unwrap()).unwrap();
        assert_eq!(json1["status"], "activated");
        assert_eq!(json1["activationNonce"], "nonce_abc-123");
        assert_eq!(fetches.load(Ordering::SeqCst), 1);

        let body2 = serde_json::to_vec(&serde_json::json!({
            "activationNonce": "nonce_abc-123",
            "probePath": probe.to_str().unwrap(),
            "accessToken": "guest-secret",
            "defaultWorkdir": "/should-not-overwrite",
            "entropySeedHex": "not-valid-hex"
        }))
        .unwrap();
        let resp2 = handle_activate(&session, &files, activate_post(&body2)).await;
        assert_eq!(resp2.status(), StatusCode::OK);
        assert_eq!(fetches.load(Ordering::SeqCst), 1);
        let permit = session.authorize(Some("guest-secret")).await.unwrap();
        assert_eq!(permit.defaults().workdir.as_deref(), Some("/first"));
    }

    #[tokio::test]
    async fn activate_rejects_wrong_token_on_matching_nonce() {
        let tmp = tempfile::tempdir().unwrap();
        let probe = tmp.path().join("probe.txt");
        std::fs::write(&probe, b"ok").unwrap();
        let fetches = Arc::new(AtomicUsize::new(0));
        let session = counting_session(fetches);
        let files = test_file_http(session.clone(), tmp.path());

        let init_body = serde_json::to_vec(&serde_json::json!({
            "activationNonce": "nonce-fixed-01",
            "probePath": probe.to_str().unwrap(),
            "accessToken": "guest-secret",
            "defaultUser": "tester"
        }))
        .unwrap();
        assert_eq!(
            handle_activate(&session, &files, activate_post(&init_body))
                .await
                .status(),
            StatusCode::OK
        );

        let bad_body = serde_json::to_vec(&serde_json::json!({
            "activationNonce": "nonce-fixed-01",
            "probePath": probe.to_str().unwrap(),
            "accessToken": "wrong-secret"
        }))
        .unwrap();
        assert_eq!(
            handle_activate(&session, &files, activate_post(&bad_body))
                .await
                .status(),
            StatusCode::UNAUTHORIZED
        );
    }

    #[tokio::test]
    async fn activate_rejects_method_content_type_nonce_and_missing_probe() {
        let tmp = tempfile::tempdir().unwrap();
        let missing = tmp.path().join("does-not-exist.txt");
        let fetches = Arc::new(AtomicUsize::new(0));
        let session = counting_session(fetches);
        let files = test_file_http(session.clone(), tmp.path());

        let get_req = Request::get("/activate")
            .header("content-type", "application/json")
            .body(Body::empty())
            .unwrap();
        assert_eq!(
            handle_activate(&session, &files, get_req).await.status(),
            StatusCode::METHOD_NOT_ALLOWED
        );

        let bad_ct = Request::post("/activate")
            .header("content-type", "text/plain")
            .body(Body::from("{}"))
            .unwrap();
        assert_eq!(
            handle_activate(&session, &files, bad_ct).await.status(),
            StatusCode::UNSUPPORTED_MEDIA_TYPE
        );

        for body in [
            serde_json::json!({ "accessToken": "guest-secret" }),
            serde_json::json!({ "activationNonce": "", "accessToken": "guest-secret" }),
            serde_json::json!({ "activationNonce": "bad nonce!", "accessToken": "guest-secret" }),
            serde_json::json!({ "activationNonce": "a".repeat(129), "accessToken": "guest-secret" }),
        ] {
            let bytes = serde_json::to_vec(&body).unwrap();
            assert_eq!(
                handle_activate(&session, &files, activate_post(&bytes))
                    .await
                    .status(),
                StatusCode::BAD_REQUEST
            );
        }

        let missing_body = serde_json::to_vec(&serde_json::json!({
            "activationNonce": "nonce-missing-probe",
            "probePath": missing.to_str().unwrap(),
            "accessToken": "guest-secret",
            "defaultUser": "tester"
        }))
        .unwrap();
        assert_eq!(
            handle_activate(&session, &files, activate_post(&missing_body))
                .await
                .status(),
            StatusCode::NOT_FOUND
        );
    }
}
