//! The current authenticated lifecycle management entry.
//! The same authentication, body bound and blocking-work lease are reused.
use super::{
    ApiCredential, ApiFailure, ApiState, Authentication, ConfigurationError, MAX_JSON_BYTES,
    PortError, RequestAdmission, RequestClass, authenticate, blocking, validate_credentials,
};
use axum::{
    Json, Router,
    extract::{
        DefaultBodyLimit, Path, Query, State,
        rejection::{JsonRejection, QueryRejection},
    },
    http::{HeaderMap, StatusCode},
    routing::{get, post},
};
use sandproof_protocol::lifecycle::{
    PROMOTE_BODY_BYTES, PublicAcceptance, PublicCreateRequest, PublicDestroyRequest,
    PublicForkRequest, PublicPromoteRequest, PublicPromoteView, PublicRequestWindow,
    PublicResumeRequest, PublicSessionPhase, PublicSessionView, PublicUnloadRequest, SessionId,
    valid_promote_key_for_session,
};
use std::sync::Arc;
use std::time::Duration;
#[cfg(test)]
mod tests;

/// Shared retry bounds for transient lazy-reclaim `QuotaExceeded` capacity lag
/// after a recent unload. Used uniformly across public HTTP handlers and
/// internal auto-resume / blocking adapters.
pub const RECENT_UNLOAD_GRACE_MS: u64 = 60_000;
pub const CAPACITY_RETRY_WINDOW: Duration = Duration::from_secs(8);
pub const CAPACITY_RETRY_INITIAL_BACKOFF: Duration = Duration::from_millis(50);
pub const CAPACITY_RETRY_MAX_BACKOFF: Duration = Duration::from_millis(200);

pub trait LifecyclePort: Send + Sync + 'static {
    /// # Errors
    /// Returns only the authenticated owner's fresh durable window.
    fn request_window(&self, owner: &str) -> Result<PublicRequestWindow, PortError>;
    /// # Errors
    /// Records termination without waiting for slow physical cleanup.
    fn destroy_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicDestroyRequest,
    ) -> Result<PublicAcceptance, PortError>;
    /// # Errors
    /// Only durable acceptance returns; this is not a completed VM result.
    fn create_lifecycle(
        &self,
        owner: &str,
        request: PublicCreateRequest,
    ) -> Result<PublicAcceptance, PortError>;
    /// Single non-blocking attempt for async permit-releasing create retry.
    /// Defaults to `create_lifecycle` for adapters without lazy-reclaim retry.
    /// # Errors
    /// Propagates the same errors as `create_lifecycle`.
    fn create_lifecycle_once(
        &self,
        owner: &str,
        request: PublicCreateRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.create_lifecycle(owner, request)
    }
    /// Returns `true` when `QuotaExceeded` on create is plausibly transient
    /// lazy-reclaim lag after a recent unload.
    fn is_create_quota_retryable(&self, _owner: &str, _request: &PublicCreateRequest) -> bool {
        false
    }
    /// # Errors
    /// Forks a committed, unloaded Mode 1 parent session into a fresh sandbox.
    fn fork_lifecycle(
        &self,
        _owner: &str,
        _parent_session: SessionId,
        _request: PublicForkRequest,
    ) -> Result<PublicAcceptance, PortError> {
        Err(PortError::NotFound)
    }
    /// Single non-blocking attempt for async permit-releasing fork retry.
    /// Defaults to `fork_lifecycle` for adapters without lazy-reclaim retry.
    /// # Errors
    /// Propagates the same errors as `fork_lifecycle`.
    fn fork_lifecycle_once(
        &self,
        owner: &str,
        parent_session: SessionId,
        request: PublicForkRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.fork_lifecycle(owner, parent_session, request)
    }
    /// Returns `true` when `QuotaExceeded` on fork is plausibly transient
    /// lazy-reclaim lag after a recent unload.
    fn is_fork_quota_retryable(&self, _owner: &str, _parent_session: &SessionId) -> bool {
        false
    }
    /// # Errors
    /// Full request replay precedes current phase/version checks.
    fn unload_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicUnloadRequest,
    ) -> Result<PublicAcceptance, PortError>;
    /// # Errors
    /// The original authority chooses material and a fresh execution identity.
    fn resume_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicResumeRequest,
    ) -> Result<PublicAcceptance, PortError>;
    /// Single non-blocking attempt for async permit-releasing resume retry.
    /// Defaults to `resume_lifecycle` for adapters that do not implement lazy
    /// reclaim retry directly.
    /// # Errors
    /// Propagates the same errors as `resume_lifecycle`.
    fn resume_lifecycle_once(
        &self,
        owner: &str,
        session: SessionId,
        request: PublicResumeRequest,
    ) -> Result<PublicAcceptance, PortError> {
        self.resume_lifecycle(owner, session, request)
    }
    /// Returns `true` when `QuotaExceeded` on resume is plausibly transient
    /// lazy-reclaim lag after a recent unload and should be retried while
    /// releasing the `RequestClass::Ordinary` permit.
    fn is_resume_quota_retryable(&self, _owner: &str, _session: &SessionId) -> bool {
        false
    }
    /// Hint the background observer to refresh node capacity promptly.
    fn request_observer_refresh(&self) {}
    /// # Errors
    /// Missing/foreign sessions share `NotFound`; unknown authority fails closed.
    fn query_lifecycle(
        &self,
        owner: &str,
        session: SessionId,
    ) -> Result<PublicSessionView, PortError>;
    /// Optional state-change notifier used by `GET /sandproof/lifecycle/sessions/{session}` long-poll.
    fn lifecycle_state_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
        None
    }
    /// Optional per-session state-change notifier used by `GET /sandproof/lifecycle/sessions/{session}` long-poll.
    fn lifecycle_session_notify(&self, _session: &SessionId) -> Option<Arc<tokio::sync::Notify>> {
        self.lifecycle_state_notify()
    }
    /// # Errors
    /// Promotes a Mode 2 winner into a live Mode 1 session and settles durably.
    fn promote_lifecycle(
        &self,
        _owner: &str,
        _session: SessionId,
        _request: PublicPromoteRequest,
    ) -> Result<PublicPromoteView, PortError> {
        Err(PortError::NotFound)
    }
    /// # Errors
    /// Missing/foreign sessions or malformed promote keys return `NotFound`.
    fn query_promote(
        &self,
        _owner: &str,
        _session: SessionId,
        _promote_key: String,
    ) -> Result<PublicPromoteView, PortError> {
        Err(PortError::NotFound)
    }
}

/// Construct the current management entry with the original shared budgets.
/// # Errors
/// Rejects the original malformed or duplicate public credentials.
pub fn router_with_admission<P: LifecyclePort>(
    port: Arc<P>,
    credentials: Vec<ApiCredential>,
    admission: Arc<RequestAdmission>,
) -> Result<Router, ConfigurationError> {
    validate_credentials(&credentials)?;
    let state = ApiState {
        port,
        authentication: Authentication::Public(credentials.into()),
        admission,
    };
    let standard_routes = Router::new()
        .route(
            "/sandproof/lifecycle/request-window",
            get(request_window::<P>),
        )
        .route("/sandproof/lifecycle/create", post(create::<P>))
        .route("/sandproof/lifecycle/sessions/{session}", get(query::<P>))
        .route(
            "/sandproof/lifecycle/sessions/{session}/unload",
            post(unload::<P>),
        )
        .route(
            "/sandproof/lifecycle/sessions/{session}/fork",
            post(fork::<P>),
        )
        .route(
            "/sandproof/lifecycle/sessions/{session}/resume",
            post(resume::<P>),
        )
        .route(
            "/sandproof/lifecycle/sessions/{session}/destroy",
            post(destroy::<P>),
        )
        .route(
            "/sandproof/lifecycle/sessions/{session}/promote/{promote_key}",
            get(query_promote::<P>),
        )
        .layer(DefaultBodyLimit::max(MAX_JSON_BYTES));
    let promote_route = Router::new()
        .route(
            "/sandproof/lifecycle/sessions/{session}/promote",
            post(promote::<P>),
        )
        .layer(DefaultBodyLimit::max(PROMOTE_BODY_BYTES));
    Ok(standard_routes.merge(promote_route).with_state(state))
}

async fn request_window<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
) -> Result<Json<PublicRequestWindow>, ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    blocking(state.admission, RequestClass::Ordinary, move || {
        state.port.request_window(&owner)
    })
    .await
    .map(Json)
}

async fn retry_on_transient_quota<P, F, C>(
    state: &ApiState<P>,
    notify: Option<Arc<tokio::sync::Notify>>,
    attempt_fn: F,
    is_retryable_fn: C,
) -> Result<(StatusCode, Json<PublicAcceptance>), ApiFailure>
where
    P: LifecyclePort,
    F: FnMut(&P) -> Result<PublicAcceptance, PortError> + Clone + Send + 'static,
    C: FnMut(&P) -> bool + Clone + Send + 'static,
{
    let mut deadline: Option<tokio::time::Instant> = None;
    let mut backoff = CAPACITY_RETRY_INITIAL_BACKOFF;
    loop {
        let notified = notify.as_ref().map(|n| {
            let mut fut = Box::pin(Arc::clone(n).notified_owned());
            fut.as_mut().enable();
            fut
        });
        let port = Arc::clone(&state.port);
        let mut run_attempt = attempt_fn.clone();
        let attempt = blocking(
            Arc::clone(&state.admission),
            RequestClass::Ordinary,
            move || run_attempt(&port),
        )
        .await;
        match attempt {
            Ok(result) => return Ok((StatusCode::ACCEPTED, Json(result))),
            Err(ApiFailure::Port(PortError::QuotaExceeded)) => {
                // Both the RequestClass::Ordinary permit and spawn_blocking thread
                // have already been released before checking retryability/sleeping.
                let port = Arc::clone(&state.port);
                let mut check = is_retryable_fn.clone();
                let retryable = blocking(
                    Arc::clone(&state.admission),
                    RequestClass::Ordinary,
                    move || Ok(check(&port)),
                )
                .await
                .unwrap_or(false);
                if !retryable {
                    return Err(ApiFailure::Port(PortError::QuotaExceeded));
                }
                let dl = *deadline
                    .get_or_insert_with(|| tokio::time::Instant::now() + CAPACITY_RETRY_WINDOW);
                let now = tokio::time::Instant::now();
                if now >= dl {
                    return Err(ApiFailure::Port(PortError::QuotaExceeded));
                }
                state.port.request_observer_refresh();
                let sleep_for = (dl - now).min(backoff);
                if let Some(notified) = notified {
                    let _ = tokio::time::timeout(sleep_for, notified).await;
                } else {
                    tokio::time::sleep(sleep_for).await;
                }
                backoff = (backoff * 2).min(CAPACITY_RETRY_MAX_BACKOFF);
            }
            Err(error) => return Err(error),
        }
    }
}

async fn create<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    request: Result<Json<PublicCreateRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<PublicAcceptance>), ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let Json(request) = request.map_err(|_| ApiFailure::BadRequest)?;
    let notify = state.port.lifecycle_state_notify();
    let owner_c = owner.clone();
    let request_c = request.clone();
    retry_on_transient_quota(
        &state,
        notify,
        move |port| port.create_lifecycle_once(&owner_c, request_c.clone()),
        move |port| port.is_create_quota_retryable(&owner, &request),
    )
    .await
}

async fn fork<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path(session): Path<String>,
    request: Result<Json<PublicForkRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<PublicAcceptance>), ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    let Json(request) = request.map_err(|_| ApiFailure::BadRequest)?;
    let notify = state.port.lifecycle_state_notify();
    let owner_c = owner.clone();
    let session_c = session.clone();
    retry_on_transient_quota(
        &state,
        notify,
        move |port| port.fork_lifecycle_once(&owner_c, session_c.clone(), request.clone()),
        move |port| port.is_fork_quota_retryable(&owner, &session),
    )
    .await
}

async fn unload<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path(session): Path<String>,
    request: Result<Json<PublicUnloadRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<PublicAcceptance>), ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    let Json(request) = request.map_err(|_| ApiFailure::BadRequest)?;
    let result = blocking(state.admission, RequestClass::Control, move || {
        state.port.unload_lifecycle(&owner, session, request)
    })
    .await?;
    Ok((StatusCode::ACCEPTED, Json(result)))
}

#[derive(Debug, Default, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct SessionWaitQuery {
    #[serde(default)]
    wait_ms: Option<u64>,
    #[serde(default)]
    while_phase: Option<String>,
}

const MAX_SESSION_WAIT_MS: u64 = 15_000;
const MAX_WHILE_PHASE_LEN: usize = 32;

const fn phase_str(phase: PublicSessionPhase) -> &'static str {
    match phase {
        PublicSessionPhase::Creating => "creating",
        PublicSessionPhase::Running => "running",
        PublicSessionPhase::Renewing => "renewing",
        PublicSessionPhase::Unloading => "unloading",
        PublicSessionPhase::Unloaded => "unloaded",
        PublicSessionPhase::Resuming => "resuming",
        PublicSessionPhase::StateLost => "state_lost",
        PublicSessionPhase::Terminating => "terminating",
        PublicSessionPhase::Cleaned => "cleaned",
    }
}

async fn query<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path(session): Path<String>,
    query: Result<Query<SessionWaitQuery>, QueryRejection>,
) -> Result<Json<PublicSessionView>, ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let Query(wait) = query.map_err(|_| ApiFailure::BadRequest)?;
    if wait
        .while_phase
        .as_deref()
        .is_some_and(|phase| phase.len() > MAX_WHILE_PHASE_LEN)
    {
        return Err(ApiFailure::BadRequest);
    }
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    let wait_ms = wait.wait_ms.unwrap_or(0).min(MAX_SESSION_WAIT_MS);
    if wait_ms > 0
        && let Some(expected_phase) = wait.while_phase
        && let Some(notify) = state.port.lifecycle_session_notify(&session)
    {
        let deadline = tokio::time::Instant::now() + std::time::Duration::from_millis(wait_ms);
        loop {
            let notified = notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            let port = Arc::clone(&state.port);
            let owner_q = owner.clone();
            let session_q = session.clone();
            let view = blocking(
                Arc::clone(&state.admission),
                RequestClass::Ordinary,
                move || port.query_lifecycle(&owner_q, session_q),
            )
            .await?;
            if phase_str(view.phase) != expected_phase {
                return Ok(Json(view));
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return Ok(Json(view));
            }
            let _ = tokio::time::timeout(deadline - now, notified).await;
        }
    }
    blocking(state.admission, RequestClass::Ordinary, move || {
        state.port.query_lifecycle(&owner, session)
    })
    .await
    .map(Json)
}

async fn resume<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path(session): Path<String>,
    request: Result<Json<PublicResumeRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<PublicAcceptance>), ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    let Json(request) = request.map_err(|_| ApiFailure::BadRequest)?;
    let notify = state.port.lifecycle_session_notify(&session);
    let owner_c = owner.clone();
    let session_c = session.clone();
    retry_on_transient_quota(
        &state,
        notify,
        move |port| port.resume_lifecycle_once(&owner_c, session_c.clone(), request.clone()),
        move |port| port.is_resume_quota_retryable(&owner, &session),
    )
    .await
}

async fn destroy<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path(session): Path<String>,
    request: Result<Json<PublicDestroyRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<PublicAcceptance>), ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    let Json(request) = request.map_err(|_| ApiFailure::BadRequest)?;
    let result = blocking(state.admission, RequestClass::Control, move || {
        state.port.destroy_lifecycle(&owner, session, request)
    })
    .await?;
    Ok((StatusCode::ACCEPTED, Json(result)))
}

async fn promote<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path(session): Path<String>,
    request: Result<Json<PublicPromoteRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<PublicPromoteView>), ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    let Json(request) = request.map_err(|_| ApiFailure::BadRequest)?;
    let result = blocking(state.admission, RequestClass::Ordinary, move || {
        state.port.promote_lifecycle(&owner, session, request)
    })
    .await?;
    Ok((StatusCode::ACCEPTED, Json(result)))
}

async fn query_promote<P: LifecyclePort>(
    State(state): State<ApiState<P>>,
    headers: HeaderMap,
    Path((session, promote_key)): Path<(String, String)>,
) -> Result<Json<PublicPromoteView>, ApiFailure> {
    let owner = authenticate(&state, &headers)?;
    let session = SessionId::try_from(session.as_str()).map_err(|_| PortError::NotFound)?;
    if !valid_promote_key_for_session(&session, &promote_key) {
        return Err(PortError::NotFound.into());
    }
    blocking(state.admission, RequestClass::Ordinary, move || {
        state.port.query_promote(&owner, session, promote_key)
    })
    .await
    .map(Json)
}

#[cfg(test)]
mod long_poll_tests {
    use super::*;
    use crate::admission::{RequestAdmission, RequestAdmissionLimits};
    use axum::{body::Body, http::Request};
    use sandproof_protocol::lifecycle::OperationKey;
    use std::sync::Mutex;
    use std::time::{Duration, Instant};
    use tokio::sync::Notify;
    use tower::ServiceExt;

    const SECRET: &str = "public-lifecycle-long-poll-only-key-0001";

    struct LongPollPort {
        phase: Mutex<PublicSessionPhase>,
        notify: Arc<Notify>,
        calls: std::sync::atomic::AtomicUsize,
    }

    impl LongPollPort {
        fn new(initial: PublicSessionPhase) -> Self {
            Self {
                phase: Mutex::new(initial),
                notify: Arc::new(Notify::new()),
                calls: std::sync::atomic::AtomicUsize::new(0),
            }
        }
    }

    impl LifecyclePort for LongPollPort {
        fn request_window(&self, _owner: &str) -> Result<PublicRequestWindow, PortError> {
            Ok(PublicRequestWindow {
                window: None,
                next_sequence: None,
            })
        }
        fn destroy_lifecycle(
            &self,
            _: &str,
            _: SessionId,
            _: PublicDestroyRequest,
        ) -> Result<PublicAcceptance, PortError> {
            Err(PortError::Conflict)
        }
        fn create_lifecycle(
            &self,
            _: &str,
            _: PublicCreateRequest,
        ) -> Result<PublicAcceptance, PortError> {
            Err(PortError::Conflict)
        }
        fn unload_lifecycle(
            &self,
            _: &str,
            _: SessionId,
            _: PublicUnloadRequest,
        ) -> Result<PublicAcceptance, PortError> {
            Err(PortError::Conflict)
        }
        fn resume_lifecycle(
            &self,
            _: &str,
            _: SessionId,
            _: PublicResumeRequest,
        ) -> Result<PublicAcceptance, PortError> {
            Err(PortError::Conflict)
        }
        fn query_lifecycle(
            &self,
            owner: &str,
            session: SessionId,
        ) -> Result<PublicSessionView, PortError> {
            self.calls.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let phase = *self.phase.lock().unwrap();
            Ok(PublicSessionView {
                session,
                operation: OperationKey {
                    deployment: "lp-deployment".try_into().unwrap(),
                    owner: owner.try_into().unwrap(),
                    window: 1.try_into().unwrap(),
                    sequence: 1.try_into().unwrap(),
                },
                current_version: 2,
                phase,
                unload_outcome: None,
                create_refusal: None,
                auto_resume: false,
            })
        }
        fn lifecycle_state_notify(&self) -> Option<Arc<Notify>> {
            Some(Arc::clone(&self.notify))
        }
    }

    fn get_session_req(query: &str) -> Request<Body> {
        let uri = if query.is_empty() {
            "/sandproof/lifecycle/sessions/session-1".to_owned()
        } else {
            format!("/sandproof/lifecycle/sessions/session-1?{query}")
        };
        Request::builder()
            .method("GET")
            .uri(uri)
            .header("x-api-key", SECRET)
            .body(Body::empty())
            .unwrap()
    }

    #[tokio::test]
    async fn session_long_poll_wakes_immediately_without_holding_admission_lease() {
        let port = Arc::new(LongPollPort::new(PublicSessionPhase::Unloading));
        // Only 1 ordinary request slot available (2 total - 1 control reserve).
        let admission = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let router = router_with_admission(
            Arc::clone(&port),
            vec![ApiCredential {
                tenant: "8".into(),
                secret: SECRET.into(),
            }],
            Arc::clone(&admission),
        )
        .unwrap();

        // 1) wait_ms=0 / omitted returns immediately.
        let started = Instant::now();
        let resp = router
            .clone()
            .oneshot(get_session_req("wait_ms=0&while_phase=unloading"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(started.elapsed() < Duration::from_millis(50));
        let body = axum::body::to_bytes(resp.into_body(), MAX_JSON_BYTES)
            .await
            .unwrap();
        let view: PublicSessionView = serde_json::from_slice(&body).unwrap();
        assert_eq!(view.phase, PublicSessionPhase::Unloading);
        assert_eq!(port.calls.load(std::sync::atomic::Ordering::SeqCst), 1);

        // 2) wait_ms=2000&while_phase=unloading wakes immediately on Notify AND holds zero admission leases while waiting.
        let port_bg = Arc::clone(&port);
        let admission_bg = Arc::clone(&admission);
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(20)).await;
            // Prove the single Ordinary admission lease is NOT held while sleeping in long-poll.
            let lease = admission_bg
                .try_acquire(RequestClass::Ordinary)
                .expect("ordinary admission lease must be free during long-poll wait");
            drop(lease);
            *port_bg.phase.lock().unwrap() = PublicSessionPhase::Unloaded;
            port_bg.notify.notify_waiters();
        });
        let started = Instant::now();
        let resp = router
            .clone()
            .oneshot(get_session_req("wait_ms=2000&while_phase=unloading"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(
            started.elapsed() < Duration::from_millis(200),
            "long-poll took {:?}",
            started.elapsed()
        );
        let body = axum::body::to_bytes(resp.into_body(), MAX_JSON_BYTES)
            .await
            .unwrap();
        let view: PublicSessionView = serde_json::from_slice(&body).unwrap();
        assert_eq!(view.phase, PublicSessionPhase::Unloaded);

        // 3) Already transitioned: returns immediately with 1 query call.
        let before_calls = port.calls.load(std::sync::atomic::Ordering::SeqCst);
        let started = Instant::now();
        let resp = router
            .clone()
            .oneshot(get_session_req("wait_ms=2000&while_phase=unloading"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(started.elapsed() < Duration::from_millis(50));
        assert_eq!(
            port.calls.load(std::sync::atomic::Ordering::SeqCst),
            before_calls + 1
        );

        // 4) Timeout expiry returns current phase cleanly.
        *port.phase.lock().unwrap() = PublicSessionPhase::Resuming;
        let started = Instant::now();
        let resp = router
            .clone()
            .oneshot(get_session_req("wait_ms=60&while_phase=resuming"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(started.elapsed() >= Duration::from_millis(50));
        let body = axum::body::to_bytes(resp.into_body(), MAX_JSON_BYTES)
            .await
            .unwrap();
        let view: PublicSessionView = serde_json::from_slice(&body).unwrap();
        assert_eq!(view.phase, PublicSessionPhase::Resuming);

        // 5) Validation rejections: while_phase > 32 chars or malformed wait_ms.
        let long_phase = "a".repeat(33);
        let resp = router
            .clone()
            .oneshot(get_session_req(&format!(
                "wait_ms=100&while_phase={long_phase}"
            )))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::BAD_REQUEST);

        let resp = router
            .clone()
            .oneshot(get_session_req("wait_ms=abc&while_phase=unloading"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::BAD_REQUEST);
    }

    #[tokio::test]
    async fn session_long_poll_loops_past_spurious_notifies() {
        let port = Arc::new(LongPollPort::new(PublicSessionPhase::Unloading));
        let admission = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let router = router_with_admission(
            Arc::clone(&port),
            vec![ApiCredential {
                tenant: "8".into(),
                secret: SECRET.into(),
            }],
            Arc::clone(&admission),
        )
        .unwrap();

        // Spurious notify does NOT return early while phase stays unchanged;
        // loop continues until phase changes (or deadline expires).
        let port_spurious = Arc::clone(&port);
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(15)).await;
            // Spurious wakeup: phase is still Unloading.
            port_spurious.notify.notify_waiters();
            tokio::time::sleep(Duration::from_millis(35)).await;
            // Real transition: phase becomes Unloaded.
            *port_spurious.phase.lock().unwrap() = PublicSessionPhase::Unloaded;
            port_spurious.notify.notify_waiters();
        });
        let started = Instant::now();
        let resp = router
            .clone()
            .oneshot(get_session_req("wait_ms=2000&while_phase=unloading"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let elapsed = started.elapsed();
        assert!(
            elapsed >= Duration::from_millis(40),
            "returned early after {elapsed:?}"
        );
        assert!(
            elapsed < Duration::from_millis(300),
            "waited too long: {elapsed:?}"
        );
        let body = axum::body::to_bytes(resp.into_body(), MAX_JSON_BYTES)
            .await
            .unwrap();
        let view: PublicSessionView = serde_json::from_slice(&body).unwrap();
        assert_eq!(view.phase, PublicSessionPhase::Unloaded);

        // Repeated spurious notifies without transition wait until deadline.
        *port.phase.lock().unwrap() = PublicSessionPhase::Resuming;
        let port_spurious2 = Arc::clone(&port);
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(15)).await;
            port_spurious2.notify.notify_waiters();
            tokio::time::sleep(Duration::from_millis(15)).await;
            port_spurious2.notify.notify_waiters();
        });
        let started = Instant::now();
        let resp = router
            .oneshot(get_session_req("wait_ms=80&while_phase=resuming"))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(started.elapsed() >= Duration::from_millis(70));
        let body = axum::body::to_bytes(resp.into_body(), MAX_JSON_BYTES)
            .await
            .unwrap();
        let view: PublicSessionView = serde_json::from_slice(&body).unwrap();
        assert_eq!(view.phase, PublicSessionPhase::Resuming);
    }

    #[tokio::test]
    async fn async_create_and_fork_quota_retry_releases_admission_permit_during_backoff() {
        struct RetryQuotaPort {
            create_attempts: std::sync::atomic::AtomicUsize,
            fork_attempts: std::sync::atomic::AtomicUsize,
            notify: Arc<Notify>,
        }

        impl LifecyclePort for RetryQuotaPort {
            fn request_window(&self, _: &str) -> Result<PublicRequestWindow, PortError> {
                Err(PortError::NotFound)
            }
            fn create_lifecycle(
                &self,
                owner: &str,
                request: PublicCreateRequest,
            ) -> Result<PublicAcceptance, PortError> {
                self.create_lifecycle_once(owner, request)
            }
            fn create_lifecycle_once(
                &self,
                owner: &str,
                request: PublicCreateRequest,
            ) -> Result<PublicAcceptance, PortError> {
                let attempt = self
                    .create_attempts
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if attempt == 0 {
                    return Err(PortError::QuotaExceeded);
                }
                Ok(PublicAcceptance {
                    key: sandproof_protocol::lifecycle::OperationKey {
                        deployment: "dep".try_into().unwrap(),
                        owner: owner.try_into().unwrap(),
                        window: request.window,
                        sequence: request.sequence,
                    },
                    session: sandproof_protocol::lifecycle::SessionId::try_from("sb-create-ok")
                        .unwrap(),
                    accepted_version: 1,
                })
            }
            fn is_create_quota_retryable(&self, _: &str, _: &PublicCreateRequest) -> bool {
                true
            }
            fn fork_lifecycle(
                &self,
                owner: &str,
                parent: sandproof_protocol::lifecycle::SessionId,
                request: PublicForkRequest,
            ) -> Result<PublicAcceptance, PortError> {
                self.fork_lifecycle_once(owner, parent, request)
            }
            fn fork_lifecycle_once(
                &self,
                owner: &str,
                _parent: sandproof_protocol::lifecycle::SessionId,
                request: PublicForkRequest,
            ) -> Result<PublicAcceptance, PortError> {
                let attempt = self
                    .fork_attempts
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if attempt == 0 {
                    return Err(PortError::QuotaExceeded);
                }
                Ok(PublicAcceptance {
                    key: sandproof_protocol::lifecycle::OperationKey {
                        deployment: "dep".try_into().unwrap(),
                        owner: owner.try_into().unwrap(),
                        window: request.window,
                        sequence: request.sequence,
                    },
                    session: sandproof_protocol::lifecycle::SessionId::try_from("sb-fork-ok")
                        .unwrap(),
                    accepted_version: 1,
                })
            }
            fn is_fork_quota_retryable(&self, _: &str, _: &SessionId) -> bool {
                true
            }
            fn unload_lifecycle(
                &self,
                _: &str,
                _: sandproof_protocol::lifecycle::SessionId,
                _: PublicUnloadRequest,
            ) -> Result<PublicAcceptance, PortError> {
                Err(PortError::NotFound)
            }
            fn resume_lifecycle(
                &self,
                _: &str,
                _: sandproof_protocol::lifecycle::SessionId,
                _: PublicResumeRequest,
            ) -> Result<PublicAcceptance, PortError> {
                Err(PortError::NotFound)
            }
            fn destroy_lifecycle(
                &self,
                _: &str,
                _: sandproof_protocol::lifecycle::SessionId,
                _: PublicDestroyRequest,
            ) -> Result<PublicAcceptance, PortError> {
                Err(PortError::NotFound)
            }
            fn query_lifecycle(
                &self,
                _: &str,
                _: SessionId,
            ) -> Result<PublicSessionView, PortError> {
                Err(PortError::NotFound)
            }
            fn lifecycle_state_notify(&self) -> Option<Arc<Notify>> {
                Some(Arc::clone(&self.notify))
            }
        }

        let port = Arc::new(RetryQuotaPort {
            create_attempts: std::sync::atomic::AtomicUsize::new(0),
            fork_attempts: std::sync::atomic::AtomicUsize::new(0),
            notify: Arc::new(Notify::new()),
        });
        let admission = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let router = router_with_admission(
            Arc::clone(&port),
            vec![ApiCredential {
                tenant: "8".into(),
                secret: SECRET.into(),
            }],
            Arc::clone(&admission),
        )
        .unwrap();

        // 1) POST /sandboxes retries transient QuotaExceeded asynchronously and wakes on Notify
        // while releasing the single Ordinary admission permit during backoff.
        let port_bg = Arc::clone(&port);
        let admission_bg = Arc::clone(&admission);
        tokio::spawn(async move {
            loop {
                if port_bg
                    .create_attempts
                    .load(std::sync::atomic::Ordering::SeqCst)
                    >= 1
                {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(2)).await;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
            let lease = admission_bg
                .try_acquire(RequestClass::Ordinary)
                .expect("ordinary permit must be free during async create retry backoff");
            drop(lease);
            port_bg.notify.notify_waiters();
        });
        let create_body = serde_json::to_vec(&PublicCreateRequest {
            window: 1.try_into().unwrap(),
            sequence: 1.try_into().unwrap(),
            parameters: sandproof_protocol::lifecycle::CreateParameters {
                template_revision: "base-r1".try_into().unwrap(),
                template_digest: [7; 32],
                resources: sandproof_protocol::internal::lifecycle::Resources {
                    instances: 1,
                    cpu: 1,
                    memory_bytes: 128 * 1024 * 1024,
                    disk_bytes: 1024 * 1024 * 1024,
                },
                options: b"{}".to_vec(),
                startup_timeout_ms: 30_000,
                timeout_ms: 60_000,
                max_lifetime_ms: 300_000,
            },
            idle_policy: None,
        })
        .unwrap();
        let resp = router
            .clone()
            .oneshot(
                Request::builder()
                    .method("POST")
                    .uri("/sandproof/lifecycle/create")
                    .header("x-api-key", SECRET)
                    .header("content-type", "application/json")
                    .body(Body::from(create_body))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::ACCEPTED);
        assert_eq!(
            port.create_attempts
                .load(std::sync::atomic::Ordering::SeqCst),
            2
        );

        // 2) POST /sandproof/lifecycle/sessions/{id}/fork also retries transient QuotaExceeded asynchronously.
        let port_bg2 = Arc::clone(&port);
        let admission_bg2 = Arc::clone(&admission);
        tokio::spawn(async move {
            loop {
                if port_bg2
                    .fork_attempts
                    .load(std::sync::atomic::Ordering::SeqCst)
                    >= 1
                {
                    break;
                }
                tokio::time::sleep(Duration::from_millis(2)).await;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
            let lease = admission_bg2
                .try_acquire(RequestClass::Ordinary)
                .expect("ordinary permit must be free during async fork retry backoff");
            drop(lease);
            port_bg2.notify.notify_waiters();
        });
        let fork_body = serde_json::to_vec(&PublicForkRequest {
            window: 1.try_into().unwrap(),
            sequence: 2.try_into().unwrap(),
            expected_parent_version: Some(1),
            timeout_ms: Some(60_000),
            max_lifetime_ms: Some(300_000),
            startup_timeout_ms: Some(30_000),
            env_vars: None,
            metadata: None,
            idle_policy: None,
        })
        .unwrap();
        let resp = router
            .oneshot(
                Request::builder()
                    .method("POST")
                    .uri("/sandproof/lifecycle/sessions/sb-parent/fork")
                    .header("x-api-key", SECRET)
                    .header("content-type", "application/json")
                    .body(Body::from(fork_body))
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::ACCEPTED);
        assert_eq!(
            port.fork_attempts.load(std::sync::atomic::Ordering::SeqCst),
            2
        );
    }
}
