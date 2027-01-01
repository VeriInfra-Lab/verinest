//! Public token -> current global authority -> fixed mTLS host. There is no
//! namespace helper, local `SQLite`, VM target or cached authorization here.
use crate::auto_resume::{
    ACCESS_TOKEN_HEADER, AutoResumePhaseKind, DEFAULT_WAKE_TIMEOUT, LIFECYCLE_VERSION_HEADER,
    SingleflightWakeMap, WakeGateOutcome, WakeLeaderGuard, WakeStatus,
    session_phase_to_auto_resume_kind,
};
use crate::business::SharedBusinessAuthority;
use crate::deployment::AssemblyError;
use crate::{
    AuthorityPort, CenterApplication, DataRoute, DataRouteResolution, RegisteredHosts,
    TemplateProvider,
};
use axum::{
    Router,
    body::Body,
    http::{HeaderMap, HeaderName, HeaderValue, Request, Response, StatusCode, header},
};
use sandproof_api::{
    PRIVATE_BUILD_CREDENTIAL_HEADER, PRIVATE_BUILD_TENANT_HEADER, PortError,
    PrivateBuildCredential,
    admission::{RequestAdmission, RequestClass},
};
use sandproof_center_core::SessionPhase;
use sandproof_controller_service::application::fault::{FaultContext, FaultRecord, FaultStage};
use sandproof_data_transport::{
    TransferBudget, TransferLimits, access_token, control_request, prepare_body, request_kind,
    response,
};
use sandproof_internal::TransportError;
use sandproof_protocol::{TenantId, lifecycle::SessionId};
use std::{sync::Arc, time::Duration};

type Instance = (String, u64, String);
/// Required authorization only: all routes share one HTTP body/transport and
/// transfer budget. Implementations must read the fresh authoritative view.
pub trait DataRouteAuthorizer: Send + Sync + 'static {
    /// # Errors
    /// Credentials, exact instance scope, lifetime and authority must agree.
    fn resolve(&self, headers: &HeaderMap, token: &str) -> Result<DataRoute, PortError>;

    /// Resolve a live route or return auto-resume gate metadata for an
    /// authenticated non-live sandbox.
    ///
    /// # Errors
    /// Unauthenticated callers must fail before touching any wake state.
    fn resolve_or_wake(
        &self,
        headers: &HeaderMap,
        token: &str,
    ) -> Result<DataRouteResolution, PortError> {
        self.resolve(headers, token)
            .map(|route| DataRouteResolution::Ready {
                route: Box::new(route),
                refreshed_token: None,
            })
    }

    /// Trigger an internal auto-resume for an `Unloaded` sandbox.
    ///
    /// # Errors
    /// Rejects when auto-resume cannot be admitted or is unsupported.
    fn trigger_auto_resume(
        &self,
        _owner: &TenantId,
        _session: &SessionId,
        _expected_version: u64,
    ) -> Result<(), PortError> {
        Err(PortError::NotFound)
    }

    fn wait_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
        None
    }

    fn wait_session_notify(&self, _session: &SessionId) -> Option<Arc<tokio::sync::Notify>> {
        self.wait_notify()
    }
}
struct PublicRoutes<A: AuthorityPort, T: TemplateProvider>(
    Arc<CenterApplication<A, RegisteredHosts, T>>,
);
impl<A: AuthorityPort, T: TemplateProvider> DataRouteAuthorizer for PublicRoutes<A, T> {
    fn resolve(&self, headers: &HeaderMap, token: &str) -> Result<DataRoute, PortError> {
        if headers.contains_key(PRIVATE_BUILD_CREDENTIAL_HEADER)
            || headers.contains_key(PRIVATE_BUILD_TENANT_HEADER)
        {
            return Err(PortError::Invalid);
        }
        self.0.resolve_data_route(token)
    }

    fn resolve_or_wake(
        &self,
        headers: &HeaderMap,
        token: &str,
    ) -> Result<DataRouteResolution, PortError> {
        if headers.contains_key(PRIVATE_BUILD_CREDENTIAL_HEADER)
            || headers.contains_key(PRIVATE_BUILD_TENANT_HEADER)
        {
            return Err(PortError::Invalid);
        }
        self.0.resolve_data_route_or_wake_target(token)
    }

    fn trigger_auto_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
    ) -> Result<(), PortError> {
        self.0.trigger_auto_resume(owner, session, expected_version)
    }

    fn wait_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
        Some(Arc::clone(self.0.lifecycle_state_notify()))
    }

    fn wait_session_notify(&self, session: &SessionId) -> Option<Arc<tokio::sync::Notify>> {
        Some(self.0.lifecycle_session_notify(session))
    }
}
struct BuildRoutes<T: TemplateProvider> {
    app: Arc<CenterApplication<SharedBusinessAuthority, RegisteredHosts, T>>,
    credential: PrivateBuildCredential,
}
impl<T: TemplateProvider> DataRouteAuthorizer for BuildRoutes<T> {
    fn resolve(&self, headers: &HeaderMap, token: &str) -> Result<DataRoute, PortError> {
        if headers.contains_key(PRIVATE_BUILD_CREDENTIAL_HEADER)
            || headers.contains_key(PRIVATE_BUILD_TENANT_HEADER)
        {
            let tenant = self
                .credential
                .authenticate(headers)
                .ok_or(PortError::Invalid)?;
            self.app.resolve_private_data_route(&tenant, token)
        } else {
            self.app.resolve_data_route(token)
        }
    }

    fn resolve_or_wake(
        &self,
        headers: &HeaderMap,
        token: &str,
    ) -> Result<DataRouteResolution, PortError> {
        if headers.contains_key(PRIVATE_BUILD_CREDENTIAL_HEADER)
            || headers.contains_key(PRIVATE_BUILD_TENANT_HEADER)
        {
            let tenant = self
                .credential
                .authenticate(headers)
                .ok_or(PortError::Invalid)?;
            self.app
                .resolve_private_data_route(&tenant, token)
                .map(|route| DataRouteResolution::Ready {
                    route: Box::new(route),
                    refreshed_token: None,
                })
        } else {
            self.app.resolve_data_route_or_wake_target(token)
        }
    }

    fn trigger_auto_resume(
        &self,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
    ) -> Result<(), PortError> {
        self.app
            .trigger_auto_resume(owner, session, expected_version)
    }

    fn wait_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
        Some(Arc::clone(self.app.lifecycle_state_notify()))
    }

    fn wait_session_notify(&self, session: &SessionId) -> Option<Arc<tokio::sync::Notify>> {
        Some(self.app.lifecycle_session_notify(session))
    }
}
struct Gateway {
    routes: Arc<dyn DataRouteAuthorizer>,
    hosts: RegisteredHosts,
    admission: Arc<RequestAdmission>,
    transfers: Arc<TransferBudget<Instance>>,
    limits: TransferLimits,
    wake_map: Arc<SingleflightWakeMap>,
    wake_timeout: Duration,
}
#[cfg(test)]
type AuthorizedRoute = (
    DataRoute,
    sandproof_internal::InternalClient,
    tokio::time::Instant,
    Arc<sandproof_api::admission::RequestLease>,
);

#[cfg(test)]
async fn authorize(
    routes: Arc<dyn DataRouteAuthorizer>,
    hosts: RegisteredHosts,
    headers: HeaderMap,
    token: String,
    lease: Arc<sandproof_api::admission::RequestLease>,
) -> Result<AuthorizedRoute, PortError> {
    tokio::task::spawn_blocking(move || {
        let observed_at = tokio::time::Instant::now();
        let route = routes.resolve(&headers, &token)?;
        let client = hosts.client(&route.identity.node)?;
        let remaining = route
            .max_end_at_ms
            .checked_sub(route.authorized_at_ms)
            .filter(|remaining| *remaining != 0)
            .ok_or(PortError::NotFound)?;
        let deadline = observed_at
            .checked_add(Duration::from_millis(remaining))
            .ok_or(PortError::Busy)?;
        // Return the same entry permit: successful authentication does not
        // remove bounded body preparation and dispatch from R1. Cancellation
        // still leaves actual blocking work owning it until that work exits.
        Ok((route, client, deadline, lease))
    })
    .await
    .map_err(|_| PortError::Busy)?
}

/// Assemble the sole public data path with the same pre-authentication budget
/// as management requests. Ingress must use the bounded original listener.
/// # Errors
/// Invalid transfer limits fail before a public listener is installed.
pub fn gateway_router<A: AuthorityPort, T: TemplateProvider>(
    app: Arc<CenterApplication<A, RegisteredHosts, T>>,
    admission: Arc<RequestAdmission>,
    limits: TransferLimits,
) -> Result<Router, AssemblyError> {
    let hosts = app.hosts.clone();
    gateway_router_with_authorizer(Arc::new(PublicRoutes(app)), hosts, admission, limits)
}

/// Add the explicitly enabled protected build authorization to the SAME data
/// pipeline. There is no separate private transfer pool or local VM fallback.
/// # Errors
/// Invalid shared limits refuse assembly before any listener is installed.
pub fn gateway_router_with_builds<T: TemplateProvider>(
    app: Arc<CenterApplication<SharedBusinessAuthority, RegisteredHosts, T>>,
    credential: PrivateBuildCredential,
    admission: Arc<RequestAdmission>,
    limits: TransferLimits,
) -> Result<Router, AssemblyError> {
    let hosts = app.hosts.clone();
    gateway_router_with_authorizer(
        Arc::new(BuildRoutes { app, credential }),
        hosts,
        admission,
        limits,
    )
}

/// One pipeline, one admission budget, one transfer budget for all authorized
/// public/private instances. No request-specific router is constructed.
/// # Errors
/// Invalid transfer budgets fail before listener assembly.
pub fn gateway_router_with_authorizer(
    routes: Arc<dyn DataRouteAuthorizer>,
    hosts: RegisteredHosts,
    admission: Arc<RequestAdmission>,
    limits: TransferLimits,
) -> Result<Router, AssemblyError> {
    gateway_router_with_wake_timeout(routes, hosts, admission, limits, DEFAULT_WAKE_TIMEOUT)
}

fn gateway_router_with_wake_timeout(
    routes: Arc<dyn DataRouteAuthorizer>,
    hosts: RegisteredHosts,
    admission: Arc<RequestAdmission>,
    limits: TransferLimits,
    wake_timeout: Duration,
) -> Result<Router, AssemblyError> {
    let gateway = Arc::new(Gateway {
        routes,
        hosts,
        admission,
        transfers: TransferBudget::new(limits.clone())
            .map_err(|_| AssemblyError::InvalidPublicBoundary)?,
        limits,
        wake_map: Arc::new(SingleflightWakeMap::new()),
        wake_timeout,
    });
    Ok(Router::new().fallback(move |request: Request<Body>| {
        let gateway = Arc::clone(&gateway);
        async move { gateway.handle(request).await }
    }))
}

struct ResolvedReady {
    route: DataRoute,
    client: sandproof_internal::InternalClient,
    deadline: tokio::time::Instant,
    refreshed_token: Option<String>,
}

enum AuthorizeStep {
    Ready(Box<ResolvedReady>),
    NeedsGate {
        owner: TenantId,
        session: SessionId,
        phase: SessionPhase,
        auto_resume_enabled: bool,
        terminal_or_destroyed: bool,
        current_version: u64,
    },
}

async fn resolve_step(
    routes: Arc<dyn DataRouteAuthorizer>,
    hosts: RegisteredHosts,
    headers: HeaderMap,
    token: String,
) -> Result<AuthorizeStep, PortError> {
    tokio::task::spawn_blocking(move || {
        let observed_at = tokio::time::Instant::now();
        match routes.resolve_or_wake(&headers, &token)? {
            DataRouteResolution::Ready {
                route,
                refreshed_token,
            } => {
                let client = hosts.client(&route.identity.node)?;
                let remaining = route
                    .max_end_at_ms
                    .checked_sub(route.authorized_at_ms)
                    .filter(|remaining| *remaining != 0)
                    .ok_or(PortError::NotFound)?;
                let deadline = observed_at
                    .checked_add(Duration::from_millis(remaining))
                    .ok_or(PortError::Busy)?;
                Ok(AuthorizeStep::Ready(Box::new(ResolvedReady {
                    route: *route,
                    client,
                    deadline,
                    refreshed_token,
                })))
            }
            DataRouteResolution::NeedsGate {
                owner,
                session,
                phase,
                auto_resume_enabled,
                terminal_or_destroyed,
                current_version,
            } => Ok(AuthorizeStep::NeedsGate {
                owner,
                session,
                phase,
                auto_resume_enabled,
                terminal_or_destroyed,
                current_version,
            }),
        }
    })
    .await
    .map_err(|_| PortError::Busy)?
}

fn is_health_probe_path(path: &str) -> bool {
    path.trim_end_matches('/') == "/health"
}

fn service_unavailable_retry_after() -> Response<Body> {
    let mut resp = response(StatusCode::SERVICE_UNAVAILABLE);
    resp.headers_mut()
        .insert(header::RETRY_AFTER, HeaderValue::from_static("1"));
    resp
}

fn admission_limit_429(message: &str) -> Response<Body> {
    let body = serde_json::json!({
        "code": 429,
        "reason": "request_admission_limit",
        "message": message,
    });
    let bytes = serde_json::to_vec(&body).unwrap_or_else(|_| {
        br#"{"code":429,"reason":"request_admission_limit","message":"request admission limit reached"}"#
            .to_vec()
    });
    let mut resp = Response::new(Body::from(bytes));
    *resp.status_mut() = StatusCode::TOO_MANY_REQUESTS;
    resp.headers_mut().insert(
        header::CONTENT_TYPE,
        HeaderValue::from_static("application/json"),
    );
    resp
}

impl Gateway {
    fn arm_wait_notify(&self) -> Option<std::pin::Pin<Box<tokio::sync::futures::OwnedNotified>>> {
        self.routes.wait_notify().map(|notify| {
            let mut fut = Box::pin(notify.notified_owned());
            fut.as_mut().enable();
            fut
        })
    }

    fn arm_wait_session_notify(
        &self,
        session: &SessionId,
    ) -> Option<std::pin::Pin<Box<tokio::sync::futures::OwnedNotified>>> {
        self.routes.wait_session_notify(session).map(|notify| {
            let mut fut = Box::pin(notify.notified_owned());
            fut.as_mut().enable();
            fut
        })
    }

    #[allow(clippy::too_many_lines)]
    async fn resolve_authorized(
        &self,
        headers: &HeaderMap,
        token: &str,
        is_user_data_request: bool,
        mut request_lease: Option<Arc<sandproof_api::admission::RequestLease>>,
    ) -> Result<
        (
            ResolvedReady,
            Option<Arc<sandproof_api::admission::RequestLease>>,
        ),
        Response<Body>,
    > {
        let wake_deadline = tokio::time::Instant::now() + self.wake_timeout;
        let mut tracked_session: Option<SessionId> = None;
        loop {
            let notified = tracked_session
                .as_ref()
                .and_then(|session| self.arm_wait_session_notify(session))
                .or_else(|| self.arm_wait_notify());
            let step = resolve_step(
                Arc::clone(&self.routes),
                self.hosts.clone(),
                headers.clone(),
                token.to_owned(),
            )
            .await;
            let (
                owner,
                session,
                phase,
                auto_resume_enabled,
                terminal_or_destroyed,
                current_version,
            ) = match step {
                Ok(AuthorizeStep::Ready(ready)) => return Ok((*ready, request_lease)),
                Ok(AuthorizeStep::NeedsGate {
                    owner,
                    session,
                    phase,
                    auto_resume_enabled,
                    terminal_or_destroyed,
                    current_version,
                }) => {
                    // Release Ordinary admission permit while waiting for wake so
                    // long-running auto-resume waits never starve other requests.
                    drop(request_lease.take());
                    tracked_session = Some(session.clone());
                    (
                        owner,
                        session,
                        phase,
                        auto_resume_enabled,
                        terminal_or_destroyed,
                        current_version,
                    )
                }
                Err(PortError::NotFound | PortError::Invalid) => {
                    return Err(response(StatusCode::UNAUTHORIZED));
                }
                Err(error) => {
                    FaultRecord::application(
                        FaultStage::CenterDataAuthorization,
                        &error,
                        FaultContext::default(),
                    )
                    .emit();
                    return Err(response(StatusCode::SERVICE_UNAVAILABLE));
                }
            };

            let session_notified: Option<
                std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>>,
            > = match (self.arm_wait_session_notify(&session), notified) {
                (Some(s), Some(g)) => Some(Box::pin(async move {
                    tokio::select! {
                        () = s => {},
                        () = g => {},
                    }
                })),
                (Some(s), None) => Some(s),
                (None, g) => g.map(|fut| {
                    fut as std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>>
                }),
            };

            match self.wake_map.enter_gate(
                &session,
                session_phase_to_auto_resume_kind(phase),
                auto_resume_enabled,
                is_user_data_request,
                terminal_or_destroyed,
            ) {
                WakeGateOutcome::StartLeader(guard) => {
                    let ready = self
                        .run_wake_leader(
                            guard,
                            headers,
                            token,
                            &owner,
                            &session,
                            current_version,
                            wake_deadline,
                        )
                        .await?;
                    return Ok((ready, None));
                }
                WakeGateOutcome::JoinFollower(rx) => {
                    if !self.wait_for_follower(rx, wake_deadline).await? {
                        // Re-check session phase after leader drop/failure:
                        // - If `Resuming` (or `Unloading`/`Creating`) is already
                        //   committed in Redis, followers MUST keep waiting for
                        //   `Resuming -> Running`.
                        // - If still `Unloaded` (e.g. CAS race or leader failed
                        //   before committing `Resuming`), return retryable 503
                        //   instead of triggering a duplicate resume storm.
                        match resolve_step(
                            Arc::clone(&self.routes),
                            self.hosts.clone(),
                            headers.clone(),
                            token.to_owned(),
                        )
                        .await
                        {
                            Ok(AuthorizeStep::Ready(ready)) => {
                                return Ok((*ready, None));
                            }
                            Ok(AuthorizeStep::NeedsGate {
                                phase,
                                auto_resume_enabled: true,
                                terminal_or_destroyed: false,
                                ..
                            }) if matches!(
                                session_phase_to_auto_resume_kind(phase),
                                AutoResumePhaseKind::Resuming
                                    | AutoResumePhaseKind::Unloading
                                    | AutoResumePhaseKind::Creating
                            ) =>
                            {
                                if tokio::time::Instant::now() >= wake_deadline {
                                    return Err(service_unavailable_retry_after());
                                }
                            }
                            Ok(AuthorizeStep::NeedsGate {
                                auto_resume_enabled,
                                terminal_or_destroyed,
                                phase,
                                ..
                            }) if terminal_or_destroyed
                                || !auto_resume_enabled
                                || matches!(
                                    session_phase_to_auto_resume_kind(phase),
                                    AutoResumePhaseKind::Terminal
                                ) =>
                            {
                                return Err(response(StatusCode::UNAUTHORIZED));
                            }
                            Err(PortError::NotFound | PortError::Invalid) => {
                                return Err(response(StatusCode::UNAUTHORIZED));
                            }
                            _ => {
                                return Err(service_unavailable_retry_after());
                            }
                        }
                    }
                }
                WakeGateOutcome::ForwardToRunning
                | WakeGateOutcome::WaitStateChange
                | WakeGateOutcome::WaitUnloading => {
                    if !self.wait_wake_step(session_notified, wake_deadline).await {
                        return Err(service_unavailable_retry_after());
                    }
                }
                WakeGateOutcome::RejectTerminal | WakeGateOutcome::RejectAutoResumeDisabled => {
                    return Err(response(StatusCode::UNAUTHORIZED));
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    async fn run_wake_leader(
        &self,
        guard: WakeLeaderGuard,
        headers: &HeaderMap,
        token: &str,
        owner: &TenantId,
        session: &SessionId,
        expected_version: u64,
        wake_deadline: tokio::time::Instant,
    ) -> Result<ResolvedReady, Response<Body>> {
        let routes = Arc::clone(&self.routes);
        let owner_cloned = owner.clone();
        let session_cloned = session.clone();
        let trigger_result = tokio::task::spawn_blocking(move || {
            routes.trigger_auto_resume(&owner_cloned, &session_cloned, expected_version)
        })
        .await
        .map_err(|_| PortError::Busy)
        .and_then(|res| res);

        let had_cas_race = match trigger_result {
            Ok(()) => false,
            Err(PortError::Conflict) => true,
            Err(PortError::NotFound | PortError::Invalid) => {
                guard.mark_unauthorized();
                return Err(response(StatusCode::UNAUTHORIZED));
            }
            Err(_) => {
                drop(guard);
                return Err(service_unavailable_retry_after());
            }
        };

        loop {
            let notified = self.arm_wait_session_notify(session);
            match resolve_step(
                Arc::clone(&self.routes),
                self.hosts.clone(),
                headers.clone(),
                token.to_owned(),
            )
            .await
            {
                Ok(AuthorizeStep::Ready(ready)) => {
                    guard.mark_ready();
                    return Ok(*ready);
                }
                Ok(AuthorizeStep::NeedsGate {
                    phase,
                    auto_resume_enabled,
                    terminal_or_destroyed,
                    ..
                }) => {
                    let phase_kind = session_phase_to_auto_resume_kind(phase);
                    if terminal_or_destroyed
                        || matches!(phase_kind, AutoResumePhaseKind::Terminal)
                        || !auto_resume_enabled
                    {
                        guard.mark_unauthorized();
                        return Err(response(StatusCode::UNAUTHORIZED));
                    }
                    if had_cas_race && matches!(phase_kind, AutoResumePhaseKind::Unloaded) {
                        drop(guard);
                        return Err(service_unavailable_retry_after());
                    }
                }
                Err(PortError::NotFound | PortError::Invalid) => {
                    guard.mark_unauthorized();
                    return Err(response(StatusCode::UNAUTHORIZED));
                }
                Err(_) => {}
            }
            if !self.wait_wake_step(notified, wake_deadline).await {
                drop(guard);
                return Err(service_unavailable_retry_after());
            }
        }
    }

    async fn wait_for_follower(
        &self,
        mut rx: tokio::sync::watch::Receiver<WakeStatus>,
        wake_deadline: tokio::time::Instant,
    ) -> Result<bool, Response<Body>> {
        loop {
            let status = *rx.borrow_and_update();
            match status {
                WakeStatus::Pending => {
                    let remaining =
                        wake_deadline.saturating_duration_since(tokio::time::Instant::now());
                    if remaining.is_zero() {
                        return Err(service_unavailable_retry_after());
                    }
                    match tokio::time::timeout(remaining, rx.changed()).await {
                        Ok(Ok(())) => {}
                        Ok(Err(_)) if *rx.borrow_and_update() == WakeStatus::Ready => {
                            return Ok(true);
                        }
                        Ok(Err(_)) if *rx.borrow_and_update() == WakeStatus::Unauthorized => {
                            return Err(response(StatusCode::UNAUTHORIZED));
                        }
                        Ok(Err(_)) => return Ok(false),
                        Err(_) => return Err(service_unavailable_retry_after()),
                    }
                }
                WakeStatus::Ready => return Ok(true),
                WakeStatus::Unauthorized => return Err(response(StatusCode::UNAUTHORIZED)),
                WakeStatus::Failed => return Ok(false),
            }
        }
    }

    async fn wait_wake_step(
        &self,
        notified: Option<impl std::future::Future<Output = ()> + Send>,
        wake_deadline: tokio::time::Instant,
    ) -> bool {
        let remaining = wake_deadline.saturating_duration_since(tokio::time::Instant::now());
        if remaining.is_zero() {
            return false;
        }
        let wait_for = remaining.min(Duration::from_millis(50));
        if let Some(notified) = notified {
            let _ = tokio::time::timeout(wait_for, notified).await;
        } else {
            tokio::time::sleep(wait_for).await;
        }
        tokio::time::Instant::now() < wake_deadline
    }

    #[allow(clippy::too_many_lines)]
    async fn handle(&self, mut request: Request<Body>) -> Response<Body> {
        let (_, file) = match request_kind(&request) {
            Ok(kind) => kind,
            Err(status) => return response(status),
        };
        let token = match access_token(request.headers()) {
            Ok(token) => token,
            Err(status) => return response(status),
        };
        let control = control_request(&request);
        let class = if control {
            RequestClass::Control
        } else {
            RequestClass::Ordinary
        };
        let Some(request_lease) = self.admission.try_acquire(class) else {
            return admission_limit_429("request admission limit reached");
        };
        let is_user_data_request = !is_health_probe_path(request.uri().path());
        let (mut ready, mut held_lease) = match self
            .resolve_authorized(
                request.headers(),
                &token,
                is_user_data_request,
                Some(request_lease),
            )
            .await
        {
            Ok(pair) => pair,
            Err(rejection) => return rejection,
        };
        // If `Ordinary` permit was released during an auto-resume wake wait,
        // re-acquire it before acquiring transfer capacity and forwarding.
        if held_lease.is_none() {
            let Some(reacquired) = self.admission.try_acquire(class) else {
                return admission_limit_429("request admission limit reached");
            };
            held_lease = Some(reacquired);
        }
        // Backend credentials authorize only the center. Neither the host nor
        // the untrusted guest receives the private key or owner assertion.
        request
            .headers_mut()
            .remove(PRIVATE_BUILD_CREDENTIAL_HEADER);
        request.headers_mut().remove(PRIVATE_BUILD_TENANT_HEADER);
        let request = match prepare_body(request, file, Some(&self.limits)).await {
            Ok(request) => request,
            Err(rejection) => return rejection,
        };
        let (req_parts, req_body) = request.into_parts();
        let replay_bytes = snapshot_replayable_body(&req_parts.headers, req_body).await;
        let (mut next_body, replay_buf) = match replay_bytes {
            Ok((body, saved)) => (body, saved),
            Err(rejection) => return rejection,
        };

        let mut retried_after_401 = false;
        loop {
            let ResolvedReady {
                route,
                client,
                deadline,
                refreshed_token,
            } = ready;
            let identity = route.identity;
            let instance = (
                identity.node.node_id.as_str().to_owned(),
                identity.node.node_generation.get(),
                identity.session.as_protocol_id().as_str().to_owned(),
            );
            let lease = match self.transfers.acquire(instance, control) {
                Ok(lease) => lease,
                Err(StatusCode::TOO_MANY_REQUESTS) => {
                    return admission_limit_429("transfer concurrency limit reached");
                }
                Err(status) => return response(status),
            };
            let outbound = Request::from_parts(req_parts.clone(), next_body);
            let response_result = match (route.restored, route.branch) {
                (Some(restored), _) => {
                    client
                        .stream_restored_data(&identity, &restored, outbound, lease, deadline)
                        .await
                }
                (None, Some(selector)) => {
                    let access =
                        sandproof_controller_service::application::branching::BranchAccessIdentity {
                            parent: identity.clone(),
                            selector,
                        };
                    client
                        .stream_branch_data(&access, outbound, lease, deadline)
                        .await
                }
                (None, None) => {
                    client
                        .stream_data(&identity, outbound, lease, deadline)
                        .await
                }
            };
            if matches!(response_result, Err(TransportError::Rejected)) && is_user_data_request {
                // Concurrent host auto-pause fast-commit can reject an already-authorized
                // token with 401. Re-check session phase before surfacing 401 to the caller.
                let recheck = resolve_step(
                    Arc::clone(&self.routes),
                    self.hosts.clone(),
                    req_parts.headers.clone(),
                    token.clone(),
                )
                .await;
                let auto_pause_race = matches!(
                    recheck,
                    Ok(AuthorizeStep::NeedsGate {
                        phase,
                        auto_resume_enabled: true,
                        terminal_or_destroyed: false,
                        ..
                    }) if !matches!(
                        session_phase_to_auto_resume_kind(phase),
                        AutoResumePhaseKind::Terminal
                    )
                );
                if auto_pause_race {
                    if !retried_after_401 && let Some(saved) = replay_buf.as_ref() {
                        retried_after_401 = true;
                        let (new_ready, mut new_lease) = match self
                            .resolve_authorized(
                                &req_parts.headers,
                                &token,
                                is_user_data_request,
                                held_lease.take(),
                            )
                            .await
                        {
                            Ok(pair) => pair,
                            Err(rejection) => return rejection,
                        };
                        if new_lease.is_none() {
                            let Some(reacquired) = self.admission.try_acquire(class) else {
                                return admission_limit_429("request admission limit reached");
                            };
                            new_lease = Some(reacquired);
                        }
                        held_lease = new_lease;
                        ready = new_ready;
                        next_body = Body::from(saved.clone());
                        continue;
                    }
                    return service_unavailable_retry_after();
                }
            }
            let _keep_lease = held_lease;
            return finalize_dispatch_response(
                response_result,
                identity.accepted_version,
                refreshed_token.as_deref(),
            );
        }
    }
}

const MAX_REPLAYABLE_REQUEST_BODY_BYTES: usize = 64 * 1024;

async fn snapshot_replayable_body(
    headers: &HeaderMap,
    body: Body,
) -> Result<(Body, Option<axum::body::Bytes>), Response<Body>> {
    use axum::body::HttpBody as _;
    let hint = body.size_hint();
    if hint.exact() == Some(0) {
        return Ok((Body::empty(), Some(axum::body::Bytes::new())));
    }
    let content_len = headers
        .get(header::CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.parse::<usize>().ok());
    let small_bounded = hint
        .upper()
        .is_some_and(|n| n <= MAX_REPLAYABLE_REQUEST_BODY_BYTES as u64)
        || content_len.is_some_and(|n| n <= MAX_REPLAYABLE_REQUEST_BODY_BYTES);
    if !small_bounded {
        return Ok((body, None));
    }
    match axum::body::to_bytes(body, MAX_REPLAYABLE_REQUEST_BODY_BYTES).await {
        Ok(bytes) => Ok((Body::from(bytes.clone()), Some(bytes))),
        Err(_) => Err(response(StatusCode::PAYLOAD_TOO_LARGE)),
    }
}

fn finalize_dispatch_response(
    response_result: Result<Response<Body>, TransportError>,
    accepted_version: u64,
    refreshed_token: Option<&str>,
) -> Response<Body> {
    match response_result {
        Ok(mut response) => {
            if let Ok(version_value) = HeaderValue::from_str(&accepted_version.to_string()) {
                response.headers_mut().insert(
                    HeaderName::from_static(LIFECYCLE_VERSION_HEADER),
                    version_value,
                );
            }
            if let Some(token_value) =
                refreshed_token.and_then(|value| HeaderValue::from_str(value).ok())
            {
                response
                    .headers_mut()
                    .insert(HeaderName::from_static(ACCESS_TOKEN_HEADER), token_value);
            }
            response
        }
        Err(TransportError::Overloaded) => {
            admission_limit_429("host transport admission limit reached")
        }
        Err(TransportError::Rejected) => response(StatusCode::UNAUTHORIZED),
        Err(err) => {
            eprintln!("[sandproof-gateway] center_gateway_502 err={err:?}");
            response(StatusCode::BAD_GATEWAY)
        }
    }
}

#[cfg(test)]
#[path = "gateway/tests.rs"]
mod tests;

#[cfg(test)]
mod auto_resume_tests {
    use super::*;
    use crate::test_tls as tls;
    use sandproof_api::admission::RequestAdmissionLimits;
    use sandproof_internal::{
        ClientTls, DataReceiver, InternalClient, InternalServer, Limits, ReceiveError,
        RegisteredEndpoint, ServerTls,
    };
    use sandproof_protocol::lifecycle::{
        AuthenticatedCenterContext, CenterIdentity, LifecycleAccessIdentity, OperationKey,
    };
    use std::sync::atomic::{AtomicUsize, Ordering};
    use tokio::sync::Mutex as AsyncMutex;
    use tower::ServiceExt;

    use super::tests::wire;

    #[derive(Clone, Copy)]
    enum MockState {
        Unauthenticated,
        UnloadedDisabled,
        Terminal,
        UnloadedEnabled,
        Running { version: u64 },
    }

    struct MockRoutes {
        state: AsyncMutex<MockState>,
        notify: Arc<tokio::sync::Notify>,
        trigger_count: AtomicUsize,
        complete_on_trigger: bool,
    }

    impl MockRoutes {
        fn new(initial: MockState, complete_on_trigger: bool) -> Self {
            Self {
                state: AsyncMutex::new(initial),
                notify: Arc::new(tokio::sync::Notify::new()),
                trigger_count: AtomicUsize::new(0),
                complete_on_trigger,
            }
        }

        fn route_with_version(version: u64) -> DataRoute {
            DataRoute {
                restored: None,
                branch: None,
                identity: LifecycleAccessIdentity {
                    protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
                    center: CenterIdentity {
                        deployment: wire::node("host-a").deployment_id,
                        center: "center".try_into().unwrap(),
                    },
                    node: wire::node("host-a"),
                    session: "sandbox-auto-1".try_into().unwrap(),
                    operation: OperationKey {
                        deployment: wire::node("host-a").deployment_id,
                        owner: "1".try_into().unwrap(),
                        window: 2.try_into().unwrap(),
                        sequence: 1.try_into().unwrap(),
                    },
                    accepted_version: version,
                    incarnation: 2.try_into().unwrap(),
                },
                authorized_at_ms: 100,
                max_end_at_ms: 60_000,
            }
        }
    }

    impl DataRouteAuthorizer for MockRoutes {
        fn resolve(&self, _: &HeaderMap, _: &str) -> Result<DataRoute, PortError> {
            Err(PortError::NotFound)
        }

        fn resolve_or_wake(
            &self,
            _: &HeaderMap,
            token: &str,
        ) -> Result<DataRouteResolution, PortError> {
            if token == "invalid-token" {
                return Err(PortError::NotFound);
            }
            let state = *self.state.blocking_lock();
            let owner: TenantId = "1".try_into().unwrap();
            let session: SessionId = "sandbox-auto-1".try_into().unwrap();
            match state {
                MockState::Unauthenticated => Err(PortError::NotFound),
                MockState::UnloadedDisabled => Ok(DataRouteResolution::NeedsGate {
                    owner,
                    session,
                    phase: SessionPhase::Unloaded,
                    auto_resume_enabled: false,
                    terminal_or_destroyed: false,
                    current_version: 2,
                }),
                MockState::Terminal => Ok(DataRouteResolution::NeedsGate {
                    owner,
                    session,
                    phase: SessionPhase::Terminating,
                    auto_resume_enabled: true,
                    terminal_or_destroyed: true,
                    current_version: 2,
                }),
                MockState::UnloadedEnabled => Ok(DataRouteResolution::NeedsGate {
                    owner,
                    session,
                    phase: SessionPhase::Unloaded,
                    auto_resume_enabled: true,
                    terminal_or_destroyed: false,
                    current_version: 2,
                }),
                MockState::Running { version } => Ok(DataRouteResolution::Ready {
                    route: Box::new(Self::route_with_version(version)),
                    refreshed_token: Some(format!("refreshed-v{version}")),
                }),
            }
        }

        fn trigger_auto_resume(
            &self,
            _owner: &TenantId,
            _session: &SessionId,
            _expected_version: u64,
        ) -> Result<(), PortError> {
            let mut state = self.state.blocking_lock();
            if !matches!(*state, MockState::UnloadedEnabled) {
                return Err(PortError::Conflict);
            }
            self.trigger_count.fetch_add(1, Ordering::SeqCst);
            if self.complete_on_trigger {
                *state = MockState::Running { version: 3 };
                self.notify.notify_waiters();
            }
            Ok(())
        }

        fn wait_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
            Some(Arc::clone(&self.notify))
        }
    }

    struct OkDataReceiver;
    impl sandproof_internal::LifecycleReceiver for OkDataReceiver {
        async fn observe_resume(
            &self,
            _: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
            _: AuthenticatedCenterContext,
        ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }
    impl DataReceiver for OkDataReceiver {
        async fn receive_data(
            &self,
            _identity: LifecycleAccessIdentity,
            _context: AuthenticatedCenterContext,
            _request: Request<Body>,
        ) -> Response<Body> {
            Response::builder()
                .status(StatusCode::OK)
                .body(Body::from("ok"))
                .unwrap()
        }
    }
    impl sandproof_internal::template::ValidationReceiver for OkDataReceiver {
        async fn validation_evidence(
            &self,
            _: sandproof_internal::template::ValidationRequest,
            _: AuthenticatedCenterContext,
        ) -> Result<sandproof_internal::template::ValidationEvidence, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }
    impl sandproof_internal::cache::CacheReceiver for OkDataReceiver {
        async fn cache_template(
            &self,
            _: sandproof_internal::cache::CacheRequest,
        ) -> Result<sandproof_internal::cache::CacheAvailability, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }
    impl sandproof_internal::status::StatusReceiver for OkDataReceiver {
        async fn status(
            &self,
            _: sandproof_internal::status::StatusRequest,
        ) -> Result<sandproof_internal::status::HostStatus, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }

    fn test_limits() -> TransferLimits {
        TransferLimits {
            file_upload_bytes: 65_536,
            file_download_bytes: 65_536,
            command_input_bytes: 65_536,
            rpc_request_bytes: 65_536,
            rpc_response_bytes: 65_536,
            max_transfers: 32,
            max_transfers_per_vm: 16,
            control_reserve: 1,
            request_idle_seconds: 5,
            file_idle_seconds: 5,
            write_idle_seconds: 5,
        }
    }

    fn test_admission() -> Arc<RequestAdmission> {
        RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 32,
            control_reserve: 1,
        })
        .unwrap()
    }

    fn dummy_hosts() -> RegisteredHosts {
        let certs = tls::certificates();
        let tls = ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap();
        let node = wire::node("host-a");
        let client = InternalClient::new(
            tls,
            RegisteredEndpoint::new(
                "127.0.0.1:9".parse().unwrap(),
                "host.test".into(),
                node.clone(),
            )
            .unwrap(),
            Limits::new(16, Duration::from_secs(1), Duration::from_secs(1)).unwrap(),
        );
        RegisteredHosts::new(
            vec![crate::RegisteredHost {
                identity: node,
                client,
            }],
            tokio::runtime::Handle::current(),
        )
        .unwrap()
    }

    fn data_request(token: &str) -> Request<Body> {
        Request::builder()
            .version(axum::http::Version::HTTP_11)
            .method(axum::http::Method::GET)
            .uri("/files?path=/tmp/hello")
            .header("x-access-token", token)
            .body(Body::empty())
            .unwrap()
    }

    #[tokio::test]
    async fn gateway_rejects_unauthenticated_disabled_and_terminal_before_auto_resume() {
        for state in [
            MockState::Unauthenticated,
            MockState::UnloadedDisabled,
            MockState::Terminal,
        ] {
            let authorizer = Arc::new(MockRoutes::new(state, true));
            let router = gateway_router_with_wake_timeout(
                Arc::clone(&authorizer) as Arc<dyn DataRouteAuthorizer>,
                dummy_hosts(),
                test_admission(),
                test_limits(),
                Duration::from_millis(50),
            )
            .unwrap();
            let resp = router.oneshot(data_request("valid-token")).await.unwrap();
            assert_eq!(resp.status(), StatusCode::UNAUTHORIZED);
            assert_eq!(authorizer.trigger_count.load(Ordering::SeqCst), 0);
        }

        let authorizer = Arc::new(MockRoutes::new(MockState::UnloadedEnabled, true));
        let router = gateway_router_with_wake_timeout(
            Arc::clone(&authorizer) as Arc<dyn DataRouteAuthorizer>,
            dummy_hosts(),
            test_admission(),
            test_limits(),
            Duration::from_millis(50),
        )
        .unwrap();
        let resp = router.oneshot(data_request("invalid-token")).await.unwrap();
        assert_eq!(resp.status(), StatusCode::UNAUTHORIZED);
        assert_eq!(authorizer.trigger_count.load(Ordering::SeqCst), 0);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn gateway_wake_timeout_coalesces_ten_requests_and_returns_503_with_retry_after() {
        let authorizer = Arc::new(MockRoutes::new(MockState::UnloadedEnabled, false));
        let router = gateway_router_with_wake_timeout(
            Arc::clone(&authorizer) as Arc<dyn DataRouteAuthorizer>,
            dummy_hosts(),
            test_admission(),
            test_limits(),
            Duration::from_millis(40),
        )
        .unwrap();

        let barrier = Arc::new(tokio::sync::Barrier::new(10));
        let mut tasks = Vec::with_capacity(10);
        for _ in 0..10 {
            let app = router.clone();
            let barrier = Arc::clone(&barrier);
            tasks.push(tokio::spawn(async move {
                barrier.wait().await;
                app.oneshot(data_request("valid-token")).await.unwrap()
            }));
        }
        for task in tasks {
            let resp = task.await.unwrap();
            assert_eq!(resp.status(), StatusCode::SERVICE_UNAVAILABLE);
            assert_eq!(
                resp.headers()
                    .get(header::RETRY_AFTER)
                    .and_then(|v| v.to_str().ok()),
                Some("1")
            );
        }
        assert_eq!(authorizer.trigger_count.load(Ordering::SeqCst), 1);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn gateway_ten_way_auto_resume_forwards_and_sets_version_and_token_headers() {
        let certs = tls::certificates();
        let server_tls = ServerTls::new(
            certs.host.material(),
            vec![certs.ca.der().clone()],
            vec![certs.center.pin()],
        )
        .unwrap();
        let node = wire::node("host-a");
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let (stop_tx, stop_rx) = tokio::sync::oneshot::channel::<()>();
        let center_id = CenterIdentity {
            deployment: node.deployment_id.clone(),
            center: "center".try_into().unwrap(),
        };
        let server = InternalServer::new(
            server_tls,
            node.clone(),
            Limits::new(32, Duration::from_secs(2), Duration::from_secs(5)).unwrap(),
            OkDataReceiver,
        )
        .with_center_peer(
            sandproof_internal::lifecycle::CenterPeerRegistration::new(
                center_id,
                node.clone(),
                vec![certs.center.pin()],
            )
            .unwrap(),
        )
        .unwrap();
        let server_task = tokio::spawn(async move {
            let _ = server.serve(listener, stop_rx).await;
        });

        let client_tls = ClientTls::new(
            certs.center.material(),
            vec![certs.ca.der().clone()],
            vec![certs.host.pin()],
        )
        .unwrap();
        let client = InternalClient::new(
            client_tls,
            RegisteredEndpoint::new(addr, "host.test".into(), node.clone()).unwrap(),
            Limits::new(32, Duration::from_secs(2), Duration::from_secs(5)).unwrap(),
        );
        let hosts = RegisteredHosts::new(
            vec![crate::RegisteredHost {
                identity: node,
                client,
            }],
            tokio::runtime::Handle::current(),
        )
        .unwrap();

        let authorizer = Arc::new(MockRoutes::new(MockState::UnloadedEnabled, true));
        let router = gateway_router_with_wake_timeout(
            Arc::clone(&authorizer) as Arc<dyn DataRouteAuthorizer>,
            hosts,
            test_admission(),
            test_limits(),
            Duration::from_secs(2),
        )
        .unwrap();

        let barrier = Arc::new(tokio::sync::Barrier::new(10));
        let mut tasks = Vec::with_capacity(10);
        for _ in 0..10 {
            let app = router.clone();
            let barrier = Arc::clone(&barrier);
            tasks.push(tokio::spawn(async move {
                barrier.wait().await;
                app.oneshot(data_request("valid-token")).await.unwrap()
            }));
        }
        for task in tasks {
            let resp = task.await.unwrap();
            assert_eq!(resp.status(), StatusCode::OK);
            assert_eq!(
                resp.headers()
                    .get(LIFECYCLE_VERSION_HEADER)
                    .and_then(|v| v.to_str().ok()),
                Some("3")
            );
            assert_eq!(
                resp.headers()
                    .get(ACCESS_TOKEN_HEADER)
                    .and_then(|v| v.to_str().ok()),
                Some("refreshed-v3")
            );
        }
        assert_eq!(authorizer.trigger_count.load(Ordering::SeqCst), 1);

        let _ = stop_tx.send(());
        let _ = server_task.await;
    }

    #[tokio::test]
    async fn gateway_health_probes_do_not_wake_unloaded_sandbox() {
        for path in ["/health", "/health/"] {
            let authorizer = Arc::new(MockRoutes::new(MockState::UnloadedEnabled, true));
            let router = gateway_router_with_wake_timeout(
                Arc::clone(&authorizer) as Arc<dyn DataRouteAuthorizer>,
                dummy_hosts(),
                test_admission(),
                test_limits(),
                Duration::from_millis(50),
            )
            .unwrap();
            let req = Request::builder()
                .version(axum::http::Version::HTTP_11)
                .method(axum::http::Method::GET)
                .uri(path)
                .header("x-access-token", "valid-token")
                .body(Body::empty())
                .unwrap();
            let resp = router.oneshot(req).await.unwrap();
            let expected = if path == "/health" {
                StatusCode::UNAUTHORIZED
            } else {
                StatusCode::NOT_FOUND
            };
            assert_eq!(resp.status(), expected, "path={path}");
            assert_eq!(authorizer.trigger_count.load(Ordering::SeqCst), 0);
        }
    }

    struct ScriptedRoutes {
        state: AsyncMutex<MockState>,
        notify: Arc<tokio::sync::Notify>,
        trigger_result: Result<(), PortError>,
        trigger_count: AtomicUsize,
        leader_started: Arc<tokio::sync::Notify>,
        release_leader: Arc<tokio::sync::Notify>,
    }

    impl DataRouteAuthorizer for ScriptedRoutes {
        fn resolve(&self, _: &HeaderMap, _: &str) -> Result<DataRoute, PortError> {
            Err(PortError::NotFound)
        }

        fn resolve_or_wake(
            &self,
            _: &HeaderMap,
            _: &str,
        ) -> Result<DataRouteResolution, PortError> {
            let state = *self.state.blocking_lock();
            let owner: TenantId = "1".try_into().unwrap();
            let session: SessionId = "sandbox-auto-1".try_into().unwrap();
            match state {
                MockState::Unauthenticated => Err(PortError::NotFound),
                MockState::UnloadedEnabled => Ok(DataRouteResolution::NeedsGate {
                    owner,
                    session,
                    phase: SessionPhase::Unloaded,
                    auto_resume_enabled: true,
                    terminal_or_destroyed: false,
                    current_version: 2,
                }),
                MockState::Terminal => Ok(DataRouteResolution::NeedsGate {
                    owner,
                    session,
                    phase: SessionPhase::Terminating,
                    auto_resume_enabled: true,
                    terminal_or_destroyed: true,
                    current_version: 2,
                }),
                MockState::UnloadedDisabled => Ok(DataRouteResolution::NeedsGate {
                    owner,
                    session,
                    phase: SessionPhase::Unloaded,
                    auto_resume_enabled: false,
                    terminal_or_destroyed: false,
                    current_version: 2,
                }),
                MockState::Running { version } => Ok(DataRouteResolution::Ready {
                    route: Box::new(MockRoutes::route_with_version(version)),
                    refreshed_token: None,
                }),
            }
        }

        fn trigger_auto_resume(
            &self,
            _owner: &TenantId,
            _session: &SessionId,
            _expected_version: u64,
        ) -> Result<(), PortError> {
            self.trigger_count.fetch_add(1, Ordering::SeqCst);
            self.leader_started.notify_waiters();
            tokio::runtime::Handle::current().block_on(self.release_leader.notified());
            self.trigger_result
        }

        fn wait_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
            Some(Arc::clone(&self.notify))
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn gateway_cas_race_returns_503_and_leader_unauthorized_propagates_401() {
        // CAS race (PortError::Conflict) while still Unloaded returns 503 Retry-After: 1.
        let cas_routes = Arc::new(ScriptedRoutes {
            state: AsyncMutex::new(MockState::UnloadedEnabled),
            notify: Arc::new(tokio::sync::Notify::new()),
            trigger_result: Err(PortError::Conflict),
            trigger_count: AtomicUsize::new(0),
            leader_started: Arc::new(tokio::sync::Notify::new()),
            release_leader: Arc::new(tokio::sync::Notify::new()),
        });
        let router = gateway_router_with_wake_timeout(
            Arc::clone(&cas_routes) as Arc<dyn DataRouteAuthorizer>,
            dummy_hosts(),
            test_admission(),
            test_limits(),
            Duration::from_millis(500),
        )
        .unwrap();
        let release = Arc::clone(&cas_routes.release_leader);
        let started = Arc::clone(&cas_routes.leader_started);
        let leader = {
            let app = router.clone();
            tokio::spawn(async move { app.oneshot(data_request("valid-token")).await.unwrap() })
        };
        started.notified().await;
        let follower = {
            let app = router.clone();
            tokio::spawn(async move { app.oneshot(data_request("valid-token")).await.unwrap() })
        };
        tokio::time::sleep(Duration::from_millis(20)).await;
        release.notify_waiters();
        for resp in [leader.await.unwrap(), follower.await.unwrap()] {
            assert_eq!(resp.status(), StatusCode::SERVICE_UNAVAILABLE);
            assert_eq!(
                resp.headers()
                    .get(header::RETRY_AFTER)
                    .and_then(|v| v.to_str().ok()),
                Some("1")
            );
        }
        assert_eq!(cas_routes.trigger_count.load(Ordering::SeqCst), 1);

        // Leader permanent rejection (NotFound) propagates 401 directly to followers.
        let unauth_routes = Arc::new(ScriptedRoutes {
            state: AsyncMutex::new(MockState::UnloadedEnabled),
            notify: Arc::new(tokio::sync::Notify::new()),
            trigger_result: Err(PortError::NotFound),
            trigger_count: AtomicUsize::new(0),
            leader_started: Arc::new(tokio::sync::Notify::new()),
            release_leader: Arc::new(tokio::sync::Notify::new()),
        });
        let router = gateway_router_with_wake_timeout(
            Arc::clone(&unauth_routes) as Arc<dyn DataRouteAuthorizer>,
            dummy_hosts(),
            test_admission(),
            test_limits(),
            Duration::from_millis(500),
        )
        .unwrap();
        let release = Arc::clone(&unauth_routes.release_leader);
        let started = Arc::clone(&unauth_routes.leader_started);
        let leader = {
            let app = router.clone();
            tokio::spawn(async move { app.oneshot(data_request("valid-token")).await.unwrap() })
        };
        started.notified().await;
        let follower = {
            let app = router.clone();
            tokio::spawn(async move { app.oneshot(data_request("valid-token")).await.unwrap() })
        };
        tokio::time::sleep(Duration::from_millis(20)).await;
        release.notify_waiters();
        assert_eq!(leader.await.unwrap().status(), StatusCode::UNAUTHORIZED);
        assert_eq!(follower.await.unwrap().status(), StatusCode::UNAUTHORIZED);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn gateway_dropped_leader_guard_wakes_follower_with_503_retry_after() {
        let wake_map = Arc::new(SingleflightWakeMap::new());
        let session: SessionId = "sandbox-drop".try_into().unwrap();
        let WakeGateOutcome::StartLeader(guard) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected leader");
        };
        let WakeGateOutcome::JoinFollower(rx) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected follower");
        };
        let gateway = Gateway {
            routes: Arc::new(MockRoutes::new(MockState::UnloadedEnabled, false)),
            hosts: dummy_hosts(),
            admission: test_admission(),
            transfers: TransferBudget::new(test_limits()).unwrap(),
            limits: test_limits(),
            wake_map: Arc::clone(&wake_map),
            wake_timeout: Duration::from_secs(2),
        };
        let started = tokio::time::Instant::now();
        let follower = tokio::spawn(async move {
            gateway
                .wait_for_follower(rx, tokio::time::Instant::now() + Duration::from_secs(2))
                .await
        });
        tokio::time::sleep(Duration::from_millis(20)).await;
        drop(guard);
        assert!(
            matches!(follower.await.unwrap(), Ok(false)),
            "dropped leader guard must wake follower with Ok(false) so resolve_authorized re-checks Redis phase"
        );
        assert!(started.elapsed() < Duration::from_millis(500));

        // Verify resolve_authorized converts dropped-leader Ok(false) into 503 Retry-After: 1
        // when the session is still Unloaded (not yet Resuming).
        let WakeGateOutcome::StartLeader(g2) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected leader");
        };
        let gateway2 = Gateway {
            routes: Arc::new(MockRoutes::new(MockState::UnloadedEnabled, false)),
            hosts: dummy_hosts(),
            admission: test_admission(),
            transfers: TransferBudget::new(test_limits()).unwrap(),
            limits: test_limits(),
            wake_map: Arc::clone(&wake_map),
            wake_timeout: Duration::from_secs(2),
        };
        let f2 = tokio::spawn(async move {
            gateway2
                .resolve_authorized(&HeaderMap::new(), "valid-token", true, None)
                .await
        });
        tokio::time::sleep(Duration::from_millis(20)).await;
        drop(g2);
        let resp = f2
            .await
            .unwrap()
            .err()
            .expect("Unloaded after dropped leader must return 503");
        assert_eq!(resp.status(), StatusCode::SERVICE_UNAVAILABLE);
        assert_eq!(
            resp.headers()
                .get(header::RETRY_AFTER)
                .and_then(|v| v.to_str().ok()),
            Some("1")
        );
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn gateway_renewing_phase_sleeps_instead_of_hot_spinning() {
        struct RenewingRoutes {
            phase: AsyncMutex<SessionPhase>,
            notify: Arc<tokio::sync::Notify>,
            resolve_calls: AtomicUsize,
        }

        impl DataRouteAuthorizer for RenewingRoutes {
            fn resolve(&self, _: &HeaderMap, _: &str) -> Result<DataRoute, PortError> {
                Err(PortError::NotFound)
            }

            fn resolve_or_wake(
                &self,
                _: &HeaderMap,
                _: &str,
            ) -> Result<DataRouteResolution, PortError> {
                self.resolve_calls.fetch_add(1, Ordering::SeqCst);
                let phase = *self.phase.blocking_lock();
                match phase {
                    SessionPhase::Running => Ok(DataRouteResolution::Ready {
                        route: Box::new(MockRoutes::route_with_version(2)),
                        refreshed_token: None,
                    }),
                    other => Ok(DataRouteResolution::NeedsGate {
                        owner: "1".try_into().unwrap(),
                        session: "sandbox-renew-1".try_into().unwrap(),
                        phase: other,
                        auto_resume_enabled: true,
                        terminal_or_destroyed: false,
                        current_version: 2,
                    }),
                }
            }

            fn wait_notify(&self) -> Option<Arc<tokio::sync::Notify>> {
                Some(Arc::clone(&self.notify))
            }
        }

        let routes = Arc::new(RenewingRoutes {
            phase: AsyncMutex::new(SessionPhase::Renewing),
            notify: Arc::new(tokio::sync::Notify::new()),
            resolve_calls: AtomicUsize::new(0),
        });
        let gateway = Arc::new(Gateway {
            routes: Arc::clone(&routes) as Arc<dyn DataRouteAuthorizer>,
            hosts: dummy_hosts(),
            admission: test_admission(),
            transfers: TransferBudget::new(test_limits()).unwrap(),
            limits: test_limits(),
            wake_map: Arc::new(SingleflightWakeMap::new()),
            wake_timeout: Duration::from_secs(2),
        });

        let flipper = {
            let routes = Arc::clone(&routes);
            tokio::spawn(async move {
                tokio::time::sleep(Duration::from_millis(100)).await;
                *routes.phase.lock().await = SessionPhase::Running;
                routes.notify.notify_waiters();
            })
        };

        let (ready, _lease) = gateway
            .resolve_authorized(&HeaderMap::new(), "valid-token", true, None)
            .await
            .expect("should resolve once Renewing transitions to Running");
        flipper.await.unwrap();
        assert_eq!(ready.route.identity.accepted_version, 2);
        let calls = routes.resolve_calls.load(Ordering::SeqCst);
        assert!(
            calls <= 6,
            "expected bounded resolve_step calls while Renewing (~50ms sleep step), got {calls}"
        );
    }

    #[tokio::test]
    async fn gateway_admission_limit_returns_structured_json_429() {
        let admission = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let held = admission.try_acquire(RequestClass::Ordinary).unwrap();

        let authorizer = Arc::new(MockRoutes::new(MockState::Running { version: 2 }, true));
        let router = gateway_router_with_wake_timeout(
            authorizer,
            dummy_hosts(),
            Arc::clone(&admission),
            test_limits(),
            Duration::from_millis(50),
        )
        .unwrap();
        let resp = router.oneshot(data_request("valid-token")).await.unwrap();
        drop(held);

        assert_eq!(resp.status(), StatusCode::TOO_MANY_REQUESTS);
        assert_eq!(
            resp.headers()
                .get(header::CONTENT_TYPE)
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        let bytes = axum::body::to_bytes(resp.into_body(), 4096).await.unwrap();
        let body: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(body["code"], 429);
        assert_eq!(body["reason"], "request_admission_limit");
        assert!(body["message"].as_str().is_some_and(|m| !m.is_empty()));
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn follower_keeps_waiting_when_wake_leader_disconnects_after_resuming_committed() {
        struct ResumingRoutes {
            phase: AsyncMutex<SessionPhase>,
            notify: Arc<tokio::sync::Notify>,
            resolve_calls: AtomicUsize,
        }

        impl DataRouteAuthorizer for ResumingRoutes {
            fn resolve(&self, _: &HeaderMap, _: &str) -> Result<DataRoute, PortError> {
                Err(PortError::NotFound)
            }
            fn resolve_or_wake(
                &self,
                _: &HeaderMap,
                _: &str,
            ) -> Result<DataRouteResolution, PortError> {
                self.resolve_calls.fetch_add(1, Ordering::SeqCst);
                let phase = *self.phase.blocking_lock();
                match phase {
                    SessionPhase::Running => Ok(DataRouteResolution::Ready {
                        route: Box::new(MockRoutes::route_with_version(2)),
                        refreshed_token: None,
                    }),
                    other => Ok(DataRouteResolution::NeedsGate {
                        owner: "1".try_into().unwrap(),
                        session: "sandbox-auto-1".try_into().unwrap(),
                        phase: other,
                        auto_resume_enabled: true,
                        terminal_or_destroyed: false,
                        current_version: 2,
                    }),
                }
            }
            fn wait_session_notify(&self, _: &SessionId) -> Option<Arc<tokio::sync::Notify>> {
                Some(Arc::clone(&self.notify))
            }
        }

        let routes = Arc::new(ResumingRoutes {
            phase: AsyncMutex::new(SessionPhase::Unloaded),
            notify: Arc::new(tokio::sync::Notify::new()),
            resolve_calls: AtomicUsize::new(0),
        });
        let wake_map = Arc::new(SingleflightWakeMap::new());
        let session: SessionId = "sandbox-auto-1".try_into().unwrap();
        let WakeGateOutcome::StartLeader(leader_guard) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected leader guard");
        };

        let gateway = Arc::new(Gateway {
            routes: Arc::clone(&routes) as Arc<dyn DataRouteAuthorizer>,
            hosts: dummy_hosts(),
            admission: test_admission(),
            transfers: TransferBudget::new(test_limits()).unwrap(),
            limits: test_limits(),
            wake_map,
            wake_timeout: Duration::from_secs(2),
        });

        let task = {
            let routes = Arc::clone(&routes);
            tokio::spawn(async move {
                tokio::time::sleep(Duration::from_millis(40)).await;
                // Leader committed Resuming, then disconnected (drops guard -> WakeStatus::Failed).
                *routes.phase.lock().await = SessionPhase::Resuming;
                drop(leader_guard);
                tokio::time::sleep(Duration::from_millis(60)).await;
                *routes.phase.lock().await = SessionPhase::Running;
                routes.notify.notify_waiters();
            })
        };

        let (ready, _lease) = gateway
            .resolve_authorized(&HeaderMap::new(), "valid-token", true, None)
            .await
            .expect(
                "follower must keep waiting after leader disconnect once Resuming is committed",
            );
        task.await.unwrap();
        assert_eq!(ready.route.identity.accepted_version, 2);
    }

    #[tokio::test]
    async fn gateway_wake_wait_releases_ordinary_admission_permit() {
        let admission = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let routes = Arc::new(MockRoutes::new(MockState::UnloadedEnabled, false));
        let gateway = Arc::new(Gateway {
            routes: Arc::clone(&routes) as Arc<dyn DataRouteAuthorizer>,
            hosts: dummy_hosts(),
            admission: Arc::clone(&admission),
            transfers: TransferBudget::new(test_limits()).unwrap(),
            limits: test_limits(),
            wake_map: Arc::new(SingleflightWakeMap::new()),
            wake_timeout: Duration::from_secs(2),
        });

        // Acquire the sole Ordinary permit and pass it into resolve_authorized.
        let initial_permit = admission.try_acquire(RequestClass::Ordinary).unwrap();
        assert!(admission.try_acquire(RequestClass::Ordinary).is_none());

        let gw = Arc::clone(&gateway);
        let waiter = tokio::spawn(async move {
            gw.resolve_authorized(&HeaderMap::new(), "valid-token", true, Some(initial_permit))
                .await
        });

        // Give resolve_authorized time to enter NeedsGate and drop the Ordinary permit.
        tokio::time::sleep(Duration::from_millis(60)).await;
        let other = admission.try_acquire(RequestClass::Ordinary);
        assert!(
            other.is_some(),
            "Ordinary permit must be released while waiting for auto-resume wake"
        );
        drop(other);

        // Complete the wake and verify waiter resolves cleanly.
        *routes.state.lock().await = MockState::Running { version: 2 };
        routes.notify.notify_waiters();
        let (ready, _) = waiter.await.unwrap().expect("waiter should succeed");
        assert_eq!(ready.route.identity.accepted_version, 2);
    }
}
