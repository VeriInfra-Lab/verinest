//! Current lifecycle route bound to the original post-TLS peer value.
use super::{
    BodyExt, Bytes, CertificatePin, Full, Incoming, LifecycleReceiver, Limited, Method,
    ReceiveError, Request, Response, StatusCode, ValidationReceiver, json_response, response,
};
use crate::checkpoint_preparation::{BODY_BYTES as PREPARATION_BODY_BYTES, PreparationCall};
use crate::frozen_lifecycle::{BODY_BYTES as FROZEN_BYTES, FrozenLifecycleCall};
use crate::lifecycle::{CREATE_OBSERVATION_BODY_BYTES, CenterPeerRegistration, REQUEST_BODY_BYTES};
use http_body_util::Collected;
use sandproof_controller_service::application::branching::BranchResumeCleanup;
use sandproof_controller_service::application::branching::{
    BRANCH_CONTROL_BODY_BYTES, BranchControlRequest,
    historical::{HISTORICAL_PREPARE_BYTES, HistoricalPrepareCall},
};
use sandproof_protocol::lifecycle::{AcceptedLifecycleIntent, RecordedLifecycleIntent};

#[derive(Clone, Copy)]
pub(super) enum Call {
    Record,
    CreateObservation,
    ResumeObservation,
    UnloadObservation,
    TerminalObservation,
    Confirm,
    Close,
    Validation,
    RenewalConfirm,
    BranchControl,
    SaveCheckpoint,
    RestoreCheckpointPhase,
    RestoreCheckpoint,
    ActivateRestore,
    HistoricalPrepare,
    CheckpointRetirement,
    FrozenLifecycle,
    BranchResumeCleanup,
    CheckpointPreparation,
    Promote,
    PromoteQuery,
}

impl Call {
    const fn body_limit(self) -> usize {
        match self {
            Self::RestoreCheckpointPhase | Self::RestoreCheckpoint | Self::ActivateRestore => {
                crate::checkpoint_restore::BODY_BYTES
            }
            Self::SaveCheckpoint => sandproof_protocol::checkpoint::host::SAVE_BODY_BYTES,
            Self::HistoricalPrepare => HISTORICAL_PREPARE_BYTES,
            Self::BranchControl => BRANCH_CONTROL_BODY_BYTES,
            Self::CheckpointRetirement => crate::checkpoint_retirement::BODY_BYTES,
            Self::FrozenLifecycle => FROZEN_BYTES,
            Self::BranchResumeCleanup => crate::branch_resume_cleanup::BODY_BYTES,
            Self::CheckpointPreparation => PREPARATION_BODY_BYTES,
            Self::Promote => sandproof_protocol::lifecycle::PROMOTE_BODY_BYTES,
            Self::PromoteQuery => sandproof_protocol::lifecycle::PROMOTE_QUERY_BODY_BYTES,
            Self::Validation => crate::template::VALIDATION_REQUEST_BODY_BYTES,
            Self::RenewalConfirm => sandproof_protocol::lifecycle::RENEWAL_CONFIRMATION_BODY_BYTES,
            Self::Confirm | Self::Close => {
                sandproof_protocol::lifecycle::TERMINAL_RESULT_BODY_BYTES
            }
            _ => REQUEST_BODY_BYTES,
        }
    }
}

const WAIT_MS_HEADER: &str = "x-sandproof-wait-ms";
const MAX_WAIT_MS: u64 = 10_000;

fn extract_wait_ms(
    headers: &hyper::HeaderMap,
    request_timeout: std::time::Duration,
) -> Result<u64, StatusCode> {
    let mut values = headers.get_all(WAIT_MS_HEADER).iter();
    let Some(first) = values.next() else {
        return Ok(0);
    };
    if values.next().is_some() {
        return Err(StatusCode::BAD_REQUEST);
    }
    let Ok(raw) = first.to_str() else {
        return Err(StatusCode::BAD_REQUEST);
    };
    if raw.is_empty() || !raw.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(StatusCode::BAD_REQUEST);
    }
    let parsed = raw.parse::<u64>().map_err(|_| StatusCode::BAD_REQUEST)?;
    let max_server_wait_ms = u64::try_from(request_timeout.as_millis())
        .unwrap_or(u64::MAX)
        .saturating_sub(250)
        .min(MAX_WAIT_MS);
    Ok(parsed.min(MAX_WAIT_MS).min(max_server_wait_ms))
}

pub(super) async fn respond<H: LifecycleReceiver + ValidationReceiver>(
    request: Request<Incoming>,
    peer: CertificatePin,
    registration: Option<&CenterPeerRegistration>,
    handler: &H,
    call: Call,
    request_timeout: std::time::Duration,
) -> Response<Full<Bytes>> {
    let Some(registration) = registration else {
        return response(StatusCode::NOT_FOUND, Bytes::new());
    };
    let Ok(context) = registration.context_for_verified_peer(peer) else {
        return response(StatusCode::UNAUTHORIZED, Bytes::new());
    };
    let wait_ms = match extract_wait_ms(request.headers(), request_timeout) {
        Ok(wait_ms) => wait_ms,
        Err(status) => return response(status, Bytes::new()),
    };
    let body = match read_command(request, call.body_limit()).await {
        Ok(body) => body,
        Err(status) => return response(status, Bytes::new()),
    };
    if matches!(call, Call::RestoreCheckpointPhase) {
        return checkpoint_restore_phase(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::RestoreCheckpoint) {
        return checkpoint_restore(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::ActivateRestore) {
        return activate_restore(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::SaveCheckpoint) {
        return checkpoint_command(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::HistoricalPrepare) {
        return historical_prepare(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::BranchControl) {
        return branch_command(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::CheckpointRetirement) {
        return checkpoint_retirement(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::FrozenLifecycle) {
        return frozen_lifecycle(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::BranchResumeCleanup) {
        return branch_resume_cleanup(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::CheckpointPreparation) {
        return checkpoint_preparation(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::Promote) {
        return promote_command(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::PromoteQuery) {
        return promote_query(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::Validation) {
        return super::validation_evidence(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::RenewalConfirm) {
        return renewal_command(&body.to_bytes(), context, handler).await;
    }
    if matches!(call, Call::Confirm | Call::Close) {
        return terminal_command(&body.to_bytes(), context, handler, call).await;
    }
    let body = body.to_bytes();
    if matches!(call, Call::CreateObservation) {
        return create_observation(&body, context, handler, wait_ms).await;
    }
    let intent = match decode_intent(&body, &context) {
        Ok(intent) => intent,
        Err(status) => return response(status, Bytes::new()),
    };
    if matches!(call, Call::ResumeObservation) {
        return resume_observation(intent, context, handler, wait_ms).await;
    }
    if matches!(call, Call::UnloadObservation) {
        return unload_observation(intent, context, handler, wait_ms).await;
    }
    if matches!(call, Call::TerminalObservation) {
        return match handler
            .observe_terminal_wait(intent.clone(), context, wait_ms)
            .await
        {
            Ok(view) if view.matches_request(&intent) => json_response(&view, REQUEST_BODY_BYTES),
            Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
            Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
                response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
            }
        };
    }
    let received = handler.record_lifecycle(intent.clone(), context).await;
    match record_reply(&intent, received) {
        Ok(recorded) => json_response(&recorded, REQUEST_BODY_BYTES),
        Err(RecordReplyError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Err(RecordReplyError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

fn decode_intent(
    body: &[u8],
    context: &sandproof_protocol::lifecycle::AuthenticatedCenterContext,
) -> Result<AcceptedLifecycleIntent, StatusCode> {
    use crate::lifecycle::AcceptedBodyError;
    crate::lifecycle::decode_accepted_with(body, context, |input| {
        serde_json::from_slice::<AcceptedLifecycleIntent>(input)
    })
    .map_err(|error| match error {
        AcceptedBodyError::InvalidJson => StatusCode::BAD_REQUEST,
        AcceptedBodyError::InvalidIntent => StatusCode::CONFLICT,
    })
}

async fn create_observation(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &impl LifecycleReceiver,
    wait_ms: u64,
) -> Response<Full<Bytes>> {
    if let Ok(request) =
        serde_json::from_slice::<crate::lifecycle::CheckpointCreateObservationRequest>(body)
    {
        return checkpoint_create_observation(request, context, handler).await;
    }
    let intent = match decode_intent(body, &context) {
        Ok(intent) => intent,
        Err(status) => return response(status, Bytes::new()),
    };
    match handler
        .observe_create_wait(intent.clone(), context, wait_ms)
        .await
    {
        Ok(view) if view.matches_request(&intent) => {
            json_response(&view, CREATE_OBSERVATION_BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn checkpoint_create_observation(
    request: crate::lifecycle::CheckpointCreateObservationRequest,
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &impl LifecycleReceiver,
) -> Response<Full<Bytes>> {
    if request.original.validate(&context).is_err() {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    let expected = request.original.clone();
    let selected = request.selected.clone();
    match handler.observe_checkpoint_create(request, context).await {
        Ok(view) if view.matches_request(&expected) => json_response(
            &crate::lifecycle::CheckpointCreateObservationReply { view, selected },
            CREATE_OBSERVATION_BODY_BYTES,
        ),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn read_command(
    request: Request<Incoming>,
    limit: usize,
) -> Result<Collected<Bytes>, StatusCode> {
    if request.uri().query().is_some() {
        return Err(StatusCode::NOT_FOUND);
    }
    if request.method() != Method::POST {
        return Err(StatusCode::METHOD_NOT_ALLOWED);
    }
    if request
        .headers()
        .get(hyper::header::CONTENT_TYPE)
        .map(hyper::header::HeaderValue::as_bytes)
        != Some(b"application/json")
        || request
            .headers()
            .contains_key(hyper::header::CONTENT_ENCODING)
    {
        return Err(StatusCode::UNSUPPORTED_MEDIA_TYPE);
    }
    if request
        .headers()
        .get(hyper::header::CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok())
        .and_then(|v| v.parse::<u64>().ok())
        .is_some_and(|length| length > limit as u64)
    {
        return Err(StatusCode::PAYLOAD_TOO_LARGE);
    }
    Limited::new(request.into_body(), limit)
        .collect()
        .await
        .map_err(|_| StatusCode::BAD_REQUEST)
}

async fn historical_prepare<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    let Ok(command) = serde_json::from_slice::<HistoricalPrepareCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !command.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.historical_prepare(command.clone(), context).await {
        Ok(reply) if reply.matches(&command) => json_response(&reply, HISTORICAL_PREPARE_BYTES),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn checkpoint_restore_phase<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use crate::checkpoint_restore::{BODY_BYTES, RestorePhaseCall};
    let Ok(call) = serde_json::from_slice::<RestorePhaseCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler
        .checkpoint_restore_phase(call.clone(), context)
        .await
    {
        Ok(reply) if reply.as_ref().is_none_or(|value| call.accepts(value)) => {
            json_response(&reply, BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn checkpoint_restore<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use crate::checkpoint_restore::{BODY_BYTES, RestorePreparationCall};
    let Ok(call) = serde_json::from_slice::<RestorePreparationCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.checkpoint_restore(call.clone(), context).await {
        Ok(reply) if reply.as_ref().is_none_or(|value| call.accepts(value)) => {
            json_response(&reply, BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn activate_restore<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use crate::checkpoint_restore::{BODY_BYTES, RestoreActivationCall};
    let Ok(call) = serde_json::from_slice::<RestoreActivationCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.matches_node(context.expected_node())
        || call.permit.dispatch.carrier.validate(&context).is_err()
    {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler
        .checkpoint_restore_activation(call.clone(), context)
        .await
    {
        Ok(reply) if reply.as_ref().is_none_or(|value| call.accepts(value)) => {
            json_response(&reply, BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        _ => response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new()),
    }
}

async fn checkpoint_retirement<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use crate::checkpoint_retirement::{BODY_BYTES, CheckpointMaterialRetirement};
    let Ok(permit) = serde_json::from_slice::<CheckpointMaterialRetirement>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if &permit.host != context.expected_node()
        || permit.saving_operation.deployment != permit.host.deployment_id
    {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.checkpoint_retirement(permit.clone(), context).await {
        Ok(receipt)
            if receipt
                .as_ref()
                .is_none_or(|value| value.retirement == permit) =>
        {
            json_response(&receipt, BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn frozen_lifecycle<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    let Ok(call) = serde_json::from_slice::<FrozenLifecycleCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.frozen_lifecycle(call.clone(), context).await {
        Ok(reply) if reply.matches(&call) => json_response(&reply, FROZEN_BYTES),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn branch_resume_cleanup<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    let Ok(work) = serde_json::from_slice::<BranchResumeCleanup>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if work.resume.validate(&context).is_err() {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.branch_resume_cleanup(work.clone(), context).await {
        Ok(reply) if reply.as_ref().is_none_or(|receipt| receipt.cleanup == work) => {
            json_response(&reply, crate::branch_resume_cleanup::BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn checkpoint_preparation<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    let Ok(call) = serde_json::from_slice::<PreparationCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.checkpoint_preparation(call.clone(), context).await {
        Ok(reply) if reply.matches(&call) => json_response(&reply, PREPARATION_BODY_BYTES),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn branch_command<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    let Ok(command) = serde_json::from_slice::<BranchControlRequest>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !command.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.branch_control(command.clone(), context).await {
        Ok(reply) if reply.matches(&command) => json_response(&reply, BRANCH_CONTROL_BODY_BYTES),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

// Preserve the complete receipt with the original transport classifications.
// A matching value is not authorization or evidence of durable effects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RecordReplyError {
    Conflict,
    Unavailable,
}

pub(super) fn record_reply(
    intent: &AcceptedLifecycleIntent,
    received: Result<RecordedLifecycleIntent, ReceiveError>,
) -> Result<RecordedLifecycleIntent, RecordReplyError> {
    match received {
        Ok(recorded) if recorded.matches(intent) => Ok(recorded),
        Err(ReceiveError::Conflict) => Err(RecordReplyError::Conflict),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            Err(RecordReplyError::Unavailable)
        }
    }
}

async fn unload_observation<H: LifecycleReceiver>(
    intent: AcceptedLifecycleIntent,
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
    wait_ms: u64,
) -> Response<Full<Bytes>> {
    match handler
        .observe_unload_wait(intent.clone(), context, wait_ms)
        .await
    {
        Ok(view) if view.matches_request(&intent) => json_response(
            &view,
            sandproof_protocol::lifecycle::TERMINAL_RESULT_BODY_BYTES,
        ),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn resume_observation<H: LifecycleReceiver>(
    intent: AcceptedLifecycleIntent,
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
    wait_ms: u64,
) -> Response<Full<Bytes>> {
    match handler
        .observe_resume_wait(intent.clone(), context, wait_ms)
        .await
    {
        Ok(view) if view.matches_request(&intent) => {
            json_response(&view, crate::lifecycle::RESUME_OBSERVATION_BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn renewal_command<H: LifecycleReceiver>(
    bytes: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use sandproof_protocol::lifecycle::{RENEWAL_CONFIRMATION_BODY_BYTES, RenewalConfirmation};
    let Ok(result) = serde_json::from_slice::<RenewalConfirmation>(bytes) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if result.request.validate(&context).is_err() || !result.is_sdk_renewal() {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.confirm_renewal(result.clone(), context).await {
        Ok(ack) if ack.matches(&result) => json_response(&ack, RENEWAL_CONFIRMATION_BODY_BYTES),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn terminal_command<H: LifecycleReceiver>(
    bytes: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
    call: Call,
) -> Response<Full<Bytes>> {
    use sandproof_protocol::lifecycle::{
        LifecycleWindowClose, TERMINAL_RESULT_BODY_BYTES, TerminalLifecycleObservation,
        TerminalStatus,
    };
    if matches!(call, Call::Confirm) {
        let Ok(result) = serde_json::from_slice::<TerminalLifecycleObservation>(bytes) else {
            return response(StatusCode::BAD_REQUEST, Bytes::new());
        };
        if result.request.validate(&context).is_err()
            || result.status != TerminalStatus::Cleaned
            || !result.matches_request(&result.request)
        {
            return response(StatusCode::CONFLICT, Bytes::new());
        }
        return match handler.confirm_terminal(result.clone(), context).await {
            Ok(ack) if ack.matches(&result) => json_response(&ack, TERMINAL_RESULT_BODY_BYTES),
            Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
            Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
                response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
            }
        };
    }
    let Ok(request) = serde_json::from_slice::<LifecycleWindowClose>(bytes) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if request.terminal.request.validate(&context).is_err() || !request.is_terminal_result() {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.close_window(request.clone(), context).await {
        Ok(ack) if ack.matches(&request) => json_response(&ack, TERMINAL_RESULT_BODY_BYTES),
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn checkpoint_command<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use sandproof_protocol::checkpoint::host::{SAVE_BODY_BYTES, SaveCall};
    let Ok(call) = serde_json::from_slice::<SaveCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.dispatch.valid() || call.dispatch.parent.validate(&context).is_err() {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    let intent = call.dispatch.intent.clone();
    match handler.checkpoint_save_outcome(call, context).await {
        Ok(reply) if reply.as_ref().is_none_or(|r| r.matches(&intent)) => {
            json_response(&reply, SAVE_BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn promote_command<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use crate::promote::{HostPromoteCall, HostPromoteReply};
    use sandproof_protocol::lifecycle::PROMOTE_QUERY_BODY_BYTES;
    let Ok(call) = serde_json::from_slice::<HostPromoteCall>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !call.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.promote_lifecycle(call.clone(), context).await {
        Ok(reply @ HostPromoteReply { .. }) if reply.matches_call(&call) => {
            json_response(&reply, PROMOTE_QUERY_BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

async fn promote_query<H: LifecycleReceiver>(
    body: &[u8],
    context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    handler: &H,
) -> Response<Full<Bytes>> {
    use crate::promote::{HostPromoteQuery, HostPromoteReply};
    use sandproof_protocol::lifecycle::PROMOTE_QUERY_BODY_BYTES;
    let Ok(query) = serde_json::from_slice::<HostPromoteQuery>(body) else {
        return response(StatusCode::BAD_REQUEST, Bytes::new());
    };
    if !query.valid_for(&context) {
        return response(StatusCode::CONFLICT, Bytes::new());
    }
    match handler.query_promote(query.clone(), context).await {
        Ok(reply @ HostPromoteReply { .. }) if reply.matches_query(&query) => {
            json_response(&reply, PROMOTE_QUERY_BODY_BYTES)
        }
        Err(ReceiveError::Conflict) => response(StatusCode::CONFLICT, Bytes::new()),
        Ok(_) | Err(ReceiveError::Capacity | ReceiveError::Unavailable) => {
            response(StatusCode::SERVICE_UNAVAILABLE, Bytes::new())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{CacheAvailability, CacheReceiver, CacheRequest};
    use crate::diagnostic::RejectTemplateCache;
    use crate::status::{HostStatus, StatusReceiver, StatusRequest};
    use crate::template::{ValidationEvidence, ValidationReceiver, ValidationRequest};
    use crate::{
        CertificatePin, ClientTls, DataReceiver, InternalClient, InternalServer, Limits,
        RegisteredEndpoint, ServerTls, TlsIdentity,
    };
    use axum::body::Body;
    use hyper::header::HeaderValue;
    use rcgen::{
        BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, Issuer,
        KeyPair, KeyUsagePurpose,
    };
    use rustls::pki_types::PrivatePkcs8KeyDer;
    use sandproof_protocol::internal::NodeIdentity;
    use sandproof_protocol::lifecycle::{
        AcceptedLifecycleIntent, AuthenticatedCenterContext, CenterIdentity, CreateObservation,
        CurrentCreateReadiness, CurrentResumeReadiness, ExpectedSession, LifecycleAccessIdentity,
        LifecycleOperation, LifecycleRequest, OperationBinding, OperationKey, ResumeObservation,
        RetentionBinding, TerminalLifecycleObservation, TerminalStatus, UnloadObservation,
        UnloadOutcome,
    };
    use std::sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    };
    use std::time::{Duration, Instant};
    use tokio::net::TcpListener;
    use tokio::sync::{Notify, oneshot};

    #[test]
    fn extract_wait_ms_validates_clamps_and_rejects_malformed() {
        let long_timeout = Duration::from_secs(30);
        let empty = hyper::HeaderMap::new();
        assert_eq!(extract_wait_ms(&empty, long_timeout), Ok(0));

        for (raw, expected) in [("0", 0), ("250", 250), ("10000", 10_000), ("99999", 10_000)] {
            let mut headers = hyper::HeaderMap::new();
            headers.insert(WAIT_MS_HEADER, HeaderValue::from_static(raw));
            assert_eq!(extract_wait_ms(&headers, long_timeout), Ok(expected));
        }

        // Clamped strictly below server request_timeout (250ms headroom).
        let mut headers = hyper::HeaderMap::new();
        headers.insert(WAIT_MS_HEADER, HeaderValue::from_static("5000"));
        assert_eq!(extract_wait_ms(&headers, Duration::from_secs(1)), Ok(750));
        assert_eq!(extract_wait_ms(&headers, Duration::from_millis(200)), Ok(0));

        // Malformed / duplicate headers fail closed with 400 BAD_REQUEST.
        for bad in [
            "",
            " ",
            "-1",
            "+5",
            "12ms",
            "abc",
            "99999999999999999999999",
        ] {
            let mut headers = hyper::HeaderMap::new();
            headers.insert(WAIT_MS_HEADER, HeaderValue::from_static(bad));
            assert_eq!(
                extract_wait_ms(&headers, long_timeout),
                Err(StatusCode::BAD_REQUEST),
                "expected 400 for {bad:?}"
            );
        }
        let mut dup = hyper::HeaderMap::new();
        dup.append(WAIT_MS_HEADER, HeaderValue::from_static("100"));
        dup.append(WAIT_MS_HEADER, HeaderValue::from_static("200"));
        assert_eq!(
            extract_wait_ms(&dup, long_timeout),
            Err(StatusCode::BAD_REQUEST)
        );
    }

    struct WaitProbeReceiver {
        last_wait_ms: AtomicU64,
        notify: Arc<Notify>,
        ready: Arc<std::sync::atomic::AtomicBool>,
    }

    impl LifecycleReceiver for WaitProbeReceiver {
        async fn observe_resume(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.last_wait_ms.store(0, Ordering::SeqCst);
            Ok(ResumeObservation {
                request: intent.clone(),
                current_request: intent,
                readiness: CurrentResumeReadiness::Pending,
            })
        }

        async fn observe_resume_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.last_wait_ms.store(wait_ms, Ordering::SeqCst);
            if wait_ms > 0 && !self.ready.load(Ordering::SeqCst) {
                let notified = self.notify.notified();
                tokio::pin!(notified);
                notified.as_mut().enable();
                if !self.ready.load(Ordering::SeqCst) {
                    let _ = tokio::time::timeout(Duration::from_millis(wait_ms), notified).await;
                }
            }
            let readiness = if self.ready.load(Ordering::SeqCst) {
                CurrentResumeReadiness::StateLost
            } else {
                CurrentResumeReadiness::Pending
            };
            Ok(ResumeObservation {
                request: intent.clone(),
                current_request: intent,
                readiness,
            })
        }

        async fn observe_unload_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<UnloadObservation, ReceiveError> {
            self.last_wait_ms.store(wait_ms, Ordering::SeqCst);
            Ok(UnloadObservation {
                request: intent,
                outcome: UnloadOutcome::Pending,
            })
        }

        async fn observe_create_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<CreateObservation, ReceiveError> {
            self.last_wait_ms.store(wait_ms, Ordering::SeqCst);
            Ok(CreateObservation {
                request: intent.clone(),
                current_request: intent,
                readiness: CurrentCreateReadiness::Pending,
                historical_create_succeeded: false,
            })
        }

        async fn observe_terminal_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            _context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<TerminalLifecycleObservation, ReceiveError> {
            self.last_wait_ms.store(wait_ms, Ordering::SeqCst);
            Ok(TerminalLifecycleObservation {
                request: intent,
                status: TerminalStatus::Pending,
            })
        }
    }

    impl DataReceiver for WaitProbeReceiver {
        async fn receive_data(
            &self,
            _: LifecycleAccessIdentity,
            _: AuthenticatedCenterContext,
            _: Request<Body>,
        ) -> Response<Body> {
            sandproof_data_transport::response(StatusCode::SERVICE_UNAVAILABLE)
        }
    }

    impl ValidationReceiver for WaitProbeReceiver {
        async fn validation_evidence(
            &self,
            _: ValidationRequest,
            _: AuthenticatedCenterContext,
        ) -> Result<ValidationEvidence, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }

    impl CacheReceiver for WaitProbeReceiver {
        async fn cache_template(&self, _: CacheRequest) -> Result<CacheAvailability, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }

    impl StatusReceiver for WaitProbeReceiver {
        async fn status(&self, _: StatusRequest) -> Result<HostStatus, ReceiveError> {
            Err(ReceiveError::Unavailable)
        }
    }

    struct SharedReceiver(Arc<WaitProbeReceiver>);

    impl LifecycleReceiver for SharedReceiver {
        async fn observe_resume(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.0.observe_resume(intent, context).await
        }
        async fn observe_resume_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<ResumeObservation, ReceiveError> {
            self.0.observe_resume_wait(intent, context, wait_ms).await
        }
        async fn observe_unload_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<UnloadObservation, ReceiveError> {
            self.0.observe_unload_wait(intent, context, wait_ms).await
        }
        async fn observe_create_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<CreateObservation, ReceiveError> {
            self.0.observe_create_wait(intent, context, wait_ms).await
        }
        async fn observe_terminal_wait(
            &self,
            intent: AcceptedLifecycleIntent,
            context: AuthenticatedCenterContext,
            wait_ms: u64,
        ) -> Result<TerminalLifecycleObservation, ReceiveError> {
            self.0.observe_terminal_wait(intent, context, wait_ms).await
        }
    }

    impl DataReceiver for SharedReceiver {
        async fn receive_data(
            &self,
            a: LifecycleAccessIdentity,
            b: AuthenticatedCenterContext,
            c: Request<Body>,
        ) -> Response<Body> {
            self.0.receive_data(a, b, c).await
        }
    }

    impl ValidationReceiver for SharedReceiver {
        async fn validation_evidence(
            &self,
            a: ValidationRequest,
            b: AuthenticatedCenterContext,
        ) -> Result<ValidationEvidence, ReceiveError> {
            self.0.validation_evidence(a, b).await
        }
    }

    struct MtlsFixture {
        ca: rcgen::Certificate,
        center_mat: TlsIdentity,
        center_pin: CertificatePin,
        host_mat: TlsIdentity,
        host_pin: CertificatePin,
        node: NodeIdentity,
        center: CenterIdentity,
    }

    fn mtls_fixture() -> MtlsFixture {
        let mut ca_params = CertificateParams::new(Vec::<String>::new()).unwrap();
        ca_params
            .distinguished_name
            .push(DnType::CommonName, "Test CA");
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
        MtlsFixture {
            ca,
            center_mat,
            center_pin,
            host_mat,
            host_pin,
            node: NodeIdentity {
                deployment_id: "lp-deploy".try_into().unwrap(),
                node_id: "host-a".try_into().unwrap(),
                node_generation: 1.try_into().unwrap(),
            },
            center: CenterIdentity {
                deployment: "lp-deploy".try_into().unwrap(),
                center: "primary".try_into().unwrap(),
            },
        }
    }

    #[tokio::test]
    async fn mtls_long_poll_header_roundtrip_and_immediate_wakeup() {
        let f = mtls_fixture();
        let limits = Limits::new(4, Duration::from_secs(2), Duration::from_secs(5)).unwrap();
        let notify = Arc::new(Notify::new());
        let ready = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let receiver = Arc::new(WaitProbeReceiver {
            last_wait_ms: AtomicU64::new(999),
            notify: Arc::clone(&notify),
            ready: Arc::clone(&ready),
        });

        let server = InternalServer::new(
            ServerTls::new(f.host_mat, vec![f.ca.der().clone()], vec![f.center_pin]).unwrap(),
            f.node.clone(),
            limits,
            RejectTemplateCache::new(SharedReceiver(Arc::clone(&receiver))),
        )
        .with_center_peer(
            CenterPeerRegistration::new(f.center.clone(), f.node.clone(), vec![f.center_pin])
                .unwrap(),
        )
        .unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let (stop, shutdown) = oneshot::channel();
        let run = server.clone();
        let task = tokio::spawn(async move { run.serve(listener, shutdown).await });

        let client = InternalClient::new(
            ClientTls::new(f.center_mat, vec![f.ca.der().clone()], vec![f.host_pin]).unwrap(),
            RegisteredEndpoint::new(addr, "host.test".into(), f.node.clone()).unwrap(),
            limits,
        );

        let resume_intent = AcceptedLifecycleIntent {
            center: f.center,
            retention: RetentionBinding {
                slot: 1,
                window: 1.try_into().unwrap(),
            },
            accepted_version: 2,
            request: LifecycleRequest {
                binding: OperationBinding {
                    protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
                    node: f.node,
                    session: "session-lp".try_into().unwrap(),
                    key: OperationKey {
                        deployment: "lp-deploy".try_into().unwrap(),
                        owner: "8".try_into().unwrap(),
                        window: 1.try_into().unwrap(),
                        sequence: 2.try_into().unwrap(),
                    },
                    expected: ExpectedSession::Version(1),
                },
                operation: LifecycleOperation::Resume {
                    source_incarnation: 1.try_into().unwrap(),
                    capture: 1.try_into().unwrap(),
                    target_incarnation: 2.try_into().unwrap(),
                    manifest_digest: sandproof_protocol::lifecycle::ContentDigest::from_sha256(
                        [3; 32],
                    ),
                },
            },
        };

        // 1) wait_ms = 0 delivers 0 and returns immediately.
        let obs = client
            .observe_lifecycle_resume(&resume_intent)
            .await
            .unwrap();
        assert!(matches!(obs.readiness, CurrentResumeReadiness::Pending));
        assert_eq!(receiver.last_wait_ms.load(Ordering::SeqCst), 0);

        // 2) wait_ms = 2000 wakes immediately when notify fires.
        let notify_bg = Arc::clone(&notify);
        let ready_bg = Arc::clone(&ready);
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(20)).await;
            ready_bg.store(true, Ordering::SeqCst);
            notify_bg.notify_waiters();
        });
        let started = Instant::now();
        let obs = client
            .observe_lifecycle_resume_wait(&resume_intent, 2000)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(250));
        assert!(matches!(obs.readiness, CurrentResumeReadiness::StateLost));
        assert_eq!(receiver.last_wait_ms.load(Ordering::SeqCst), 2000);

        // 3) Timeout expiry returns Pending cleanly.
        ready.store(false, Ordering::SeqCst);
        let started = Instant::now();
        let obs = client
            .observe_lifecycle_resume_wait(&resume_intent, 50)
            .await
            .unwrap();
        assert!(started.elapsed() >= Duration::from_millis(40));
        assert!(matches!(obs.readiness, CurrentResumeReadiness::Pending));

        drop(client);
        stop.send(()).unwrap();
        task.await.unwrap().unwrap();
    }
}
