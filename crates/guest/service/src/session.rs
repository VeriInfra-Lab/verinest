use std::collections::BTreeMap;
use std::future::Future;
use std::sync::Arc;
use std::time::Duration;

use serde::Deserialize;
use sha2::{Digest, Sha512};
use subtle::ConstantTimeEq;
use tokio::sync::{Mutex, OwnedRwLockReadGuard, RwLock, Semaphore, SemaphorePermit};
use zeroize::Zeroizing;

/// Payload-free errors: never include tokens, environment values or metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServiceError {
    InvalidArgument,
    Unauthenticated,
    ResourceExhausted,
    PayloadTooLarge,
    Unavailable,
    DeadlineExceeded,
}

/// The metadata transport must obtain these fields from this VM's trusted
/// host-provided MMDS. A caller-controlled JSON body is not metadata evidence.
pub struct Metadata {
    pub instance_id: String,
    pub template_id: String,
    pub access_token_sha512: [u8; 64],
}

pub trait MetadataSource: Send + Sync + 'static {
    fn fetch(&self) -> impl Future<Output = Result<Metadata, ServiceError>> + Send;
}

#[derive(Clone, Copy, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InitLimits {
    pub body_bytes: usize,
    pub token_bytes: usize,
    /// Retained user/default-directory/env key/value UTF-8 bytes, not allocator
    /// or total service RAM. Request/connection and metadata budgets are extra.
    pub state_bytes: usize,
    pub env_entries: usize,
    pub in_flight: usize,
    pub timeout: Duration,
}

impl InitLimits {
    pub(crate) fn validate(self) -> Result<Self, ServiceError> {
        if self.body_bytes == 0
            || self.token_bytes == 0
            || self.state_bytes == 0
            || self.env_entries == 0
            || self.in_flight == 0
            || self.timeout.is_zero()
            || self.in_flight > tokio::sync::Semaphore::MAX_PERMITS
            || self.token_bytes > self.body_bytes
            || tokio::time::Instant::now()
                .checked_add(self.timeout)
                .is_none()
        {
            return Err(ServiceError::InvalidArgument);
        }
        Ok(self)
    }
}

/// Template+creation environment is already merged by the original host. The
/// two E2B identity entries are taken from MMDS and cannot be replaced by init;
/// the fixed command API still permits per-command environment overrides.
/// Per-command account resolution, cwd expansion and final env overrides must
/// use one authorized snapshot; these defaults do not constitute a uid/gid.
#[derive(Clone, PartialEq, Eq)]
pub struct Defaults {
    pub user: String,
    pub workdir: Option<String>,
    pub env: BTreeMap<String, String>,
}

impl Default for Defaults {
    fn default() -> Self {
        Self {
            user: "root".into(),
            workdir: None,
            env: BTreeMap::new(),
        }
    }
}

struct Initialized {
    hash: [u8; 64],
    // Fixed file signing needs the original token, not its MMDS digest.
    // Move the bounded init secret here; never expose it through AuthPermit.
    token: Secret,
    instance: String,
    template: String,
    defaults: Defaults,
    last_activation_nonce: Option<String>,
}

/// Pure decision for live MMDS identity verification during `/init` or `/activate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum GuestActivationIdentityDecision {
    AcceptInitial,
    AcceptSameInstance,
    AcceptAuthorizedForkRotation,
    RejectUnauthenticated,
}

/// Evaluate whether a live MMDS fetch authorizes initializing or rotating guest identity.
#[allow(clippy::too_many_arguments, clippy::fn_params_excessive_bools)]
pub fn decide_guest_activation_identity(
    metadata_instance_valid: bool,
    metadata_template_valid: bool,
    metadata_is_template_seal: bool,
    metadata_hash_nonzero: bool,
    request_matches_mmds_hash: bool,
    has_existing_identity: bool,
    same_instance: bool,
    same_template: bool,
) -> GuestActivationIdentityDecision {
    if !metadata_instance_valid
        || !metadata_template_valid
        || metadata_is_template_seal
        || !metadata_hash_nonzero
        || !request_matches_mmds_hash
    {
        return GuestActivationIdentityDecision::RejectUnauthenticated;
    }
    if !has_existing_identity {
        return GuestActivationIdentityDecision::AcceptInitial;
    }
    if !same_template {
        return GuestActivationIdentityDecision::RejectUnauthenticated;
    }
    if same_instance {
        GuestActivationIdentityDecision::AcceptSameInstance
    } else {
        GuestActivationIdentityDecision::AcceptAuthorizedForkRotation
    }
}

/// Verified outcome of an idempotent single-request guest activation.
pub struct ActivateOutcome {
    pub access_token: Zeroizing<String>,
    pub activation_nonce: String,
    pub probe_path: String,
}

struct Shared {
    current: Arc<RwLock<Option<Initialized>>>,
    init: Mutex<()>,
    init_requests: Semaphore,
}

/// OS side-effect hooks for guest activation entropy reseeding and wall-clock sync.
/// Production uses [`StrictSystemEffects`] which strictly fails closed on any OS error;
/// unit tests inject an explicit stub rather than relying on non-root bypasses.
pub trait SystemEffects: Send + Sync + 'static {
    /// Mix 256-bit host entropy into `/dev/urandom` (layer 3 of 3-layer CSPRNG defense).
    /// # Errors
    /// Must fail closed on any I/O error.
    fn reseed_urandom(&self, seed: &[u8; 32]) -> Result<(), ServiceError>;
    /// Synchronize the guest wall clock to `timestamp_unix_ms`.
    /// # Errors
    /// Rejects zero/unrepresentable timestamps and any OS clock error.
    fn sync_wall_clock(
        &self,
        timestamp_unix_ms: u64,
    ) -> std::pin::Pin<Box<dyn Future<Output = Result<(), ServiceError>> + Send + '_>>;
}

/// Fail-closed production [`SystemEffects`] implementation: never inspects
/// `/proc/self/status`, never swallows `/dev/urandom` or clock errors, and
/// prefers `clock_settime(CLOCK_REALTIME)` over spawning external processes.
#[derive(Clone, Copy, Debug, Default)]
pub struct StrictSystemEffects;

impl SystemEffects for StrictSystemEffects {
    fn reseed_urandom(&self, seed: &[u8; 32]) -> Result<(), ServiceError> {
        #[cfg(target_os = "linux")]
        {
            use std::io::Write as _;
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .open("/dev/urandom")
                .map_err(|_| ServiceError::Unavailable)?;
            file.write_all(seed)
                .map_err(|_| ServiceError::Unavailable)?;
            Ok(())
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = seed;
            Err(ServiceError::Unavailable)
        }
    }

    fn sync_wall_clock(
        &self,
        timestamp_unix_ms: u64,
    ) -> std::pin::Pin<Box<dyn Future<Output = Result<(), ServiceError>> + Send + '_>> {
        Box::pin(async move {
            if timestamp_unix_ms == 0 {
                return Err(ServiceError::InvalidArgument);
            }
            #[cfg(target_os = "linux")]
            {
                // Prefer direct `clock_settime(CLOCK_REALTIME)` syscall (no subprocess,
                // strictly fail-closed on EPERM/EINVAL). Fall back to `date -u -s` only
                // if the kernel returns ENOSYS (38).
                match sandproof_guest_runtime::set_realtime_clock_unix_ms(timestamp_unix_ms) {
                    Ok(()) => return Ok(()),
                    Err(err) if err.raw_os_error() == Some(38) => {}
                    Err(_) => return Err(ServiceError::Unavailable),
                }
                let bin = ["/usr/bin/date", "/bin/date"]
                    .into_iter()
                    .find(|path| std::path::Path::new(path).exists())
                    .ok_or(ServiceError::Unavailable)?;
                let (fractional, whole) = wall_clock_date_args(timestamp_unix_ms);
                for arg in [&fractional, &whole] {
                    let output = tokio::process::Command::new(bin)
                        .args(["-u", "-s", arg])
                        .stdin(std::process::Stdio::null())
                        .stdout(std::process::Stdio::null())
                        .stderr(std::process::Stdio::null())
                        .output()
                        .await
                        .map_err(|_| ServiceError::Unavailable)?;
                    if output.status.success() {
                        return Ok(());
                    }
                }
                Err(ServiceError::Unavailable)
            }
            #[cfg(not(target_os = "linux"))]
            {
                Err(ServiceError::Unavailable)
            }
        })
    }
}

/// One service lifetime. Restart begins uninitialized and must authenticate
/// against MMDS again; this type never adopts old command processes or PIDs.
pub struct Session<M> {
    metadata: Arc<M>,
    effects: Arc<dyn SystemEffects>,
    shared: Arc<Shared>,
    limits: InitLimits,
}

impl<M> Clone for Session<M> {
    fn clone(&self) -> Self {
        Self {
            metadata: Arc::clone(&self.metadata),
            effects: Arc::clone(&self.effects),
            shared: Arc::clone(&self.shared),
            limits: self.limits,
        }
    }
}

/// Hold through the operation's admission/side-effect dispatch, not a long
/// output subscription. Initialization waits for already admitted dispatches;
/// a new request always rechecks the current token. No token is exposed here.
pub struct AuthPermit {
    guard: OwnedRwLockReadGuard<Option<Initialized>, Initialized>,
}

impl AuthPermit {
    #[must_use]
    pub fn defaults(&self) -> &Defaults {
        &self.guard.defaults
    }
}

impl<M: MetadataSource> Session<M> {
    #[cfg(target_os = "linux")]
    pub(crate) fn shares_state(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.shared, &other.shared)
    }
    /// # Errors
    /// Refuses zero, inconsistent or unrepresentable initialization limits.
    pub fn new(metadata: M, limits: InitLimits) -> Result<Self, ServiceError> {
        Self::with_system_effects(metadata, limits, Arc::new(StrictSystemEffects))
    }

    /// Construct a session with explicit [`SystemEffects`] hooks (production uses
    /// [`Session::new`] with fail-closed [`StrictSystemEffects`]).
    /// # Errors
    /// Refuses zero, inconsistent or unrepresentable initialization limits.
    pub fn with_system_effects(
        metadata: M,
        limits: InitLimits,
        effects: Arc<dyn SystemEffects>,
    ) -> Result<Self, ServiceError> {
        let limits = limits.validate()?;
        Ok(Self {
            metadata: Arc::new(metadata),
            effects,
            shared: Arc::new(Shared {
                current: Arc::new(RwLock::new(None)),
                init: Mutex::new(()),
                init_requests: Semaphore::new(limits.in_flight),
            }),
            limits,
        })
    }

    #[must_use]
    pub const fn limits(&self) -> InitLimits {
        self.limits
    }

    pub(crate) fn try_init_slot(&self) -> Result<SemaphorePermit<'_>, ServiceError> {
        self.shared
            .init_requests
            .try_acquire()
            .map_err(|_| ServiceError::ResourceExhausted)
    }

    /// # Errors
    /// Missing, malformed, oversized, stale and pre-init tokens all fail
    /// closed. The caller separately bounds request slots and lock wait time.
    pub async fn authorize(&self, token: Option<&str>) -> Result<AuthPermit, ServiceError> {
        let token = token.ok_or(ServiceError::Unauthenticated)?;
        let digest = token_digest(token, self.limits.token_bytes)?;
        let guard = Arc::clone(&self.shared.current).read_owned().await;
        let guard = OwnedRwLockReadGuard::try_map(guard, Option::as_ref)
            .map_err(|_| ServiceError::Unauthenticated)?;
        if !bool::from(guard.hash.ct_eq(&digest)) {
            return Err(ServiceError::Unauthenticated);
        }
        Ok(AuthPermit { guard })
    }

    /// Apply the original host's restricted init body atomically. Concurrent
    /// init is rejected without a queue; same-token replay is convergent. A
    /// cancelled call either leaves the old state or has already committed the
    /// entire replacement. It never installs a token/defaults partial state.
    /// # Errors
    /// Malformed/over-budget input, invalid token/metadata, unavailable MMDS,
    /// overlapping init or deadline expiration leaves no new authorization.
    /// A lost response after commit remains unknown to the host, not undone.
    pub async fn initialize(&self, body: &[u8]) -> Result<(), ServiceError> {
        let request = self.parse_json::<InitRequest>(body)?;
        tokio::time::timeout(self.limits.timeout, self.apply(request))
            .await
            .map_err(|_| ServiceError::DeadlineExceeded)?
    }

    /// Perform an idempotent single-request guest activation keyed by
    /// `activationNonce`. On replay with the matching nonce, token identity is
    /// still verified in constant time and defaults/entropy/clock updates are
    /// skipped.
    /// # Errors
    /// Malformed/over-budget input, invalid nonce/probe path/token/metadata,
    /// unavailable MMDS, overlapping init or deadline expiration.
    pub async fn activate(&self, body: &[u8]) -> Result<ActivateOutcome, ServiceError> {
        let request = self.parse_json::<ActivateRequest>(body)?;
        validate_activation_nonce(&request.activation_nonce)?;
        let probe_path = validate_probe_path(request.probe_path)?;
        let activation_nonce = request.activation_nonce;
        let init_request = InitRequest {
            access_token: request.access_token,
            default_user: request.default_user,
            default_workdir: request.default_workdir,
            env_vars: request.env_vars,
            timestamp_unix_ms: request.timestamp_unix_ms,
            entropy_seed_hex: request.entropy_seed_hex,
        };
        let access_token = tokio::time::timeout(
            self.limits.timeout,
            self.apply_inner(init_request, Some(&activation_nonce)),
        )
        .await
        .map_err(|_| ServiceError::DeadlineExceeded)??
        .ok_or(ServiceError::Unavailable)?;
        Ok(ActivateOutcome {
            access_token,
            activation_nonce,
            probe_path,
        })
    }

    fn parse_json<T: serde::de::DeserializeOwned>(&self, body: &[u8]) -> Result<T, ServiceError> {
        if body.len() > self.limits.body_bytes {
            return Err(ServiceError::PayloadTooLarge);
        }
        if body.iter().find(|byte| !byte.is_ascii_whitespace()) != Some(&b'{') {
            return Err(ServiceError::InvalidArgument);
        }
        serde_json::from_slice(body).map_err(|_| ServiceError::InvalidArgument)
    }

    async fn apply(&self, request: InitRequest) -> Result<(), ServiceError> {
        let _ = self.apply_inner(request, None).await?;
        Ok(())
    }

    async fn verify_live_mmds_identity(
        &self,
        identity: Option<(String, String)>,
        digest: [u8; 64],
    ) -> Result<(String, String, GuestActivationIdentityDecision), ServiceError> {
        let metadata = self.metadata.fetch().await?;
        let metadata_instance_valid = !metadata.instance_id.is_empty()
            && !metadata.instance_id.contains('\0')
            && metadata.instance_id.len() <= self.limits.state_bytes;
        let metadata_template_valid = !metadata.template_id.is_empty()
            && !metadata.template_id.contains('\0')
            && metadata.template_id.len() <= self.limits.state_bytes;
        let metadata_is_template_seal =
            metadata.instance_id == crate::startup::TEMPLATE_SEAL_INSTANCE_ID;
        let metadata_hash_nonzero = !bool::from(metadata.access_token_sha512.ct_eq(&[0_u8; 64]));
        let request_matches_mmds_hash = bool::from(metadata.access_token_sha512.ct_eq(&digest));
        let (has_existing_identity, same_instance, same_template) = match identity.as_ref() {
            Some((original_instance, original_template)) => (
                true,
                original_instance == &metadata.instance_id,
                original_template == &metadata.template_id,
            ),
            None => (false, false, false),
        };
        let decision = decide_guest_activation_identity(
            metadata_instance_valid,
            metadata_template_valid,
            metadata_is_template_seal,
            metadata_hash_nonzero,
            request_matches_mmds_hash,
            has_existing_identity,
            same_instance,
            same_template,
        );
        match decision {
            GuestActivationIdentityDecision::AcceptInitial
            | GuestActivationIdentityDecision::AcceptSameInstance
            | GuestActivationIdentityDecision::AcceptAuthorizedForkRotation => {
                Ok((metadata.instance_id, metadata.template_id, decision))
            }
            GuestActivationIdentityDecision::RejectUnauthenticated => {
                Err(ServiceError::Unauthenticated)
            }
        }
    }

    async fn apply_inner(
        &self,
        mut request: InitRequest,
        activation_nonce: Option<&str>,
    ) -> Result<Option<Zeroizing<String>>, ServiceError> {
        let token = request
            .access_token
            .take()
            .ok_or(ServiceError::Unauthenticated)?;
        let digest = token_digest(&token.0, self.limits.token_bytes)?;
        let _init = self
            .shared
            .init
            .try_lock()
            .map_err(|_| ServiceError::ResourceExhausted)?;
        let (current_hash, identity, nonce_matches) = {
            let state = self.shared.current.read().await;
            state.as_ref().map_or((None, None, false), |state| {
                (
                    Some(state.hash),
                    Some((state.instance.clone(), state.template.clone())),
                    activation_nonce.is_some()
                        && state.last_activation_nonce.as_deref() == activation_nonce,
                )
            })
        };
        if nonce_matches {
            return if current_hash.is_some_and(|hash| bool::from(hash.ct_eq(&digest))) {
                Ok(Some(token.0.clone()))
            } else {
                Err(ServiceError::Unauthenticated)
            };
        }
        let (instance, template, decision) =
            self.verify_live_mmds_identity(identity, digest).await?;
        let timestamp_unix_ms = request.timestamp_unix_ms.take();
        let entropy_seed_hex = request.entropy_seed_hex.take();
        if timestamp_unix_ms == Some(0) {
            return Err(ServiceError::InvalidArgument);
        }
        let entropy_seed = entropy_seed_hex
            .as_deref()
            .map(decode_entropy_seed_hex)
            .transpose()?;
        let mut current = self.shared.current.write().await;
        let mut defaults = current
            .as_ref()
            .map_or_else(Defaults::default, |state| state.defaults.clone());
        apply_defaults(
            &mut defaults,
            request,
            &instance,
            &template,
            decision,
            self.limits,
        )?;
        if let Some(seed) = entropy_seed.as_ref() {
            self.effects.reseed_urandom(seed)?;
        }
        if let Some(ms) = timestamp_unix_ms {
            self.effects.sync_wall_clock(ms).await?;
        }
        let outcome_token = activation_nonce.map(|_| token.0.clone());
        let last_activation_nonce = activation_nonce.map(str::to_owned);
        *current = Some(Initialized {
            hash: digest,
            token,
            instance,
            template,
            defaults,
            last_activation_nonce,
        });
        Ok(outcome_token)
    }
}

mod file_authorization;

struct Secret(Zeroizing<String>);

impl<'de> Deserialize<'de> for Secret {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        String::deserialize(deserializer).map(|value| Self(Zeroizing::new(value)))
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct InitRequest {
    access_token: Option<Secret>,
    default_user: Option<String>,
    default_workdir: Option<String>,
    env_vars: Option<BTreeMap<String, String>>,
    timestamp_unix_ms: Option<u64>,
    entropy_seed_hex: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ActivateRequest {
    activation_nonce: String,
    probe_path: Option<String>,
    access_token: Option<Secret>,
    default_user: Option<String>,
    default_workdir: Option<String>,
    env_vars: Option<BTreeMap<String, String>>,
    timestamp_unix_ms: Option<u64>,
    entropy_seed_hex: Option<String>,
}

fn validate_activation_nonce(nonce: &str) -> Result<(), ServiceError> {
    if nonce.is_empty()
        || nonce.len() > 128
        || !nonce
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_')
    {
        return Err(ServiceError::InvalidArgument);
    }
    Ok(())
}

fn validate_probe_path(probe_path: Option<String>) -> Result<String, ServiceError> {
    let path = probe_path.unwrap_or_else(|| "/etc/passwd".to_owned());
    if path.is_empty()
        || path.len() > 4096
        || path
            .bytes()
            .any(|byte| byte == b'\0' || byte == b'\r' || byte == b'\n')
    {
        return Err(ServiceError::InvalidArgument);
    }
    Ok(path)
}

const fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

fn decode_entropy_seed_hex(hex: &str) -> Result<[u8; 32], ServiceError> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(ServiceError::InvalidArgument);
    }
    let mut seed = [0_u8; 32];
    for (idx, pair) in bytes.chunks_exact(2).enumerate() {
        let hi = hex_nibble(pair[0]).ok_or(ServiceError::InvalidArgument)?;
        let lo = hex_nibble(pair[1]).ok_or(ServiceError::InvalidArgument)?;
        seed[idx] = (hi << 4) | lo;
    }
    Ok(seed)
}

/// Format `(fractional, whole_seconds)` `@`-prefixed arguments for `date -u -s`
/// (GNU coreutils accepts fractional seconds; `BusyBox` falls back to whole seconds).
#[must_use]
pub fn wall_clock_date_args(timestamp_unix_ms: u64) -> (String, String) {
    let secs = timestamp_unix_ms / 1000;
    let millis = timestamp_unix_ms % 1000;
    (format!("@{secs}.{millis:03}"), format!("@{secs}"))
}

fn token_digest(token: &str, limit: usize) -> Result<[u8; 64], ServiceError> {
    if token.is_empty()
        || token.len() > limit
        || !token.bytes().all(|byte| (33..=126).contains(&byte))
    {
        return Err(ServiceError::Unauthenticated);
    }
    Ok(Sha512::digest(token.as_bytes()).into())
}

fn apply_defaults(
    defaults: &mut Defaults,
    request: InitRequest,
    instance: &str,
    template: &str,
    decision: GuestActivationIdentityDecision,
    limits: InitLimits,
) -> Result<(), ServiceError> {
    if let Some(user) = request.default_user.filter(|value| !value.is_empty()) {
        defaults.user = user;
    }
    if let Some(workdir) = request.default_workdir.filter(|value| !value.is_empty()) {
        defaults.workdir = Some(workdir);
    }
    if let Some(env) = request.env_vars {
        match decision {
            // Contract C1: on authorized fork rotation, preserve the parent
            // VM's runtime environment and merge only caller-supplied overrides.
            GuestActivationIdentityDecision::AcceptAuthorizedForkRotation => {
                defaults.env.extend(env);
            }
            GuestActivationIdentityDecision::AcceptInitial
            | GuestActivationIdentityDecision::AcceptSameInstance => {
                defaults.env = env;
            }
            GuestActivationIdentityDecision::RejectUnauthenticated => {
                return Err(ServiceError::Unauthenticated);
            }
        }
    }
    defaults
        .env
        .insert("E2B_SANDBOX_ID".into(), instance.into());
    defaults
        .env
        .insert("E2B_TEMPLATE_ID".into(), template.into());
    if defaults.user.contains('\0')
        || defaults
            .workdir
            .as_ref()
            .is_some_and(|value| value.contains('\0'))
        || defaults
            .env
            .iter()
            .any(|(key, value)| key.is_empty() || key.contains(['=', '\0']) || value.contains('\0'))
    {
        return Err(ServiceError::InvalidArgument);
    }
    let size = defaults
        .user
        .len()
        .checked_add(defaults.workdir.as_ref().map_or(0, String::len))
        .and_then(|size| {
            defaults.env.iter().try_fold(size, |size, (key, value)| {
                size.checked_add(key.len())?.checked_add(value.len())
            })
        });
    if defaults.env.len() > limits.env_entries || size.is_none_or(|size| size > limits.state_bytes)
    {
        return Err(ServiceError::ResourceExhausted);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_entropy_seed_hex_validates_strictly() {
        let decoded = decode_entropy_seed_hex(
            "00112233445566778899aabbccddeeff00112233445566778899AABBCCDDEEFF",
        )
        .unwrap();
        assert_eq!(decoded[0], 0x00);
        assert_eq!(decoded[15], 0xff);
        assert_eq!(decoded[16], 0x00);
        assert_eq!(decoded[31], 0xff);

        for bad in [
            "",
            "00",
            &"aa".repeat(31),
            &"aa".repeat(33),
            &format!("{}zz", "00".repeat(31)),
            &format!("{} 0", "00".repeat(31)),
        ] {
            assert_eq!(
                decode_entropy_seed_hex(bad),
                Err(ServiceError::InvalidArgument)
            );
        }
    }

    struct StubSystemEffects {
        fail_reseed: bool,
        fail_clock: bool,
        seeds: std::sync::Mutex<Vec<[u8; 32]>>,
        clocks: std::sync::Mutex<Vec<u64>>,
    }

    impl StubSystemEffects {
        fn ok() -> Arc<Self> {
            Arc::new(Self {
                fail_reseed: false,
                fail_clock: false,
                seeds: std::sync::Mutex::new(Vec::new()),
                clocks: std::sync::Mutex::new(Vec::new()),
            })
        }
    }

    impl SystemEffects for StubSystemEffects {
        fn reseed_urandom(&self, seed: &[u8; 32]) -> Result<(), ServiceError> {
            if self.fail_reseed {
                return Err(ServiceError::Unavailable);
            }
            self.seeds.lock().unwrap().push(*seed);
            Ok(())
        }

        fn sync_wall_clock(
            &self,
            timestamp_unix_ms: u64,
        ) -> std::pin::Pin<Box<dyn Future<Output = Result<(), ServiceError>> + Send + '_>> {
            Box::pin(async move {
                if timestamp_unix_ms == 0 {
                    return Err(ServiceError::InvalidArgument);
                }
                if self.fail_clock {
                    return Err(ServiceError::Unavailable);
                }
                self.clocks.lock().unwrap().push(timestamp_unix_ms);
                Ok(())
            })
        }
    }

    #[tokio::test]
    async fn system_effects_errors_fail_closed_without_committing_session() {
        let meta = MockMetadata::new("sbx-fail", "tmpl-a", "tok-fail");
        let fail_reseed = Arc::new(StubSystemEffects {
            fail_reseed: true,
            fail_clock: false,
            seeds: std::sync::Mutex::new(Vec::new()),
            clocks: std::sync::Mutex::new(Vec::new()),
        });
        let session = Session::with_system_effects(meta, test_limits(), fail_reseed).unwrap();
        let body = br#"{"activationNonce":"n1","accessToken":"tok-fail","entropySeedHex":"00112233445566778899aabbccddeeff00112233445566778899AABBCCDDEEFF"}"#;
        assert_eq!(
            session.activate(body).await.err(),
            Some(ServiceError::Unavailable)
        );
        assert_eq!(
            session.authorize(Some("tok-fail")).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        let meta = MockMetadata::new("sbx-fail2", "tmpl-a", "tok-fail2");
        let fail_clock = Arc::new(StubSystemEffects {
            fail_reseed: false,
            fail_clock: true,
            seeds: std::sync::Mutex::new(Vec::new()),
            clocks: std::sync::Mutex::new(Vec::new()),
        });
        let session = Session::with_system_effects(meta, test_limits(), fail_clock).unwrap();
        let body = br#"{"activationNonce":"n2","accessToken":"tok-fail2","timestampUnixMs":1700000000123}"#;
        assert_eq!(
            session.activate(body).await.err(),
            Some(ServiceError::Unavailable)
        );
        assert_eq!(
            session.authorize(Some("tok-fail2")).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        let meta = MockMetadata::new("sbx-ok", "tmpl-a", "tok-ok");
        let ok = StubSystemEffects::ok();
        let session = Session::with_system_effects(
            meta,
            test_limits(),
            Arc::clone(&ok) as Arc<dyn SystemEffects>,
        )
        .unwrap();
        let body = br#"{"activationNonce":"n3","accessToken":"tok-ok","timestampUnixMs":1700000000123,"entropySeedHex":"00112233445566778899aabbccddeeff00112233445566778899AABBCCDDEEFF"}"#;
        session.activate(body).await.unwrap();
        assert_eq!(ok.seeds.lock().unwrap().len(), 1);
        assert_eq!(*ok.clocks.lock().unwrap(), vec![1_700_000_000_123]);
        // Same-nonce replay skips system effects.
        session.activate(body).await.unwrap();
        assert_eq!(ok.seeds.lock().unwrap().len(), 1);
        assert_eq!(ok.clocks.lock().unwrap().len(), 1);
    }

    #[test]
    fn wall_clock_date_args_formats_fractional_and_whole_seconds() {
        assert_eq!(
            wall_clock_date_args(1_700_000_000_045),
            ("@1700000000.045".to_owned(), "@1700000000".to_owned())
        );
        assert_eq!(
            wall_clock_date_args(1_000),
            ("@1.000".to_owned(), "@1".to_owned())
        );
    }

    type MockMetadataState = Result<(String, String, [u8; 64]), ServiceError>;

    struct MockMetadata {
        fetch_count: std::sync::atomic::AtomicUsize,
        current: std::sync::Mutex<MockMetadataState>,
    }

    impl MockMetadata {
        fn new(instance_id: &str, template_id: &str, token: &str) -> Self {
            Self {
                fetch_count: std::sync::atomic::AtomicUsize::new(0),
                current: std::sync::Mutex::new(Ok((
                    instance_id.to_owned(),
                    template_id.to_owned(),
                    Sha512::digest(token.as_bytes()).into(),
                ))),
            }
        }

        fn set(&self, instance_id: &str, template_id: &str, hash: [u8; 64]) {
            *self.current.lock().unwrap() =
                Ok((instance_id.to_owned(), template_id.to_owned(), hash));
        }

        fn fetches(&self) -> usize {
            self.fetch_count.load(std::sync::atomic::Ordering::SeqCst)
        }
    }

    impl MetadataSource for MockMetadata {
        async fn fetch(&self) -> Result<Metadata, ServiceError> {
            self.fetch_count
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let (instance_id, template_id, access_token_sha512) =
                self.current.lock().unwrap().clone()?;
            Ok(Metadata {
                instance_id,
                template_id,
                access_token_sha512,
            })
        }
    }

    fn test_limits() -> InitLimits {
        InitLimits {
            body_bytes: 4096,
            token_bytes: 256,
            state_bytes: 4096,
            env_entries: 32,
            in_flight: 4,
            timeout: Duration::from_secs(5),
        }
    }

    #[test]
    fn decide_guest_activation_identity_matrix() {
        assert_eq!(
            decide_guest_activation_identity(true, true, false, true, true, false, false, false),
            GuestActivationIdentityDecision::AcceptInitial
        );
        assert_eq!(
            decide_guest_activation_identity(true, true, false, true, true, true, true, true),
            GuestActivationIdentityDecision::AcceptSameInstance
        );
        assert_eq!(
            decide_guest_activation_identity(true, true, false, true, true, true, false, true),
            GuestActivationIdentityDecision::AcceptAuthorizedForkRotation
        );
        // Cross-template always rejected.
        assert_eq!(
            decide_guest_activation_identity(true, true, false, true, true, true, false, false),
            GuestActivationIdentityDecision::RejectUnauthenticated
        );
        assert_eq!(
            decide_guest_activation_identity(true, true, false, true, true, true, true, false),
            GuestActivationIdentityDecision::RejectUnauthenticated
        );
        // Any invalid metadata / seal / zero hash / mismatched digest is rejected.
        for (inst_ok, tmpl_ok, is_seal, nonzero, matches) in [
            (false, true, false, true, true),
            (true, false, false, true, true),
            (true, true, true, true, true),
            (true, true, false, false, true),
            (true, true, false, true, false),
        ] {
            for has_existing in [false, true] {
                assert_eq!(
                    decide_guest_activation_identity(
                        inst_ok,
                        tmpl_ok,
                        is_seal,
                        nonzero,
                        matches,
                        has_existing,
                        true,
                        true,
                    ),
                    GuestActivationIdentityDecision::RejectUnauthenticated
                );
            }
        }
    }

    #[tokio::test]
    async fn session_always_fetches_mmds_and_authorizes_fork_rotation() {
        let meta = MockMetadata::new("sbx-1", "tmpl-a", "tok-initial");
        let session = Session::new(meta, test_limits()).unwrap();

        // Initial activate fetches MMDS once.
        let body_initial = br#"{"activationNonce":"nonce-1","accessToken":"tok-initial"}"#;
        let out = session.activate(body_initial).await.unwrap();
        assert_eq!(&*out.access_token, "tok-initial");
        assert_eq!(session.metadata.fetches(), 1);

        // Same-nonce replay reuses verified identity without extra MMDS fetch.
        let replay = session.activate(body_initial).await.unwrap();
        assert_eq!(&*replay.access_token, "tok-initial");
        assert_eq!(session.metadata.fetches(), 1);

        // Same-token replay with a new nonce MUST still fetch live MMDS (F-4.2).
        session.metadata.set(
            "sbx-1",
            "tmpl-a",
            Sha512::digest(b"tok-rotated-away").into(),
        );
        let body_new_nonce_stale = br#"{"activationNonce":"nonce-2","accessToken":"tok-initial"}"#;
        assert_eq!(
            session.activate(body_new_nonce_stale).await.err(),
            Some(ServiceError::Unauthenticated)
        );
        assert_eq!(session.metadata.fetches(), 2);

        // Same-token /init MUST also fetch live MMDS and fail if rotated away.
        let init_stale = br#"{"accessToken":"tok-initial"}"#;
        assert_eq!(
            session.initialize(init_stale).await,
            Err(ServiceError::Unauthenticated)
        );
        assert_eq!(session.metadata.fetches(), 3);

        // Same-instance re-activation succeeds when MMDS matches.
        session
            .metadata
            .set("sbx-1", "tmpl-a", Sha512::digest(b"tok-same-inst").into());
        let out = session
            .activate(br#"{"activationNonce":"nonce-3","accessToken":"tok-same-inst"}"#)
            .await
            .unwrap();
        assert_eq!(&*out.access_token, "tok-same-inst");
        assert_eq!(session.metadata.fetches(), 4);

        // Authorized fork rotation (new instance_id, same template_id) succeeds and updates env.
        session
            .metadata
            .set("sbx-fork-2", "tmpl-a", Sha512::digest(b"tok-fork").into());
        let out = session
            .activate(br#"{"activationNonce":"nonce-4","accessToken":"tok-fork"}"#)
            .await
            .unwrap();
        assert_eq!(&*out.access_token, "tok-fork");
        assert_eq!(session.metadata.fetches(), 5);
        // Old token is invalidated.
        assert_eq!(
            session.authorize(Some("tok-same-inst")).await.err(),
            Some(ServiceError::Unauthenticated)
        );
        let permit = session.authorize(Some("tok-fork")).await.unwrap();
        assert_eq!(
            permit
                .defaults()
                .env
                .get("E2B_SANDBOX_ID")
                .map(String::as_str),
            Some("sbx-fork-2")
        );
        assert_eq!(
            permit
                .defaults()
                .env
                .get("E2B_TEMPLATE_ID")
                .map(String::as_str),
            Some("tmpl-a")
        );
        drop(permit);

        // Seal instance_id is always rejected.
        let seal_body =
            "{\"activationNonce\":\"nonce-5\",\"accessToken\":\"tok-seal\"}".to_string();
        session.metadata.set(
            crate::startup::TEMPLATE_SEAL_INSTANCE_ID,
            "tmpl-a",
            Sha512::digest(b"tok-seal").into(),
        );
        assert_eq!(
            session.activate(seal_body.as_bytes()).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        // Cross-template rotation is always rejected.
        session
            .metadata
            .set("sbx-fork-3", "tmpl-b", Sha512::digest(b"tok-cross").into());
        assert_eq!(
            session
                .activate(br#"{"activationNonce":"nonce-6","accessToken":"tok-cross"}"#)
                .await
                .err(),
            Some(ServiceError::Unauthenticated)
        );
    }

    #[tokio::test]
    async fn fork_rotation_replaces_identity_token_and_rejects_invalid_mmds() {
        let parent_token = "parent-token-0123456789abcdef";
        let child_token = "child-token-fedcba9876543210";
        let meta = MockMetadata::new("parent-1", "tpl-1", parent_token);
        let session = Session::new(meta, test_limits()).unwrap();

        let parent_body =
            format!(r#"{{"activationNonce":"n-parent","accessToken":"{parent_token}"}}"#);
        let out = session.activate(parent_body.as_bytes()).await.unwrap();
        assert_eq!(&*out.access_token, parent_token);
        assert!(session.authorize(Some(parent_token)).await.is_ok());

        // Rotate host MMDS to forked child identity and token.
        session.metadata.set(
            "child-2",
            "tpl-1",
            Sha512::digest(child_token.as_bytes()).into(),
        );

        // Replaying old parent token against child MMDS must fail closed.
        let stale_parent_body =
            format!(r#"{{"activationNonce":"n-child-stale","accessToken":"{parent_token}"}}"#);
        assert_eq!(
            session.activate(stale_parent_body.as_bytes()).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        // Mismatched template_id must fail closed.
        session.metadata.set(
            "child-2",
            "tpl-other",
            Sha512::digest(child_token.as_bytes()).into(),
        );
        let child_body =
            format!(r#"{{"activationNonce":"n-child","accessToken":"{child_token}"}}"#);
        assert_eq!(
            session.activate(child_body.as_bytes()).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        // Template seal instance_id must fail closed.
        session.metadata.set(
            crate::startup::TEMPLATE_SEAL_INSTANCE_ID,
            "tpl-1",
            Sha512::digest(child_token.as_bytes()).into(),
        );
        assert_eq!(
            session.activate(child_body.as_bytes()).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        // Zero MMDS hash must fail closed.
        session.metadata.set("child-2", "tpl-1", [0_u8; 64]);
        assert_eq!(
            session.activate(child_body.as_bytes()).await.err(),
            Some(ServiceError::Unauthenticated)
        );

        // Authorized child activation succeeds, rotates env, and invalidates parent token.
        session.metadata.set(
            "child-2",
            "tpl-1",
            Sha512::digest(child_token.as_bytes()).into(),
        );
        let rotated = session.activate(child_body.as_bytes()).await.unwrap();
        assert_eq!(&*rotated.access_token, child_token);
        assert_eq!(
            session.authorize(Some(parent_token)).await.err(),
            Some(ServiceError::Unauthenticated)
        );
        let permit = session.authorize(Some(child_token)).await.unwrap();
        assert_eq!(
            permit
                .defaults()
                .env
                .get("E2B_SANDBOX_ID")
                .map(String::as_str),
            Some("child-2")
        );
    }

    #[tokio::test]
    async fn fork_rotation_merges_env_vars_and_preserves_replace_on_same_instance() {
        let parent_token = "parent-token-0123456789abcdef";
        let child_token = "child-token-fedcba9876543210";
        let meta = MockMetadata::new("parent-1", "tpl-1", parent_token);
        let session = Session::new(meta, test_limits()).unwrap();

        let parent_body = format!(
            r#"{{"activationNonce":"n-parent","accessToken":"{parent_token}","envVars":{{"PARENT_ONLY":"keep","SHARED":"from-parent"}}}}"#
        );
        session.activate(parent_body.as_bytes()).await.unwrap();

        // Same-instance reactivation replaces env_vars (non-fork contract).
        let same_body = format!(
            r#"{{"activationNonce":"n-same","accessToken":"{parent_token}","envVars":{{"PARENT_ONLY":"keep","SHARED":"from-same","EXTRA":"yes"}}}}"#
        );
        session.activate(same_body.as_bytes()).await.unwrap();
        let replace_body = format!(
            r#"{{"activationNonce":"n-replace","accessToken":"{parent_token}","envVars":{{"PARENT_ONLY":"keep","SHARED":"replaced"}}}}"#
        );
        session.activate(replace_body.as_bytes()).await.unwrap();
        let permit = session.authorize(Some(parent_token)).await.unwrap();
        assert!(!permit.defaults().env.contains_key("EXTRA"));
        assert_eq!(
            permit.defaults().env.get("SHARED").map(String::as_str),
            Some("replaced")
        );
        drop(permit);

        // Authorized fork rotation merges env_vars on top of parent's runtime env.
        session.metadata.set(
            "child-9",
            "tpl-1",
            Sha512::digest(child_token.as_bytes()).into(),
        );
        let child_body = format!(
            r#"{{"activationNonce":"n-child-merge","accessToken":"{child_token}","envVars":{{"SHARED":"from-child","CHILD_ONLY":"added"}}}}"#
        );
        session.activate(child_body.as_bytes()).await.unwrap();
        let permit = session.authorize(Some(child_token)).await.unwrap();
        let env = &permit.defaults().env;
        assert_eq!(env.get("PARENT_ONLY").map(String::as_str), Some("keep"));
        assert_eq!(env.get("SHARED").map(String::as_str), Some("from-child"));
        assert_eq!(env.get("CHILD_ONLY").map(String::as_str), Some("added"));
        assert_eq!(
            env.get("E2B_SANDBOX_ID").map(String::as_str),
            Some("child-9")
        );
        assert_eq!(
            env.get("E2B_TEMPLATE_ID").map(String::as_str),
            Some("tpl-1")
        );
    }
}
