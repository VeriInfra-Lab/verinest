use crate::{
    ControlState, Revision, StoreError, WriterLease, codec, redis_version_supported, scripts,
};
use redis::{Connection, ConnectionAddr, IntoConnectionInfo, RedisConnectionInfo};
use sandproof_protocol::DeploymentId;
use std::{
    collections::BTreeMap,
    net::SocketAddrV4,
    time::{Duration, Instant},
};

pub(crate) mod diagnostics;
use diagnostics::{Failure, Phase};

const MAX_BLOCK_BYTES: usize = 64 * 1024 * 1024;
pub const DEFAULT_HEALTH_CHECK_TTL: Duration = Duration::from_secs(5);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CasWriteOutcome {
    Committed,
    StoreErr(StoreError),
    FenceUnknown,
}

pub(crate) fn permits_commit_start(write_fenced: bool) -> Result<(), StoreError> {
    if write_fenced {
        return Err(StoreError::WriteFenced);
    }
    Ok(())
}

pub(crate) fn classify_cas_response(
    query_result: Option<i64>,
    post_health_ok: bool,
) -> CasWriteOutcome {
    match query_result {
        Some(0) => {
            if post_health_ok {
                CasWriteOutcome::Committed
            } else {
                CasWriteOutcome::FenceUnknown
            }
        }
        Some(1) => CasWriteOutcome::StoreErr(StoreError::Missing),
        Some(2) => CasWriteOutcome::StoreErr(StoreError::AlreadyInitialized),
        Some(3) => CasWriteOutcome::StoreErr(StoreError::InvalidRecord),
        Some(4) => CasWriteOutcome::StoreErr(StoreError::Conflict),
        _ => CasWriteOutcome::FenceUnknown,
    }
}

pub(crate) fn classify_read_confirm_response(query_result: Option<i64>) -> Result<(), StoreError> {
    match query_result {
        Some(0) => Ok(()),
        Some(1) => Err(StoreError::Missing),
        Some(3) => Err(StoreError::InvalidRecord),
        Some(4) => Err(StoreError::Conflict),
        _ => Err(StoreError::Unavailable),
    }
}

pub(crate) fn next_write_fence(previous_fenced: bool, outcome: CasWriteOutcome) -> bool {
    match outcome {
        CasWriteOutcome::Committed => false,
        CasWriteOutcome::FenceUnknown => true,
        CasWriteOutcome::StoreErr(_) => previous_fenced,
    }
}

/// Supplied only by protected center assembly. Remote Redis is not supported by
/// this initial adapter: only a literal IPv4 loopback address plus ACL, without
/// URL/DNS, sentinel or failover. The co-located host is a trusted boundary.
#[derive(PartialEq, Eq)]
pub struct RedisEndpoint {
    address: SocketAddrV4,
    username: String,
    password: String,
}

impl RedisEndpoint {
    /// # Errors
    /// Rejects non-loopback/zero-port endpoints or missing/oversized credentials.
    pub fn new(
        address: SocketAddrV4,
        username: String,
        password: String,
    ) -> Result<Self, StoreError> {
        if !address.ip().is_loopback()
            || address.port() == 0
            || username.is_empty()
            || username.len() > 128
            || password.is_empty()
            || password.len() > 1024
        {
            return Err(StoreError::Configuration);
        }
        Ok(Self {
            address,
            username,
            password,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct StoreConfig {
    deployment: DeploymentId,
    max_block_bytes: usize,
    redis_memory_bytes: u64,
    operation_timeout: Duration,
    health_check_ttl: Duration,
}

impl StoreConfig {
    /// `redis_memory_bytes` must exactly match the dedicated engine's configured
    /// ceiling, not a shared cache. AOF/backup filesystem quotas are a separate
    /// deployment obligation; this component does not infer free disk space.
    /// # Errors
    /// Rejects unusable byte/time budgets or insufficient engine envelope.
    pub fn new(
        deployment: DeploymentId,
        max_block_bytes: usize,
        redis_memory_bytes: u64,
        operation_timeout: Duration,
    ) -> Result<Self, StoreError> {
        let block = u64::try_from(max_block_bytes).map_err(|_| StoreError::Configuration)?;
        if !(2..=MAX_BLOCK_BYTES).contains(&max_block_bytes)
            || redis_memory_bytes < block * 4 + 16 * 1024 * 1024
            || operation_timeout.is_zero()
            || operation_timeout > Duration::from_mins(1)
        {
            return Err(StoreError::Configuration);
        }
        Ok(Self {
            deployment,
            max_block_bytes,
            redis_memory_bytes,
            operation_timeout,
            health_check_ttl: DEFAULT_HEALTH_CHECK_TTL,
        })
    }

    /// Override the steady-state health-check cache TTL (bounded to at most 1 minute).
    /// Startup/connect and reconnect/error recovery always run a full check.
    /// # Errors
    /// Rejects TTL values exceeding 1 minute.
    pub fn with_health_check_ttl(mut self, ttl: Duration) -> Result<Self, StoreError> {
        if ttl > Duration::from_mins(1) {
            return Err(StoreError::Configuration);
        }
        self.health_check_ttl = ttl;
        Ok(self)
    }

    fn key(&self) -> String {
        format!("sandproof:authority:{}", self.deployment.as_str())
    }
}

/// An observed snapshot cannot be constructed by callers and is not a durable
/// dispatch certificate. Its original bytes are retained for exact CAS checks.
pub struct Observed<T> {
    deployment: DeploymentId,
    revision: Revision,
    state: T,
    encoded: Vec<u8>,
}

impl<T> Observed<T> {
    #[must_use]
    pub const fn revision(&self) -> Revision {
        self.revision
    }
    #[must_use]
    pub const fn state(&self) -> &T {
        &self.state
    }
}

/// A successful bounded write plus durability-health acknowledgement. Dispatch
/// still needs the center's domain/identity/intent checks and original bindings.
pub struct Committed<T>(Observed<T>);

impl<T> Committed<T> {
    #[must_use]
    pub const fn revision(&self) -> Revision {
        self.0.revision
    }
    #[must_use]
    pub const fn state(&self) -> &T {
        &self.0.state
    }
    #[must_use]
    pub fn into_observed(self) -> Observed<T> {
        self.0
    }
}

/// Exactly one synchronous connection, one writer lease and no background
/// reconnection/retry/pool. `&mut self` serializes this adapter only, not remote
/// VM work. The future center decision lock must not span host RPC or streams.
pub struct RedisLedger<T> {
    endpoint: RedisEndpoint,
    config: StoreConfig,
    _lease: WriterLease,
    connection: Option<Connection>,
    write_fenced: bool,
    last_healthy_at: Option<Instant>,
    health_check_count: u64,
    write_count: u64,
    read_confirm_count: u64,
    _state: std::marker::PhantomData<T>,
}

impl<T: ControlState> RedisLedger<T> {
    #[must_use]
    pub const fn max_block_bytes(&self) -> usize {
        self.config.max_block_bytes
    }
    #[must_use]
    pub const fn deployment(&self) -> &DeploymentId {
        &self.config.deployment
    }
    #[must_use]
    pub const fn health_check_count(&self) -> u64 {
        self.health_check_count
    }
    #[must_use]
    pub const fn write_count(&self) -> u64 {
        self.write_count
    }
    #[must_use]
    pub const fn read_confirm_count(&self) -> u64 {
        self.read_confirm_count
    }

    /// Explicit provisioning only; never called by ordinary startup/recovery.
    /// Does not overwrite ANY existing key, even a wrong-type/corrupt one.
    /// # Errors
    /// Returns validation/refusal, or `OutcomeUnknown` for an uncertain write.
    pub fn initialize(
        endpoint: RedisEndpoint,
        config: StoreConfig,
        lease: WriterLease,
        state: &T,
    ) -> Result<(Self, Committed<T>), StoreError> {
        let mut ledger = Self::connect(endpoint, config, lease)?;
        let deadline = ledger.deadline();
        let encoded = codec::encode(state, ledger.config.max_block_bytes)?;
        ledger.check_health(deadline)?;
        let revision = Revision::try_from(1).map_err(|_| StoreError::Configuration)?;
        let committed = ledger.write(None, state.clone(), encoded, revision, deadline)?;
        Ok((ledger, committed))
    }

    /// Normal startup must find and validate the original authority block.
    /// A read is not dispatch approval; reaffirm before resuming original work.
    /// # Errors
    /// Rejects missing, corrupt, unsafe, foreign or unsupported deployments.
    pub fn open(
        endpoint: RedisEndpoint,
        config: StoreConfig,
        lease: WriterLease,
    ) -> Result<(Self, Observed<T>), StoreError> {
        let mut ledger = Self::connect(endpoint, config, lease)?;
        let observed = ledger.read()?;
        Ok((ledger, observed))
    }

    fn connect(
        endpoint: RedisEndpoint,
        config: StoreConfig,
        lease: WriterLease,
    ) -> Result<Self, StoreError> {
        if T::FORMAT_VERSION == 0 || lease.deployment != config.deployment {
            return Err(StoreError::Configuration);
        }
        let mut ledger = Self {
            endpoint,
            config,
            _lease: lease,
            connection: None,
            write_fenced: false,
            last_healthy_at: None,
            health_check_count: 0,
            write_count: 0,
            read_confirm_count: 0,
            _state: std::marker::PhantomData,
        };
        ledger.reconnect()?;
        Ok(ledger)
    }

    /// Explicit reconnect; does not clear an uncertain-write fence or dispatch.
    /// # Errors
    /// Rejects unavailable or unhealthy storage without automatic retry.
    pub fn reconnect(&mut self) -> Result<(), StoreError> {
        self.connection = None;
        self.last_healthy_at = None;
        let deadline = self.deadline();
        // redis-rs applies connect_timeout to TCP, but NOT to UnixStream::connect.
        // Literal loopback therefore avoids an unbounded local socket connect.
        let info = ConnectionAddr::Tcp(
            self.endpoint.address.ip().to_string(),
            self.endpoint.address.port(),
        )
        .into_connection_info()
        .map_err(|_| StoreError::Configuration)?
        .set_redis_settings(
            RedisConnectionInfo::default()
                .set_username(&self.endpoint.username)
                .set_password(&self.endpoint.password)
                .set_skip_set_lib_name(),
        );
        let client = redis::Client::open(info).map_err(|_| StoreError::Configuration)?;
        self.connection = Some(
            client
                .get_connection_with_timeout(self.config.operation_timeout)
                .map_err(|_| StoreError::Unavailable)?,
        );
        if let Err(error) = self.check_health(deadline) {
            self.connection = None;
            return Err(error);
        }
        Ok(())
    }

    #[must_use]
    pub const fn writes_fenced(&self) -> bool {
        self.write_fenced
    }

    /// # Errors
    /// Rejects an unhealthy/missing/oversized/foreign/unvalidated control block.
    pub fn read(&mut self) -> Result<Observed<T>, StoreError> {
        let deadline = self.deadline();
        self.check_health(deadline)?;
        let response: Vec<redis::Value> = self.query(
            redis::cmd("EVAL")
                .arg(scripts::READ)
                .arg(1)
                .arg(self.config.key())
                .arg(self.config.deployment.as_str())
                .arg(T::FORMAT_VERSION)
                .arg(self.config.max_block_bytes),
            deadline,
            Phase::Read,
        )?;
        let length = response.len();
        let mut response = response.into_iter();
        let Some(first) = response.next() else {
            return Err(StoreError::InvalidRecord);
        };
        let code: i64 = redis::from_redis_value(first).map_err(|_| StoreError::InvalidRecord)?;
        match code {
            1 if length == 1 => return Err(StoreError::Missing),
            3 if length == 1 => {
                self.last_healthy_at = None;
                return Err(StoreError::InvalidRecord);
            }
            0 if length == 3 => {}
            _ => {
                self.last_healthy_at = None;
                return Err(StoreError::InvalidRecord);
            }
        }
        let raw: String =
            redis::from_redis_value(response.next().ok_or(StoreError::InvalidRecord)?)
                .map_err(|_| StoreError::InvalidRecord)?;
        let number: u64 = raw.parse().map_err(|_| StoreError::InvalidRecord)?;
        if number.to_string() != raw {
            return Err(StoreError::InvalidRecord);
        }
        let revision = Revision::try_from(number).map_err(|_| StoreError::InvalidRecord)?;
        let encoded: Vec<u8> =
            redis::from_redis_value(response.next().ok_or(StoreError::InvalidRecord)?)
                .map_err(|_| StoreError::InvalidRecord)?;
        let state = codec::decode(&encoded, self.config.max_block_bytes)?;
        Ok(Observed {
            deployment: self.config.deployment.clone(),
            revision,
            state,
            encoded,
        })
    }

    /// Read-only confirmation against Redis without `HSET`, AOF `fsync`, or
    /// JSON decode on hit. Uses the steady-state `health_check_ttl` cache.
    /// Any mismatch or disconnect clears the health cache and raises the write
    /// fence so subsequent writes require explicit recovery.
    /// # Errors
    /// Rejects unhealthy, missing, stale, corrupt, or disconnected storage.
    pub fn read_confirm(&mut self, expected: &Observed<T>) -> Result<(), StoreError> {
        permits_commit_start(self.write_fenced)?;
        if expected.deployment != self.config.deployment {
            self.last_healthy_at = None;
            self.write_fenced = true;
            return Err(StoreError::InvalidRecord);
        }
        let deadline = self.deadline();
        if let Err(error) = self.check_health(deadline) {
            self.last_healthy_at = None;
            self.write_fenced = true;
            return Err(error);
        }
        self.read_confirm_count = self.read_confirm_count.saturating_add(1);
        let revision = expected.revision.get().to_string();
        let mut command = redis::cmd("EVAL");
        command
            .arg(scripts::READ_CONFIRM)
            .arg(1)
            .arg(self.config.key())
            .arg(self.config.deployment.as_str())
            .arg(T::FORMAT_VERSION)
            .arg(&revision)
            .arg(self.config.max_block_bytes)
            .arg(expected.encoded.as_slice());
        let query_result = self.query::<i64>(&mut command, deadline, Phase::Read);
        match query_result {
            Ok(code) => {
                let classified = classify_read_confirm_response(Some(code));
                if classified.is_err() {
                    self.last_healthy_at = None;
                    self.write_fenced = true;
                }
                classified
            }
            Err(error) => {
                self.last_healthy_at = None;
                self.write_fenced = true;
                Err(error)
            }
        }
    }

    /// # Errors
    /// Refuses while write-fenced; CAS conflicts do not mutate the record.
    /// Any write transport/error/late health failure is `OutcomeUnknown`.
    pub fn commit(&mut self, expected: &Observed<T>, next: &T) -> Result<Committed<T>, StoreError> {
        permits_commit_start(self.write_fenced)?;
        let deadline = self.deadline();
        let encoded = codec::encode(next, self.config.max_block_bytes)?;
        self.replace(expected, next.clone(), encoded, deadline)
    }

    /// Recovery must validate the current record and durably recommit its EXACT
    /// original payload with a fresh revision before dispatch. Reads/reconnects
    /// never clear the fence. This is not allocating a new sandbox/operation.
    ///
    /// Restricted to `pub(crate)` so external callers cannot bypass
    /// `CenterAuthority` fencing and attachment invariants.
    /// # Errors
    /// CAS/health/capacity/identity/exhaustion or an unknown recommit outcome.
    pub(crate) fn reaffirm(&mut self, expected: &Observed<T>) -> Result<Committed<T>, StoreError> {
        self.replace(
            expected,
            expected.state.clone(),
            expected.encoded.clone(),
            self.deadline(),
        )
    }

    #[cfg(feature = "redis-tests")]
    #[doc(hidden)]
    /// Integration-test-only wrapper around [`Self::reaffirm`].
    /// # Errors
    /// Propagates the same errors as [`Self::reaffirm`].
    pub fn reaffirm_for_tests(
        &mut self,
        expected: &Observed<T>,
    ) -> Result<Committed<T>, StoreError> {
        self.reaffirm(expected)
    }

    fn replace(
        &mut self,
        expected: &Observed<T>,
        state: T,
        encoded: Vec<u8>,
        deadline: Instant,
    ) -> Result<Committed<T>, StoreError> {
        if expected.deployment != self.config.deployment {
            return Err(StoreError::InvalidRecord);
        }
        let next = expected
            .revision
            .checked_next()
            .map_err(|_| StoreError::RevisionExhausted)?;
        self.check_health(deadline)?;
        self.write(Some(expected), state, encoded, next, deadline)
    }

    fn write(
        &mut self,
        expected: Option<&Observed<T>>,
        state: T,
        encoded: Vec<u8>,
        revision: Revision,
        deadline: Instant,
    ) -> Result<Committed<T>, StoreError> {
        let prior = expected.map_or_else(String::new, |value| value.revision.get().to_string());
        let mut command = redis::cmd("EVAL");
        command
            .arg(scripts::CAS)
            .arg(1)
            .arg(self.config.key())
            .arg(self.config.deployment.as_str())
            .arg(T::FORMAT_VERSION)
            .arg(prior)
            .arg(revision.get())
            .arg(&encoded)
            .arg(self.config.max_block_bytes)
            .arg(expected.map_or(&[][..], |value| value.encoded.as_slice()));
        let query_code = self.query::<i64>(&mut command, deadline, Phase::Cas).ok();
        let post_health_ok = if query_code == Some(0) {
            self.write_count = self.write_count.saturating_add(1);
            self.check_health(deadline).is_ok()
        } else {
            false
        };
        let outcome = classify_cas_response(query_code, post_health_ok);
        self.write_fenced = next_write_fence(self.write_fenced, outcome);
        match outcome {
            CasWriteOutcome::Committed => Ok(Committed(Observed {
                deployment: self.config.deployment.clone(),
                revision,
                state,
                encoded,
            })),
            CasWriteOutcome::StoreErr(error) => {
                if error == StoreError::InvalidRecord {
                    self.last_healthy_at = None;
                }
                Err(error)
            }
            CasWriteOutcome::FenceUnknown => self.fence_unknown(),
        }
    }

    fn fence_unknown<R>(&mut self) -> Result<R, StoreError> {
        self.write_fenced = true;
        self.connection = None;
        self.last_healthy_at = None;
        Err(StoreError::OutcomeUnknown)
    }

    fn deadline(&self) -> Instant {
        Instant::now() + self.config.operation_timeout
    }

    fn query<R: redis::FromRedisValue>(
        &mut self,
        command: &mut redis::Cmd,
        deadline: Instant,
        phase: Phase,
    ) -> Result<R, StoreError> {
        let started = Instant::now();
        let remaining = deadline
            .checked_duration_since(started)
            .filter(|value| !value.is_zero())
            .ok_or_else(|| {
                diagnostics::emit(
                    phase,
                    Failure::BudgetExpired,
                    Duration::ZERO,
                    Duration::ZERO,
                );
                StoreError::Unavailable
            })?;
        let mut failure = Failure::MissingConnection;
        let result = (|| {
            let connection = self.connection.as_mut().ok_or(StoreError::Unavailable)?;
            failure = Failure::ReadTimeoutSetup;
            connection
                .set_read_timeout(Some(remaining))
                .map_err(|_| StoreError::Unavailable)?;
            failure = Failure::WriteTimeoutSetup;
            connection
                .set_write_timeout(Some(remaining))
                .map_err(|_| StoreError::Unavailable)?;
            command.query(connection).map_err(|error| {
                failure = diagnostics::classify(&error);
                StoreError::Unavailable
            })
        })();
        // Never reuse a timed-out protocol stream with a possibly pending reply.
        if result.is_err() {
            self.connection = None;
            self.last_healthy_at = None;
            diagnostics::emit(phase, failure, started.elapsed(), remaining);
        }
        result
    }

    fn query_pipeline<R: redis::FromRedisValue>(
        &mut self,
        pipe: &redis::Pipeline,
        deadline: Instant,
        phase: Phase,
    ) -> Result<R, StoreError> {
        let started = Instant::now();
        let remaining = deadline
            .checked_duration_since(started)
            .filter(|value| !value.is_zero())
            .ok_or_else(|| {
                diagnostics::emit(
                    phase,
                    Failure::BudgetExpired,
                    Duration::ZERO,
                    Duration::ZERO,
                );
                StoreError::Unavailable
            })?;
        let mut failure = Failure::MissingConnection;
        let result = (|| {
            let connection = self.connection.as_mut().ok_or(StoreError::Unavailable)?;
            failure = Failure::ReadTimeoutSetup;
            connection
                .set_read_timeout(Some(remaining))
                .map_err(|_| StoreError::Unavailable)?;
            failure = Failure::WriteTimeoutSetup;
            connection
                .set_write_timeout(Some(remaining))
                .map_err(|_| StoreError::Unavailable)?;
            pipe.query(connection).map_err(|error| {
                failure = diagnostics::classify(&error);
                StoreError::Unavailable
            })
        })();
        if result.is_err() {
            self.connection = None;
            self.last_healthy_at = None;
            diagnostics::emit(phase, failure, started.elapsed(), remaining);
        }
        result
    }

    fn check_health(&mut self, deadline: Instant) -> Result<(), StoreError> {
        if !self.config.health_check_ttl.is_zero()
            && self
                .last_healthy_at
                .is_some_and(|at| at.elapsed() < self.config.health_check_ttl)
        {
            return Ok(());
        }
        self.last_healthy_at = None;
        self.health_check_count = self.health_check_count.saturating_add(1);
        let mut pipe = redis::pipe();
        pipe.cmd("INFO")
            .arg("server")
            .cmd("CONFIG")
            .arg("GET")
            .arg("appendonly")
            .arg("appendfsync")
            .arg("maxmemory-policy")
            .arg("no-appendfsync-on-rewrite")
            .arg("aof-load-truncated")
            .arg("maxmemory")
            .cmd("INFO")
            .arg("persistence");
        let (info, settings, persistence): (String, BTreeMap<String, String>, String) =
            self.query_pipeline(&pipe, deadline, Phase::ServerHealth)?;
        if !info_field(&info, "redis_version").is_some_and(redis_version_supported) {
            diagnostics::emit(
                Phase::ServerHealth,
                Failure::ConfigurationMismatch,
                Duration::ZERO,
                Duration::ZERO,
            );
            return Err(StoreError::Configuration);
        }
        let memory = self.config.redis_memory_bytes.to_string();
        for (key, required) in [
            ("appendonly", "yes"),
            ("appendfsync", "always"),
            ("maxmemory-policy", "noeviction"),
            ("no-appendfsync-on-rewrite", "no"),
            ("aof-load-truncated", "no"),
            ("maxmemory", memory.as_str()),
        ] {
            if settings.get(key).map(String::as_str) != Some(required) {
                diagnostics::emit(
                    Phase::SettingsHealth,
                    Failure::ConfigurationMismatch,
                    Duration::ZERO,
                    Duration::ZERO,
                );
                return Err(StoreError::Configuration);
            }
        }
        for (key, required) in [
            ("loading", "0"),
            ("aof_enabled", "1"),
            ("aof_last_write_status", "ok"),
            ("aof_last_bgrewrite_status", "ok"),
        ] {
            if info_field(&persistence, key) != Some(required) {
                diagnostics::emit(
                    Phase::PersistenceHealth,
                    Failure::UnhealthyPersistence,
                    Duration::ZERO,
                    Duration::ZERO,
                );
                return Err(StoreError::Unavailable);
            }
        }
        self.last_healthy_at = Some(Instant::now());
        Ok(())
    }
}

fn info_field<'a>(info: &'a str, key: &str) -> Option<&'a str> {
    let mut matching = info
        .lines()
        .filter_map(|line| line.split_once(':'))
        .filter(|(name, _)| *name == key)
        .map(|(_, value)| value.trim_end_matches('\r'));
    let value = matching.next()?;
    if matching.next().is_some() {
        None
    } else {
        Some(value)
    }
}

#[cfg(test)]
mod version_tests {
    use crate::{MIN_REDIS_VERSION, REDIS_VERSION, parse_redis_version, redis_version_supported};

    #[test]
    fn redis_version_accepts_semver_at_or_above_7_2_16_and_rejects_older_or_malformed() {
        assert_eq!(parse_redis_version(REDIS_VERSION), Some(MIN_REDIS_VERSION));
        for ok in ["7.2.16", "7.2.17", "7.4.0", "8.0.0", "10.1.2"] {
            assert!(redis_version_supported(ok), "expected {ok} to be supported");
        }
        for bad in [
            "",
            "7",
            "7.2",
            "7.2.15",
            "7.1.99",
            "6.2.16",
            "7.2.16.1",
            "7.2.16-rc1",
            "07.2.16",
            "7.02.16",
            "abc.def.ghi",
        ] {
            assert!(
                !redis_version_supported(bad),
                "expected {bad} to be rejected"
            );
        }
    }
}
