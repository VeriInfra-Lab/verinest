//! Serialized durable decisions and revocations; slow physical work runs outside the lock.
mod lifecycle_branch_cleanup;
mod lifecycle_capture_end;
mod lifecycle_continue;
mod lifecycle_continued_exit;
mod lifecycle_material_retirement;
mod lifecycle_restore;
mod lifecycle_restore_exit;
mod lifecycle_source;
mod lifecycle_unload;

use std::{
    collections::{BTreeMap, BTreeSet},
    marker::PhantomData,
    sync::Arc,
};

#[cfg(feature = "contention-diagnostics")]
use super::diagnostics::{SerialGuard as RuntimeGuard, SerialMutex as Mutex};
#[cfg(not(feature = "contention-diagnostics"))]
use std::sync::{Mutex, MutexGuard as RuntimeGuard};

use crate::application::{
    ControllerHost, DataAccessPort, DataAuthorization, DataKind, DataLease, DataTarget,
    RelayReaper, TrackedRelayChild,
};
use crate::template_registry::{
    CandidateStore, PublicationFailure, PublicationView, TemplatePage, TemplateView, valid_alias,
    valid_candidate_id,
};
use crate::templates::{TemplateBinding, TemplateCatalog, TemplateError};
use crate::{
    AdmissionError, AdmissionLimits, ControllerJournal, CreateAdmission, CreateOptions,
    JournalError, WorkerTransportError, finish_accepted_kill, finish_admitted_create_timed,
};
use sandbox_controller_core as core;
use sandproof_protocol::{WorkAction, WorkReceipt};
use tokio::sync::watch;

use super::fault::{FaultContext, FaultRecord, FaultStage};
use super::listing::{InstancePage, ListSelection};
use super::models::{
    BuildCommand, BuildSettlement, BuildSettlementCommand, BuildStatus, BuildWindowClosed,
    ConnectCommand, CreateCommand, InstanceDetail, InstanceInfo, Session,
};
use super::{ApplicationError, Clock, SystemClock};
use recovery::{recover_locked, release_reclaimed_slots};

mod branching;
#[cfg(unix)]
mod checkpoint_material;
#[cfg(unix)]
pub(super) mod checkpoint_preparation;
#[cfg(unix)]
mod checkpoint_restore_control;
#[cfg(unix)]
mod checkpoint_sdk_data;
mod crash_dispatch;
pub use branching::{HostBranchControl, HostBranchPermit};
#[cfg(unix)]
pub use checkpoint_restore_control::{
    CheckpointRestoreControlEvidence, CheckpointRestoreIngress, RestoreDrainCheck,
    RestoreDrainObserver,
};
#[cfg(unix)]
pub use checkpoint_sdk_data::RestoredDataPermit;
mod data_access;
mod data_credentials;
mod execution;
#[cfg(test)]
mod group_commit_tests;
mod internal_health;
mod internal_validation;
mod lifecycle;
mod lifecycle_intent;
mod lifecycle_pending;
mod maintenance;
mod physical_storage;
mod promote;
pub(super) mod recovery;
#[cfg(test)]
mod regression_tests;
mod stuttering;
mod template_commands;
pub use maintenance::MaintenanceReport;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RecoveryReport {
    pub receipts_recovered: usize,
    pub workflows_completed: usize,
    pub unresolved_sandboxes: usize,
    /// Sandboxes whose recovery hit a host error or rejected observation.
    /// Their current operation stays incomplete until exact evidence arrives.
    pub failed_sandboxes: usize,
    /// One bounded diagnostic sample from this pass, not a durable failure log.
    /// Does not determine whether recovery may continue.
    pub first_fault: Option<FaultRecord>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExpiryReport {
    pub completed: usize,
    /// Already expired instances whose stop or cleanup is still unresolved.
    pub unresolved_sandboxes: usize,
}

/// A request authorized against the durable world, with a local cancellation
/// signal. The signal can withdraw an existing route; it never grants access.
#[derive(Debug)]
pub struct DataPermit {
    sandbox: core::SandboxId,
    kind: DataKind,
    pub target: DataTarget,
    pub revocation: watch::Receiver<bool>,
    /// Held through the response body and exact relay-process exit.
    pub drain: DataLease,
    /// Already-locked host gate acquired under the same authority check.
    pub helper_gate: Option<std::fs::File>,
    lifecycle: Option<(
        sandproof_protocol::lifecycle::LifecycleAccessIdentity,
        sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    )>,
}

fn same_secret(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut difference = 0_u8;
    for (&a, &b) in left.iter().zip(right) {
        difference |= a ^ b;
    }
    difference == 0
}

#[derive(Clone, Debug)]
pub struct ApplicationConfig {
    pub public_ipv4_enabled: bool,
    pub limits: AdmissionLimits,
    pub disk_bytes: u64,
    pub file_policy_digest: core::PolicyDigest,
    pub cpu_count: u32,
    pub memory_mb: u32,
    pub disk_size_mb: u32,
    pub envd_version: String,
    pub domain: String,
}

/// Shared deterministic crash-hook callback type for fault-injection tests.
type CrashHook = Arc<dyn Fn(crate::CrashPoint) -> Result<(), JournalError> + Send + Sync>;

/// Pure in-memory coordinator state (occupied sandbox/session sets and `watch`
/// revocation handles only; zero SQL or disk I/O).
pub(super) struct CoordinatorRuntime {
    pub(super) active_sandboxes: BTreeSet<core::SandboxId>,
    pub(super) active_sessions: BTreeSet<String>,
    pub(super) data_revocations: BTreeMap<u64, Vec<watch::Sender<bool>>>,
    restored_data_revocations: BTreeMap<u64, BTreeMap<u16, checkpoint_sdk_data::RestoredDataPins>>,
    pub(super) data_drains: BTreeMap<u64, DataLease>,
    pub(super) original_data_drains: BTreeMap<u64, DataLease>,
    branch_data_pins: BTreeMap<u64, BTreeMap<String, branching::BranchPins>>,
    /// One-shot fresh activation markers populated immediately after
    /// `PublishRunning` commits so the first `observe_create_wait` /
    /// `observe_resume_wait` skips the redundant `setns` second Guest `/files`
    /// probe while still probing `ActivateVm` live. Never persisted.
    pub(super) fresh_file_policy_activations: BTreeMap<u64, (core::Generation, core::Epoch)>,
    pub(super) crash_hook: Option<CrashHook>,
}

impl CoordinatorRuntime {
    fn new() -> Self {
        Self {
            active_sandboxes: BTreeSet::new(),
            active_sessions: BTreeSet::new(),
            data_revocations: BTreeMap::new(),
            restored_data_revocations: BTreeMap::new(),
            data_drains: BTreeMap::new(),
            original_data_drains: BTreeMap::new(),
            branch_data_pins: BTreeMap::new(),
            fresh_file_policy_activations: BTreeMap::new(),
            crash_hook: None,
        }
    }

    pub(super) fn crash_injector(&self) -> SharedCrashInjector {
        SharedCrashInjector(self.crash_hook.clone())
    }

    pub(super) fn revoke_branch_data(&self, sandbox: core::SandboxId) {
        if let Some(handles) = self.branch_data_pins.get(&sandbox.0) {
            for branch in handles.values() {
                branch.revoke();
            }
        }
    }

    pub(super) fn revoke_all_data(&self) {
        for signal in self.data_revocations.values().flatten() {
            signal.send_replace(true);
        }
        for pin in self
            .restored_data_revocations
            .values()
            .flat_map(BTreeMap::values)
        {
            pin.revoke();
        }
        for handles in self.branch_data_pins.values() {
            for branch in handles.values() {
                branch.revoke();
            }
        }
    }

    pub(super) fn revoke_data_signals(&mut self, sandbox: core::SandboxId) {
        self.fresh_file_policy_activations.remove(&sandbox.0);
        self.revoke_branch_data(sandbox);
        if let Some(signals) = self.data_revocations.get(&sandbox.0) {
            for signal in signals {
                signal.send_replace(true);
            }
        }
        if let Some(routes) = self.restored_data_revocations.get(&sandbox.0) {
            for pin in routes.values() {
                pin.revoke();
            }
        }
    }

    pub(super) fn clear_sandbox(&mut self, sandbox: core::SandboxId) {
        self.data_revocations.remove(&sandbox.0);
        self.restored_data_revocations.remove(&sandbox.0);
        self.data_drains.remove(&sandbox.0);
        self.original_data_drains.remove(&sandbox.0);
        self.branch_data_pins.remove(&sandbox.0);
    }
}

/// Exclusive writer + runtime view for cold-path operations that need both
/// `&mut ControllerJournal` and `&mut CoordinatorRuntime`.
///
/// Field drop order is critical: `runtime` unlocks BEFORE `journal` publishes
/// `CommittedProjection` and hands off leadership, guaranteeing strict
/// `writer -> runtime` lock order with zero deadlock possibility.
pub(super) struct Inner<'a, H: ControllerHost> {
    pub(super) runtime: RuntimeGuard<'a, CoordinatorRuntime>,
    pub(super) journal: crate::controller::ExclusiveJournalGuard<'a, H::Evidence>,
    pub(super) host: &'a Arc<H>,
}

impl<H: ControllerHost> std::ops::Deref for Inner<'_, H> {
    type Target = CoordinatorRuntime;

    fn deref(&self) -> &Self::Target {
        &self.runtime
    }
}

impl<H: ControllerHost> std::ops::DerefMut for Inner<'_, H> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.runtime
    }
}

impl<H: ControllerHost> Inner<'_, H> {
    pub(super) fn revoke_data(&mut self, sandbox: core::SandboxId) {
        self.runtime.revoke_data_signals(sandbox);
        self.host.teardown_data_relay_mux(sandbox);
    }
}

/// Split coordinator architecture:
/// - `host: Arc<H>`: shared physical executor outside every SQL lock
/// - `runtime`: pure in-memory occupancy sets & `watch` revocation handles (0 SQL/disk I/O)
/// - `readers: Arc<WalReadService>`: lock-free `CommittedProjection` reads + 4–8 conn WAL pool
/// - `writer: GroupCommitJournal`: Flat-Combining Leader-Follower writer (`SAVEPOINT` batching)
///
/// Drop order: `readers` drops BEFORE `writer` so pooled read-only WAL
/// connections close before `writer` closes `SQLite` and releases `.controller.lock`.
pub struct ControllerApplication<H: ControllerHost> {
    pub(super) host: Arc<H>,
    pub(super) runtime: Arc<Mutex<CoordinatorRuntime>>,
    /// Serializes cross-position `host.bind_host_slot` without blocking SQL
    /// readers, `runtime`, or `writer`.
    pub(super) slot_bind_lock: std::sync::Mutex<()>,
    pub(super) readers: Arc<crate::controller::WalReadService>,
    pub(super) writer: crate::controller::GroupCommitJournal<H::Evidence>,
    config: ApplicationConfig,
    templates: Option<TemplateCatalog>,
    registry: Option<CandidateStore>,
    internal_build_vms: bool,
    _evidence: PhantomData<fn() -> H::Evidence>,
    clock: Arc<dyn Clock>,
    crash_hook: Option<CrashHook>,
    last_advance_sqlite_commits: std::sync::atomic::AtomicU64,
}

/// Wrapper adapting an optional shared crash hook into a `CrashInjector`.
/// Defaults to a no-op (`NeverCrash` equivalent) in production.
pub(super) struct SharedCrashInjector(Option<CrashHook>);

impl crate::CrashInjector for SharedCrashInjector {
    fn hit(&mut self, point: crate::CrashPoint) -> Result<(), JournalError> {
        match &self.0 {
            Some(hook) => hook(point),
            None => Ok(()),
        }
    }
}

fn token() -> Result<String, ApplicationError> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut bytes = [0_u8; 32];
    getrandom::fill(&mut bytes).map_err(|error| {
        let mut fault = FaultRecord::host(
            FaultStage::PutCredential,
            super::fault::FaultKind::EntropyUnavailable,
            FaultContext::default(),
        );
        fault.code = error.raw_os_error();
        fault.emit();
        ApplicationError::Busy
    })?;
    let mut result = String::with_capacity(64);
    for byte in bytes {
        result.push(char::from(HEX[usize::from(byte >> 4)]));
        result.push(char::from(HEX[usize::from(byte & 15)]));
    }
    Ok(result)
}

fn tenant_id(tenant: &str) -> Result<core::TenantId, ApplicationError> {
    let value = tenant
        .parse::<u64>()
        .map_err(|_| ApplicationError::Invalid)?;
    if value == 0 {
        return Err(ApplicationError::Invalid);
    }
    Ok(core::TenantId(value))
}

fn sandbox_id(
    journal: &ControllerJournal,
    external: &str,
) -> Result<core::SandboxId, ApplicationError> {
    let world = journal.world().map_err(map_journal)?;
    let private = journal
        .template_validation_sandboxes()
        .map_err(map_journal)?;
    for (sandbox, _) in world.sandbox_records() {
        if !private.contains(&sandbox.0)
            && journal.sandbox_id(*sandbox).map_err(map_journal)?.as_str() == external
        {
            return Ok(*sandbox);
        }
    }
    Err(ApplicationError::NotFound)
}

fn next_sandbox(journal: &ControllerJournal) -> Result<core::SandboxId, ApplicationError> {
    journal.next_sandbox_id().map_err(map_journal)
}

fn next_operation(
    journal: &ControllerJournal,
    sandbox: core::SandboxId,
) -> Result<core::OperationId, ApplicationError> {
    journal
        .next_operation_id(sandbox)
        .map_err(|error| match error {
            JournalError::IdentifierExhausted => ApplicationError::Conflict,
            other => map_journal(other),
        })
}

fn map_journal(error: JournalError) -> ApplicationError {
    map_journal_at(error, FaultStage::Journal, FaultContext::default())
}

fn map_journal_at(
    error: JournalError,
    stage: FaultStage,
    context: FaultContext,
) -> ApplicationError {
    // Expected public refusals do not become operator failure logs.
    if !matches!(
        error,
        JournalError::ControllerRejected(_)
            | JournalError::Conflict
            | JournalError::RevisionConflict
            | JournalError::IdentifierExhausted
            | JournalError::CaptureMaterialQuotaExceeded
    ) {
        FaultRecord::journal(stage, &error, context).emit();
    }
    let result = match &error {
        JournalError::ControllerRejected(core::controller::ControllerReject::Request(
            core::request::Reject::Unauthorized | core::request::Reject::SandboxNotFound,
        )) => ApplicationError::NotFound,
        JournalError::ControllerRejected(_)
        | JournalError::Conflict
        | JournalError::RevisionConflict => ApplicationError::Conflict,
        JournalError::UnresolvedAction | JournalError::CommitUncertain(_) => {
            ApplicationError::OutcomeUnknown
        }
        JournalError::OperationFailed => ApplicationError::Failed,
        JournalError::IdentifierExhausted | JournalError::CaptureMaterialQuotaExceeded => {
            ApplicationError::QuotaExceeded
        }
        _ => ApplicationError::Busy,
    };
    drop(error);
    result
}

fn map_unknown_journal(
    error: JournalError,
    stage: FaultStage,
    context: FaultContext,
) -> ApplicationError {
    FaultRecord::journal(stage, &error, context).emit();
    drop(error);
    ApplicationError::OutcomeUnknown
}

fn map_unknown_application(
    error: ApplicationError,
    stage: FaultStage,
    context: FaultContext,
) -> ApplicationError {
    FaultRecord::application(stage, &error, context).emit();
    ApplicationError::OutcomeUnknown
}

fn map_admission(error: AdmissionError) -> ApplicationError {
    match error {
        AdmissionError::InvalidTimeout
        | AdmissionError::TimeOverflow
        | AdmissionError::InvalidClock
        | AdmissionError::MaxLifetimeExceeded
        | AdmissionError::InvalidCreateOptions => ApplicationError::Invalid,
        AdmissionError::ChangingState => ApplicationError::Conflict,
        AdmissionError::QuotaExceeded => ApplicationError::QuotaExceeded,
        AdmissionError::Unauthorized | AdmissionError::NotRunning | AdmissionError::Expired => {
            ApplicationError::NotFound
        }
        AdmissionError::Journal(error) => map_journal(error),
        _ => ApplicationError::Busy,
    }
}

impl<H: ControllerHost> ControllerApplication<H> {
    #[must_use]
    pub fn new(journal: ControllerJournal, host: H, config: ApplicationConfig) -> Self {
        let host = Arc::new(host);
        let runtime = Arc::new(Mutex::new(CoordinatorRuntime::new()));
        let db_path = journal.db_path().to_path_buf();
        let initial_projection = journal.build_projection(0);
        let readers = Arc::new(crate::controller::WalReadService::new(
            db_path,
            initial_projection,
        ));
        let post_runtime = Arc::clone(&runtime);
        let post_host = Arc::clone(&host);
        let on_post_commit: crate::controller::PostCommitCallback = Arc::new(move |effect| {
            use crate::controller::PostCommitEffect;
            match effect {
                PostCommitEffect::RevokeSandbox(sandbox) => {
                    if let Ok(mut rt) = post_runtime.lock() {
                        rt.revoke_data_signals(sandbox);
                    }
                    post_host.teardown_data_relay_mux(sandbox);
                }
                PostCommitEffect::RevokeAll => {
                    if let Ok(rt) = post_runtime.lock() {
                        rt.revoke_all_data();
                    }
                }
                PostCommitEffect::InsertFreshActivation(sandbox, generation, epoch) => {
                    if let Ok(mut rt) = post_runtime.lock() {
                        rt.fresh_file_policy_activations
                            .insert(sandbox.0, (generation, epoch));
                    }
                }
                PostCommitEffect::ClearSandboxRuntime(sandbox) => {
                    if let Ok(mut rt) = post_runtime.lock() {
                        rt.clear_sandbox(sandbox);
                    }
                }
                PostCommitEffect::RemoveBranchPins(sandbox) => {
                    if let Ok(mut rt) = post_runtime.lock() {
                        rt.branch_data_pins.remove(&sandbox.0);
                    }
                }
            }
        });
        let writer = crate::controller::GroupCommitJournal::new(
            journal,
            Arc::clone(&readers),
            on_post_commit,
        );
        Self {
            host,
            runtime,
            slot_bind_lock: std::sync::Mutex::new(()),
            readers,
            writer,
            config,
            templates: None,
            registry: None,
            internal_build_vms: false,
            _evidence: PhantomData,
            clock: Arc::new(SystemClock),
            crash_hook: None,
            last_advance_sqlite_commits: std::sync::atomic::AtomicU64::new(0),
        }
    }

    /// Acquire exclusive writer + runtime access for cold-path operations,
    /// preserving strict `writer -> runtime` lock order and publishing a fresh
    /// `CommittedProjection` automatically on drop.
    pub(super) fn lock_exclusive(&self) -> Result<Inner<'_, H>, JournalError> {
        let journal = self.writer.acquire_exclusive()?;
        let runtime = self
            .runtime
            .lock()
            .map_err(|_| JournalError::ControllerBusy)?;
        Ok(Inner {
            runtime,
            journal,
            host: &self.host,
        })
    }

    /// Configured admission limits for this host application.
    #[must_use]
    pub fn limits(&self) -> AdmissionLimits {
        self.config.limits
    }

    /// Maximum globally active sandboxes configured for this host application.
    #[must_use]
    pub fn max_active_global(&self) -> usize {
        usize::try_from(self.config.limits.max_active_global).unwrap_or(usize::MAX)
    }

    /// Inject a deterministic crash hook for fault-injection testing.
    /// Production assemblies leave this unset (no-op, matching `NeverCrash`).
    #[must_use]
    pub fn with_crash_hook(
        mut self,
        hook: Arc<dyn Fn(crate::CrashPoint) -> Result<(), JournalError> + Send + Sync>,
    ) -> Self {
        if let Ok(mut rt) = self.runtime.lock() {
            rt.crash_hook = Some(Arc::clone(&hook));
        }
        self.writer.set_crash_hook(Some(Arc::clone(&hook)));
        self.crash_hook = Some(hook);
        self
    }

    pub(super) fn crash_injector(&self) -> SharedCrashInjector {
        SharedCrashInjector(self.crash_hook.clone())
    }

    #[doc(hidden)]
    #[must_use]
    pub fn last_advance_sqlite_commits(&self) -> u64 {
        self.last_advance_sqlite_commits
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Total physical SQLite `fdatasync` commits performed by `GroupCommitJournal`.
    #[doc(hidden)]
    #[must_use]
    pub fn physical_sqlite_commits(&self) -> u64 {
        self.writer.physical_commit_count()
    }

    /// Inject a trusted deployment clock; never exposed through HTTP.
    #[must_use]
    pub fn with_clock(mut self, clock: Arc<dyn Clock>) -> Self {
        self.clock = clock;
        self
    }

    /// Opt-in trusted prebuilt templates. The original base-only constructor stays unchanged.
    /// # Errors
    /// Rejects an invalid catalog before serving requests.
    pub fn with_templates(
        journal: ControllerJournal,
        host: H,
        config: ApplicationConfig,
        templates: TemplateCatalog,
    ) -> Result<Self, ApplicationError> {
        templates
            .validate()
            .map_err(|_| ApplicationError::Invalid)?;
        let mut port = Self::new(journal, host, config);
        port.templates = Some(templates);
        Ok(port)
    }

    /// Enable durable publication only with explicit compute accounting.
    /// # Errors
    /// Rejects a changed registry root, missing catalog, or overlapping static names.
    pub fn with_registry(mut self, store: CandidateStore) -> Result<Self, ApplicationError> {
        {
            let guard = self.writer.acquire_exclusive().map_err(map_journal)?;
            physical_storage::validate_registry_configuration(
                &guard,
                self.internal_build_vms,
                store.config(),
            )?;
        }
        let catalog = self.templates.as_ref().ok_or(ApplicationError::Invalid)?;
        if store.config().validation_timeout_secs > self.config.limits.max_timeout_secs
            || catalog
                .templates
                .iter()
                .any(|t| t.template_id.starts_with("tpl-"))
            || catalog.aliases.keys().any(|name| name.starts_with("tpl-"))
        {
            return Err(ApplicationError::Invalid);
        }
        {
            let mut guard = self.writer.acquire_exclusive().map_err(map_journal)?;
            guard
                .enable_template_registry(store.config())
                .map_err(map_journal)?;
        }
        self.registry = Some(store);
        Ok(self)
    }

    /// Enable only on a separately configured private build pool.
    #[must_use]
    pub fn with_internal_build_vms(mut self, enabled: bool) -> Self {
        self.internal_build_vms = enabled;
        self
    }

    /// Enable finite retry anchors only after the bounded maintenance store is configured.
    /// # Errors
    /// Rejects public pools, missing maintenance, or changed persistent settings.
    pub fn with_build_retry_windows(
        self,
        config: crate::BuildRetryConfig,
    ) -> Result<Self, ApplicationError> {
        if !self.internal_build_vms || self.registry.is_some() {
            return Err(ApplicationError::Invalid);
        }
        {
            let mut guard = self.writer.acquire_exclusive().map_err(map_journal)?;
            physical_storage::validate_builder_configuration(&guard)?;
            guard
                .enable_build_retry_windows(config)
                .map_err(map_journal)?;
        }
        Ok(self)
    }
}
