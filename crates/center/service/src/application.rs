//! Global orchestration: short durable decisions, detached host I/O, then a
//! matched durable observation. No local VM steps are reproduced here.
use crate::{AuthorityPort, CenterConfig, HostPort, TemplateProvider, token::Tokens};
use sandproof_api::PortError;
use sandproof_center_core::{CenterState, DecisionError, Sandbox};
use sandproof_center_store::authority::AuthorityError;
use sandproof_controller_service::application::{
    Clock, ConnectCommand, CreateCommand, SystemClock,
};
use sandproof_controller_service::{CreateNetworking, CreateOptions};
use sandproof_protocol::internal::NodeIdentity;
use sandproof_protocol::{SandboxId, TenantId};
use std::{
    collections::{HashMap, HashSet, VecDeque},
    sync::{
        Arc, Mutex, Weak,
        atomic::{AtomicBool, Ordering},
    },
    time::Instant,
};

const MAX_RECORDED_LIFECYCLE_INTENTS: usize = 512;

#[derive(Default)]
struct BoundedRecordedIntents {
    set: HashSet<RecordedIntentKey>,
    order: VecDeque<RecordedIntentKey>,
}

impl BoundedRecordedIntents {
    fn contains(&self, key: &RecordedIntentKey) -> bool {
        self.set.contains(key)
    }

    fn insert(&mut self, key: RecordedIntentKey) {
        if self.set.contains(&key) {
            return;
        }
        while self.set.len() >= MAX_RECORDED_LIFECYCLE_INTENTS {
            if let Some(oldest) = self.order.pop_front() {
                self.set.remove(&oldest);
            } else {
                self.set.clear();
                break;
            }
        }
        self.set.insert(key.clone());
        self.order.push_back(key);
    }

    fn remove(&mut self, key: &RecordedIntentKey) {
        if self.set.remove(key) {
            self.order.retain(|existing| existing != key);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct RecordedIntentKey {
    deployment_id: String,
    node_id: String,
    node_generation: u64,
    session: String,
    accepted_version: u64,
    key_deployment: String,
    key_owner: String,
    key_window: u64,
    key_sequence: u64,
}

impl RecordedIntentKey {
    pub(crate) fn from_intent(
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    ) -> Self {
        let binding = &intent.request.binding;
        Self {
            deployment_id: binding.node.deployment_id.as_str().to_owned(),
            node_id: binding.node.node_id.as_str().to_owned(),
            node_generation: binding.node.node_generation.get(),
            session: binding.session.as_protocol_id().as_str().to_owned(),
            accepted_version: intent.accepted_version,
            key_deployment: binding.key.deployment.as_str().to_owned(),
            key_owner: binding.key.owner.as_str().to_owned(),
            key_window: binding.key.window.get(),
            key_sequence: binding.key.sequence.get(),
        }
    }
}

pub(crate) mod diagnostics;
use diagnostics::{Failure as DiagnosticFailure, Stage as DiagnosticStage};

pub(crate) struct ForegroundReconcileGuard {
    session_key: String,
    active: Arc<Mutex<HashMap<String, usize>>>,
    lifecycle_wakeup: Arc<tokio::sync::Notify>,
}

impl Drop for ForegroundReconcileGuard {
    fn drop(&mut self) {
        let became_idle = if let Ok(mut map) = self.active.lock() {
            if let Some(count) = map.get_mut(&self.session_key) {
                *count = count.saturating_sub(1);
                if *count == 0 {
                    map.remove(&self.session_key);
                    true
                } else {
                    false
                }
            } else {
                false
            }
        } else {
            // Fail-safe: wake lifecycle even if the mutex is poisoned so the
            // background reconciler cannot stall.
            true
        };
        if became_idle {
            self.lifecycle_wakeup.notify_one();
        }
    }
}

pub struct CenterApplication<A: AuthorityPort, H: HostPort, T: TemplateProvider> {
    pub(crate) authority: Mutex<A>,
    pub(crate) hosts: H,
    pub(crate) templates: T,
    pub(crate) config: CenterConfig,
    pub(crate) tokens: Tokens,
    clock: Arc<dyn Clock>,
    pub(crate) whole_machine_branch_lifecycle:
        Vec<sandproof_protocol::checkpoint::host::IsolatedSaveValidation>,
    pub(crate) lifecycle_observation_policy: Option<crate::NodeObservationPolicy>,
    /// Execution-only budget, never an authoritative pending-work queue.
    pub(crate) lifecycle_dispatch_slots: Arc<tokio::sync::Semaphore>,
    pub(crate) lifecycle_dispatch_limit: usize,
    lifecycle_wakeup: Arc<tokio::sync::Notify>,
    observer_wakeup: Arc<tokio::sync::Notify>,
    lifecycle_state_changed: Arc<(std::sync::Mutex<u64>, std::sync::Condvar)>,
    lifecycle_state_notify: Arc<tokio::sync::Notify>,
    lifecycle_session_notifiers: Arc<Mutex<HashMap<String, Weak<tokio::sync::Notify>>>>,
    foreground_reconciling: Arc<Mutex<HashMap<String, usize>>>,
    recorded_lifecycle_intents: Mutex<BoundedRecordedIntents>,
    observer_active: Arc<AtomicBool>,
    force_observation_refresh: Arc<AtomicBool>,
    branch_wakeup: Arc<tokio::sync::Notify>,
    checkpoint_wakeup: Arc<tokio::sync::Notify>,
    material_wakeup: Arc<tokio::sync::Notify>,
}
pub(crate) fn derive_lifecycle_dispatch_limit(max_sandboxes: u16) -> usize {
    usize::from(max_sandboxes).clamp(8, 64)
}

impl<A: AuthorityPort, H: HostPort, T: TemplateProvider> CenterApplication<A, H, T> {
    /// Protected assembly supplies one authority, immutable token key, and the
    /// registered endpoint/template ports. No implicit storage initialization.
    /// # Errors
    /// Rejects invalid configuration/key or an unconfirmed authority.
    pub fn new(
        mut authority: A,
        hosts: H,
        templates: T,
        config: CenterConfig,
        token_key: &[u8],
    ) -> Result<Self, PortError> {
        config.validate()?;
        let initial_state = authority.snapshot().map_err(authority_error)?;
        let lifecycle_dispatch_limit =
            derive_lifecycle_dispatch_limit(initial_state.bounds().max_sandboxes);
        Ok(Self {
            authority: Mutex::new(authority),
            hosts,
            templates,
            config,
            tokens: Tokens::new(token_key)?,
            clock: Arc::new(SystemClock),
            whole_machine_branch_lifecycle: Vec::new(),
            lifecycle_observation_policy: None,
            lifecycle_dispatch_slots: Arc::new(tokio::sync::Semaphore::new(
                lifecycle_dispatch_limit,
            )),
            lifecycle_dispatch_limit,
            lifecycle_wakeup: Arc::new(tokio::sync::Notify::new()),
            observer_wakeup: Arc::new(tokio::sync::Notify::new()),
            lifecycle_state_changed: Arc::new((Mutex::new(0), std::sync::Condvar::new())),
            lifecycle_state_notify: Arc::new(tokio::sync::Notify::new()),
            lifecycle_session_notifiers: Arc::new(Mutex::new(HashMap::new())),
            foreground_reconciling: Arc::new(Mutex::new(HashMap::new())),
            recorded_lifecycle_intents: Mutex::new(BoundedRecordedIntents::default()),
            observer_active: Arc::new(AtomicBool::new(false)),
            force_observation_refresh: Arc::new(AtomicBool::new(false)),
            branch_wakeup: Arc::new(tokio::sync::Notify::new()),
            checkpoint_wakeup: Arc::new(tokio::sync::Notify::new()),
            material_wakeup: Arc::new(tokio::sync::Notify::new()),
        })
    }

    #[must_use]
    pub const fn lifecycle_wakeup(&self) -> &Arc<tokio::sync::Notify> {
        &self.lifecycle_wakeup
    }

    #[must_use]
    pub const fn observer_wakeup(&self) -> &Arc<tokio::sync::Notify> {
        &self.observer_wakeup
    }

    #[must_use]
    pub const fn branch_wakeup(&self) -> &Arc<tokio::sync::Notify> {
        &self.branch_wakeup
    }

    #[must_use]
    pub const fn checkpoint_wakeup(&self) -> &Arc<tokio::sync::Notify> {
        &self.checkpoint_wakeup
    }

    #[must_use]
    pub const fn material_wakeup(&self) -> &Arc<tokio::sync::Notify> {
        &self.material_wakeup
    }

    #[must_use]
    pub const fn lifecycle_state_notify(&self) -> &Arc<tokio::sync::Notify> {
        &self.lifecycle_state_notify
    }

    #[must_use]
    pub fn lifecycle_session_notify(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
    ) -> Arc<tokio::sync::Notify> {
        let key = session.as_protocol_id().as_str();
        let mut map = self
            .lifecycle_session_notifiers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        map.retain(|_, weak| weak.strong_count() > 0);
        if let Some(existing) = map.get(key).and_then(Weak::upgrade) {
            return existing;
        }
        let notify = Arc::new(tokio::sync::Notify::new());
        map.insert(key.to_owned(), Arc::downgrade(&notify));
        notify
    }

    pub fn notify_session_state_changed(&self, session: &sandproof_protocol::lifecycle::SessionId) {
        if let Ok(mut seq) = self.lifecycle_state_changed.0.lock() {
            *seq = seq.wrapping_add(1);
            self.lifecycle_state_changed.1.notify_all();
        }
        let key = session.as_protocol_id().as_str();
        let target = {
            let mut map = self
                .lifecycle_session_notifiers
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            map.retain(|_, weak| weak.strong_count() > 0);
            map.get(key).and_then(Weak::upgrade)
        };
        if let Some(notify) = target {
            notify.notify_waiters();
        }
    }

    pub fn notify_lifecycle_state_changed(&self) {
        if let Ok(mut seq) = self.lifecycle_state_changed.0.lock() {
            *seq = seq.wrapping_add(1);
            self.lifecycle_state_changed.1.notify_all();
        }
        self.lifecycle_state_notify.notify_waiters();
        let targets: Vec<Arc<tokio::sync::Notify>> = {
            let mut map = self
                .lifecycle_session_notifiers
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            map.retain(|_, weak| weak.strong_count() > 0);
            map.values().filter_map(Weak::upgrade).collect()
        };
        for notify in targets {
            notify.notify_waiters();
        }
    }

    pub(crate) fn begin_foreground_reconcile(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
    ) -> ForegroundReconcileGuard {
        let session_key = session.as_protocol_id().as_str().to_owned();
        if let Ok(mut map) = self.foreground_reconciling.lock() {
            let entry = map.entry(session_key.clone()).or_insert(0);
            *entry = entry.saturating_add(1);
        }
        ForegroundReconcileGuard {
            session_key,
            active: Arc::clone(&self.foreground_reconciling),
            lifecycle_wakeup: Arc::clone(&self.lifecycle_wakeup),
        }
    }

    #[must_use]
    pub(crate) fn is_foreground_reconciling(
        &self,
        session: &sandproof_protocol::lifecycle::SessionId,
    ) -> bool {
        let key = session.as_protocol_id().as_str();
        self.foreground_reconciling
            .lock()
            .is_ok_and(|map| map.get(key).is_some_and(|&count| count > 0))
    }

    pub(crate) fn is_lifecycle_intent_recorded(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    ) -> bool {
        let key = RecordedIntentKey::from_intent(intent);
        self.recorded_lifecycle_intents
            .lock()
            .is_ok_and(|recorded| recorded.contains(&key))
    }

    pub(crate) fn mark_lifecycle_intent_recorded(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    ) {
        let key = RecordedIntentKey::from_intent(intent);
        if let Ok(mut recorded) = self.recorded_lifecycle_intents.lock() {
            recorded.insert(key);
        }
    }

    pub(crate) fn evict_recorded_lifecycle_intent(
        &self,
        intent: &sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
    ) {
        let key = RecordedIntentKey::from_intent(intent);
        if let Ok(mut recorded) = self.recorded_lifecycle_intents.lock() {
            recorded.remove(&key);
        }
    }

    #[cfg(test)]
    pub(crate) fn lifecycle_session_notifiers_len(&self) -> usize {
        self.lifecycle_session_notifiers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .len()
    }

    /// Wake the background lifecycle/observer loop without broadcasting a
    /// state-change wakeup to long-polling client sessions. Committed session
    /// transitions must call `notify_session_state_changed(session)` directly.
    pub fn wake_lifecycle(&self) {
        self.lifecycle_wakeup.notify_one();
    }

    /// Wake only the background observer loop without broadcasting a
    /// state-change wakeup to long-polling client sessions.
    pub fn wake_observer(&self) {
        self.observer_wakeup.notify_one();
    }

    #[must_use]
    pub(crate) fn lifecycle_state_seq(&self) -> u64 {
        self.lifecycle_state_changed.0.lock().map_or(0, |seq| *seq)
    }

    pub(crate) fn wait_for_lifecycle_state_change(
        &self,
        seen_seq: u64,
        timeout: std::time::Duration,
    ) {
        if timeout.is_zero() {
            return;
        }
        sandproof_api::admission::without_current_request_permit(|| {
            let Ok(guard) = self.lifecycle_state_changed.0.lock() else {
                return;
            };
            if *guard != seen_seq {
                return;
            }
            let _ = self.lifecycle_state_changed.1.wait_timeout(guard, timeout);
        });
    }

    pub fn mark_observer_active(&self) {
        self.observer_active.store(true, Ordering::Release);
    }

    #[must_use]
    pub fn observer_active(&self) -> bool {
        self.observer_active.load(Ordering::Acquire)
    }

    pub fn request_observation_refresh(&self) {
        self.force_observation_refresh
            .store(true, Ordering::Release);
    }

    #[must_use]
    pub fn take_force_observation_refresh(&self) -> bool {
        self.force_observation_refresh.swap(false, Ordering::AcqRel)
    }

    pub fn wake_branches(&self) {
        self.branch_wakeup.notify_one();
    }

    pub fn wake_checkpoints(&self) {
        self.checkpoint_wakeup.notify_one();
    }

    pub fn wake_material(&self) {
        self.material_wakeup.notify_one();
    }
    #[must_use]
    pub fn with_clock(mut self, clock: Arc<dyn Clock>) -> Self {
        self.clock = clock;
        self
    }
    /// Opt the validated isolated descriptor into branch-bearing lifecycle admission.
    #[must_use]
    pub fn with_whole_machine_branch_lifecycle(
        mut self,
        scope: impl IntoIterator<Item = sandproof_protocol::checkpoint::host::IsolatedSaveValidation>,
    ) -> Self {
        self.whole_machine_branch_lifecycle = scope.into_iter().collect();
        self
    }

    pub(crate) fn now(&self) -> Result<u64, PortError> {
        u64::try_from(self.clock.now_ms()?).map_err(|_| PortError::Busy)
    }
    pub(crate) fn clock_handle(&self) -> Arc<dyn Clock> {
        Arc::clone(&self.clock)
    }
    pub(crate) fn shared_business_authority(
        &self,
    ) -> Result<Option<crate::business::SharedBusinessAuthority>, PortError> {
        self.authority
            .lock()
            .map(|guard| guard.frozen_lifecycle_authority())
            .map_err(|_| PortError::OutcomeUnknown)
    }
    /// # Errors
    /// Every successful view is durably confirmed during this call.
    pub fn snapshot(&self) -> Result<CenterState, PortError> {
        let shared = self
            .authority
            .lock()
            .map_err(|_| {
                diagnostics::emit(
                    DiagnosticStage::AuthoritySnapshotLock,
                    DiagnosticFailure::Authority(AuthorityError::RecoveryRequired),
                );
                PortError::Busy
            })?
            .frozen_lifecycle_authority();
        if let Some(shared) = shared {
            return shared.snapshot().map(|env| env.center);
        }
        self.authority
            .lock()
            .map_err(|_| {
                diagnostics::emit(
                    DiagnosticStage::AuthoritySnapshotLock,
                    DiagnosticFailure::Authority(AuthorityError::RecoveryRequired),
                );
                PortError::Busy
            })?
            .snapshot()
            .map_err(authority_error)
    }
    /// # Errors
    /// Visibility and lifetime are read from the SAME durable business view.
    pub fn public_snapshot(&self) -> Result<crate::PublicSnapshot, PortError> {
        if let Some(mut shared) = self
            .authority
            .lock()
            .map_err(|_| PortError::Busy)?
            .frozen_lifecycle_authority()
        {
            return shared.public_snapshot().map_err(authority_error);
        }
        self.authority
            .lock()
            .map_err(|_| PortError::Busy)?
            .public_snapshot()
            .map_err(authority_error)
    }
    /// # Errors
    /// Reads or reconnection alone do not permit dispatch after an unknown write.
    pub fn recover_authority(&self) -> Result<(), PortError> {
        self.authority
            .lock()
            .map_err(|_| PortError::Busy)?
            .recover()
            .map_err(authority_error)
    }
    /// One original synchronous background round. Recovery is attempted once
    /// only after refresh/reconciliation failure; neither branch retries work.
    /// Retiring history retains its original failure handling until next round.
    pub fn lifecycle_background_round(&self, refresh: impl FnOnce() -> Result<(), PortError>) {
        let _ = self.lifecycle_background_round_completed(refresh);
    }

    pub(crate) fn lifecycle_background_round_completed(
        &self,
        refresh: impl FnOnce() -> Result<(), PortError>,
    ) -> usize {
        use sandproof_center_store::{DiagnosticFlow, DiagnosticScope, DiagnosticStep};
        let _round = DiagnosticScope::enter(DiagnosticFlow::Background, DiagnosticStep::Refresh);
        if let Err(error) = refresh() {
            diagnostics::emit(
                diagnostics::Stage::BackgroundRefresh,
                diagnostics::Failure::Port(error),
            );
            self.recover_background_round();
            return 0;
        }
        let reconcile = {
            let _step = DiagnosticScope::step(DiagnosticStep::Reconcile);
            self.reconcile_once()
        };
        let completed = match reconcile {
            Ok(completed) => completed,
            Err(error) => {
                let _step = DiagnosticScope::step(DiagnosticStep::Reconcile);
                diagnostics::emit(
                    diagnostics::Stage::BackgroundReconcile,
                    diagnostics::Failure::Port(error),
                );
                self.recover_background_round();
                return 0;
            }
        };
        let _step = DiagnosticScope::step(DiagnosticStep::Retire);
        if let Err(error) = self.retire_terminal_history_once() {
            diagnostics::emit(
                diagnostics::Stage::BackgroundRetire,
                diagnostics::Failure::Port(error),
            );
        }
        completed
    }
    fn recover_background_round(&self) {
        let _step = sandproof_center_store::DiagnosticScope::step(
            sandproof_center_store::DiagnosticStep::Recovery,
        );
        if let Err(error) = self.recover_authority() {
            diagnostics::emit(
                diagnostics::Stage::BackgroundRecovery,
                diagnostics::Failure::Port(error),
            );
        }
    }
    /// Run from a bounded blocking worker. Public HTTP cancellation must not
    /// discard its work permit while the actual task remains running.
    /// # Errors
    /// Accepted requests retain their exact outbox identity on all failures.
    pub fn create(
        &self,
        tenant: &str,
        command: CreateCommand,
    ) -> Result<sandproof_controller_service::application::Session, PortError> {
        let tenant = tenant_id(tenant)?;
        if command
            .metadata
            .as_ref()
            .is_some_and(|m| m.keys().any(|k| k.starts_with("_sandproof_")))
        {
            return Err(PortError::Invalid);
        }
        let policy = sandproof_controller_service::application::selected_policy(&command)?;
        if policy != sandbox_controller_core::NetworkPolicy::DenyAll
            && !self.config.public_ipv4_enabled
        {
            return Err(PortError::Invalid);
        }
        let timeout = normalized_duration(command.timeout, &self.config)?;
        let template = self
            .templates
            .resolve(&tenant, &command.template_id)
            .inspect_err(|error| {
                diagnostics::emit(
                    DiagnosticStage::TemplateResolve,
                    DiagnosticFailure::Port(*error),
                );
            })?;
        if !template.is_valid() {
            return Err(PortError::Busy);
        }
        let options = CreateOptions {
            env_vars: command.env_vars.unwrap_or_default(),
            metadata: command.metadata.unwrap_or_default(),
            networking: Some(CreateNetworking {
                allow_internet_access: command.allow_internet_access,
                network: command.network,
            }),
            idle_policy: command.idle_policy,
            // The host alone installs its trusted LOCAL descriptor.
            template: None,
        };
        options.validate().map_err(|_| PortError::Invalid)?;
        let now = self.now()?;
        let parameters = crate::create_binding::create_parameters(
            &template,
            &options,
            timeout,
            (&self.config).into(),
        )?;
        let admitted = if let Some(mut shared) = self.shared_business_authority()? {
            shared.create_current(&tenant, &parameters, (&self.config).into(), now)
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::Busy)?
                .create_current(&tenant, &parameters, (&self.config).into(), now)
        };
        // Drop the decision guard before diagnostic output, as for host I/O.
        let request = admitted.inspect_err(|error| {
            diagnostics::emit(
                DiagnosticStage::CreateAdmission,
                DiagnosticFailure::Port(*error),
            );
        })?;
        self.notify_session_state_changed(&request.request.binding.session);
        self.wake_lifecycle();
        self.wait_current_session(&request)
    }
    /// # Errors
    /// Connect only extends the original lifetime; no original-now reset.
    pub fn connect(
        &self,
        tenant: &str,
        sandbox: &str,
        command: ConnectCommand,
    ) -> Result<sandproof_controller_service::application::Session, PortError> {
        let tenant = tenant_id(tenant)?;
        let sandbox: SandboxId = sandbox.try_into().map_err(|_| PortError::NotFound)?;
        let duration = normalized_duration(command.timeout, &self.config)?;
        if sandbox.as_str().starts_with("branch-") {
            return self
                .branch_session_attempt(&tenant, &sandbox)?
                .ok_or(PortError::NotFound);
        }
        let deadline = self.reply_deadline()?;
        self.confirm_prior_sdk_renewal_before(
            &tenant,
            &sandproof_protocol::lifecycle::SessionId::from_protocol_id(sandbox.clone()),
            deadline,
        )?;
        let now = self.now()?;
        let request = if let Some(mut shared) = self.shared_business_authority()? {
            shared
                .renew_current(&tenant, &sandbox, duration, true, now)
                .map_err(authority_error)?
        } else {
            let mut authority = self.authority.lock().map_err(|_| PortError::Busy)?;
            authority
                .renew_current(&tenant, &sandbox, duration, true, now)
                .map_err(authority_error)?
        };
        self.notify_session_state_changed(&request.request.binding.session);
        self.wake_lifecycle();
        self.wait_current_session_before(&request, deadline)
    }
    /// # Errors
    /// Ordinary lifetime changes succeed only after the host commits them.
    /// Nonpositive expiry first commits termination; its stop remains pending.
    pub fn set_timeout(&self, tenant: &str, sandbox: &str, seconds: i64) -> Result<(), PortError> {
        let tenant = tenant_id(tenant)?;
        let sandbox: SandboxId = sandbox.try_into().map_err(|_| PortError::NotFound)?;
        if seconds <= 0 {
            if let Some(mut shared) = self.shared_business_authority()? {
                shared
                    .destroy_current(&tenant, &sandbox)
                    .map_err(authority_error)?;
            } else {
                self.authority
                    .lock()
                    .map_err(|_| PortError::Busy)?
                    .destroy_current(&tenant, &sandbox)
                    .map_err(authority_error)?;
            }
            self.notify_session_state_changed(
                &sandproof_protocol::lifecycle::SessionId::from_protocol_id(sandbox),
            );
            self.wake_lifecycle();
            return Ok(());
        }
        let deadline = self.reply_deadline()?;
        self.confirm_prior_sdk_renewal_before(
            &tenant,
            &sandproof_protocol::lifecycle::SessionId::from_protocol_id(sandbox.clone()),
            deadline,
        )?;
        let now = self.now()?;
        let request = if let Some(mut shared) = self.shared_business_authority()? {
            shared
                .renew_current(
                    &tenant,
                    &sandbox,
                    u64::try_from(seconds).map_err(|_| PortError::Invalid)?,
                    false,
                    now,
                )
                .map_err(authority_error)?
        } else {
            let mut authority = self.authority.lock().map_err(|_| PortError::Busy)?;
            authority
                .renew_current(
                    &tenant,
                    &sandbox,
                    u64::try_from(seconds).map_err(|_| PortError::Invalid)?,
                    false,
                    now,
                )
                .map_err(authority_error)?
        };
        self.notify_session_state_changed(&request.request.binding.session);
        self.wake_lifecycle();
        self.wait_current_session_before(&request, deadline)
            .map(|_| ())
    }
    /// # Errors
    /// Success requires exact Cleaned evidence, not an absent heartbeat.
    pub fn kill(&self, tenant: &str, sandbox: &str) -> Result<(), PortError> {
        let tenant = tenant_id(tenant)?;
        let sandbox: SandboxId = sandbox.try_into().map_err(|_| PortError::NotFound)?;
        if sandbox.as_str().starts_with("branch-") {
            let res = self
                .authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?
                .revoke_training_branch(&tenant, &sandbox);
            if res.is_ok() {
                self.wake_branches();
            }
            return res;
        }
        let request = if let Some(mut shared) = self.shared_business_authority()? {
            shared
                .destroy_current(&tenant, &sandbox)
                .map_err(authority_error)?
        } else {
            let mut authority = self
                .authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?;
            authority
                .destroy_current(&tenant, &sandbox)
                .map_err(authority_error)?
        };
        self.notify_session_state_changed(&request.request.binding.session);
        self.wake_lifecycle();
        self.wait_current_terminal(&request)
    }
    pub(crate) fn reply_deadline(&self) -> Result<Instant, PortError> {
        Instant::now()
            .checked_add(self.config.reply_timeout)
            .ok_or(PortError::OutcomeUnknown)
    }
    pub(crate) fn poll_pause(&self, deadline: Instant) {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return;
        }
        let wait_for = self.config.poll_interval.min(remaining);
        sandproof_api::admission::without_current_request_permit(|| {
            let (lock, condvar) = &*self.lifecycle_state_changed;
            if let Ok(guard) = lock.lock() {
                let seq = *guard;
                let _ = condvar.wait_timeout_while(guard, wait_for, |current| *current == seq);
            } else {
                std::thread::sleep(wait_for);
            }
        });
    }
    /// Trusted assembly explicitly stops new creates; public callers never
    /// choose a host or issue a retention lane.
    /// # Errors
    /// Unknown nodes and uncertain authority writes remain fenced.
    pub fn begin_drain(&self, node: &NodeIdentity) -> Result<(), PortError> {
        let res = self
            .authority
            .lock()
            .map_err(|_| PortError::Busy)?
            .begin_drain(node)
            .map_err(authority_error);
        if res.is_ok() {
            self.wake_lifecycle();
        }
        res
    }
    /// Commit a close responsibility through the full business authority before
    /// detached dispatch in reconciliation. This is NOT a close acknowledgement.
    /// # Errors
    /// Active/unconfirmed lanes or unsettled business pins cannot dispatch.
    pub fn begin_close(
        &self,
        terminal: &sandproof_protocol::lifecycle::TerminalLifecycleObservation,
    ) -> Result<sandproof_protocol::lifecycle::LifecycleWindowClose, PortError> {
        let now = self.now()?;
        let res = if let Some(shared) = self.shared_business_authority()? {
            shared.begin_close(terminal, now)
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::Busy)?
                .begin_close(terminal, now)
                .map_err(authority_error)
        };
        if res.is_ok() {
            self.wake_lifecycle();
        }
        res
    }
    /// Retire only individual histories with exact durable terminal
    /// confirmations. A live sibling never needs to stop. Template/build
    /// references are checked by the SAME business authority before closing.
    /// Call after publication reconciliation so its evidence has been settled.
    /// There is no time-based deletion or separately retained retry queue.
    /// # Errors
    /// Shared authority failures stop this scan; a known business pin keeps
    /// only its own lane while other confirmed lanes may close safely.
    pub fn retire_terminal_history_once(&self) -> Result<(), PortError> {
        let candidates = self.snapshot()?.retirement_candidates(self.now()?);
        if !candidates.is_empty() {
            if let Some(shared) = self.shared_business_authority()? {
                let _ = shared
                    .begin_business_closes_batch(candidates, self.now()?)
                    .map_err(authority_error)?;
            } else {
                for terminal in candidates {
                    let mut authority = self.authority.lock().map_err(|_| PortError::Busy)?;
                    match authority.begin_close(&terminal, self.now()?) {
                        Ok(_)
                        | Err(AuthorityError::Decision(
                            DecisionError::Conflict
                            | DecisionError::Stale
                            | DecisionError::NotFound
                            | DecisionError::Unavailable,
                        )) => {}
                        Err(error) => return Err(authority_error(error)),
                    }
                }
            }
        }
        self.reconcile_closes()
    }
    fn reconcile_closes(&self) -> Result<(), PortError> {
        let requests = if let Some(mut shared) = self.shared_business_authority()? {
            shared.close_batch(self.now()?).map_err(authority_error)?
        } else {
            self.authority
                .lock()
                .map_err(|_| PortError::Busy)?
                .close_batch(self.now()?)
                .map_err(authority_error)?
        };
        if requests.is_empty() {
            return Ok(());
        }
        let workers = requests.len().min(self.lifecycle_dispatch_limit).max(1);
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let acks = Mutex::new(Vec::with_capacity(requests.len()));
        // No authority guard survives network I/O. Lost/wrong replies leave
        // the same durable ClosePending package available after restart.
        if workers <= 1 {
            for request in &requests {
                if let Ok(ack) = self
                    .hosts
                    .close_lifecycle_window(request, self.config.reply_timeout)
                    && ack.matches(request)
                {
                    acks.lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .push(ack);
                }
            }
        } else {
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    let requests = &requests;
                    let next_idx = &next_idx;
                    let acks = &acks;
                    scope.spawn(move || {
                        loop {
                            let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(request) = requests.get(idx) else {
                                break;
                            };
                            if let Ok(ack) = self
                                .hosts
                                .close_lifecycle_window(request, self.config.reply_timeout)
                                && ack.matches(request)
                            {
                                acks.lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                                    .push(ack);
                            }
                        }
                    });
                }
            });
        }
        let acks = acks
            .into_inner()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if acks.is_empty() {
            return Ok(());
        }
        if let Some(shared) = self.shared_business_authority()? {
            let closed = shared
                .apply_business_close_acks_batch(acks, self.now()?)
                .map_err(authority_error)?;
            for session in closed {
                self.notify_session_state_changed(&session);
            }
        } else {
            for ack in acks {
                self.authority
                    .lock()
                    .map_err(|_| PortError::Busy)?
                    .apply_close_ack(&ack, self.now()?)
                    .map_err(authority_error)?;
                self.notify_session_state_changed(&ack.terminal.request.request.binding.session);
            }
        }
        Ok(())
    }
    /// Bounded background reconciliation. A bad node does not prevent attempts
    /// for another record; storage faults invalidate the next snapshot/attempt.
    /// # Errors
    /// Shared authority faults stop the scan. Unknown host work stays pending.
    pub fn reconcile_once(&self) -> Result<usize, PortError> {
        let now = self.now()?;
        let expired_sessions: Vec<sandproof_protocol::lifecycle::SessionId> = {
            let mut authority = self
                .authority
                .lock()
                .map_err(|_| PortError::OutcomeUnknown)?;
            let due = authority
                .snapshot()
                .map_err(authority_error)?
                .sandboxes()
                .iter()
                .filter(|record| record.termination_due(now))
                .filter_map(|record| {
                    record
                        .operations()
                        .first()
                        .map(|op| op.intent().request.binding.session.clone())
                })
                .collect::<Vec<_>>();
            authority.expire_current(now).map_err(authority_error)?;
            due
        };
        for session in &expired_sessions {
            self.notify_session_state_changed(session);
        }
        let completed = self.reconcile_lifecycle_once()?;
        // Only already-committed close work is sent here. New close admission
        // remains after publication reconciliation and its original pin veto.
        self.reconcile_closes()?;
        Ok(completed)
    }
}
pub(crate) fn tenant_id(value: &str) -> Result<TenantId, PortError> {
    // Preserve the existing positive numeric public tenant configuration.
    let numeric = value.parse::<u64>().map_err(|_| PortError::Invalid)?;
    if numeric == 0 {
        return Err(PortError::Invalid);
    }
    numeric
        .to_string()
        .try_into()
        .map_err(|_| PortError::Invalid)
}
pub(crate) fn find<'a>(
    state: &'a CenterState,
    tenant: &TenantId,
    sandbox: &SandboxId,
) -> Result<&'a Sandbox, PortError> {
    state
        .sandboxes()
        .iter()
        .find(|record| {
            record.operations.first().is_some_and(|op| {
                &op.intent().request.binding.key.owner == tenant
                    && op.intent().request.binding.session.as_protocol_id() == sandbox
            })
        })
        .ok_or(PortError::NotFound)
}
fn normalized_duration(value: Option<i64>, config: &CenterConfig) -> Result<u64, PortError> {
    let seconds = value
        .map(|seconds| u64::try_from(seconds).map_err(|_| PortError::Invalid))
        .transpose()?
        .unwrap_or(sandproof_controller_service::DEFAULT_TIMEOUT_SECS);
    if seconds == 0 || seconds > config.max_timeout_secs || seconds > config.max_lifetime_secs {
        return Err(PortError::Invalid);
    }
    Ok(seconds)
}
pub(crate) fn authority_error(error: AuthorityError) -> PortError {
    match error {
        AuthorityError::Decision(DecisionError::Invalid) => PortError::Invalid,
        AuthorityError::Decision(DecisionError::NotFound) => PortError::NotFound,
        AuthorityError::Decision(DecisionError::Unavailable) => PortError::Busy,
        AuthorityError::Decision(DecisionError::Conflict | DecisionError::Stale) => {
            PortError::Conflict
        }
        AuthorityError::Decision(DecisionError::Capacity | DecisionError::Exhausted) => {
            PortError::QuotaExceeded
        }
        AuthorityError::Store(_) => {
            // Preserve the closed original cause before a background caller
            // discards this result or attempts recovery of the same authority.
            diagnostics::emit(
                diagnostics::Stage::AuthorityStore,
                diagnostics::Failure::Authority(error),
            );
            PortError::OutcomeUnknown
        }
        AuthorityError::RecoveryRequired => PortError::OutcomeUnknown,
    }
}

#[cfg(test)]
mod scaling_tests {
    use super::*;

    #[test]
    fn lifecycle_dispatch_limit_scales_from_max_sandboxes() {
        assert_eq!(derive_lifecycle_dispatch_limit(1), 8);
        assert_eq!(derive_lifecycle_dispatch_limit(4), 8);
        assert_eq!(derive_lifecycle_dispatch_limit(8), 8);
        assert_eq!(derive_lifecycle_dispatch_limit(32), 32);
        assert_eq!(derive_lifecycle_dispatch_limit(64), 64);
        assert_eq!(derive_lifecycle_dispatch_limit(128), 64);
    }

    #[test]
    fn bounded_recorded_intents_evicts_fifo_without_clearing_recent_entries() {
        let mut cache = BoundedRecordedIntents::default();
        let make_key = |seq: u64| RecordedIntentKey {
            deployment_id: "dep".to_owned(),
            node_id: "host-a".to_owned(),
            node_generation: 1,
            session: format!("sb-{seq}"),
            accepted_version: 1,
            key_deployment: "dep".to_owned(),
            key_owner: "1".to_owned(),
            key_window: 1,
            key_sequence: seq,
        };
        for seq in 1..=(MAX_RECORDED_LIFECYCLE_INTENTS as u64) {
            cache.insert(make_key(seq));
        }
        assert_eq!(cache.set.len(), MAX_RECORDED_LIFECYCLE_INTENTS);
        assert_eq!(cache.order.len(), MAX_RECORDED_LIFECYCLE_INTENTS);

        // Inserting one beyond the cap must evict ONLY the oldest entry (seq=1),
        // never wiping the other 511 entries.
        cache.insert(make_key(MAX_RECORDED_LIFECYCLE_INTENTS as u64 + 1));
        assert_eq!(cache.set.len(), MAX_RECORDED_LIFECYCLE_INTENTS);
        assert!(!cache.contains(&make_key(1)));
        assert!(cache.contains(&make_key(2)));
        assert!(cache.contains(&make_key(MAX_RECORDED_LIFECYCLE_INTENTS as u64 + 1)));

        // Duplicate insert does not double-count or evict anything.
        cache.insert(make_key(2));
        assert_eq!(cache.set.len(), MAX_RECORDED_LIFECYCLE_INTENTS);
        assert!(cache.contains(&make_key(2)));

        // Explicit remove evicts cleanly and preserves remaining entries.
        cache.remove(&make_key(2));
        assert!(!cache.contains(&make_key(2)));
        assert_eq!(cache.set.len(), MAX_RECORDED_LIFECYCLE_INTENTS - 1);
    }
}
