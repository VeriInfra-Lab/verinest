#![forbid(unsafe_code)]

//! One host application owns reception, execution and recovery. No second writer.
use sandproof_controller_service::{
    InternalTemplate, JournalError,
    application::{
        ApplicationError, ControllerApplication, ControllerHost, ExpiryReport, RecoveryReport,
    },
    templates::ComputeLimits,
};
use sandproof_internal::template::{ValidationEvidence, ValidationReceiver, ValidationRequest};
use sandproof_internal::{LifecycleReceiver, ReceiveError};
use sandproof_protocol::internal::NodeIdentity;
use sandproof_protocol::lifecycle::AcceptedLifecycleIntent;
use std::sync::Arc;
use std::sync::atomic::AtomicUsize;
use tokio::sync::{Notify, OwnedSemaphorePermit, Semaphore};

mod branching;
#[cfg(unix)]
mod checkpoint_fork;
#[cfg(unix)]
pub mod checkpoint_material;
mod checkpoint_save;
pub mod data_gateway;
#[cfg(unix)]
pub use checkpoint_fork::{HistoricalPrepareBinding, HistoricalPrepareGuest};
pub use checkpoint_save::{CheckpointGuestBinding, CheckpointGuestPort};
pub use data_gateway::{
    ActivityLeaseGuard, IdleTransitionDecision, SandboxActivityTracker, decide_idle_action,
};
mod driver;
mod facade;
mod observation;
mod promote;
mod status_admission;
pub use driver::{DriveReport, DriverConfig, TemplateSource};
#[cfg(target_os = "linux")]
pub use driver::{PrewarmDriverConfig, PrewarmPoolPort, run_prewarm_driver};
pub use facade::HostFacade;
pub use promote::{
    BranchdControlWinnerCleaner, Mode2WinnerCleaner, Mode2WinnerCleanupError, Mode2WinnerTarget,
    UnconfiguredMode2WinnerCleaner,
};

// Closed categories only; the finite sink never controls admission or retries.
fn create_observation_failure(category: &'static str) {
    use std::{io::Write, sync::atomic::Ordering};
    static EMITTED: AtomicUsize = AtomicUsize::new(0);
    if EMITTED
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
            (n < 64).then_some(n + 1)
        })
        .is_ok()
    {
        let unix_ms = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .ok()
            .map(|d| d.as_millis());
        let _ = writeln!(
            std::io::stderr().lock(),
            "host_create_observation unix_ms={unix_ms:?} cause={category}"
        );
    }
}

const LONG_POLL_RECHECK_SLICE: std::time::Duration = std::time::Duration::from_millis(80);

struct SessionNotifier {
    global: Arc<Notify>,
    sessions: std::sync::Mutex<std::collections::HashMap<String, std::sync::Weak<Notify>>>,
}

impl SessionNotifier {
    fn new() -> Self {
        Self {
            global: Arc::new(Notify::new()),
            sessions: std::sync::Mutex::new(std::collections::HashMap::new()),
        }
    }

    fn session_notify(&self, session: &str) -> Arc<Notify> {
        let mut map = self
            .sessions
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        map.retain(|_, weak| weak.strong_count() > 0);
        if let Some(existing) = map.get(session).and_then(std::sync::Weak::upgrade) {
            return existing;
        }
        let notify = Arc::new(Notify::new());
        map.insert(session.to_owned(), Arc::downgrade(&notify));
        notify
    }

    fn notify_session(&self, session: &str) {
        let target = {
            let mut map = self
                .sessions
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            map.retain(|_, weak| weak.strong_count() > 0);
            map.get(session).and_then(std::sync::Weak::upgrade)
        };
        if let Some(notify) = target {
            notify.notify_waiters();
        }
    }

    fn notify_all(&self) {
        self.global.notify_waiters();
        let targets: Vec<Arc<Notify>> = {
            let mut map = self
                .sessions
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            map.retain(|_, weak| weak.strong_count() > 0);
            map.values().filter_map(std::sync::Weak::upgrade).collect()
        };
        for notify in targets {
            notify.notify_waiters();
        }
    }
}

/// Separate bounded budgets for control, observation, normal work and cleanup.
/// A canceled caller retains its permit until actual blocking work has exited.
pub struct HostLifecycle<H: ControllerHost> {
    application: Arc<ControllerApplication<H>>,
    work: Arc<Semaphore>,
    status: Arc<Semaphore>,
    control: Arc<Semaphore>,
    observations: Arc<Semaphore>,
    observation_waiters: Arc<Semaphore>,
    cleanup: Arc<Semaphore>,
    max_work: usize,
    scan_cursor: Arc<AtomicUsize>,
    wakeup: Arc<Notify>,
    session_notifier: Arc<SessionNotifier>,
    mode2_winner_cleaner: Arc<dyn Mode2WinnerCleaner>,
}
impl<H: ControllerHost> Clone for HostLifecycle<H> {
    fn clone(&self) -> Self {
        Self {
            application: Arc::clone(&self.application),
            work: Arc::clone(&self.work),
            status: Arc::clone(&self.status),
            control: Arc::clone(&self.control),
            observations: Arc::clone(&self.observations),
            observation_waiters: Arc::clone(&self.observation_waiters),
            cleanup: Arc::clone(&self.cleanup),
            max_work: self.max_work,
            scan_cursor: Arc::clone(&self.scan_cursor),
            wakeup: Arc::clone(&self.wakeup),
            session_notifier: Arc::clone(&self.session_notifier),
            mode2_winner_cleaner: Arc::clone(&self.mode2_winner_cleaner),
        }
    }
}
fn branch_lifecycle_error(error: &JournalError) -> ApplicationError {
    match error {
        JournalError::Conflict => ApplicationError::Conflict,
        JournalError::MaintenanceCapacity => ApplicationError::QuotaExceeded,
        _ => ApplicationError::OutcomeUnknown,
    }
}

impl<H: ControllerHost + Send + 'static> HostLifecycle<H> {
    /// Reconfirm the original appended close from the authenticated center.
    /// # Errors
    /// Unknown target work, undrained routes or incomplete physical cleanup
    /// keep the same center responsibility pending.
    pub async fn drive_branch_resume_cleanup(
        &self,
        request: sandproof_controller_service::application::branching::BranchResumeCleanup,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<
        Option<sandproof_controller_service::application::branching::BranchResumeCleanupReceipt>,
        ApplicationError,
    > {
        let permit = self.work_permit(false)?;
        self.execute_blocking(permit, move |app| {
            app.reconfirm_recorded_branch_cleanup(&request, &context)
        })
        .await
    }

    /// Protected registration entry for a center-confirmed frozen Unload.
    /// # Errors
    /// Changed identities, roster, or unknown source work refuse.
    pub async fn drive_frozen_branch_unload(
        &self,
        roster: sandproof_controller_service::application::branching::BranchSnapshot,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<
        Option<sandproof_controller_service::application::branching::BranchFreezeReceipt>,
        ApplicationError,
    > {
        let work = self.work_permit(false)?;
        self.execute_blocking(work, move |app| {
            let intent = roster.unload();
            app.record_frozen_branch_unload(&roster, &context)
                .map_err(|error| branch_lifecycle_error(&error))?;
            app.advance_recorded_frozen_lifecycle_unload(
                intent,
                &intent.request.binding.node,
                &roster,
            )?;
            app.observe_branch_freeze_receipt(intent, &context)
                .map_err(|error| branch_lifecycle_error(&error))
        })
        .await
    }

    /// Protected registration entry for the center's exact original Resume permit.
    /// # Errors
    /// Unknown, changed or incomplete installation retains the same decision.
    pub async fn drive_frozen_branch_resume(
        &self,
        permit: sandproof_controller_service::application::branching::BranchResumePermit,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        compute: ComputeLimits,
    ) -> Result<
        Option<sandproof_controller_service::application::branching::BranchResumeReceipt>,
        ApplicationError,
    > {
        let work = self.work_permit(false)?;
        self.execute_blocking(work, move |app| {
            app.record_lifecycle_intent(&permit.resume, &context)
                .map_err(|error| branch_lifecycle_error(&error))?;
            app.advance_recorded_branch_resume(
                &permit,
                &permit.resume.request.binding.node,
                compute,
            )?;
            app.observe_branch_resume_receipt(&permit, &context)
                .map_err(|error| branch_lifecycle_error(&error))
        })
        .await
    }

    async fn observe_create_using(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        selected: Option<sandproof_protocol::checkpoint::restore::RestoreRouteIdentity>,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, ReceiveError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| {
                create_observation_failure("AdmissionCapacity");
                ReceiveError::Capacity
            })?;
        let app = Arc::clone(&self.application);
        let observation = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            let view = match &selected {
                Some(route) => app.observe_checkpoint_lifecycle_create(&intent, &context, route),
                None => app.observe_lifecycle_create(&intent, &context),
            }
            .map_err(|error| match error {
                JournalError::Conflict => {
                    create_observation_failure("JournalConflict");
                    ReceiveError::Conflict
                }
                JournalError::MaintenanceCapacity => {
                    create_observation_failure("JournalCapacity");
                    ReceiveError::Capacity
                }
                _ => {
                    create_observation_failure("JournalUnavailable");
                    ReceiveError::Unavailable
                }
            })?;
            Ok(observation::project(view))
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        if matches!(
            observation.readiness,
            sandproof_protocol::lifecycle::CurrentCreateReadiness::Pending
        ) {
            self.wake_driver();
        }
        Ok(observation)
    }

    /// Trusted assembly supplies the original fully configured application.
    #[must_use]
    pub fn new(application: Arc<ControllerApplication<H>>) -> Self {
        Self {
            application,
            work: Arc::new(Semaphore::new(4)),
            status: Arc::new(Semaphore::new(1)),
            control: Arc::new(Semaphore::new(2)),
            observations: Arc::new(Semaphore::new(2)),
            observation_waiters: Arc::new(Semaphore::new(2)),
            cleanup: Arc::new(Semaphore::new(1)),
            max_work: 4,
            scan_cursor: Arc::new(AtomicUsize::new(0)),
            wakeup: Arc::new(Notify::new()),
            session_notifier: Arc::new(SessionNotifier::new()),
            mode2_winner_cleaner: Arc::new(UnconfiguredMode2WinnerCleaner),
        }
    }

    /// Attach the cleaner responsible for deleting pinned Mode 2 winners after Mode 1 commit.
    #[must_use]
    pub fn with_mode2_winner_cleaner(mut self, cleaner: Arc<dyn Mode2WinnerCleaner>) -> Self {
        self.mode2_winner_cleaner = cleaner;
        self
    }

    pub fn wake_driver(&self) {
        self.wakeup.notify_one();
    }

    pub(crate) fn session_notify(&self, session: &str) -> Arc<Notify> {
        self.session_notifier.session_notify(session)
    }

    pub fn notify_session_changed(&self, session: &str) {
        self.session_notifier.notify_session(session);
    }

    pub fn notify_all_sessions_changed(&self) {
        self.session_notifier.notify_all();
    }

    pub fn notify_state_changed(&self) {
        self.notify_all_sessions_changed();
    }

    #[must_use]
    pub fn active_work(&self) -> usize {
        self.max_work - self.work.available_permits() + 1 - self.cleanup.available_permits()
    }

    #[must_use]
    pub fn scan_count(&self) -> usize {
        self.scan_cursor.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Advance only an already recorded request using original local workflows.
    /// No implicit reception, retries, template alias resolution or VM replacement.
    /// # Errors
    /// Busy/unknown work remains held by the original durable identity.
    pub async fn advance(
        &self,
        request: AcceptedLifecycleIntent,
        template: Option<InternalTemplate>,
        compute: ComputeLimits,
    ) -> Result<sandproof_controller_service::LifecycleWorkState, ApplicationError> {
        let session = request
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let permit = self.work_permit(false)?;
        let result = self
            .execute_blocking(permit, move |app| {
                app.advance_recorded_lifecycle_create_with_verification(
                    &request,
                    &request.request.binding.node,
                    template,
                    compute,
                    None,
                )
            })
            .await?;
        self.notify_session_changed(&session);
        self.wake_driver();
        Ok(result)
    }

    /// One bounded snapshot of original pending identities for the trusted
    /// worker. Template resolution is a separate protected cache concern;
    /// renewal/destruction/recovery do not require source artifacts.
    /// # Errors
    /// Shared authority errors or wrong registered identity abort the scan.
    pub async fn pending(
        &self,
        node: NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, ApplicationError> {
        self.blocking(move |app| {
            app.lifecycle_pending_creates(&node)
                .map_err(|_| ApplicationError::OutcomeUnknown)
        })
        .await
    }

    /// One bounded health waiter shares only the observation budget. Slow host
    /// sampling cannot consume the reserved intent-recording/control capacity.
    /// # Errors
    /// Unknown observations never refresh a node as healthy.
    pub async fn free_resources(
        &self,
        node: NodeIdentity,
        compute: ComputeLimits,
    ) -> Result<(u64, sandproof_protocol::internal::lifecycle::Resources), ApplicationError> {
        let (observed_at_ms, free, _) = self.free_capacity(node, compute).await?;
        Ok((observed_at_ms, free))
    }

    /// Physical free capacity separating new-session `free.instances` from
    /// physical `free_execution_slots` available to resume existing sessions.
    /// # Errors
    /// Unknown observations never refresh a node as healthy.
    pub async fn free_capacity(
        &self,
        node: NodeIdentity,
        compute: ComputeLimits,
    ) -> Result<(u64, sandproof_protocol::internal::lifecycle::Resources, u64), ApplicationError>
    {
        let permits = status_admission::acquire(&self.observations, &self.status).await?;
        let app = Arc::clone(&self.application);
        tokio::task::spawn_blocking(move || {
            let _permits = permits;
            app.internal_free_capacity(&node, compute)
        })
        .await
        .map_err(|_| ApplicationError::Busy)?
    }
    /// Original physical lease/peak validation before managed cache writes.
    /// # Errors
    /// A busy original worker, changed registration or low reserve refuses.
    pub async fn cache_storage_ready(
        &self,
        node: NodeIdentity,
        cache: sandproof_controller_service::physical_storage::PhysicalTemplateCache,
    ) -> Result<(), ApplicationError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| ApplicationError::Busy)?;
        let app = Arc::clone(&self.application);
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.validate_internal_cache_storage(&node, &cache)
        })
        .await
        .map_err(|_| ApplicationError::OutcomeUnknown)?
    }

    /// Startup/periodic reconciliation even if the center is disconnected.
    /// Preserve independent local expiry; never reset a lifetime on restart.
    /// # Errors
    /// Shared authority faults abort; reports retain local unknown work.
    pub async fn recover(&self) -> Result<(RecoveryReport, ExpiryReport), ApplicationError> {
        let candidates = self
            .blocking(|app| {
                app.accept_due_work()?;
                app.pending_workflows()
            })
            .await?;
        let mut workers = tokio::task::JoinSet::new();
        let mut report = RecoveryReport::default();
        for (sandbox, terminal) in candidates {
            let Ok(permit) = self.work_permit(terminal) else {
                report.unresolved_sandboxes += 1;
                continue;
            };
            let host = self.clone();
            workers.spawn(async move {
                host.execute_blocking(permit, move |app| app.advance_current_workflow(sandbox))
                    .await
            });
        }
        while let Some(result) = workers.join_next().await {
            match result.map_err(|_| ApplicationError::OutcomeUnknown)? {
                Ok(true) => {
                    report.workflows_completed += 1;
                    self.notify_state_changed();
                }
                Ok(false) | Err(ApplicationError::Busy) => report.unresolved_sandboxes += 1,
                Err(error) => return Err(error),
            }
        }
        Ok((report, ExpiryReport::default()))
    }

    fn work_permit(&self, cleanup: bool) -> Result<OwnedSemaphorePermit, ApplicationError> {
        Arc::clone(if cleanup { &self.cleanup } else { &self.work })
            .try_acquire_owned()
            .map_err(|_| ApplicationError::Busy)
    }

    async fn execute_blocking<T: Send + 'static>(
        &self,
        permit: OwnedSemaphorePermit,
        run: impl FnOnce(&ControllerApplication<H>) -> Result<T, ApplicationError> + Send + 'static,
    ) -> Result<T, ApplicationError> {
        let app = Arc::clone(&self.application);
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            run(&app)
        })
        .await
        .map_err(|_| ApplicationError::OutcomeUnknown)?
    }

    async fn blocking<T: Send + 'static>(
        &self,
        run: impl FnOnce(&ControllerApplication<H>) -> Result<T, ApplicationError> + Send + 'static,
    ) -> Result<T, ApplicationError> {
        let permit = Arc::clone(&self.control)
            .try_acquire_owned()
            .map_err(|_| ApplicationError::Busy)?;
        let app = Arc::clone(&self.application);
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            run(&app)
        })
        .await
        .map_err(|_| ApplicationError::Busy)?
    }
}
impl<H: ControllerHost + Send + 'static> LifecycleReceiver for HostLifecycle<H> {
    async fn observe_unload(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::UnloadObservation, ReceiveError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        let observation = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.observe_lifecycle_unloaded(&intent, &context)
                .map_err(|error| match error {
                    JournalError::Conflict => ReceiveError::Conflict,
                    JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                    _ => ReceiveError::Unavailable,
                })
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        if matches!(
            observation.outcome,
            sandproof_protocol::lifecycle::UnloadOutcome::Pending
        ) {
            self.wake_driver();
        }
        Ok(observation)
    }

    async fn observe_unload_wait(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::UnloadObservation, ReceiveError> {
        let wait_ms = wait_ms.min(10_000);
        if wait_ms == 0 {
            return self.observe_unload(intent, context).await;
        }
        let session_notify =
            self.session_notify(intent.request.binding.session.as_protocol_id().as_str());
        let deadline = tokio::time::Instant::now() + std::time::Duration::from_millis(wait_ms);
        loop {
            let session_notified = session_notify.notified();
            let global_notified = self.session_notifier.global.notified();
            tokio::pin!(session_notified);
            tokio::pin!(global_notified);
            session_notified.as_mut().enable();
            global_notified.as_mut().enable();
            let observation = self.observe_unload(intent.clone(), context.clone()).await?;
            if !matches!(
                observation.outcome,
                sandproof_protocol::lifecycle::UnloadOutcome::Pending
            ) {
                return Ok(observation);
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return Ok(observation);
            }
            let slice = (deadline - now).min(LONG_POLL_RECHECK_SLICE);
            let _ = tokio::time::timeout(slice, async {
                tokio::select! {
                    () = session_notified => {},
                    () = global_notified => {},
                }
            })
            .await;
        }
    }

    async fn confirm_renewal(
        &self,
        result: sandproof_protocol::lifecycle::RenewalConfirmation,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::ConfirmedRenewal, ReceiveError> {
        let session = result
            .request
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let permit = Arc::clone(&self.control)
            .try_acquire_owned()
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        let confirmed = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.confirm_lifecycle_renewal(&result, &context)
                .map_err(|error| match error {
                    JournalError::Conflict => ReceiveError::Conflict,
                    JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                    _ => ReceiveError::Unavailable,
                })
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        self.notify_session_changed(&session);
        self.wake_driver();
        Ok(confirmed)
    }

    async fn confirm_terminal(
        &self,
        result: sandproof_protocol::lifecycle::TerminalLifecycleObservation,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::ConfirmedLifecycleResult, ReceiveError> {
        let session = result
            .request
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let permit = Arc::clone(&self.control)
            .try_acquire_owned()
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        let confirmed = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.confirm_lifecycle_terminal(&result, &context)
                .map_err(|error| match error {
                    JournalError::Conflict => ReceiveError::Conflict,
                    JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                    _ => ReceiveError::Unavailable,
                })
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        self.notify_session_changed(&session);
        self.wake_driver();
        Ok(confirmed)
    }

    async fn close_window(
        &self,
        request: sandproof_protocol::lifecycle::LifecycleWindowClose,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::ClosedLifecycleWindow, ReceiveError> {
        let session = request
            .terminal
            .request
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let permit = Arc::clone(&self.control)
            .try_acquire_owned()
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        let closed = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.close_lifecycle_window(&request, &context)
                .map_err(|error| match error {
                    JournalError::Conflict => ReceiveError::Conflict,
                    JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                    _ => ReceiveError::Unavailable,
                })
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        self.notify_session_changed(&session);
        self.wake_driver();
        Ok(closed)
    }

    async fn observe_terminal(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::TerminalLifecycleObservation, ReceiveError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        let observation = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            let cleaned = app
                .lifecycle_destroy_cleaned(&intent, &context)
                .map_err(|error| match error {
                    JournalError::Conflict => ReceiveError::Conflict,
                    JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                    _ => ReceiveError::Unavailable,
                })?;
            Ok(
                sandproof_protocol::lifecycle::TerminalLifecycleObservation {
                    request: intent,
                    status: if cleaned {
                        sandproof_protocol::lifecycle::TerminalStatus::Cleaned
                    } else {
                        sandproof_protocol::lifecycle::TerminalStatus::Pending
                    },
                },
            )
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        if observation.status == sandproof_protocol::lifecycle::TerminalStatus::Pending {
            self.wake_driver();
        }
        Ok(observation)
    }

    async fn observe_terminal_wait(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::TerminalLifecycleObservation, ReceiveError> {
        let wait_ms = wait_ms.min(10_000);
        if wait_ms == 0 {
            return self.observe_terminal(intent, context).await;
        }
        let session_notify =
            self.session_notify(intent.request.binding.session.as_protocol_id().as_str());
        let deadline = tokio::time::Instant::now() + std::time::Duration::from_millis(wait_ms);
        loop {
            let session_notified = session_notify.notified();
            let global_notified = self.session_notifier.global.notified();
            tokio::pin!(session_notified);
            tokio::pin!(global_notified);
            session_notified.as_mut().enable();
            global_notified.as_mut().enable();
            let observation = self
                .observe_terminal(intent.clone(), context.clone())
                .await?;
            if observation.status != sandproof_protocol::lifecycle::TerminalStatus::Pending {
                return Ok(observation);
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return Ok(observation);
            }
            let slice = (deadline - now).min(LONG_POLL_RECHECK_SLICE);
            let _ = tokio::time::timeout(slice, async {
                tokio::select! {
                    () = session_notified => {},
                    () = global_notified => {},
                }
            })
            .await;
        }
    }

    async fn observe_create(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, ReceiveError> {
        self.observe_create_using(intent, context, None).await
    }

    async fn observe_create_wait(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, ReceiveError> {
        let wait_ms = wait_ms.min(10_000);
        if wait_ms == 0 {
            return self.observe_create(intent, context).await;
        }
        let session_notify =
            self.session_notify(intent.request.binding.session.as_protocol_id().as_str());
        let deadline = tokio::time::Instant::now() + std::time::Duration::from_millis(wait_ms);
        loop {
            let session_notified = session_notify.notified();
            let global_notified = self.session_notifier.global.notified();
            tokio::pin!(session_notified);
            tokio::pin!(global_notified);
            session_notified.as_mut().enable();
            global_notified.as_mut().enable();
            let observation = self.observe_create(intent.clone(), context.clone()).await?;
            if !matches!(
                observation.readiness,
                sandproof_protocol::lifecycle::CurrentCreateReadiness::Pending
            ) {
                return Ok(observation);
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return Ok(observation);
            }
            let slice = (deadline - now).min(LONG_POLL_RECHECK_SLICE);
            let _ = tokio::time::timeout(slice, async {
                tokio::select! {
                    () = session_notified => {},
                    () = global_notified => {},
                }
            })
            .await;
        }
    }

    async fn observe_checkpoint_create(
        &self,
        request: sandproof_internal::lifecycle::CheckpointCreateObservationRequest,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, ReceiveError> {
        self.observe_create_using(request.original, context, Some(request.selected))
            .await
    }
    async fn observe_resume(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, ReceiveError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        let observation = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.observe_lifecycle_resume(&intent, &context)
                .map_err(|error| match error {
                    JournalError::Conflict => ReceiveError::Conflict,
                    JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                    _ => ReceiveError::Unavailable,
                })
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        if matches!(
            observation.readiness,
            sandproof_protocol::lifecycle::CurrentResumeReadiness::Pending
        ) {
            self.wake_driver();
        }
        Ok(observation)
    }
    async fn observe_resume_wait(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        wait_ms: u64,
    ) -> Result<sandproof_protocol::lifecycle::ResumeObservation, ReceiveError> {
        let wait_ms = wait_ms.min(10_000);
        if wait_ms == 0 {
            return self.observe_resume(intent, context).await;
        }
        let session_notify =
            self.session_notify(intent.request.binding.session.as_protocol_id().as_str());
        let deadline = tokio::time::Instant::now() + std::time::Duration::from_millis(wait_ms);
        loop {
            let session_notified = session_notify.notified();
            let global_notified = self.session_notifier.global.notified();
            tokio::pin!(session_notified);
            tokio::pin!(global_notified);
            session_notified.as_mut().enable();
            global_notified.as_mut().enable();
            let observation = self.observe_resume(intent.clone(), context.clone()).await?;
            if !matches!(
                observation.readiness,
                sandproof_protocol::lifecycle::CurrentResumeReadiness::Pending
            ) {
                return Ok(observation);
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return Ok(observation);
            }
            let slice = (deadline - now).min(LONG_POLL_RECHECK_SLICE);
            let _ = tokio::time::timeout(slice, async {
                tokio::select! {
                    () = session_notified => {},
                    () = global_notified => {},
                }
            })
            .await;
        }
    }
    async fn record_lifecycle(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<sandproof_protocol::lifecycle::RecordedLifecycleIntent, ReceiveError> {
        let session = intent
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let is_destroy = matches!(
            intent.request.operation,
            sandproof_protocol::lifecycle::LifecycleOperation::Destroy {}
        );
        let deadline =
            is_destroy.then(|| tokio::time::Instant::now() + std::time::Duration::from_secs(10));
        let session_notify = is_destroy.then(|| self.session_notify(&session));
        loop {
            let mut session_notified = session_notify
                .as_ref()
                .map(|notify| Box::pin(notify.notified()));
            let mut global_notified =
                is_destroy.then(|| Box::pin(self.session_notifier.global.notified()));
            if let Some(fut) = session_notified.as_mut() {
                fut.as_mut().enable();
            }
            if let Some(fut) = global_notified.as_mut() {
                fut.as_mut().enable();
            }
            match self
                .record_lifecycle_once(intent.clone(), context.clone())
                .await
            {
                Ok((recorded, changed)) => {
                    if changed {
                        self.notify_session_changed(&session);
                        self.wake_driver();
                    }
                    return Ok(recorded);
                }
                Err((mapped, true)) if is_destroy => {
                    if !matches!(mapped, ReceiveError::Capacity) {
                        self.wake_driver();
                    }
                    let Some(deadline) = deadline else {
                        return Err(mapped);
                    };
                    let now = tokio::time::Instant::now();
                    if now >= deadline {
                        return Err(mapped);
                    }
                    let slice = (deadline - now).min(LONG_POLL_RECHECK_SLICE);
                    let _ = tokio::time::timeout(slice, async {
                        match (session_notified, global_notified) {
                            (Some(s), Some(g)) => tokio::select! {
                                () = s => {},
                                () = g => {},
                            },
                            _ => std::future::pending::<()>().await,
                        }
                    })
                    .await;
                }
                Err((mapped, _)) => return Err(mapped),
            }
        }
    }
}

impl<H: ControllerHost + Send + 'static> HostLifecycle<H> {
    async fn record_lifecycle_once(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<(sandproof_protocol::lifecycle::RecordedLifecycleIntent, bool), (ReceiveError, bool)>
    {
        let permit = Arc::clone(&self.control)
            .try_acquire_owned()
            .map_err(|_| (ReceiveError::Capacity, true))?;
        let app = Arc::clone(&self.application);
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            let prior = app
                .lifecycle_work_state_for_recorded(&intent, &intent.request.binding.node)
                .ok();
            let state = app
                .record_lifecycle_intent(&intent, &context)
                .map_err(|error| {
                    let mapped = match error {
                        JournalError::Conflict => ReceiveError::Conflict,
                        JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                        _ => ReceiveError::Unavailable,
                    };
                    // `guard_destroy` is the sole source of `JournalError::UnresolvedAction`
                    // in `record_lifecycle_intent` (reclaim/release pending on a fast-committed
                    // `Paused` sandbox); the caller retries `Destroy` within its bounded window.
                    (mapped, matches!(error, JournalError::UnresolvedAction))
                })?;
            let mut renew_applied = false;
            if state.current
                && !state.terminal
                && matches!(
                    intent.request.operation,
                    sandproof_protocol::lifecycle::LifecycleOperation::Renew { .. }
                )
            {
                app.apply_lifecycle_renew(&intent, &context)
                    .map_err(|error| {
                        let mapped = match error {
                            ApplicationError::Invalid
                            | ApplicationError::NotFound
                            | ApplicationError::Conflict => ReceiveError::Conflict,
                            ApplicationError::Busy => ReceiveError::Capacity,
                            _ => ReceiveError::Unavailable,
                        };
                        (mapped, false)
                    })?;
                renew_applied = true;
            }
            let changed = prior.as_ref() != Some(&state) || renew_applied;
            Ok((
                sandproof_protocol::lifecycle::RecordedLifecycleIntent {
                    intent: state.intent,
                    current_session_version: state.current_session_version,
                    current: state.current,
                    terminal: state.terminal,
                },
                changed,
            ))
        })
        .await
        .map_err(|_| (ReceiveError::Unavailable, false))?
    }
}

impl<H: ControllerHost + Send + 'static> ValidationReceiver for HostLifecycle<H> {
    async fn validation_evidence(
        &self,
        request: ValidationRequest,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<ValidationEvidence, ReceiveError> {
        let permit = Arc::clone(&self.control)
            .try_acquire_owned()
            .map_err(|_| ReceiveError::Capacity)?;
        let app = Arc::clone(&self.application);
        tokio::task::spawn_blocking(move || {
            let _permit = permit;
            app.lifecycle_validation_evidence(
                &request.create,
                &request.terminal,
                &request.revision,
                &request.publication,
                &context,
            )
            .map_err(|error| match error {
                JournalError::Conflict => ReceiveError::Conflict,
                JournalError::MaintenanceCapacity => ReceiveError::Capacity,
                _ => ReceiveError::Unavailable,
            })
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)?
    }
}

#[cfg(test)]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "shared original application fixture"
)]
#[path = "../../controller/service/tests/support/lifecycle_application.rs"]
mod long_poll_local;

#[cfg(test)]
mod long_poll_tests {
    use super::long_poll_local as local;
    use super::*;
    use sandproof_controller_service::{InternalTemplate, capture::SourceProcessIdentity};
    use sandproof_protocol::internal::lifecycle::CreateBinding;
    use sandproof_protocol::lifecycle::{
        CurrentCreateReadiness, CurrentResumeReadiness, ExpectedSession, LifecycleOperation,
        TerminalStatus, UnloadOutcome,
    };
    use std::sync::Mutex;
    use std::time::{Duration, Instant};

    struct Templates;
    impl TemplateSource for Templates {
        fn bound(&self, binding: &CreateBinding) -> Result<InternalTemplate, ApplicationError> {
            let original = local::fixture::template();
            if binding.template_revision != original.revision
                || binding.template_digest != original.digest
            {
                return Err(ApplicationError::NotFound);
            }
            Ok(original)
        }
    }

    fn setup_host_with_lose_activation(
        lose_activation: bool,
    ) -> (
        tempfile::TempDir,
        Arc<ControllerApplication<local::fixture::TestHost>>,
        HostLifecycle<local::fixture::TestHost>,
        AcceptedLifecycleIntent,
    ) {
        let dir = tempfile::tempdir().unwrap();
        let state = Arc::new(Mutex::new(local::fixture::State {
            epoch: local::fixture::TestEpoch::Matching,
            lose_activation,
            source: Some(SourceProcessIdentity {
                pid: 1234,
                start_time_ticks: 5678,
                boot_id: "fixture-boot".into(),
            }),
            ..local::fixture::State::default()
        }));
        let app = Arc::new(local::application(&dir.path().join("db"), state, true));
        app.establish_lifecycle_host_epoch().unwrap();
        let host = HostLifecycle::new(Arc::clone(&app));
        let create = local::request();
        (dir, app, host, create)
    }

    fn setup_host() -> (
        tempfile::TempDir,
        Arc<ControllerApplication<local::fixture::TestHost>>,
        HostLifecycle<local::fixture::TestHost>,
        AcceptedLifecycleIntent,
    ) {
        setup_host_with_lose_activation(false)
    }

    #[tokio::test]
    async fn observe_wait_zero_returns_immediately_and_expiry_returns_pending() {
        let (_dir, _app, host, create) = setup_host();
        let ctx = local::context();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();

        let started = Instant::now();
        let obs = host
            .observe_create_wait(create.clone(), ctx.clone(), 0)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert!(matches!(obs.readiness, CurrentCreateReadiness::Pending));

        let started = Instant::now();
        let obs = host
            .observe_create_wait(create.clone(), ctx.clone(), 60)
            .await
            .unwrap();
        assert!(started.elapsed() >= Duration::from_millis(50));
        assert!(matches!(obs.readiness, CurrentCreateReadiness::Pending));

        host.advance(
            create.clone(),
            Some(local::fixture::template()),
            local::fixture::compute(),
        )
        .await
        .unwrap();
        let mut unload = create.clone();
        unload.accepted_version = 2;
        unload.request.binding.expected = ExpectedSession::Version(1);
        unload.request.binding.key.sequence = 2.try_into().unwrap();
        unload.request.operation = LifecycleOperation::Unload {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
        };
        host.record_lifecycle(unload.clone(), ctx.clone())
            .await
            .unwrap();
        let started = Instant::now();
        let unload_obs = host
            .observe_unload_wait(unload, ctx.clone(), 0)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert!(matches!(unload_obs.outcome, UnloadOutcome::Pending));

        let mut destroy = create;
        destroy.accepted_version = 3;
        destroy.request.binding.expected = ExpectedSession::Version(2);
        destroy.request.binding.key.sequence = 3.try_into().unwrap();
        destroy.request.operation = LifecycleOperation::Destroy {};
        host.record_lifecycle(destroy.clone(), ctx.clone())
            .await
            .unwrap();
        let started = Instant::now();
        let term_obs = host.observe_terminal_wait(destroy, ctx, 60).await.unwrap();
        assert!(started.elapsed() >= Duration::from_millis(50));
        assert_eq!(term_obs.status, TerminalStatus::Pending);
    }

    #[tokio::test]
    async fn observe_resume_wait_zero_returns_immediately_and_expiry_returns_pending() {
        let ctx = local::context();
        let (_dir, _app, resume_host, resume_create) = setup_host_with_lose_activation(true);
        resume_host
            .record_lifecycle(resume_create.clone(), ctx.clone())
            .await
            .unwrap();
        resume_host
            .advance(
                resume_create.clone(),
                Some(local::fixture::template()),
                local::fixture::compute(),
            )
            .await
            .unwrap();
        let mut unload = resume_create.clone();
        unload.accepted_version = 2;
        unload.request.binding.expected = ExpectedSession::Version(1);
        unload.request.binding.key.sequence = 2.try_into().unwrap();
        unload.request.operation = LifecycleOperation::Unload {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
        };
        resume_host
            .record_lifecycle(unload, ctx.clone())
            .await
            .unwrap();
        let mut resume = resume_create;
        resume.accepted_version = 3;
        resume.request.binding.expected = ExpectedSession::Version(2);
        resume.request.binding.key.sequence = 3.try_into().unwrap();
        resume.request.operation = LifecycleOperation::Resume {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            target_incarnation: 102.try_into().unwrap(),
            manifest_digest: sandproof_protocol::lifecycle::ContentDigest::from_sha256([7; 32]),
        };
        resume_host
            .record_lifecycle(resume.clone(), ctx.clone())
            .await
            .unwrap();
        let started = Instant::now();
        let resume_obs = resume_host
            .observe_resume_wait(resume.clone(), ctx.clone(), 0)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert!(matches!(
            resume_obs.readiness,
            CurrentResumeReadiness::Pending
        ));

        let started = Instant::now();
        let resume_obs = resume_host
            .observe_resume_wait(resume, ctx, 60)
            .await
            .unwrap();
        assert!(started.elapsed() >= Duration::from_millis(50));
        assert!(matches!(
            resume_obs.readiness,
            CurrentResumeReadiness::Pending
        ));
    }

    #[tokio::test]
    async fn observe_create_and_terminal_wait_wake_immediately_without_holding_permits() {
        let (_dir, _app, host, create) = setup_host();
        let ctx = local::context();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();

        // Spawn two concurrent long-polls while a third non-wait observe runs.
        // Because permits are dropped before sleeping, zero observation permits
        // or waiters are consumed during the wait!
        let h1 = host.clone();
        let c1 = create.clone();
        let ctx1 = ctx.clone();
        let waiter1 = tokio::spawn(async move { h1.observe_create_wait(c1, ctx1, 2000).await });

        let h2 = host.clone();
        let c2 = create.clone();
        let ctx2 = ctx.clone();
        let waiter2 = tokio::spawn(async move { h2.observe_create_wait(c2, ctx2, 2000).await });

        tokio::time::sleep(Duration::from_millis(20)).await;
        assert_eq!(host.observations.available_permits(), 2);
        assert_eq!(host.observation_waiters.available_permits(), 2);

        // Concurrent non-wait observe succeeds without contention while both long-polls sleep.
        let instant = host
            .observe_create_wait(create.clone(), ctx.clone(), 0)
            .await
            .unwrap();
        assert!(matches!(instant.readiness, CurrentCreateReadiness::Pending));

        // Drive Create via scheduler -> notifies state_changed and wakes both waiters immediately.
        let driver_cfg = DriverConfig {
            node: local::config().node,
            compute: local::fixture::compute(),
            interval: Duration::from_millis(100),
        };
        let total_started = Instant::now();
        let report = host
            .drive_once(driver_cfg.clone(), Arc::new(Templates))
            .await
            .unwrap();
        assert_eq!(report.advanced, 1);
        let wake_started = Instant::now();

        let obs1 = waiter1.await.unwrap().unwrap();
        let obs2 = waiter2.await.unwrap().unwrap();
        assert!(wake_started.elapsed() < Duration::from_millis(200));
        assert!(total_started.elapsed() < Duration::from_secs(1));
        assert!(matches!(
            obs1.readiness,
            CurrentCreateReadiness::Observed { .. }
        ));
        assert!(matches!(
            obs2.readiness,
            CurrentCreateReadiness::Observed { .. }
        ));

        // Now test Destroy / observe_terminal_wait wakeup via scheduler driver.
        let mut destroy = create.clone();
        destroy.accepted_version = 2;
        destroy.request.binding.expected = ExpectedSession::Version(1);
        destroy.request.binding.key.sequence = 2.try_into().unwrap();
        destroy.request.operation = LifecycleOperation::Destroy {};
        host.record_lifecycle(destroy.clone(), ctx.clone())
            .await
            .unwrap();

        let h3 = host.clone();
        let d3 = destroy.clone();
        let ctx3 = ctx.clone();
        let term_waiter =
            tokio::spawn(async move { h3.observe_terminal_wait(d3, ctx3, 2000).await });

        tokio::time::sleep(Duration::from_millis(20)).await;
        assert_eq!(host.observations.available_permits(), 2);
        let total_started = Instant::now();
        for _ in 0..2 {
            let report = host
                .drive_once(driver_cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
            if report.advanced > 0 {
                break;
            }
        }
        let wake_started = Instant::now();
        let term_obs = term_waiter.await.unwrap().unwrap();
        assert!(wake_started.elapsed() < Duration::from_millis(200));
        assert!(total_started.elapsed() < Duration::from_secs(1));
        assert_eq!(term_obs.status, TerminalStatus::Cleaned);
    }

    #[tokio::test]
    async fn observe_unload_and_resume_wait_wake_immediately_on_notify_state_changed() {
        let (_dir, _app, host, create) = setup_host();
        let ctx = local::context();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();
        host.advance(
            create.clone(),
            Some(local::fixture::template()),
            local::fixture::compute(),
        )
        .await
        .unwrap();

        let mut unload = create.clone();
        unload.accepted_version = 2;
        unload.request.binding.expected = ExpectedSession::Version(1);
        unload.request.binding.key.sequence = 2.try_into().unwrap();
        unload.request.operation = LifecycleOperation::Unload {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
        };
        host.record_lifecycle(unload.clone(), ctx.clone())
            .await
            .unwrap();

        // Spurious global/cross-sandbox wakeup while still Pending MUST NOT return early;
        // the wait loop continues until the deadline expires.
        let h_notify = host.clone();
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(20)).await;
            h_notify.notify_session_changed("other-session");
            h_notify.notify_state_changed();
        });
        let started = Instant::now();
        let obs = host
            .observe_unload_wait(unload, ctx.clone(), 180)
            .await
            .unwrap();
        assert!(
            started.elapsed() >= Duration::from_millis(160),
            "spurious wakeup returned early after {:?}",
            started.elapsed()
        );
        assert!(matches!(obs.outcome, UnloadOutcome::Pending));

        let (_dir2, _app2, resume_host, resume_create) = setup_host_with_lose_activation(true);
        resume_host
            .record_lifecycle(resume_create.clone(), ctx.clone())
            .await
            .unwrap();
        resume_host
            .advance(
                resume_create.clone(),
                Some(local::fixture::template()),
                local::fixture::compute(),
            )
            .await
            .unwrap();
        let mut unload_for_resume = resume_create.clone();
        unload_for_resume.accepted_version = 2;
        unload_for_resume.request.binding.expected = ExpectedSession::Version(1);
        unload_for_resume.request.binding.key.sequence = 2.try_into().unwrap();
        unload_for_resume.request.operation = LifecycleOperation::Unload {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
        };
        resume_host
            .record_lifecycle(unload_for_resume, ctx.clone())
            .await
            .unwrap();
        let mut resume = resume_create;
        resume.accepted_version = 3;
        resume.request.binding.expected = ExpectedSession::Version(2);
        resume.request.binding.key.sequence = 3.try_into().unwrap();
        resume.request.operation = LifecycleOperation::Resume {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            target_incarnation: 102.try_into().unwrap(),
            manifest_digest: sandproof_protocol::lifecycle::ContentDigest::from_sha256([7; 32]),
        };
        resume_host
            .record_lifecycle(resume.clone(), ctx.clone())
            .await
            .unwrap();

        let h_notify = resume_host.clone();
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(20)).await;
            h_notify.notify_session_changed("other-session");
            h_notify.notify_state_changed();
        });
        let started = Instant::now();
        let obs = resume_host
            .observe_resume_wait(resume, ctx, 180)
            .await
            .unwrap();
        assert!(
            started.elapsed() >= Duration::from_millis(160),
            "spurious wakeup returned early after {:?}",
            started.elapsed()
        );
        assert!(matches!(obs.readiness, CurrentResumeReadiness::Pending));
    }

    #[tokio::test]
    async fn cross_sandbox_wakeup_does_not_return_pending_early_and_maintenance_keeps_none() {
        let (_dir, _app, host, create) = setup_host();
        let ctx = local::context();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();

        let h_other = host.clone();
        tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(15)).await;
            h_other.notify_session_changed("unrelated-sandbox");
            tokio::time::sleep(Duration::from_millis(20)).await;
            h_other.notify_session_changed("unrelated-sandbox-2");
        });
        let started = Instant::now();
        let obs = host
            .observe_create_wait(create.clone(), ctx.clone(), 160)
            .await
            .unwrap();
        assert!(
            started.elapsed() >= Duration::from_millis(145),
            "cross-sandbox wakeup caused early Pending return after {:?}",
            started.elapsed()
        );
        assert!(matches!(obs.readiness, CurrentCreateReadiness::Pending));

        let notify = host.session_notify(create.request.binding.session.as_protocol_id().as_str());
        assert!(Arc::ptr_eq(
            &notify,
            &host.session_notify(create.request.binding.session.as_protocol_id().as_str())
        ));
        drop(notify);
        assert_eq!(host.session_notifier.sessions.lock().unwrap().len(), 1);
        // Pruning dead weak entries happens on next access/notify.
        host.notify_session_changed("unrelated-sandbox");
        assert!(host.session_notifier.sessions.lock().unwrap().is_empty());
    }

    #[tokio::test]
    async fn observe_unload_wait_rechecks_within_slice_and_terminal_wakes_on_maintenance() {
        let (_dir, _app, host, create) = setup_host();
        let ctx = local::context();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();
        host.advance(
            create.clone(),
            Some(local::fixture::template()),
            local::fixture::compute(),
        )
        .await
        .unwrap();

        let mut unload = create.clone();
        unload.accepted_version = 2;
        unload.request.binding.expected = ExpectedSession::Version(1);
        unload.request.binding.key.sequence = 2.try_into().unwrap();
        unload.request.operation = LifecycleOperation::Unload {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
        };
        host.record_lifecycle(unload.clone(), ctx.clone())
            .await
            .unwrap();

        // Even with NO notify fired after entering the wait loop, the safety slice
        // re-checks promptly and returns well before the 2000ms caller deadline.
        let started = Instant::now();
        let obs = host
            .observe_unload_wait(unload, ctx.clone(), 160)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(350));
        assert!(matches!(obs.outcome, UnloadOutcome::Pending));

        // Verify observe_terminal_wait wakes immediately when Candidate::Maintenance finishes
        // (emits Ok(None)) via notify_state_changed().
        let (_d2, _a2, term_host, term_create) = setup_host();
        term_host
            .record_lifecycle(term_create.clone(), ctx.clone())
            .await
            .unwrap();
        term_host
            .advance(
                term_create.clone(),
                Some(local::fixture::template()),
                local::fixture::compute(),
            )
            .await
            .unwrap();
        let mut term_destroy = term_create;
        term_destroy.accepted_version = 2;
        term_destroy.request.binding.expected = ExpectedSession::Version(1);
        term_destroy.request.binding.key.sequence = 2.try_into().unwrap();
        term_destroy.request.operation = LifecycleOperation::Destroy {};
        term_host
            .record_lifecycle(term_destroy.clone(), ctx.clone())
            .await
            .unwrap();
        let waiter_host = term_host.clone();
        let waiter = tokio::spawn(async move {
            waiter_host
                .observe_terminal_wait(term_destroy, ctx, 2000)
                .await
        });
        tokio::time::sleep(Duration::from_millis(20)).await;
        let driver_cfg = DriverConfig {
            node: local::config().node,
            compute: local::fixture::compute(),
            interval: Duration::from_millis(100),
        };
        let t0 = Instant::now();
        let _ = term_host
            .drive_once(driver_cfg, Arc::new(Templates))
            .await
            .unwrap();
        let term_obs = waiter.await.unwrap().unwrap();
        assert!(t0.elapsed() < Duration::from_millis(400));
        assert_eq!(term_obs.status, TerminalStatus::Cleaned);
    }
}
