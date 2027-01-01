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
pub use driver::{
    PrewarmDriverConfig, PrewarmPoolPort, run_prewarm_driver, run_prewarm_driver_with_scaling,
};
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

fn resume_observation_failure(category: &'static str) {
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
            "host_resume_observation unix_ms={unix_ms:?} cause={category}"
        );
    }
}

const LONG_POLL_RECHECK_SLICE: std::time::Duration = std::time::Duration::from_millis(80);
const CONTROL_ACQUIRE_TIMEOUT: std::time::Duration = std::time::Duration::from_millis(250);

/// Internal poll outcome for `observe_create_wait` so transient `SQLITE_BUSY` /
/// `ControllerBusy` / `RevisionConflict` contention parks without ever
/// fabricating an unauthenticated `CreateObservation`.
enum ObserveCreatePoll {
    Observed(Box<sandproof_protocol::lifecycle::CreateObservation>, bool),
    TransientBusy,
}

fn resolve_create_wait_deadline(
    last_observed: Option<sandproof_protocol::lifecycle::CreateObservation>,
) -> Result<sandproof_protocol::lifecycle::CreateObservation, ReceiveError> {
    if let Some(observation) = last_observed {
        Ok(observation)
    } else {
        create_observation_failure("WaitDeadlineTransientBusy");
        Err(ReceiveError::Unavailable)
    }
}

/// Internal poll outcome for `observe_resume_wait` so transient `SQLITE_BUSY` /
/// `RevisionConflict` contention parks without ever fabricating an unauthenticated
/// `ResumeObservation { readiness: NotRunning }`.
enum ObservePoll {
    Observed(Box<sandproof_protocol::lifecycle::ResumeObservation>, bool),
    TransientBusy,
}

fn resolve_resume_wait_deadline(
    last_observed: Option<sandproof_protocol::lifecycle::ResumeObservation>,
) -> Result<sandproof_protocol::lifecycle::ResumeObservation, ReceiveError> {
    if let Some(observation) = last_observed {
        Ok(observation)
    } else {
        resume_observation_failure("WaitDeadlineTransientBusy");
        Err(ReceiveError::Unavailable)
    }
}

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

/// Derived concurrency limits for [`HostLifecycle`] and [`HostFacade`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostScalingProfile {
    pub max_work: usize,
    pub maintenance: usize,
    pub terminal_cleanup: usize,
    pub control: usize,
    pub observations: usize,
    pub observation_waiters: usize,
    pub prewarm_parallel: usize,
}

impl HostScalingProfile {
    /// Derive bounded host concurrency budgets from configured sandbox slots
    /// and available host CPUs.
    #[must_use]
    pub fn from_slots_and_cpus(slots: usize, cpus: usize) -> Self {
        Self {
            max_work: slots.min(cpus).clamp(4, 64),
            maintenance: 1,
            terminal_cleanup: (slots / 2).min(cpus).clamp(2, 32),
            control: slots.clamp(8, 64),
            observations: slots.clamp(8, 64),
            observation_waiters: (slots * 2).clamp(16, 128),
            prewarm_parallel: (slots / 8).clamp(2, 8),
        }
    }
}

/// Separate bounded budgets for control, observation, normal work, terminal
/// cleanup, and background maintenance. A canceled caller retains its permit
/// until actual blocking work has exited.
pub struct HostLifecycle<H: ControllerHost> {
    application: Arc<ControllerApplication<H>>,
    scaling: HostScalingProfile,
    work: Arc<Semaphore>,
    status: Arc<Semaphore>,
    control: Arc<Semaphore>,
    scheduler_control: Arc<Semaphore>,
    observations: Arc<Semaphore>,
    observation_waiters: Arc<Semaphore>,
    maintenance: Arc<Semaphore>,
    terminal_cleanup: Arc<Semaphore>,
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
            scaling: self.scaling,
            work: Arc::clone(&self.work),
            status: Arc::clone(&self.status),
            control: Arc::clone(&self.control),
            scheduler_control: Arc::clone(&self.scheduler_control),
            observations: Arc::clone(&self.observations),
            observation_waiters: Arc::clone(&self.observation_waiters),
            maintenance: Arc::clone(&self.maintenance),
            terminal_cleanup: Arc::clone(&self.terminal_cleanup),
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

    async fn observe_create_using_with_in_progress(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        selected: Option<sandproof_protocol::checkpoint::restore::RestoreRouteIdentity>,
    ) -> Result<(sandproof_protocol::lifecycle::CreateObservation, bool), ReceiveError> {
        match self
            .observe_create_using_with_in_progress_inner(intent, context, selected, false)
            .await?
        {
            ObserveCreatePoll::Observed(observation, still_in_progress) => {
                Ok((*observation, still_in_progress))
            }
            ObserveCreatePoll::TransientBusy => Err(ReceiveError::Unavailable),
        }
    }

    async fn observe_create_using_with_in_progress_inner(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        selected: Option<sandproof_protocol::checkpoint::restore::RestoreRouteIdentity>,
        park_on_transient_busy: bool,
    ) -> Result<ObserveCreatePoll, ReceiveError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| {
                create_observation_failure("AdmissionCapacity");
                ReceiveError::Capacity
            })?;
        let app = Arc::clone(&self.application);
        let poll = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            let result = match &selected {
                Some(route) => app.observe_checkpoint_lifecycle_create(&intent, &context, route),
                None => app.observe_lifecycle_create(&intent, &context),
            };
            match result {
                Ok(view) => {
                    let transient_not_running = view.current_request == intent
                        && view.native.as_ref().is_some_and(|n| {
                            !n.terminal && n.phase == sandbox_controller_core::Phase::Starting
                        });
                    let projected = observation::project(view);
                    let still_in_progress = matches!(
                        projected.readiness,
                        sandproof_protocol::lifecycle::CurrentCreateReadiness::Pending
                    ) || (matches!(
                        projected.readiness,
                        sandproof_protocol::lifecycle::CurrentCreateReadiness::NotRunning
                    ) && transient_not_running);
                    Ok(ObserveCreatePoll::Observed(
                        Box::new(projected),
                        still_in_progress,
                    ))
                }
                Err(ref error)
                    if park_on_transient_busy
                        && (error.is_transient_busy()
                            || matches!(
                                error,
                                JournalError::RevisionConflict | JournalError::ControllerBusy
                            )) =>
                {
                    Ok(ObserveCreatePoll::TransientBusy)
                }
                Err(JournalError::Conflict) => {
                    create_observation_failure("JournalConflict");
                    Err(ReceiveError::Conflict)
                }
                Err(JournalError::MaintenanceCapacity) => {
                    create_observation_failure("JournalCapacity");
                    Err(ReceiveError::Capacity)
                }
                Err(ref error)
                    if error.is_transient_busy()
                        || matches!(error, JournalError::ControllerBusy) =>
                {
                    create_observation_failure("JournalBusy");
                    Err(ReceiveError::Unavailable)
                }
                Err(_) => {
                    create_observation_failure("JournalUnavailable");
                    Err(ReceiveError::Unavailable)
                }
            }
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        if matches!(
            poll,
            ObserveCreatePoll::Observed(_, true) | ObserveCreatePoll::TransientBusy
        ) {
            self.wake_driver();
        }
        Ok(poll)
    }

    async fn observe_create_using(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        selected: Option<sandproof_protocol::checkpoint::restore::RestoreRouteIdentity>,
    ) -> Result<sandproof_protocol::lifecycle::CreateObservation, ReceiveError> {
        self.observe_create_using_with_in_progress(intent, context, selected)
            .await
            .map(|(observation, _)| observation)
    }

    async fn observe_resume_with_in_progress(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
    ) -> Result<(sandproof_protocol::lifecycle::ResumeObservation, bool), ReceiveError> {
        match self
            .observe_resume_with_in_progress_inner(intent, context, false)
            .await?
        {
            ObservePoll::Observed(observation, still_in_progress) => {
                Ok((*observation, still_in_progress))
            }
            ObservePoll::TransientBusy => Err(ReceiveError::Unavailable),
        }
    }

    async fn observe_resume_with_in_progress_inner(
        &self,
        intent: sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        context: sandproof_protocol::lifecycle::AuthenticatedCenterContext,
        park_on_transient_busy: bool,
    ) -> Result<ObservePoll, ReceiveError> {
        let permit = status_admission::observe(&self.observations, &self.observation_waiters)
            .await
            .map_err(|_| {
                resume_observation_failure("AdmissionCapacity");
                ReceiveError::Capacity
            })?;
        let app = Arc::clone(&self.application);
        let poll = tokio::task::spawn_blocking(move || {
            let _permit = permit;
            match app.observe_lifecycle_resume_with_in_progress(&intent, &context) {
                Ok((observation, transient_not_running)) => {
                    let still_in_progress = matches!(
                        observation.readiness,
                        sandproof_protocol::lifecycle::CurrentResumeReadiness::Pending
                    ) || transient_not_running;
                    Ok(ObservePoll::Observed(
                        Box::new(observation),
                        still_in_progress,
                    ))
                }
                Err(ref error)
                    if park_on_transient_busy
                        && (error.is_transient_busy()
                            || matches!(
                                error,
                                JournalError::RevisionConflict | JournalError::ControllerBusy
                            )) =>
                {
                    Ok(ObservePoll::TransientBusy)
                }
                Err(JournalError::Conflict) => {
                    resume_observation_failure("JournalConflict");
                    Err(ReceiveError::Conflict)
                }
                Err(JournalError::MaintenanceCapacity) => {
                    resume_observation_failure("JournalCapacity");
                    Err(ReceiveError::Capacity)
                }
                Err(JournalError::UnresolvedAction) => {
                    resume_observation_failure("JournalUnresolvedAction");
                    Err(ReceiveError::Unavailable)
                }
                Err(ref error) if error.is_transient_busy() => {
                    resume_observation_failure("JournalBusy");
                    Err(ReceiveError::Unavailable)
                }
                Err(_) => {
                    resume_observation_failure("JournalUnavailable");
                    Err(ReceiveError::Unavailable)
                }
            }
        })
        .await
        .map_err(|_| ReceiveError::Unavailable)??;
        if matches!(
            poll,
            ObservePoll::Observed(_, true) | ObservePoll::TransientBusy
        ) {
            self.wake_driver();
        }
        Ok(poll)
    }

    /// Trusted assembly supplies the original fully configured application.
    /// Automatically derives [`HostScalingProfile`] from
    /// `application.max_active_global()` and host CPU parallelism.
    #[must_use]
    pub fn new(application: Arc<ControllerApplication<H>>) -> Self {
        let slots = application.max_active_global();
        let cpus = std::thread::available_parallelism().map_or(4, usize::from);
        let profile = HostScalingProfile::from_slots_and_cpus(slots, cpus);
        Self::new_with_scaling(application, profile)
    }

    fn new_with_scaling(
        application: Arc<ControllerApplication<H>>,
        profile: HostScalingProfile,
    ) -> Self {
        Self {
            application,
            scaling: profile,
            work: Arc::new(Semaphore::new(profile.max_work)),
            status: Arc::new(Semaphore::new(1)),
            control: Arc::new(Semaphore::new(profile.control)),
            scheduler_control: Arc::new(Semaphore::new(1)),
            observations: Arc::new(Semaphore::new(profile.observations)),
            observation_waiters: Arc::new(Semaphore::new(profile.observation_waiters)),
            maintenance: Arc::new(Semaphore::new(profile.maintenance)),
            terminal_cleanup: Arc::new(Semaphore::new(profile.terminal_cleanup)),
            max_work: profile.max_work,
            scan_cursor: Arc::new(AtomicUsize::new(0)),
            wakeup: Arc::new(Notify::new()),
            session_notifier: Arc::new(SessionNotifier::new()),
            mode2_winner_cleaner: Arc::new(UnconfiguredMode2WinnerCleaner),
        }
    }

    /// Override the derived [`HostScalingProfile`] before serving.
    #[must_use]
    pub fn with_scaling(mut self, profile: HostScalingProfile) -> Self {
        self.scaling = profile;
        self.work = Arc::new(Semaphore::new(profile.max_work));
        self.control = Arc::new(Semaphore::new(profile.control));
        self.scheduler_control = Arc::new(Semaphore::new(1));
        self.observations = Arc::new(Semaphore::new(profile.observations));
        self.observation_waiters = Arc::new(Semaphore::new(profile.observation_waiters));
        self.maintenance = Arc::new(Semaphore::new(profile.maintenance));
        self.terminal_cleanup = Arc::new(Semaphore::new(profile.terminal_cleanup));
        self.max_work = profile.max_work;
        self
    }

    /// Current derived or overridden [`HostScalingProfile`].
    #[must_use]
    pub fn scaling(&self) -> HostScalingProfile {
        self.scaling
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
        self.max_work.saturating_sub(self.work.available_permits())
            + self
                .scaling
                .terminal_cleanup
                .saturating_sub(self.terminal_cleanup.available_permits())
            + self
                .scaling
                .maintenance
                .saturating_sub(self.maintenance.available_permits())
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
                }
                Ok(false) | Err(ApplicationError::Busy) => report.unresolved_sandboxes += 1,
                Err(error) => return Err(error),
            }
        }
        if report.workflows_completed > 0 {
            self.notify_state_changed();
        }
        if report.workflows_completed > 0 || report.unresolved_sandboxes > 0 {
            self.wake_driver();
        }
        Ok((report, ExpiryReport::default()))
    }

    fn work_permit(&self, cleanup: bool) -> Result<OwnedSemaphorePermit, ApplicationError> {
        Arc::clone(if cleanup {
            &self.terminal_cleanup
        } else {
            &self.work
        })
        .try_acquire_owned()
        .map_err(|_| ApplicationError::Busy)
    }

    fn maintenance_permit(&self) -> Result<OwnedSemaphorePermit, ApplicationError> {
        Arc::clone(&self.maintenance)
            .try_acquire_owned()
            .map_err(|_| ApplicationError::Busy)
    }

    async fn acquire_control(&self) -> Result<OwnedSemaphorePermit, ApplicationError> {
        tokio::time::timeout(
            CONTROL_ACQUIRE_TIMEOUT,
            Arc::clone(&self.control).acquire_owned(),
        )
        .await
        .map_err(|_| ApplicationError::Busy)?
        .map_err(|_| ApplicationError::Busy)
    }

    async fn scheduler_blocking<T: Send + 'static>(
        &self,
        run: impl FnOnce(&ControllerApplication<H>) -> Result<T, ApplicationError> + Send + 'static,
    ) -> Result<T, ApplicationError> {
        let permit = Arc::clone(&self.scheduler_control)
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
        let permit = self.acquire_control().await?;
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
        let permit = self
            .acquire_control()
            .await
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
        let permit = self
            .acquire_control()
            .await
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
        let permit = self
            .acquire_control()
            .await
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
        let mut last_observed: Option<sandproof_protocol::lifecycle::CreateObservation> = None;
        loop {
            let session_notified = session_notify.notified();
            let global_notified = self.session_notifier.global.notified();
            tokio::pin!(session_notified);
            tokio::pin!(global_notified);
            session_notified.as_mut().enable();
            global_notified.as_mut().enable();
            match self
                .observe_create_using_with_in_progress_inner(
                    intent.clone(),
                    context.clone(),
                    None,
                    true,
                )
                .await?
            {
                ObserveCreatePoll::Observed(observation, false) => return Ok(*observation),
                ObserveCreatePoll::Observed(observation, true) => {
                    last_observed = Some(*observation);
                }
                ObserveCreatePoll::TransientBusy => {}
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return resolve_create_wait_deadline(last_observed);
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
        self.observe_resume_with_in_progress(intent, context)
            .await
            .map(|(observation, _)| observation)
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
        let mut last_observed: Option<sandproof_protocol::lifecycle::ResumeObservation> = None;
        loop {
            let session_notified = session_notify.notified();
            let global_notified = self.session_notifier.global.notified();
            tokio::pin!(session_notified);
            tokio::pin!(global_notified);
            session_notified.as_mut().enable();
            global_notified.as_mut().enable();
            match self
                .observe_resume_with_in_progress_inner(intent.clone(), context.clone(), true)
                .await?
            {
                ObservePoll::Observed(observation, false) => return Ok(*observation),
                ObservePoll::Observed(observation, true) => {
                    last_observed = Some(*observation);
                }
                ObservePoll::TransientBusy => {}
            }
            let now = tokio::time::Instant::now();
            if now >= deadline {
                return resolve_resume_wait_deadline(last_observed);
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
        // H-7: never block Center's Background thread with a 10s synchronous wait loop
        // inside record_lifecycle(Destroy); return promptly so observation::refresh
        // stays well below health_window_ms = 6,000 ms, while waking the driver.
        match self.record_lifecycle_once(intent, context).await {
            Ok((recorded, changed)) => {
                if changed {
                    self.notify_session_changed(&session);
                    self.wake_driver();
                }
                Ok(recorded)
            }
            Err((mapped, retryable)) => {
                if retryable && !matches!(mapped, ReceiveError::Capacity) {
                    self.wake_driver();
                }
                Err(mapped)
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
        let permit = self
            .acquire_control()
            .await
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
        let permit = self
            .acquire_control()
            .await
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
        assert_eq!(
            host.observations.available_permits(),
            host.scaling().observations
        );
        assert_eq!(
            host.observation_waiters.available_permits(),
            host.scaling().observation_waiters
        );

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
        assert_eq!(
            host.observations.available_permits(),
            host.scaling().observations
        );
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

    mod paused_resume_fixture {
        use super::local::{self, fixture};
        use super::*;
        use sandbox_controller_core as core;
        use sandproof_controller_service::{
            ControllerJournal, HostEvidence, HostSlotContext, NeverCrash, WorkerTransportError,
            application::{
                ApplicationConfig, DataRelay, HostCapacity, HostSlots, LaunchConfiguration,
                TemplateArtifacts, WorkEvidence, WorkExecution, WorkRecovery,
            },
            capture::{
                CaptureRequestEndObservation, CaptureRequestEndOutcome, CaptureWorkerBinding,
                CommittedCaptureExpectation, FullCaptureLaunchPermit, FullCaptureResult,
                FullCaptureWorkRequest, OriginalContinueExitObservation,
                OriginalContinueWorkRequest, PauseWorkRequest, PreparedFullCapture,
                RawSourceObservation, RestoreActivationPermit, RestoreCandidateExitObservation,
                RestoreWorkRequest, SourceObservationRequirement, SourceProcessIdentity,
            },
            physical_storage::{PhysicalPool, PhysicalStorageProfile},
            template_registry::CandidateVerification,
            templates::TemplateBinding,
        };
        use sandproof_protocol::{
            ResourceEvidence, ResourceRef, WorkAction, WorkOutcome, WorkReceipt,
            lifecycle::{ContentDigest, VmCompatibility, WritableDrive},
        };

        pub const MANIFEST_DIGEST: [u8; 32] = [77; 32];

        #[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
        pub struct PausedEvidence {
            resource: ResourceRef,
            command: core::Command,
            source: Option<SourceProcessIdentity>,
        }

        impl ResourceEvidence for PausedEvidence {
            fn resource(&self) -> &ResourceRef {
                &self.resource
            }
        }

        impl HostEvidence for PausedEvidence {
            fn validates(&self, command: &core::Command) -> bool {
                &self.command == command
            }

            fn source_process_identity(
                &self,
                command: &core::Command,
                resource: &ResourceRef,
            ) -> Option<SourceProcessIdentity> {
                (self.command == *command
                    && self.resource == *resource
                    && matches!(
                        command,
                        core::Command::PrepareVm { .. } | core::Command::ActivateVm { .. }
                    ))
                .then(|| self.source.clone())
                .flatten()
            }

            fn capture_manifest_digest(&self, command: &core::Command) -> Option<ContentDigest> {
                (self.command == *command
                    && matches!(
                        command,
                        core::Command::SealSnapshot { .. } | core::Command::CommitSnapshot { .. }
                    ))
                .then_some(ContentDigest::from_sha256(MANIFEST_DIGEST))
            }

            fn capture_material_bytes(&self, command: &core::Command) -> Option<u64> {
                self.capture_manifest_digest(command).map(|_| 4096)
            }
        }

        #[derive(Default)]
        pub struct PausedState {
            pub physical_sealed: bool,
        }

        struct PreparedCapture {
            action: WorkAction<core::EffectId>,
            binding: CaptureWorkerBinding,
            state: Arc<Mutex<PausedState>>,
        }

        impl PreparedFullCapture<PausedEvidence> for PreparedCapture {
            fn binding(&self) -> CaptureWorkerBinding {
                self.binding.clone()
            }

            fn release(
                self: Box<Self>,
                _permit: FullCaptureLaunchPermit,
            ) -> FullCaptureResult<PausedEvidence> {
                self.state.lock().unwrap().physical_sealed = true;
                FullCaptureResult::Captured(PausedHost::receipt(&self.action, None))
            }
        }

        pub struct PausedHost {
            pub base: fixture::TestHost,
            pub state: Arc<Mutex<PausedState>>,
        }

        impl PausedHost {
            fn receipt(
                action: &WorkAction<core::EffectId>,
                source: Option<SourceProcessIdentity>,
            ) -> WorkReceipt<PausedEvidence> {
                WorkReceipt {
                    identity: action.identity.clone(),
                    outcome: WorkOutcome::ObservedSuccess(PausedEvidence {
                        resource: action.identity.resource.clone(),
                        command: action.command.command().clone(),
                        source,
                    }),
                }
            }
        }

        impl WorkEvidence for PausedHost {
            type Evidence = PausedEvidence;
        }

        impl WorkExecution for PausedHost {
            fn propose_lifecycle_full(
                &self,
                pause: &PauseWorkRequest,
                source: &SourceObservationRequirement,
                has_frozen_roster: bool,
            ) -> Result<FullCaptureWorkRequest, ApplicationError> {
                self.base
                    .propose_lifecycle_full(pause, source, has_frozen_roster)
            }

            fn prepare_lifecycle_capture_worker(
                &self,
                action: &WorkAction<core::EffectId>,
                _full: &FullCaptureWorkRequest,
                _source: &SourceObservationRequirement,
            ) -> Result<Box<dyn PreparedFullCapture<Self::Evidence>>, ApplicationError>
            {
                let binding = CaptureWorkerBinding::new(
                    SourceProcessIdentity {
                        pid: 2235,
                        start_time_ticks: 6679,
                        boot_id: "fixture-boot".into(),
                    },
                    ContentDigest::from_sha256([5; 32]),
                )
                .map_err(|_| ApplicationError::Busy)?;
                Ok(Box::new(PreparedCapture {
                    action: action.clone(),
                    binding,
                    state: Arc::clone(&self.state),
                }))
            }

            fn execute_lifecycle_capture_action(
                &self,
                action: &WorkAction<core::EffectId>,
                _full: &FullCaptureWorkRequest,
                _source: &SourceObservationRequirement,
                _worker: Option<&CaptureWorkerBinding>,
                _committed: Option<&CommittedCaptureExpectation>,
            ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
                Ok(Self::receipt(action, None))
            }

            fn execute_lifecycle_restore_action(
                &self,
                action: &WorkAction<core::EffectId>,
                _work: &RestoreWorkRequest,
                _activation: Option<&RestoreActivationPermit>,
            ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
                let source = self.base.0.lock().unwrap().source.clone();
                Ok(Self::receipt(action, source))
            }

            fn retire_lifecycle_material(
                &self,
                request: &sandproof_controller_service::capture::CaptureMaterialRetirementRequest,
                plan: &[u8],
                _permit: &sandproof_controller_service::capture::MaterialRetirementPermit,
            ) -> Result<
                sandproof_controller_service::capture::MaterialRetirementObservation,
                ApplicationError,
            > {
                use sha2::{Digest, Sha256};
                Ok(
                    sandproof_controller_service::capture::MaterialRetirementObservation {
                        work_binding: request
                            .binding_digest()
                            .map_err(|_| ApplicationError::Invalid)?,
                        plan_binding: ContentDigest::from_sha256(Sha256::digest(plan).into()),
                    },
                )
            }

            fn execute(
                &self,
                action: &WorkAction<core::EffectId>,
            ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
                let source = self.base.0.lock().unwrap().source.clone();
                Ok(Self::receipt(action, source))
            }
        }

        impl WorkRecovery for PausedHost {
            fn observe_lifecycle_original_continue_exit(
                &self,
                action: &WorkAction<core::EffectId>,
                work: &OriginalContinueWorkRequest,
            ) -> Option<OriginalContinueExitObservation> {
                self.base
                    .observe_lifecycle_original_continue_exit(action, work)
            }

            fn observe_lifecycle_restore_exit(
                &self,
                action: &WorkAction<core::EffectId>,
                work: &RestoreWorkRequest,
            ) -> Option<RestoreCandidateExitObservation> {
                self.base.observe_lifecycle_restore_exit(action, work)
            }

            fn observe_lifecycle_capture_request_end(
                &self,
                action: &WorkAction<core::EffectId>,
                full: &FullCaptureWorkRequest,
                source: &SourceObservationRequirement,
                worker: &CaptureWorkerBinding,
            ) -> Option<CaptureRequestEndObservation> {
                if !self.state.lock().unwrap().physical_sealed {
                    return None;
                }
                Some(CaptureRequestEndObservation {
                    action: action.clone(),
                    full_work_binding: full.binding_digest().ok()?,
                    worker: worker.clone(),
                    source: source.source.clone(),
                    outcome: CaptureRequestEndOutcome::Returned { http_status: 204 },
                })
            }

            fn observe_lifecycle_capture_action(
                &self,
                action: &WorkAction<core::EffectId>,
                _full: &FullCaptureWorkRequest,
                _source: &SourceObservationRequirement,
                _worker: Option<&CaptureWorkerBinding>,
                _committed: Option<&CommittedCaptureExpectation>,
            ) -> Option<WorkReceipt<Self::Evidence>> {
                Some(Self::receipt(action, None))
            }

            fn prepare_lifecycle_material_retirement(
                &self,
                _request: &sandproof_controller_service::capture::CaptureMaterialRetirementRequest,
            ) -> Result<Vec<u8>, ApplicationError> {
                Ok(b"paused-fixture-plan".to_vec())
            }

            fn observe_lifecycle_restore_action(
                &self,
                action: &WorkAction<core::EffectId>,
                _work: &RestoreWorkRequest,
            ) -> Option<WorkReceipt<Self::Evidence>> {
                let source = self.base.0.lock().unwrap().source.clone();
                Some(Self::receipt(action, source))
            }

            fn observe(
                &self,
                action: &WorkAction<core::EffectId>,
            ) -> Option<WorkReceipt<Self::Evidence>> {
                let source = self.base.0.lock().unwrap().source.clone();
                Some(Self::receipt(action, source))
            }

            fn reclaim_incomplete_prepare(
                &self,
                _action: &WorkAction<core::EffectId>,
            ) -> Result<(), ApplicationError> {
                Ok(())
            }

            fn reclaim_incomplete_cleanup(
                &self,
                _action: &WorkAction<core::EffectId>,
            ) -> Result<(), ApplicationError> {
                Ok(())
            }
        }

        impl HostSlots for PausedHost {
            fn bind_host_slot(
                &self,
                context: &HostSlotContext,
                may_install: bool,
            ) -> Result<(), ApplicationError> {
                self.base.bind_host_slot(context, may_install)
            }

            fn release_host_slot(&self, context: &HostSlotContext) -> Result<(), ApplicationError> {
                self.base.release_host_slot(context)
            }

            fn release_lifecycle_host_slot(
                &self,
                context: &HostSlotContext,
                _full: &FullCaptureWorkRequest,
                _source: &SourceObservationRequirement,
                _committed: &CommittedCaptureExpectation,
            ) -> Result<(), ApplicationError> {
                self.release_host_slot(context)
            }
        }

        impl DataRelay for PausedHost {
            fn acquire_data_gate(
                &self,
                sandbox: core::SandboxId,
                vm: core::VmId,
                generation: core::Generation,
            ) -> Result<Option<std::fs::File>, ApplicationError> {
                self.base.acquire_data_gate(sandbox, vm, generation)
            }

            fn acquire_checkpoint_gate(
                &self,
                sandbox: core::SandboxId,
                vm: core::VmId,
                generation: core::Generation,
            ) -> Result<Option<std::fs::File>, ApplicationError> {
                self.base.acquire_checkpoint_gate(sandbox, vm, generation)
            }

            fn data_gate_drained(
                &self,
                context: &HostSlotContext,
            ) -> Result<bool, ApplicationError> {
                self.base.data_gate_drained(context)
            }
        }

        impl HostCapacity for PausedHost {
            fn observe_lifecycle_source(
                &self,
                requirement: &SourceObservationRequirement,
            ) -> Result<RawSourceObservation, WorkerTransportError> {
                self.base.observe_lifecycle_source(requirement)
            }

            fn observe_host_epoch(
                &self,
                requirement: &sandproof_controller_service::capture::HostEpochRequirement,
            ) -> Result<
                sandproof_controller_service::capture::HostEpochObservation,
                WorkerTransportError,
            > {
                self.base.observe_host_epoch(requirement)
            }

            fn available_disk_bytes(&self) -> Result<u64, ApplicationError> {
                self.base.available_disk_bytes()
            }

            fn available_compute(&self) -> Result<(u64, u64), ApplicationError> {
                self.base.available_compute()
            }

            fn validate_physical_storage(
                &self,
                profile: &PhysicalStorageProfile,
                pool: &PhysicalPool,
            ) -> Result<(), ApplicationError> {
                self.base.validate_physical_storage(profile, pool)
            }
        }

        impl LaunchConfiguration for PausedHost {
            fn put_secret(
                &self,
                sandbox: core::SandboxId,
                generation: core::Generation,
                secret: &str,
            ) -> Result<(), ApplicationError> {
                self.base.put_secret(sandbox, generation, secret)
            }

            fn has_secret(
                &self,
                sandbox: core::SandboxId,
                generation: core::Generation,
            ) -> Result<bool, ApplicationError> {
                self.base.has_secret(sandbox, generation)
            }

            fn token_for(
                &self,
                sandbox: core::SandboxId,
                generation: core::Generation,
            ) -> Result<String, ApplicationError> {
                self.base.token_for(sandbox, generation)
            }

            fn put_bound_launch_config(
                &self,
                sandbox: core::SandboxId,
                generation: core::Generation,
                secret: &str,
                options: &sandproof_controller_service::CreateOptions,
            ) -> Result<(), ApplicationError> {
                self.base
                    .put_bound_launch_config(sandbox, generation, secret, options)
            }

            fn has_bound_launch_config(
                &self,
                sandbox: core::SandboxId,
                generation: core::Generation,
                options: &sandproof_controller_service::CreateOptions,
            ) -> Result<bool, ApplicationError> {
                self.base
                    .has_bound_launch_config(sandbox, generation, options)
            }
        }

        impl TemplateArtifacts for PausedHost {
            fn validate_template(
                &self,
                template: &TemplateBinding,
            ) -> Result<(), ApplicationError> {
                self.base.validate_template(template)
            }

            fn cache_candidate_verification(
                &self,
                template: &TemplateBinding,
                verification: &CandidateVerification,
            ) {
                self.base
                    .cache_candidate_verification(template, verification);
            }
        }

        pub type PausedAppFixture = (
            Arc<ControllerApplication<PausedHost>>,
            HostLifecycle<PausedHost>,
            Arc<Mutex<fixture::State>>,
            Arc<fixture::TestClock>,
        );

        pub fn open_app(db: &std::path::Path) -> PausedAppFixture {
            let base = Arc::new(Mutex::new(fixture::State {
                epoch: fixture::TestEpoch::Matching,
                source: Some(SourceProcessIdentity {
                    pid: 1234,
                    start_time_ticks: 5678,
                    boot_id: "fixture-boot".into(),
                }),
                ..fixture::State::default()
            }));
            let reserve = local::CLEANUP_BYTES + 1000;
            let host_cfg = fixture::complete_fixture::host(
                db,
                "0123456789abcdef",
                2,
                2 * 1024 * 1024,
                reserve,
            );
            let mut journal = ControllerJournal::open_complete(
                db,
                "0123456789abcdef",
                host_cfg,
                local::maintenance(),
                0,
            )
            .unwrap();
            let inbox = local::config();
            journal
                .initialize_lifecycle_inbox(inbox, local::source_limits(), &mut NeverCrash)
                .unwrap();
            let app_cfg = ApplicationConfig {
                public_ipv4_enabled: false,
                limits: sandproof_controller_service::AdmissionLimits {
                    max_active_global: 2,
                    max_active_per_tenant: 2,
                    max_disk_bytes_global: reserve + 2 * 1024 * 1024,
                    max_disk_bytes_per_tenant: 2 * 1024 * 1024,
                    cleanup_reserve_bytes: reserve,
                    max_timeout_secs: 300,
                    max_lifetime_secs: 300,
                    startup_timeout_secs: 300,
                },
                disk_bytes: 4096,
                file_policy_digest: core::PolicyDigest(1),
                cpu_count: 1,
                memory_mb: 128,
                disk_size_mb: 1,
                envd_version: "fixed-envd".into(),
                domain: "example.invalid".into(),
            };
            let clock = Arc::new(fixture::TestClock(std::sync::atomic::AtomicI64::new(10)));
            let app = Arc::new(
                ControllerApplication::new(
                    journal,
                    PausedHost {
                        base: fixture::TestHost(Arc::clone(&base)),
                        state: Arc::new(Mutex::new(PausedState::default())),
                    },
                    app_cfg,
                )
                .with_clock(
                    Arc::clone(&clock) as Arc<dyn sandproof_controller_service::application::Clock>
                ),
            );
            app.establish_lifecycle_host_epoch().unwrap();
            let host = HostLifecycle::new(Arc::clone(&app));
            (app, host, base, clock)
        }

        pub fn prepare_unload(
            app: &ControllerApplication<PausedHost>,
            base: &Arc<Mutex<fixture::State>>,
            create: &AcceptedLifecycleIntent,
        ) -> AcceptedLifecycleIntent {
            let ctx = local::context();
            let mut unload = create.clone();
            unload.accepted_version = 2;
            unload.request.binding.expected = ExpectedSession::Version(1);
            unload.request.binding.key.sequence = 2.try_into().unwrap();
            unload.request.operation = LifecycleOperation::Unload {
                source_incarnation: 101.try_into().unwrap(),
                capture: 1.try_into().unwrap(),
            };
            app.record_lifecycle_intent(&unload, &ctx).unwrap();
            let question = app.prepare_lifecycle_source_work(&unload, &ctx).unwrap();
            base.lock().unwrap().source_probe = Some(Box::new(|r| {
                Ok(RawSourceObservation {
                    work_binding: r.work_binding,
                    resource: r.resource.clone(),
                    source: r.source.clone(),
                    configuration: br#"{"vcpu_count":1}"#.to_vec(),
                    executable_sha256: [11; 32],
                    kernel_sha256: [12; 32],
                    kernel_bytes: 100,
                    disk_bytes: 4096,
                })
            }));
            let source = app
                .observe_lifecycle_source_work(&question.work, &ctx)
                .unwrap();
            base.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
                pause: source.work.pause_request().unwrap(),
                compatibility: VmCompatibility {
                    snapshot_format: 1,
                    tool: ContentDigest::from_sha256([1; 32]),
                    cpu: ContentDigest::from_sha256([2; 32]),
                    devices: ContentDigest::from_sha256([3; 32]),
                    image_configuration: ContentDigest::from_sha256([4; 32]),
                    writable_drives: vec![WritableDrive {
                        drive_id: "rootfs".try_into().unwrap(),
                        jail_relative_path: "rootfs.ext4".into(),
                    }],
                },
                state_bytes: 4096,
                memory_bytes: 4096,
                disk_bytes: 4096,
                api_timeout_ms: 1000,
                worker_timeout_ms: 1000,
            });
            unload
        }
    }

    #[tokio::test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end paused resume long-poll regression drives full create, unload, and resume cycle"
    )]
    async fn observe_resume_wait_parks_on_transient_paused_not_running_and_wakes_on_transition() {
        let dir = tempfile::tempdir().unwrap();
        let (app, host, base, _clock) = paused_resume_fixture::open_app(&dir.path().join("db"));
        let ctx = local::context();
        let cfg = DriverConfig {
            node: local::config().node,
            compute: local::fixture::compute(),
            interval: Duration::from_millis(100),
        };
        let create = local::request();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();
        for _ in 0..4 {
            let report = host
                .drive_once(cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
            if report.advanced > 0 {
                break;
            }
        }
        let unload = paused_resume_fixture::prepare_unload(&app, &base, &create);
        for _ in 0..4 {
            let report = host
                .drive_once(cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
            if report.advanced > 0 {
                break;
            }
        }
        assert!(
            app.observe_lifecycle_unloaded(&unload, &ctx)
                .unwrap()
                .outcome
                .unloaded()
                .is_some()
        );

        let mut resume = create;
        resume.accepted_version = 3;
        resume.request.binding.expected = ExpectedSession::Version(2);
        resume.request.binding.key.sequence = 3.try_into().unwrap();
        resume.request.operation = LifecycleOperation::Resume {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            manifest_digest: sandproof_protocol::lifecycle::ContentDigest::from_sha256(
                paused_resume_fixture::MANIFEST_DIGEST,
            ),
            target_incarnation: 102.try_into().unwrap(),
        };
        host.record_lifecycle(resume.clone(), ctx.clone())
            .await
            .unwrap();

        let (obs, transient) = app
            .observe_lifecycle_resume_with_in_progress(&resume, &ctx)
            .unwrap();
        assert_eq!(obs.readiness, CurrentResumeReadiness::NotRunning);
        assert!(
            transient,
            "current Resume against non-terminal Paused sandbox must be transient"
        );

        // wait_ms == 0 still returns NotRunning immediately.
        let started = Instant::now();
        let obs = host
            .observe_resume_wait(resume.clone(), ctx.clone(), 0)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert_eq!(obs.readiness, CurrentResumeReadiness::NotRunning);

        // wait_ms > 0 stays parked until deadline while transient NotRunning persists.
        let started = Instant::now();
        let obs = host
            .observe_resume_wait(resume.clone(), ctx.clone(), 120)
            .await
            .unwrap();
        assert!(
            started.elapsed() >= Duration::from_millis(100),
            "observe_resume_wait exited early on transient NotRunning after {:?}",
            started.elapsed()
        );
        assert_eq!(obs.readiness, CurrentResumeReadiness::NotRunning);

        // Wakes promptly when notified and transitioned to Observed.
        let waiter_host = host.clone();
        let waiter_resume = resume.clone();
        let waiter_ctx = ctx.clone();
        let waiter = tokio::spawn(async move {
            waiter_host
                .observe_resume_wait(waiter_resume, waiter_ctx, 2000)
                .await
        });
        tokio::time::sleep(Duration::from_millis(20)).await;
        let wake_started = Instant::now();
        for _ in 0..8 {
            if app.lifecycle_pending_resumes(&cfg.node).unwrap().is_empty() {
                break;
            }
            host.drive_once(cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
        }
        let obs = waiter.await.unwrap().unwrap();
        assert!(
            wake_started.elapsed() < Duration::from_millis(400),
            "observe_resume_wait did not wake promptly after {:?}",
            wake_started.elapsed()
        );
        assert!(matches!(
            obs.readiness,
            CurrentResumeReadiness::Observed { .. }
        ));
    }

    #[tokio::test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies terminal, superseded, and expired wait exits in a single lifecycle setup"
    )]
    async fn observe_wait_exits_immediately_on_terminal_superseded_and_expired() {
        let dir = tempfile::tempdir().unwrap();
        let (app, host, base, clock) = paused_resume_fixture::open_app(&dir.path().join("db"));
        let ctx = local::context();
        let cfg = DriverConfig {
            node: local::config().node,
            compute: local::fixture::compute(),
            interval: Duration::from_millis(100),
        };
        let create = local::request();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();
        for _ in 0..4 {
            let report = host
                .drive_once(cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
            if report.advanced > 0 {
                break;
            }
        }

        // Expired Create exits immediately even when wait_ms > 0.
        clock.0.store(900_000, std::sync::atomic::Ordering::SeqCst);
        let started = Instant::now();
        let obs = host
            .observe_create_wait(create.clone(), ctx.clone(), 500)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert!(matches!(obs.readiness, CurrentCreateReadiness::Expired));
        clock.0.store(10, std::sync::atomic::Ordering::SeqCst);

        // Unload -> Paused, drain reclaim, record Resume, then supersede it with Destroy.
        let unload = paused_resume_fixture::prepare_unload(&app, &base, &create);
        for _ in 0..8 {
            if app
                .observe_lifecycle_unloaded(&unload, &ctx)
                .unwrap()
                .outcome
                .unloaded()
                .is_some()
                && app.pending_workflows().unwrap().is_empty()
            {
                break;
            }
            host.drive_once(cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
        }
        assert!(
            app.observe_lifecycle_unloaded(&unload, &ctx)
                .unwrap()
                .outcome
                .unloaded()
                .is_some()
        );

        // Superseded Create exits immediately even when wait_ms > 0.
        let started = Instant::now();
        let obs = host
            .observe_create_wait(create.clone(), ctx.clone(), 500)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert!(matches!(obs.readiness, CurrentCreateReadiness::NotCurrent));

        let mut resume = create.clone();
        resume.accepted_version = 3;
        resume.request.binding.expected = ExpectedSession::Version(2);
        resume.request.binding.key.sequence = 3.try_into().unwrap();
        resume.request.operation = LifecycleOperation::Resume {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            manifest_digest: sandproof_protocol::lifecycle::ContentDigest::from_sha256(
                paused_resume_fixture::MANIFEST_DIGEST,
            ),
            target_incarnation: 102.try_into().unwrap(),
        };
        host.record_lifecycle(resume.clone(), ctx.clone())
            .await
            .unwrap();

        let mut destroy = create;
        destroy.accepted_version = 4;
        destroy.request.binding.expected = ExpectedSession::Version(3);
        destroy.request.binding.key.sequence = 4.try_into().unwrap();
        destroy.request.operation = LifecycleOperation::Destroy {};
        host.record_lifecycle(destroy, ctx.clone()).await.unwrap();

        // Superseded Resume (NotCurrent) exits immediately.
        let (obs, transient) = app
            .observe_lifecycle_resume_with_in_progress(&resume, &ctx)
            .unwrap();
        assert_eq!(obs.readiness, CurrentResumeReadiness::NotCurrent);
        assert!(!transient);
        let started = Instant::now();
        let obs = host
            .observe_resume_wait(resume.clone(), ctx.clone(), 500)
            .await
            .unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert_eq!(obs.readiness, CurrentResumeReadiness::NotCurrent);

        // Drive Destroy to terminal state and re-check both Resume and Create exit immediately.
        for _ in 0..4 {
            let report = host
                .drive_once(cfg.clone(), Arc::new(Templates))
                .await
                .unwrap();
            if report.advanced > 0 {
                break;
            }
        }
        let (obs, transient) = app
            .observe_lifecycle_resume_with_in_progress(&resume, &ctx)
            .unwrap();
        assert!(!transient);
        let started = Instant::now();
        let wait_obs = host.observe_resume_wait(resume, ctx, 500).await.unwrap();
        assert!(started.elapsed() < Duration::from_millis(50));
        assert_eq!(wait_obs.readiness, obs.readiness);
    }

    #[test]
    fn host_scaling_profile_derives_formulas_and_clamps() {
        let small = HostScalingProfile::from_slots_and_cpus(1, 2);
        assert_eq!(small.max_work, 4);
        assert_eq!(small.maintenance, 1);
        assert_eq!(small.terminal_cleanup, 2);
        assert_eq!(small.control, 8);
        assert_eq!(small.observations, 8);
        assert_eq!(small.observation_waiters, 16);
        assert_eq!(small.prewarm_parallel, 2);

        let mid = HostScalingProfile::from_slots_and_cpus(64, 16);
        assert_eq!(mid.max_work, 16);
        assert_eq!(mid.maintenance, 1);
        assert_eq!(mid.terminal_cleanup, 16);
        assert_eq!(mid.control, 64);
        assert_eq!(mid.observations, 64);
        assert_eq!(mid.observation_waiters, 128);
        assert_eq!(mid.prewarm_parallel, 8);

        let full_64 = HostScalingProfile::from_slots_and_cpus(64, 64);
        assert_eq!(full_64.max_work, 64);
        assert_eq!(full_64.terminal_cleanup, 32);
        assert_eq!(full_64.control, 64);

        let huge = HostScalingProfile::from_slots_and_cpus(256, 128);
        assert_eq!(huge.max_work, 64);
        assert_eq!(huge.maintenance, 1);
        assert_eq!(huge.terminal_cleanup, 32);
        assert_eq!(huge.control, 64);
        assert_eq!(huge.observations, 64);
        assert_eq!(huge.observation_waiters, 128);
        assert_eq!(huge.prewarm_parallel, 8);
    }

    #[test]
    fn journal_error_is_transient_busy_only_matches_sqlite_lock_contention() {
        let busy = JournalError::Sqlite(rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_BUSY),
            None,
        ));
        let locked = JournalError::Sqlite(rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_LOCKED),
            None,
        ));
        assert!(busy.is_transient_busy());
        assert!(locked.is_transient_busy());
        assert!(!JournalError::CorruptStore.is_transient_busy());
        assert!(!JournalError::UnsupportedStore.is_transient_busy());
        assert!(!JournalError::Conflict.is_transient_busy());
        assert!(!JournalError::MaintenanceCapacity.is_transient_busy());
        assert!(!JournalError::ControllerBusy.is_transient_busy());
        assert!(!JournalError::UnresolvedAction.is_transient_busy());
    }

    #[tokio::test]
    async fn native_workflow_advance_resolves_session_and_wakes_waiter_immediately() {
        let dir = tempfile::tempdir().unwrap();
        let (app, host, _base, _clock) = paused_resume_fixture::open_app(&dir.path().join("db"));
        let create = local::request();
        let ctx = local::context();
        host.record_lifecycle(create.clone(), ctx.clone())
            .await
            .unwrap();
        let local = app
            .advance_lifecycle_create_with_verification(
                &create,
                &ctx,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap()
            .local
            .unwrap();
        let expected_session = create
            .request
            .binding
            .session
            .as_protocol_id()
            .as_str()
            .to_owned();
        let session = app
            .lifecycle_session_for_sandbox(local.sandbox)
            .unwrap()
            .expect("admitted sandbox must resolve back to its lifecycle session");
        assert_eq!(session, expected_session);
        let notify = host.session_notify(&session);
        let notified = notify.notified();
        tokio::pin!(notified);
        notified.as_mut().enable();
        let started = Instant::now();
        host.notify_session_changed(&session);
        tokio::time::timeout(Duration::from_millis(20), notified)
            .await
            .expect("targeted session wakeup must fire immediately without 80ms slice delay");
        assert!(started.elapsed() < Duration::from_millis(20));
        assert_eq!(
            app.lifecycle_session_for_sandbox(sandbox_controller_core::SandboxId(999))
                .unwrap(),
            None
        );
    }

    #[test]
    fn t4_observe_resume_wait_deadline_without_db_read_never_fabricates_not_running() {
        assert_eq!(
            resolve_resume_wait_deadline(None),
            Err(ReceiveError::Unavailable)
        );
    }

    #[test]
    fn t4_observe_create_wait_deadline_without_db_read_never_fabricates_observation() {
        assert_eq!(
            resolve_create_wait_deadline(None),
            Err(ReceiveError::Unavailable)
        );
    }
}
