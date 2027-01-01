//! In-process occupancy only; restart responsibility belongs to the outbox.
use super::{DriveReport, DriverConfig, HostLifecycle, TemplateSource};
use sandproof_controller_service::application::{
    ApplicationError, ControllerApplication, ControllerHost,
};
use sandproof_protocol::internal::NodeIdentity;
use sandproof_protocol::lifecycle::{AcceptedLifecycleIntent, LifecycleOperation};
use std::sync::atomic::Ordering;
use std::{collections::BTreeSet, sync::Arc};
use tokio::{sync::watch, task::JoinSet};

enum Candidate {
    Create(AcceptedLifecycleIntent),
    Renew(AcceptedLifecycleIntent),
    Unload(AcceptedLifecycleIntent),
    Resume(AcceptedLifecycleIntent),
    Native(sandbox_controller_core::SandboxId, bool),
    Maintenance,
}

impl Candidate {
    fn kind(&self) -> CandidateKind {
        match self {
            Self::Create(_) => CandidateKind::Create,
            Self::Renew(_) => CandidateKind::Renew,
            Self::Unload(_) => CandidateKind::Unload,
            Self::Resume(_) => CandidateKind::Resume,
            Self::Native(_, terminal) => CandidateKind::Native {
                terminal: *terminal,
            },
            Self::Maintenance => CandidateKind::Maintenance,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CandidateKind {
    Create,
    Renew,
    Unload,
    Resume,
    Native { terminal: bool },
    Maintenance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum CandidateWorkClass {
    ForegroundWork,
    TerminalCleanup,
    BackgroundMaintenance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SandboxCandidateSource {
    LifecycleIntent {
        current: bool,
        terminal: bool,
        refused: bool,
    },
    NativeWorkflow {
        covered_by_intent: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum SchedulerTickDecision {
    Sleep,
    DispatchWork,
    DrainReleasingSlot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum WorkerWakeDecision {
    WakeAndClearRetry,
    ScheduleShortRetry,
    KeepQuiescent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum ResumeSchedulingDecision {
    DeferForCleanup,
    DispatchResume,
}

/// Pure same-sandbox Resume scheduling guard: defers `Resume` while the same
/// sandbox has a pending high-priority `TerminalCleanup` / `DrainReleasingSlot`
/// reclaim, while dispatching immediately for sandboxes without pending cleanup.
pub(crate) fn decide_resume_candidate_scheduling(
    cleanup_pending_for_sandbox: bool,
) -> ResumeSchedulingDecision {
    if cleanup_pending_for_sandbox {
        ResumeSchedulingDecision::DeferForCleanup
    } else {
        ResumeSchedulingDecision::DispatchResume
    }
}

/// Pure per-sandbox candidate scheduling predicate:
/// - A `LifecycleIntent` candidate requires scheduling iff `current && !terminal && !refused`.
/// - A `NativeWorkflow` candidate (transitional phase, pending/uncertain outbox
///   action, or unreleased/`Releasing` host slot) requires scheduling iff it is
///   not already covered by a pending lifecycle intent (`!covered_by_intent`).
#[must_use]
pub(crate) fn sandbox_needs_scheduling(source: SandboxCandidateSource) -> bool {
    match source {
        SandboxCandidateSource::LifecycleIntent {
            current,
            terminal,
            refused,
        } => current && !terminal && !refused,
        SandboxCandidateSource::NativeWorkflow { covered_by_intent } => !covered_by_intent,
    }
}

/// Pure candidate classification governing `DriveReport::scanned`, semaphore
/// pool selection (`work` vs `cleanup`), and worker completion reporting
/// (`Some(advanced)` vs `None`).
pub(crate) fn classify_candidate(kind: CandidateKind) -> CandidateWorkClass {
    match kind {
        CandidateKind::Create
        | CandidateKind::Renew
        | CandidateKind::Unload
        | CandidateKind::Resume
        | CandidateKind::Native { terminal: false } => CandidateWorkClass::ForegroundWork,
        CandidateKind::Native { terminal: true } => CandidateWorkClass::TerminalCleanup,
        CandidateKind::Maintenance => CandidateWorkClass::BackgroundMaintenance,
    }
}

/// Pure tick-level scheduler decision (`scheduler.rs`):
/// - `DrainReleasingSlot`: prioritized whenever `cleanup_workflows > 0`
///   (terminal cleanup or releasing-slot drain pending), ensuring cleanup/slot
///   drainage is never starved behind regular foreground work;
/// - `DispatchWork`: when `cleanup_workflows == 0` and at least one lifecycle
///   intent or non-terminal transitional workflow is pending
///   (`pending_intents > 0 || transitional_workflows > 0`);
/// - `Sleep`: iff all three counts are `0` (quiescent steady state).
pub(crate) fn decide_scheduler_tick(
    pending_intents: usize,
    transitional_workflows: usize,
    cleanup_workflows: usize,
) -> SchedulerTickDecision {
    if cleanup_workflows > 0 {
        SchedulerTickDecision::DrainReleasingSlot
    } else if pending_intents > 0 || transitional_workflows > 0 {
        SchedulerTickDecision::DispatchWork
    } else {
        SchedulerTickDecision::Sleep
    }
}

/// Pure worker-completion wake-driver decision (`run_driver`):
/// - `Some(true)`: foreground work advanced -> clear retry timer and wake the
///   driver immediately;
/// - `Some(false)`: foreground work did not advance -> schedule bounded short
///   retry iff `short_retry_enabled && !retry_scheduled`;
/// - `None`: passive `Candidate::Maintenance` finished -> remain quiescent so
///   idle ticks never self-wake or busy-spin.
pub(crate) fn decide_worker_wake(
    worker_outcome: Option<bool>,
    short_retry_enabled: bool,
    retry_scheduled: bool,
) -> WorkerWakeDecision {
    match worker_outcome {
        Some(true) => WorkerWakeDecision::WakeAndClearRetry,
        Some(false) => {
            if short_retry_enabled && !retry_scheduled {
                WorkerWakeDecision::ScheduleShortRetry
            } else {
                WorkerWakeDecision::KeepQuiescent
            }
        }
        None => WorkerWakeDecision::KeepQuiescent,
    }
}

// Called inside the original blocking callback and its control permit.
fn recorded_candidates<H: ControllerHost>(
    app: &ControllerApplication<H>,
    node: &NodeIdentity,
) -> Result<Vec<Candidate>, ApplicationError> {
    app.check_internal_authority(node)
        .map_err(|_| ApplicationError::OutcomeUnknown)?;
    app.accept_due_work()?;
    let creates = app
        .lifecycle_pending_creates(node)
        .map_err(|_| ApplicationError::OutcomeUnknown)?;
    let mut covered = BTreeSet::new();
    let mut result = Vec::new();
    for intent in creates {
        let state = app.lifecycle_work_state_for_recorded(&intent, node)?;
        if sandbox_needs_scheduling(SandboxCandidateSource::LifecycleIntent {
            current: state.current,
            terminal: state.terminal,
            refused: state.refusal.is_some(),
        }) {
            if let Some(local) = state.local {
                covered.insert(local.sandbox);
            }
            result.push(Candidate::Create(intent));
        }
    }
    for intent in app
        .lifecycle_pending_renewals(node)
        .map_err(|_| ApplicationError::OutcomeUnknown)?
    {
        let state = app.lifecycle_work_state_for_recorded(&intent, node)?;
        if sandbox_needs_scheduling(SandboxCandidateSource::LifecycleIntent {
            current: state.current,
            terminal: state.terminal,
            refused: state.refusal.is_some(),
        }) {
            result.push(Candidate::Renew(intent));
        }
    }
    let pending = app.pending_workflows()?;
    // H-4: include sandboxes currently executing background reclaim inside
    // active_sandboxes so concurrent Resume defers cleanly instead of spinning.
    let cleanup_sandboxes = app.cleanup_sandboxes()?;
    for intent in app
        .lifecycle_pending_unloads(node)
        .map_err(|_| ApplicationError::OutcomeUnknown)?
    {
        let state = app.lifecycle_work_state_for_recorded(&intent, node)?;
        if sandbox_needs_scheduling(SandboxCandidateSource::LifecycleIntent {
            current: state.current,
            terminal: state.terminal,
            refused: state.refusal.is_some(),
        }) {
            // B8: a Paused, reclaimed sandbox with a host slot still pending release
            // (is_cleanup == true) must NOT be masked by Candidate::Unload so its
            // Candidate::Native(sandbox, true) enters TerminalCleanup / DrainReleasingSlot.
            if let Some(local) = state.local
                && !cleanup_sandboxes.contains(&local.sandbox)
            {
                covered.insert(local.sandbox);
            }
            result.push(Candidate::Unload(intent));
        }
    }
    for intent in app
        .lifecycle_pending_resumes(node)
        .map_err(|_| ApplicationError::OutcomeUnknown)?
    {
        let state = app.lifecycle_work_state_for_recorded(&intent, node)?;
        if sandbox_needs_scheduling(SandboxCandidateSource::LifecycleIntent {
            current: state.current,
            terminal: state.terminal,
            refused: state.refusal.is_some(),
        }) {
            let cleanup_pending = state
                .local
                .is_some_and(|local| cleanup_sandboxes.contains(&local.sandbox));
            match decide_resume_candidate_scheduling(cleanup_pending) {
                ResumeSchedulingDecision::DeferForCleanup => {}
                ResumeSchedulingDecision::DispatchResume => {
                    if let Some(local) = state.local {
                        covered.insert(local.sandbox);
                    }
                    result.push(Candidate::Resume(intent));
                }
            }
        }
    }
    for (sandbox, is_cleanup) in pending {
        if sandbox_needs_scheduling(SandboxCandidateSource::NativeWorkflow {
            covered_by_intent: covered.contains(&sandbox),
        }) {
            result.push(Candidate::Native(sandbox, is_cleanup));
        }
    }
    // Material obligations outlive native workflows and remain in the journal.
    // This is only a scheduling entry; slow maintenance never runs in this scan.
    result.push(Candidate::Maintenance);
    Ok(result)
}

impl<H: ControllerHost + Send + 'static> HostLifecycle<H> {
    fn execute_candidate<T: TemplateSource>(
        app: &ControllerApplication<H>,
        candidate: Candidate,
        config: &DriverConfig,
        templates: &T,
    ) -> Result<bool, ApplicationError> {
        match candidate {
            Candidate::Create(intent) => {
                let LifecycleOperation::Create { create, .. } = &intent.request.operation else {
                    return Err(ApplicationError::Invalid);
                };
                let template = templates.bound(create).ok();
                let verification = template
                    .as_ref()
                    .and_then(|_| templates.verification(create));
                app.advance_recorded_lifecycle_create_with_verification(
                    &intent,
                    &config.node,
                    template,
                    config.compute,
                    verification.as_deref(),
                )
                .map(|_| true)
            }
            Candidate::Unload(intent) => {
                let result = app.advance_recorded_lifecycle_unload(&intent, &config.node);
                #[cfg(all(target_os = "linux", debug_assertions))]
                if matches!(result, Err(ApplicationError::Busy)) {
                    crate::data_gateway::test_unload_busy(&intent, app);
                }
                result
            }
            Candidate::Resume(intent) => {
                app.advance_recorded_lifecycle_resume(&intent, &config.node, config.compute)
            }
            Candidate::Native(sandbox, _) => app.advance_current_workflow(sandbox),
            Candidate::Renew(intent) => app
                .apply_recorded_lifecycle_renew(&intent, &config.node)
                .map(|_| true),
            Candidate::Maintenance => app.maintain().map(|report| {
                report.retired_sandboxes > 0
                    || report.expired_results > 0
                    || report.pruned_inputs > 0
            }),
        }
    }

    fn dispatch_candidates<T: TemplateSource>(
        &self,
        candidates: Vec<Candidate>,
        config: &DriverConfig,
        templates: &Arc<T>,
        workers: &mut JoinSet<Result<Option<bool>, ApplicationError>>,
        report: &mut DriveReport,
    ) {
        for candidate in candidates {
            let work_class = classify_candidate(candidate.kind());
            let (counted_in_scan, permit_result, emits_progress) = match work_class {
                CandidateWorkClass::ForegroundWork => (true, self.work_permit(false), true),
                CandidateWorkClass::TerminalCleanup => (true, self.work_permit(true), true),
                CandidateWorkClass::BackgroundMaintenance => {
                    (false, self.maintenance_permit(), false)
                }
            };
            if counted_in_scan {
                report.scanned += 1;
            }
            let Ok(permit) = permit_result else {
                if counted_in_scan {
                    report.unavailable += 1;
                }
                continue;
            };
            let max_concurrent = self
                .scaling
                .max_work
                .saturating_add(self.scaling.terminal_cleanup)
                .saturating_add(self.scaling.maintenance);
            if workers.len() > max_concurrent {
                if counted_in_scan {
                    report.unavailable += 1;
                }
                continue;
            }
            let host = self.clone();
            let templates = Arc::clone(templates);
            let config = config.clone();
            let (target_session, native_sandbox) = match &candidate {
                Candidate::Create(intent)
                | Candidate::Renew(intent)
                | Candidate::Unload(intent)
                | Candidate::Resume(intent) => (
                    Some(
                        intent
                            .request
                            .binding
                            .session
                            .as_protocol_id()
                            .as_str()
                            .to_owned(),
                    ),
                    None,
                ),
                Candidate::Native(sandbox, _) => (None, Some(*sandbox)),
                Candidate::Maintenance => (None, None),
            };
            workers.spawn(async move {
                let node = config.node.clone();
                let outcome = host
                    .execute_blocking(permit, move |app| {
                        let result =
                            Self::execute_candidate(app, candidate, &config, templates.as_ref());
                        let advanced = if let Ok(value) = result {
                            value
                        } else {
                            // Classify against the original authority while this
                            // actual callback still owns its work permit. Failed
                            // local work must not compete again for control slots.
                            app.check_internal_authority(&node)
                                .map_err(|_| ApplicationError::OutcomeUnknown)?;
                            false
                        };
                        let notify_session = if advanced {
                            match target_session {
                                Some(session) => Some(session),
                                None => native_sandbox.and_then(|sandbox| {
                                    app.lifecycle_session_for_sandbox(sandbox).ok().flatten()
                                }),
                            }
                        } else {
                            None
                        };
                        // Preserve business progress counters; a maintenance pass
                        // is neither a public operation nor a missing observation.
                        Ok((emits_progress.then_some(advanced), notify_session))
                    })
                    .await;
                match outcome {
                    Ok((worker_outcome, notify_session)) => {
                        if let Some(session) = notify_session.as_deref() {
                            host.notify_session_changed(session);
                        }
                        Ok(worker_outcome)
                    }
                    Err(error) => Err(error),
                }
            });
        }
    }

    async fn schedule<T: TemplateSource>(
        &self,
        config: &DriverConfig,
        templates: Arc<T>,
        workers: &mut JoinSet<Result<Option<bool>, ApplicationError>>,
    ) -> Result<DriveReport, ApplicationError> {
        let node = config.node.clone();
        let mut candidates = self
            .scheduler_blocking(move |app| recorded_candidates(app, &node))
            .await?;
        let mut pending_intents = 0usize;
        let mut transitional_workflows = 0usize;
        let mut cleanup_workflows = 0usize;
        for candidate in &candidates {
            match candidate.kind() {
                CandidateKind::Create
                | CandidateKind::Renew
                | CandidateKind::Unload
                | CandidateKind::Resume => pending_intents += 1,
                CandidateKind::Native { terminal: false } => transitional_workflows += 1,
                CandidateKind::Native { terminal: true } => cleanup_workflows += 1,
                CandidateKind::Maintenance => {}
            }
        }
        let mut report = DriveReport::default();
        let start = self.scan_cursor.fetch_add(1, Ordering::Relaxed);
        match decide_scheduler_tick(pending_intents, transitional_workflows, cleanup_workflows) {
            SchedulerTickDecision::Sleep => {
                // Quiescent steady state: no foreground intents or native workflows.
                // Only passive background maintenance runs so idle paused sandboxes
                // never busy-spin while retired materials can still drain.
                let maintenance: Vec<Candidate> = candidates
                    .into_iter()
                    .filter(|c| {
                        matches!(
                            classify_candidate(c.kind()),
                            CandidateWorkClass::BackgroundMaintenance
                        )
                    })
                    .collect();
                self.dispatch_candidates(maintenance, config, &templates, workers, &mut report);
            }
            SchedulerTickDecision::DrainReleasingSlot => {
                // H-3: strictly partition and dispatch TerminalCleanup BEFORE
                // BackgroundMaintenance so odd ticks never rotate Maintenance
                // ahead of TerminalCleanup and starve it for 1,000 ms.
                let mut terminal_cleanup = Vec::new();
                let mut maintenance = Vec::new();
                let mut foreground = Vec::new();
                for candidate in candidates {
                    match classify_candidate(candidate.kind()) {
                        CandidateWorkClass::TerminalCleanup => terminal_cleanup.push(candidate),
                        CandidateWorkClass::BackgroundMaintenance => maintenance.push(candidate),
                        CandidateWorkClass::ForegroundWork => foreground.push(candidate),
                    }
                }
                if !terminal_cleanup.is_empty() {
                    let offset = start % terminal_cleanup.len();
                    terminal_cleanup.rotate_left(offset);
                    self.dispatch_candidates(
                        terminal_cleanup,
                        config,
                        &templates,
                        workers,
                        &mut report,
                    );
                }
                if !maintenance.is_empty() {
                    self.dispatch_candidates(maintenance, config, &templates, workers, &mut report);
                }
                if !foreground.is_empty() {
                    let offset = start % foreground.len();
                    foreground.rotate_left(offset);
                    self.dispatch_candidates(foreground, config, &templates, workers, &mut report);
                }
            }
            SchedulerTickDecision::DispatchWork => {
                if !candidates.is_empty() {
                    let offset = start % candidates.len();
                    candidates.rotate_left(offset);
                }
                self.dispatch_candidates(candidates, config, &templates, workers, &mut report);
            }
        }
        Ok(report)
    }

    /// One finite scan. Production continues scanning while earlier sessions
    /// are blocked instead of awaiting a whole batch at each timer tick.
    /// # Errors
    /// Shared faults and panics retain explicit unknown responsibility.
    pub async fn drive_once<T: TemplateSource>(
        &self,
        config: DriverConfig,
        templates: Arc<T>,
    ) -> Result<DriveReport, ApplicationError> {
        config.validate()?;
        let mut workers = JoinSet::new();
        let mut report = self.schedule(&config, templates, &mut workers).await?;
        while let Some(result) = workers.join_next().await {
            match result.map_err(|_| ApplicationError::OutcomeUnknown)?? {
                Some(true) => report.advanced += 1,
                Some(false) => report.unavailable += 1,
                None => {}
            }
        }
        Ok(report)
    }

    /// Keep a bounded set across timer ticks. Shutdown stops issuance and
    /// awaits actual work; canceling this caller cannot refund blocking work.
    /// # Errors
    /// Corrupt or fenced authority halts new scheduling without erasing work.
    pub async fn run_driver<T: TemplateSource>(
        &self,
        config: DriverConfig,
        templates: Arc<T>,
        mut shutdown: watch::Receiver<bool>,
    ) -> Result<(), ApplicationError> {
        config.validate()?;
        let mut ticks = tokio::time::interval(config.interval);
        ticks.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
        let mut workers = JoinSet::new();
        let mut retry_at: Option<tokio::time::Instant> = None;
        let short_retry = config.interval.min(std::time::Duration::from_millis(10));
        loop {
            if *shutdown.borrow() {
                break;
            }
            let retry_sleep = async {
                match retry_at {
                    Some(deadline) => tokio::time::sleep_until(deadline).await,
                    None => std::future::pending().await,
                }
            };
            tokio::select! {
                biased;
                changed = shutdown.changed() => { if changed.is_err() || *shutdown.borrow() { break } }
                result = workers.join_next(), if !workers.is_empty() => {
                    if let Some(result) = result {
                        let outcome = result.map_err(|_| ApplicationError::OutcomeUnknown)??;
                        match decide_worker_wake(
                            outcome,
                            short_retry < config.interval,
                            retry_at.is_some(),
                        ) {
                            WorkerWakeDecision::WakeAndClearRetry => {
                                retry_at = None;
                                self.wake_driver();
                            }
                            WorkerWakeDecision::ScheduleShortRetry => {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                            WorkerWakeDecision::KeepQuiescent => {}
                        }
                    }
                }
                () = self.wakeup.notified() => {
                    retry_at = None;
                    match self.schedule(&config, Arc::clone(&templates), &mut workers).await {
                        Ok(report) => {
                            if report.unavailable > 0 && short_retry < config.interval {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                        }
                        Err(ApplicationError::Busy) => {
                            if short_retry < config.interval {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                        }
                        Err(error) => return Err(error),
                    }
                }
                () = retry_sleep, if retry_at.is_some() => {
                    retry_at = None;
                    match self.schedule(&config, Arc::clone(&templates), &mut workers).await {
                        Ok(report) => {
                            if report.unavailable > 0 && short_retry < config.interval {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                        }
                        Err(ApplicationError::Busy) => {
                            if short_retry < config.interval {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                        }
                        Err(error) => return Err(error),
                    }
                }
                _ = ticks.tick() => {
                    retry_at = None;
                    match self.schedule(&config, Arc::clone(&templates), &mut workers).await {
                        Ok(report) => {
                            if report.unavailable > 0 && short_retry < config.interval {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                        }
                        Err(ApplicationError::Busy) => {
                            if short_retry < config.interval {
                                retry_at = Some(tokio::time::Instant::now() + short_retry);
                            }
                        }
                        Err(error) => return Err(error),
                    }
                }
            }
        }
        while let Some(result) = workers.join_next().await {
            let _ = result.map_err(|_| ApplicationError::OutcomeUnknown)??;
        }
        Ok(())
    }
}

#[cfg(test)]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "shared original application fixture"
)]
#[path = "../../../controller/service/tests/support/lifecycle_application.rs"]
mod scheduler_test_lifecycle;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sandbox_needs_scheduling_exact_for_intents_and_workflows() {
        for current in [false, true] {
            for terminal in [false, true] {
                for refused in [false, true] {
                    let actual =
                        sandbox_needs_scheduling(SandboxCandidateSource::LifecycleIntent {
                            current,
                            terminal,
                            refused,
                        });
                    assert_eq!(actual, current && !terminal && !refused);
                }
            }
        }
        assert!(sandbox_needs_scheduling(
            SandboxCandidateSource::NativeWorkflow {
                covered_by_intent: false,
            }
        ));
        assert!(!sandbox_needs_scheduling(
            SandboxCandidateSource::NativeWorkflow {
                covered_by_intent: true,
            }
        ));
    }

    #[test]
    fn decide_scheduler_tick_quiescence_progress_and_drain_priority() {
        assert_eq!(decide_scheduler_tick(0, 0, 0), SchedulerTickDecision::Sleep);
        assert_eq!(
            decide_scheduler_tick(1, 0, 0),
            SchedulerTickDecision::DispatchWork
        );
        assert_eq!(
            decide_scheduler_tick(0, 2, 0),
            SchedulerTickDecision::DispatchWork
        );
        assert_eq!(
            decide_scheduler_tick(3, 4, 0),
            SchedulerTickDecision::DispatchWork
        );
        // DrainReleasingSlot takes priority whenever cleanup/releasing-slot work is pending.
        assert_eq!(
            decide_scheduler_tick(0, 0, 1),
            SchedulerTickDecision::DrainReleasingSlot
        );
        assert_eq!(
            decide_scheduler_tick(5, 3, 1),
            SchedulerTickDecision::DrainReleasingSlot
        );
    }

    #[test]
    fn classify_candidate_exhaustive_across_all_kinds() {
        for kind in [
            CandidateKind::Create,
            CandidateKind::Renew,
            CandidateKind::Unload,
            CandidateKind::Resume,
            CandidateKind::Native { terminal: false },
        ] {
            assert_eq!(classify_candidate(kind), CandidateWorkClass::ForegroundWork);
        }
        assert_eq!(
            classify_candidate(CandidateKind::Native { terminal: true }),
            CandidateWorkClass::TerminalCleanup
        );
        assert_eq!(
            classify_candidate(CandidateKind::Maintenance),
            CandidateWorkClass::BackgroundMaintenance
        );
    }

    #[test]
    fn decide_worker_wake_exhaustive_and_maintenance_never_self_wakes() {
        for short_retry_enabled in [false, true] {
            for retry_scheduled in [false, true] {
                assert_eq!(
                    decide_worker_wake(Some(true), short_retry_enabled, retry_scheduled),
                    WorkerWakeDecision::WakeAndClearRetry
                );
                assert_eq!(
                    decide_worker_wake(None, short_retry_enabled, retry_scheduled),
                    WorkerWakeDecision::KeepQuiescent
                );
                let expected_false = if short_retry_enabled && !retry_scheduled {
                    WorkerWakeDecision::ScheduleShortRetry
                } else {
                    WorkerWakeDecision::KeepQuiescent
                };
                assert_eq!(
                    decide_worker_wake(Some(false), short_retry_enabled, retry_scheduled),
                    expected_false
                );
            }
        }
    }

    #[test]
    fn decide_resume_candidate_scheduling_defers_only_when_cleanup_pending() {
        assert_eq!(
            decide_resume_candidate_scheduling(true),
            ResumeSchedulingDecision::DeferForCleanup
        );
        assert_eq!(
            decide_resume_candidate_scheduling(false),
            ResumeSchedulingDecision::DispatchResume
        );
    }

    struct NoTemplates;
    impl TemplateSource for NoTemplates {
        fn bound(
            &self,
            _binding: &sandproof_protocol::internal::lifecycle::CreateBinding,
        ) -> Result<sandproof_controller_service::InternalTemplate, ApplicationError> {
            Err(ApplicationError::NotFound)
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    struct PausedReleaseEvidence {
        resource: sandproof_protocol::ResourceRef,
        command: sandbox_controller_core::Command,
        source: Option<sandproof_controller_service::capture::SourceProcessIdentity>,
    }

    impl sandproof_protocol::ResourceEvidence for PausedReleaseEvidence {
        fn resource(&self) -> &sandproof_protocol::ResourceRef {
            &self.resource
        }
    }

    impl sandproof_controller_service::HostEvidence for PausedReleaseEvidence {
        fn validates(&self, command: &sandbox_controller_core::Command) -> bool {
            &self.command == command
        }

        fn source_process_identity(
            &self,
            command: &sandbox_controller_core::Command,
            resource: &sandproof_protocol::ResourceRef,
        ) -> Option<sandproof_controller_service::capture::SourceProcessIdentity> {
            (self.command == *command
                && self.resource == *resource
                && matches!(
                    command,
                    sandbox_controller_core::Command::PrepareVm { .. }
                        | sandbox_controller_core::Command::ActivateVm { .. }
                ))
            .then(|| self.source.clone())
            .flatten()
        }

        fn capture_manifest_digest(
            &self,
            command: &sandbox_controller_core::Command,
        ) -> Option<sandproof_protocol::lifecycle::ContentDigest> {
            (self.command == *command
                && matches!(
                    command,
                    sandbox_controller_core::Command::SealSnapshot { .. }
                        | sandbox_controller_core::Command::CommitSnapshot { .. }
                ))
            .then_some(sandproof_protocol::lifecycle::ContentDigest::from_sha256(
                [88; 32],
            ))
        }

        fn capture_material_bytes(
            &self,
            command: &sandbox_controller_core::Command,
        ) -> Option<u64> {
            self.capture_manifest_digest(command).map(|_| 12_288)
        }
    }

    #[derive(Default)]
    struct PausedReleaseFlags {
        physical_sealed: bool,
        physical_vm_stopped: bool,
        fail_slot_release_once: bool,
    }

    struct PausedPreparedCapture {
        action: sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
        binding: sandproof_controller_service::capture::CaptureWorkerBinding,
        flags: Arc<std::sync::Mutex<PausedReleaseFlags>>,
    }

    impl sandproof_controller_service::capture::PreparedFullCapture<PausedReleaseEvidence>
        for PausedPreparedCapture
    {
        fn binding(&self) -> sandproof_controller_service::capture::CaptureWorkerBinding {
            self.binding.clone()
        }

        fn release(
            self: Box<Self>,
            _permit: sandproof_controller_service::capture::FullCaptureLaunchPermit,
        ) -> sandproof_controller_service::capture::FullCaptureResult<PausedReleaseEvidence>
        {
            self.flags.lock().unwrap().physical_sealed = true;
            sandproof_controller_service::capture::FullCaptureResult::Captured(
                sandproof_protocol::WorkReceipt {
                    identity: self.action.identity.clone(),
                    outcome: sandproof_protocol::WorkOutcome::ObservedSuccess(
                        PausedReleaseEvidence {
                            resource: self.action.identity.resource.clone(),
                            command: self.action.command.command().clone(),
                            source: None,
                        },
                    ),
                },
            )
        }
    }

    struct PausedReleaseHost {
        base: super::scheduler_test_lifecycle::fixture::TestHost,
        flags: Arc<std::sync::Mutex<PausedReleaseFlags>>,
    }

    impl PausedReleaseHost {
        fn receipt(
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            source: Option<sandproof_controller_service::capture::SourceProcessIdentity>,
        ) -> sandproof_protocol::WorkReceipt<PausedReleaseEvidence> {
            sandproof_protocol::WorkReceipt {
                identity: action.identity.clone(),
                outcome: sandproof_protocol::WorkOutcome::ObservedSuccess(PausedReleaseEvidence {
                    resource: action.identity.resource.clone(),
                    command: action.command.command().clone(),
                    source,
                }),
            }
        }
    }

    impl sandproof_controller_service::application::WorkEvidence for PausedReleaseHost {
        type Evidence = PausedReleaseEvidence;
    }

    impl sandproof_controller_service::application::WorkExecution for PausedReleaseHost {
        fn propose_lifecycle_full(
            &self,
            pause: &sandproof_controller_service::capture::PauseWorkRequest,
            source: &sandproof_controller_service::capture::SourceObservationRequirement,
            has_frozen_roster: bool,
        ) -> Result<sandproof_controller_service::capture::FullCaptureWorkRequest, ApplicationError>
        {
            sandproof_controller_service::application::WorkExecution::propose_lifecycle_full(
                &self.base,
                pause,
                source,
                has_frozen_roster,
            )
        }

        fn prepare_lifecycle_capture_worker(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            _full: &sandproof_controller_service::capture::FullCaptureWorkRequest,
            _source: &sandproof_controller_service::capture::SourceObservationRequirement,
        ) -> Result<
            Box<dyn sandproof_controller_service::capture::PreparedFullCapture<Self::Evidence>>,
            ApplicationError,
        > {
            let binding = sandproof_controller_service::capture::CaptureWorkerBinding::new(
                sandproof_controller_service::capture::SourceProcessIdentity {
                    pid: 2235,
                    start_time_ticks: 6679,
                    boot_id: "fixture-boot".into(),
                },
                sandproof_protocol::lifecycle::ContentDigest::from_sha256([5; 32]),
            )
            .map_err(|_| ApplicationError::Busy)?;
            Ok(Box::new(PausedPreparedCapture {
                action: action.clone(),
                binding,
                flags: Arc::clone(&self.flags),
            }))
        }

        fn execute_lifecycle_capture_action(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            _full: &sandproof_controller_service::capture::FullCaptureWorkRequest,
            _source: &sandproof_controller_service::capture::SourceObservationRequirement,
            _worker: Option<&sandproof_controller_service::capture::CaptureWorkerBinding>,
            committed: Option<&sandproof_controller_service::capture::CommittedCaptureExpectation>,
        ) -> Result<
            sandproof_protocol::WorkReceipt<Self::Evidence>,
            sandproof_controller_service::WorkerTransportError,
        > {
            let mut flags = self.flags.lock().unwrap();
            match action.command.command() {
                sandbox_controller_core::Command::FreezeVm { .. }
                | sandbox_controller_core::Command::CommitSnapshot { .. }
                | sandbox_controller_core::Command::CleanupVm { .. }
                | sandbox_controller_core::Command::CleanupSlot { .. } => {}
                sandbox_controller_core::Command::StopVm { .. } => {
                    if committed.is_none() {
                        return Err(
                            sandproof_controller_service::WorkerTransportError::ConnectionLost,
                        );
                    }
                    flags.physical_vm_stopped = true;
                }
                _ => {
                    return Err(sandproof_controller_service::WorkerTransportError::ConnectionLost);
                }
            }
            Ok(Self::receipt(action, None))
        }

        fn execute(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
        ) -> Result<
            sandproof_protocol::WorkReceipt<Self::Evidence>,
            sandproof_controller_service::WorkerTransportError,
        > {
            let source = self.base.0.lock().unwrap().source.clone();
            Ok(Self::receipt(action, source))
        }
    }

    impl sandproof_controller_service::application::WorkRecovery for PausedReleaseHost {
        fn observe_lifecycle_capture_request_end(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            full: &sandproof_controller_service::capture::FullCaptureWorkRequest,
            source: &sandproof_controller_service::capture::SourceObservationRequirement,
            worker: &sandproof_controller_service::capture::CaptureWorkerBinding,
        ) -> Option<sandproof_controller_service::capture::CaptureRequestEndObservation> {
            if !self.flags.lock().unwrap().physical_sealed {
                return None;
            }
            Some(
                sandproof_controller_service::capture::CaptureRequestEndObservation {
                    action: action.clone(),
                    full_work_binding: full.binding_digest().ok()?,
                    worker: worker.clone(),
                    source: source.source.clone(),
                    outcome:
                        sandproof_controller_service::capture::CaptureRequestEndOutcome::Returned {
                            http_status: 204,
                        },
                },
            )
        }

        fn observe_lifecycle_capture_action(
            &self,
            _action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            _full: &sandproof_controller_service::capture::FullCaptureWorkRequest,
            _source: &sandproof_controller_service::capture::SourceObservationRequirement,
            _worker: Option<&sandproof_controller_service::capture::CaptureWorkerBinding>,
            _committed: Option<&sandproof_controller_service::capture::CommittedCaptureExpectation>,
        ) -> Option<sandproof_protocol::WorkReceipt<Self::Evidence>> {
            None
        }

        fn observe(
            &self,
            _action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
        ) -> Option<sandproof_protocol::WorkReceipt<Self::Evidence>> {
            None
        }

        fn observe_lifecycle_original_continue_exit(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            work: &sandproof_controller_service::capture::OriginalContinueWorkRequest,
        ) -> Option<sandproof_controller_service::capture::OriginalContinueExitObservation>
        {
            sandproof_controller_service::application::WorkRecovery::observe_lifecycle_original_continue_exit(
                &self.base, action, work,
            )
        }

        fn observe_lifecycle_restore_exit(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
            work: &sandproof_controller_service::capture::RestoreWorkRequest,
        ) -> Option<sandproof_controller_service::capture::RestoreCandidateExitObservation>
        {
            sandproof_controller_service::application::WorkRecovery::observe_lifecycle_restore_exit(
                &self.base, action, work,
            )
        }

        fn reclaim_incomplete_cleanup(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::WorkRecovery::reclaim_incomplete_cleanup(
                &self.base, action,
            )
        }

        fn reclaim_incomplete_prepare(
            &self,
            action: &sandproof_protocol::WorkAction<sandbox_controller_core::EffectId>,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::WorkRecovery::reclaim_incomplete_prepare(
                &self.base, action,
            )
        }
    }

    impl sandproof_controller_service::application::HostSlots for PausedReleaseHost {
        fn bind_host_slot(
            &self,
            context: &sandproof_controller_service::HostSlotContext,
            may_install: bool,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::HostSlots::bind_host_slot(
                &self.base,
                context,
                may_install,
            )
        }

        fn release_host_slot(
            &self,
            context: &sandproof_controller_service::HostSlotContext,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::HostSlots::release_host_slot(
                &self.base, context,
            )
        }

        fn release_lifecycle_host_slot(
            &self,
            context: &sandproof_controller_service::HostSlotContext,
            _full: &sandproof_controller_service::capture::FullCaptureWorkRequest,
            _source: &sandproof_controller_service::capture::SourceObservationRequirement,
            _committed: &sandproof_controller_service::capture::CommittedCaptureExpectation,
        ) -> Result<(), ApplicationError> {
            let mut flags = self.flags.lock().unwrap();
            if flags.fail_slot_release_once {
                flags.fail_slot_release_once = false;
                return Err(ApplicationError::Busy);
            }
            drop(flags);
            sandproof_controller_service::application::HostSlots::release_host_slot(
                &self.base, context,
            )
        }
    }

    impl sandproof_controller_service::application::DataRelay for PausedReleaseHost {
        fn acquire_data_gate(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            vm: sandbox_controller_core::VmId,
            generation: sandbox_controller_core::Generation,
        ) -> Result<Option<std::fs::File>, ApplicationError> {
            sandproof_controller_service::application::DataRelay::acquire_data_gate(
                &self.base, sandbox, vm, generation,
            )
        }

        fn acquire_checkpoint_gate(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            vm: sandbox_controller_core::VmId,
            generation: sandbox_controller_core::Generation,
        ) -> Result<Option<std::fs::File>, ApplicationError> {
            sandproof_controller_service::application::DataRelay::acquire_checkpoint_gate(
                &self.base, sandbox, vm, generation,
            )
        }

        fn data_gate_drained(
            &self,
            context: &sandproof_controller_service::HostSlotContext,
        ) -> Result<bool, ApplicationError> {
            sandproof_controller_service::application::DataRelay::data_gate_drained(
                &self.base, context,
            )
        }
    }

    impl sandproof_controller_service::application::HostCapacity for PausedReleaseHost {
        fn observe_lifecycle_source(
            &self,
            requirement: &sandproof_controller_service::capture::SourceObservationRequirement,
        ) -> Result<
            sandproof_controller_service::capture::RawSourceObservation,
            sandproof_controller_service::WorkerTransportError,
        > {
            sandproof_controller_service::application::HostCapacity::observe_lifecycle_source(
                &self.base,
                requirement,
            )
        }

        fn observe_host_epoch(
            &self,
            requirement: &sandproof_controller_service::capture::HostEpochRequirement,
        ) -> Result<
            sandproof_controller_service::capture::HostEpochObservation,
            sandproof_controller_service::WorkerTransportError,
        > {
            sandproof_controller_service::application::HostCapacity::observe_host_epoch(
                &self.base,
                requirement,
            )
        }

        fn available_disk_bytes(&self) -> Result<u64, ApplicationError> {
            sandproof_controller_service::application::HostCapacity::available_disk_bytes(
                &self.base,
            )
        }

        fn available_compute(&self) -> Result<(u64, u64), ApplicationError> {
            sandproof_controller_service::application::HostCapacity::available_compute(&self.base)
        }

        fn validate_physical_storage(
            &self,
            profile: &sandproof_controller_service::physical_storage::PhysicalStorageProfile,
            pool: &sandproof_controller_service::physical_storage::PhysicalPool,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::HostCapacity::validate_physical_storage(
                &self.base, profile, pool,
            )
        }
    }

    impl sandproof_controller_service::application::LaunchConfiguration for PausedReleaseHost {
        fn put_secret(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            generation: sandbox_controller_core::Generation,
            secret: &str,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::LaunchConfiguration::put_secret(
                &self.base, sandbox, generation, secret,
            )
        }

        fn has_secret(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            generation: sandbox_controller_core::Generation,
        ) -> Result<bool, ApplicationError> {
            sandproof_controller_service::application::LaunchConfiguration::has_secret(
                &self.base, sandbox, generation,
            )
        }

        fn token_for(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            generation: sandbox_controller_core::Generation,
        ) -> Result<String, ApplicationError> {
            sandproof_controller_service::application::LaunchConfiguration::token_for(
                &self.base, sandbox, generation,
            )
        }

        fn put_bound_launch_config(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            generation: sandbox_controller_core::Generation,
            secret: &str,
            options: &sandproof_controller_service::CreateOptions,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::LaunchConfiguration::put_bound_launch_config(
                &self.base, sandbox, generation, secret, options,
            )
        }

        fn has_bound_launch_config(
            &self,
            sandbox: sandbox_controller_core::SandboxId,
            generation: sandbox_controller_core::Generation,
            options: &sandproof_controller_service::CreateOptions,
        ) -> Result<bool, ApplicationError> {
            sandproof_controller_service::application::LaunchConfiguration::has_bound_launch_config(
                &self.base, sandbox, generation, options,
            )
        }
    }

    impl sandproof_controller_service::application::TemplateArtifacts for PausedReleaseHost {
        fn validate_template(
            &self,
            template: &sandproof_controller_service::templates::TemplateBinding,
        ) -> Result<(), ApplicationError> {
            sandproof_controller_service::application::TemplateArtifacts::validate_template(
                &self.base, template,
            )
        }

        fn cache_candidate_verification(
            &self,
            template: &sandproof_controller_service::templates::TemplateBinding,
            verification: &sandproof_controller_service::template_registry::CandidateVerification,
        ) {
            sandproof_controller_service::application::TemplateArtifacts::cache_candidate_verification(
                &self.base,
                template,
                verification,
            );
        }
    }

    fn open_paused_release_app(
        db: &std::path::Path,
        base_state: Arc<std::sync::Mutex<super::scheduler_test_lifecycle::fixture::State>>,
    ) -> Arc<ControllerApplication<PausedReleaseHost>> {
        use sandproof_controller_service::{
            AdmissionLimits, ControllerJournal, NeverCrash, application::ApplicationConfig,
        };
        let ns = "0123456789abcdef";
        let reserve = super::scheduler_test_lifecycle::CLEANUP_BYTES + 1000;
        let host_cfg = super::scheduler_test_lifecycle::fixture::complete_fixture::host(
            db,
            ns,
            64,
            2 * 1024 * 1024,
            reserve,
        );
        let mut journal = ControllerJournal::open_complete(
            db,
            ns,
            host_cfg,
            super::scheduler_test_lifecycle::maintenance(),
            0,
        )
        .unwrap();
        journal
            .initialize_lifecycle_inbox(
                super::scheduler_test_lifecycle::config(),
                super::scheduler_test_lifecycle::source_limits(),
                &mut NeverCrash,
            )
            .unwrap();
        let flags = Arc::new(std::sync::Mutex::new(PausedReleaseFlags {
            fail_slot_release_once: true,
            ..PausedReleaseFlags::default()
        }));
        let app_config = ApplicationConfig {
            public_ipv4_enabled: false,
            limits: AdmissionLimits {
                max_active_global: 64,
                max_active_per_tenant: 64,
                max_disk_bytes_global: reserve + 2 * 1024 * 1024,
                max_disk_bytes_per_tenant: 2 * 1024 * 1024,
                cleanup_reserve_bytes: reserve,
                max_timeout_secs: 300,
                max_lifetime_secs: 300,
                startup_timeout_secs: 300,
            },
            disk_bytes: 4096,
            file_policy_digest: sandbox_controller_core::PolicyDigest(1),
            cpu_count: 1,
            memory_mb: 128,
            disk_size_mb: 1,
            envd_version: "fixed-envd".into(),
            domain: "example.invalid".into(),
        };
        Arc::new(
            ControllerApplication::new(
                journal,
                PausedReleaseHost {
                    base: super::scheduler_test_lifecycle::fixture::TestHost(base_state),
                    flags,
                },
                app_config,
            )
            .with_clock(Arc::new(
                super::scheduler_test_lifecycle::fixture::TestClock(
                    std::sync::atomic::AtomicI64::new(10),
                ),
            )),
        )
    }

    fn setup_paused_release_unload_fixture() -> (
        tempfile::TempDir,
        Arc<ControllerApplication<PausedReleaseHost>>,
        sandproof_protocol::lifecycle::AcceptedLifecycleIntent,
        sandbox_controller_core::SandboxId,
    ) {
        use sandproof_controller_service::capture::{
            FullCaptureWorkRequest, RawSourceObservation, SourceProcessIdentity,
        };
        use sandproof_protocol::lifecycle::{
            ContentDigest, ExpectedSession, LifecycleOperation, VmCompatibility, WritableDrive,
        };

        let dir = tempfile::tempdir().unwrap();
        let base_state = Arc::new(std::sync::Mutex::new(
            super::scheduler_test_lifecycle::fixture::State {
                epoch: super::scheduler_test_lifecycle::fixture::TestEpoch::Matching,
                source: Some(SourceProcessIdentity {
                    pid: 1234,
                    start_time_ticks: 5678,
                    boot_id: "fixture-boot".into(),
                }),
                ..super::scheduler_test_lifecycle::fixture::State::default()
            },
        ));
        let app =
            open_paused_release_app(&dir.path().join("controller.db"), Arc::clone(&base_state));
        let create = super::scheduler_test_lifecycle::request();
        let context = super::scheduler_test_lifecycle::context();
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        app.advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(super::scheduler_test_lifecycle::fixture::template()),
            super::scheduler_test_lifecycle::fixture::compute(),
            None,
        )
        .unwrap();
        let sandbox = app
            .lifecycle_work_state(&create, &context)
            .unwrap()
            .local
            .unwrap()
            .sandbox;

        // Prepare a full Unload intent matching regression_tests::prepare_crash_unload,
        // failing slot release once so the sandbox stays Paused + reclaimed + Releasing.
        let mut unload = create.clone();
        unload.accepted_version = 2;
        unload.request.binding.expected = ExpectedSession::Version(1);
        unload.request.binding.key.sequence = 2.try_into().unwrap();
        unload.request.operation = LifecycleOperation::Unload {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
        };
        app.record_lifecycle_intent(&unload, &context).unwrap();
        let question = app
            .prepare_lifecycle_source_work(&unload, &context)
            .unwrap();
        base_state.lock().unwrap().source_probe = Some(Box::new(|r| {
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
            .observe_lifecycle_source_work(&question.work, &context)
            .unwrap();
        base_state.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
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
        // Fast-commit returns Ok(true) immediately upon PublicationInput::Paused;
        // the next background workflow turn drives CleanupVm/CleanupSlot/release
        // and hits the injected slot release failure.
        assert!(
            app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                .unwrap()
        );
        let unload_err = app.advance_current_workflow(sandbox).unwrap_err();
        assert_eq!(unload_err, ApplicationError::Busy);
        (dir, app, create, sandbox)
    }

    #[tokio::test]
    async fn b8_recorded_candidates_and_schedule_preserve_paused_pending_release_cleanup() {
        let (_dir, app, create, sandbox) = setup_paused_release_unload_fixture();
        assert_eq!(
            app.pending_workflows().unwrap(),
            vec![(sandbox, true)],
            "fixture must leave sandbox Paused, reclaimed, and pending release"
        );

        // PR-6 fast-commit + B8: once `Paused` is committed, foreground
        // `lifecycle_pending_unloads` drops `Candidate::Unload` while
        // `recorded_candidates` preserves `Candidate::Native(sandbox, true)`.
        let candidates = recorded_candidates(&app, &create.request.binding.node).unwrap();
        assert!(!candidates.iter().any(|c| matches!(c, Candidate::Unload(_))));
        assert!(
            candidates
                .iter()
                .any(|c| matches!(c, Candidate::Native(s, true) if *s == sandbox)),
            "B8: Candidate::Native(sandbox, true) must be scheduled for pending release"
        );

        // schedule() must enter DrainReleasingSlot and scan Native(true).
        let host = HostLifecycle::new(Arc::clone(&app));
        let config = DriverConfig {
            node: create.request.binding.node.clone(),
            compute: super::scheduler_test_lifecycle::fixture::compute(),
            interval: std::time::Duration::from_millis(50),
        };
        let mut workers = JoinSet::new();
        let report = host
            .schedule(&config, Arc::new(NoTemplates), &mut workers)
            .await
            .unwrap();
        assert_eq!(report.scanned, 1);
        assert_eq!(report.unavailable, 0);
        while let Some(res) = workers.join_next().await {
            let _ = res.unwrap();
        }
    }

    #[test]
    fn maintenance_candidate_remains_background_and_never_self_wakes() {
        assert_eq!(
            classify_candidate(CandidateKind::Maintenance),
            CandidateWorkClass::BackgroundMaintenance
        );
        assert_eq!(
            decide_worker_wake(None, true, false),
            WorkerWakeDecision::KeepQuiescent
        );
        assert_eq!(
            decide_worker_wake(None, true, true),
            WorkerWakeDecision::KeepQuiescent
        );
    }
}
