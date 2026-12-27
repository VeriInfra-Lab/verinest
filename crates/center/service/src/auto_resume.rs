//! Pure auto-resume gate decision and singleflight wake coordinator.
//!
//! `decide_auto_resume_gate` and `session_phase_to_auto_resume_kind` contain
//! zero I/O, zero clocks, zero `tokio`, and no heap collections so they remain
//! cleanly extractable via Charon/Aeneas for Lean 4 verification.

use sandproof_center_core::SessionPhase;
use sandproof_protocol::{SandboxId, lifecycle::SessionId};
use std::{
    collections::HashMap,
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::sync::watch;

pub const LIFECYCLE_VERSION_HEADER: &str = "x-verinest-lifecycle-version";
pub const ACCESS_TOKEN_HEADER: &str = "x-verinest-access-token";
pub const DEFAULT_WAKE_TIMEOUT: Duration = Duration::from_secs(30);

/// Coarse session phase classification for the pure auto-resume gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutoResumePhaseKind {
    Running,
    Unloading,
    Unloaded,
    Resuming,
    Creating,
    Terminal,
}

/// Pure data-plane routing decision when an authenticated request reaches the
/// center gateway.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutoResumeGateDecision {
    ForwardToRunning,
    StartSingleflightResume,
    JoinInflightResume,
    WaitForUnloadingThenResume,
    RejectTerminal,
    RejectAutoResumeDisabled,
}

/// Map a core `SessionPhase` into the coarse phase kind consumed by
/// `decide_auto_resume_gate`.
#[must_use]
pub const fn session_phase_to_auto_resume_kind(phase: SessionPhase) -> AutoResumePhaseKind {
    match phase {
        SessionPhase::Running | SessionPhase::Renewing => AutoResumePhaseKind::Running,
        SessionPhase::Unloading => AutoResumePhaseKind::Unloading,
        SessionPhase::Unloaded => AutoResumePhaseKind::Unloaded,
        SessionPhase::Resuming => AutoResumePhaseKind::Resuming,
        SessionPhase::Creating => AutoResumePhaseKind::Creating,
        SessionPhase::StateLost | SessionPhase::Terminating | SessionPhase::Cleaned => {
            AutoResumePhaseKind::Terminal
        }
    }
}

/// Pure Aeneas-ready gate decision for auto-resume on user data requests.
#[must_use]
#[allow(clippy::fn_params_excessive_bools)]
pub const fn decide_auto_resume_gate(
    session_phase: AutoResumePhaseKind,
    auto_resume_enabled: bool,
    inflight_wake_exists: bool,
    is_user_data_request: bool,
    terminal_or_destroyed: bool,
) -> AutoResumeGateDecision {
    if terminal_or_destroyed || matches!(session_phase, AutoResumePhaseKind::Terminal) {
        return AutoResumeGateDecision::RejectTerminal;
    }
    if matches!(session_phase, AutoResumePhaseKind::Running) {
        return AutoResumeGateDecision::ForwardToRunning;
    }
    if !is_user_data_request || !auto_resume_enabled {
        return AutoResumeGateDecision::RejectAutoResumeDisabled;
    }
    match session_phase {
        AutoResumePhaseKind::Unloading => AutoResumeGateDecision::WaitForUnloadingThenResume,
        AutoResumePhaseKind::Resuming | AutoResumePhaseKind::Creating => {
            AutoResumeGateDecision::JoinInflightResume
        }
        AutoResumePhaseKind::Unloaded => {
            if inflight_wake_exists {
                AutoResumeGateDecision::JoinInflightResume
            } else {
                AutoResumeGateDecision::StartSingleflightResume
            }
        }
        AutoResumePhaseKind::Running => AutoResumeGateDecision::ForwardToRunning,
        AutoResumePhaseKind::Terminal => AutoResumeGateDecision::RejectTerminal,
    }
}

/// Status broadcast to followers of an in-flight singleflight auto-resume.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WakeStatus {
    Pending,
    Ready,
    Failed,
    Unauthorized,
}

struct InflightWake {
    tx: watch::Sender<WakeStatus>,
}

/// RAII leader guard that removes the session entry and broadcasts
/// `WakeStatus::Failed` on drop if not finalized.
pub struct WakeLeaderGuard {
    map: Arc<Mutex<HashMap<SandboxId, Arc<InflightWake>>>>,
    session: SandboxId,
    wake: Arc<InflightWake>,
    finalized: bool,
}

impl WakeLeaderGuard {
    fn finalize(mut self, status: WakeStatus) {
        {
            let mut map = self
                .map
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if map
                .get(&self.session)
                .is_some_and(|entry| Arc::ptr_eq(entry, &self.wake))
            {
                map.remove(&self.session);
            }
            self.wake.tx.send_replace(status);
        }
        self.finalized = true;
    }

    /// Broadcast `WakeStatus::Ready` to all followers and clear the map entry.
    pub fn mark_ready(self) {
        self.finalize(WakeStatus::Ready);
    }

    /// Broadcast `WakeStatus::Unauthorized` to all followers and clear the map entry.
    pub fn mark_unauthorized(self) {
        self.finalize(WakeStatus::Unauthorized);
    }
}

impl Drop for WakeLeaderGuard {
    fn drop(&mut self) {
        if !self.finalized {
            let mut map = self
                .map
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if map
                .get(&self.session)
                .is_some_and(|entry| Arc::ptr_eq(entry, &self.wake))
            {
                map.remove(&self.session);
            }
            self.wake.tx.send_replace(WakeStatus::Failed);
        }
    }
}

/// Result of atomically entering the singleflight auto-resume gate.
pub enum WakeGateOutcome {
    ForwardToRunning,
    StartLeader(WakeLeaderGuard),
    JoinFollower(watch::Receiver<WakeStatus>),
    WaitStateChange,
    WaitUnloading,
    RejectTerminal,
    RejectAutoResumeDisabled,
}

/// Process-local singleflight coalescer for auto-resuming `Unloaded` sandboxes.
#[derive(Default)]
pub struct SingleflightWakeMap {
    inner: Arc<Mutex<HashMap<SandboxId, Arc<InflightWake>>>>,
}

impl SingleflightWakeMap {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Atomically inspect any in-flight leader for `session`, evaluate
    /// `decide_auto_resume_gate`, and register as leader or follower.
    #[must_use]
    pub fn enter_gate(
        &self,
        session: &SessionId,
        phase: AutoResumePhaseKind,
        auto_resume_enabled: bool,
        is_user_data_request: bool,
        terminal_or_destroyed: bool,
    ) -> WakeGateOutcome {
        let mut map = self
            .inner
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let key = session.as_protocol_id();
        let inflight_wake_exists = map.contains_key(key);
        match decide_auto_resume_gate(
            phase,
            auto_resume_enabled,
            inflight_wake_exists,
            is_user_data_request,
            terminal_or_destroyed,
        ) {
            AutoResumeGateDecision::ForwardToRunning => WakeGateOutcome::ForwardToRunning,
            AutoResumeGateDecision::StartSingleflightResume => {
                let (tx, _rx) = watch::channel(WakeStatus::Pending);
                let wake = Arc::new(InflightWake { tx });
                map.insert(key.clone(), Arc::clone(&wake));
                WakeGateOutcome::StartLeader(WakeLeaderGuard {
                    map: Arc::clone(&self.inner),
                    session: key.clone(),
                    wake,
                    finalized: false,
                })
            }
            AutoResumeGateDecision::JoinInflightResume => {
                if let Some(wake) = map.get(key) {
                    WakeGateOutcome::JoinFollower(wake.tx.subscribe())
                } else {
                    WakeGateOutcome::WaitStateChange
                }
            }
            AutoResumeGateDecision::WaitForUnloadingThenResume => WakeGateOutcome::WaitUnloading,
            AutoResumeGateDecision::RejectTerminal => WakeGateOutcome::RejectTerminal,
            AutoResumeGateDecision::RejectAutoResumeDisabled => {
                WakeGateOutcome::RejectAutoResumeDisabled
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn exhaustive_decide_auto_resume_gate_covers_all_six_decisions() {
        // Terminal always wins regardless of auto_resume or inflight state.
        for phase in [
            AutoResumePhaseKind::Running,
            AutoResumePhaseKind::Unloading,
            AutoResumePhaseKind::Unloaded,
            AutoResumePhaseKind::Resuming,
            AutoResumePhaseKind::Creating,
            AutoResumePhaseKind::Terminal,
        ] {
            for auto_resume in [false, true] {
                for inflight in [false, true] {
                    for user_data in [false, true] {
                        assert_eq!(
                            decide_auto_resume_gate(phase, auto_resume, inflight, user_data, true),
                            AutoResumeGateDecision::RejectTerminal
                        );
                    }
                }
            }
        }
        assert_eq!(
            decide_auto_resume_gate(AutoResumePhaseKind::Terminal, true, false, true, false),
            AutoResumeGateDecision::RejectTerminal
        );

        // Running forwards even if auto_resume is false or non-data check.
        for auto_resume in [false, true] {
            for inflight in [false, true] {
                for user_data in [false, true] {
                    assert_eq!(
                        decide_auto_resume_gate(
                            AutoResumePhaseKind::Running,
                            auto_resume,
                            inflight,
                            user_data,
                            false
                        ),
                        AutoResumeGateDecision::ForwardToRunning
                    );
                }
            }
        }

        // Disabled auto_resume or non-user-data request rejects on non-running non-terminal phases.
        for phase in [
            AutoResumePhaseKind::Unloading,
            AutoResumePhaseKind::Unloaded,
            AutoResumePhaseKind::Resuming,
            AutoResumePhaseKind::Creating,
        ] {
            assert_eq!(
                decide_auto_resume_gate(phase, false, false, true, false),
                AutoResumeGateDecision::RejectAutoResumeDisabled
            );
            assert_eq!(
                decide_auto_resume_gate(phase, true, false, false, false),
                AutoResumeGateDecision::RejectAutoResumeDisabled
            );
        }

        // Enabled user-data requests route to exact remaining decisions.
        assert_eq!(
            decide_auto_resume_gate(AutoResumePhaseKind::Unloading, true, false, true, false),
            AutoResumeGateDecision::WaitForUnloadingThenResume
        );
        assert_eq!(
            decide_auto_resume_gate(AutoResumePhaseKind::Resuming, true, false, true, false),
            AutoResumeGateDecision::JoinInflightResume
        );
        assert_eq!(
            decide_auto_resume_gate(AutoResumePhaseKind::Creating, true, false, true, false),
            AutoResumeGateDecision::JoinInflightResume
        );
        assert_eq!(
            decide_auto_resume_gate(AutoResumePhaseKind::Unloaded, true, false, true, false),
            AutoResumeGateDecision::StartSingleflightResume
        );
        assert_eq!(
            decide_auto_resume_gate(AutoResumePhaseKind::Unloaded, true, true, true, false),
            AutoResumeGateDecision::JoinInflightResume
        );
    }

    #[test]
    fn session_phase_to_auto_resume_kind_covers_all_variants() {
        // Verify phase mapper covers every SessionPhase variant.
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Running),
            AutoResumePhaseKind::Running
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Renewing),
            AutoResumePhaseKind::Running
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Unloading),
            AutoResumePhaseKind::Unloading
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Unloaded),
            AutoResumePhaseKind::Unloaded
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Resuming),
            AutoResumePhaseKind::Resuming
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Creating),
            AutoResumePhaseKind::Creating
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::StateLost),
            AutoResumePhaseKind::Terminal
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Terminating),
            AutoResumePhaseKind::Terminal
        );
        assert_eq!(
            session_phase_to_auto_resume_kind(SessionPhase::Cleaned),
            AutoResumePhaseKind::Terminal
        );
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn singleflight_ten_way_concurrent_wake_selects_one_leader_and_notifies_all_ready() {
        let wake_map = Arc::new(SingleflightWakeMap::new());
        let session: SessionId = "sandbox-wake-10".try_into().unwrap();
        let barrier = Arc::new(tokio::sync::Barrier::new(10));
        let leaders = Arc::new(AtomicUsize::new(0));
        let followers = Arc::new(AtomicUsize::new(0));
        let ready_count = Arc::new(AtomicUsize::new(0));

        let mut handles = Vec::with_capacity(10);
        for _ in 0..10 {
            let map = Arc::clone(&wake_map);
            let session = session.clone();
            let barrier = Arc::clone(&barrier);
            let leaders = Arc::clone(&leaders);
            let followers = Arc::clone(&followers);
            let ready_count = Arc::clone(&ready_count);
            handles.push(tokio::spawn(async move {
                barrier.wait().await;
                match map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false) {
                    WakeGateOutcome::StartLeader(guard) => {
                        leaders.fetch_add(1, Ordering::SeqCst);
                        tokio::time::sleep(Duration::from_millis(20)).await;
                        guard.mark_ready();
                        ready_count.fetch_add(1, Ordering::SeqCst);
                    }
                    WakeGateOutcome::JoinFollower(mut rx) => {
                        followers.fetch_add(1, Ordering::SeqCst);
                        while *rx.borrow_and_update() == WakeStatus::Pending {
                            rx.changed().await.unwrap();
                        }
                        assert_eq!(*rx.borrow(), WakeStatus::Ready);
                        ready_count.fetch_add(1, Ordering::SeqCst);
                    }
                    _ => panic!("unexpected wake gate outcome"),
                }
            }));
        }

        for handle in handles {
            handle.await.unwrap();
        }
        assert_eq!(leaders.load(Ordering::SeqCst), 1);
        assert_eq!(followers.load(Ordering::SeqCst), 9);
        assert_eq!(ready_count.load(Ordering::SeqCst), 10);
    }

    #[tokio::test]
    async fn dropped_leader_broadcasts_failed_and_clears_map_for_next_leader() {
        let wake_map = SingleflightWakeMap::new();
        let session: SessionId = "sandbox-wake-drop".try_into().unwrap();

        let WakeGateOutcome::StartLeader(guard) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected leader");
        };
        let WakeGateOutcome::JoinFollower(mut rx) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected follower");
        };
        assert_eq!(*rx.borrow(), WakeStatus::Pending);

        // Simulate leader cancellation/panic without mark_ready.
        drop(guard);
        rx.changed().await.unwrap();
        assert_eq!(*rx.borrow(), WakeStatus::Failed);

        // Next attempt must cleanly become a fresh leader and succeed.
        let WakeGateOutcome::StartLeader(next_guard) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected fresh leader after prior drop");
        };
        let WakeGateOutcome::JoinFollower(mut next_rx) =
            wake_map.enter_gate(&session, AutoResumePhaseKind::Unloaded, true, true, false)
        else {
            panic!("expected follower on fresh leader");
        };
        next_guard.mark_ready();
        next_rx.changed().await.unwrap();
        assert_eq!(*next_rx.borrow(), WakeStatus::Ready);
    }

    #[test]
    fn resuming_without_inflight_entry_returns_wait_state_change() {
        let wake_map = SingleflightWakeMap::new();
        let session: SessionId = "sandbox-wake-restart".try_into().unwrap();
        assert!(matches!(
            wake_map.enter_gate(&session, AutoResumePhaseKind::Resuming, true, true, false),
            WakeGateOutcome::WaitStateChange
        ));
    }
}
