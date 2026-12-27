//! Pure idle-policy decision logic and volatile per-sandbox user activity tracking.
use std::{
    collections::{HashMap, HashSet},
    sync::{
        Arc, RwLock,
        atomic::{AtomicU64, Ordering},
    },
    time::{SystemTime, UNIX_EPOCH},
};

pub use sandproof_protocol::lifecycle::TimeoutAction;

/// Outcome of evaluating a running sandbox's idle policy against current activity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdleTransitionDecision {
    KeepRunning,
    TriggerSafeUnload,
    TriggerDestroy,
    RejectClockRegression,
}

/// Pure, Aeneas-extractable idle timeout decision.
///
/// Clock regression is checked first; absent activity (`last_activity_ms == 0`),
/// non-running phase, active user data leases, pending lifecycle intents, or a
/// disabled timeout (`idle_timeout_ms == 0`) always keep the sandbox running.
#[must_use]
pub const fn decide_idle_action(
    phase_is_running: bool,
    active_user_leases: u64,
    has_pending_intent: bool,
    now_ms: u64,
    last_activity_ms: u64,
    idle_timeout_ms: u64,
    on_timeout: TimeoutAction,
) -> IdleTransitionDecision {
    if now_ms < last_activity_ms {
        return IdleTransitionDecision::RejectClockRegression;
    }
    if !phase_is_running
        || active_user_leases > 0
        || has_pending_intent
        || idle_timeout_ms == 0
        || last_activity_ms == 0
    {
        return IdleTransitionDecision::KeepRunning;
    }
    if now_ms - last_activity_ms < idle_timeout_ms {
        return IdleTransitionDecision::KeepRunning;
    }
    match on_timeout {
        TimeoutAction::Pause => IdleTransitionDecision::TriggerSafeUnload,
        TimeoutAction::Destroy => IdleTransitionDecision::TriggerDestroy,
    }
}

/// Current wall-clock time in milliseconds since the Unix epoch, or `0` if unavailable.
#[must_use]
pub fn current_unix_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()
        .and_then(|duration| u64::try_from(duration.as_millis()).ok())
        .unwrap_or(0)
}

#[derive(Debug)]
struct SandboxActivitySlot {
    last_user_activity_ms: AtomicU64,
    active_user_leases: AtomicU64,
    generation: AtomicU64,
}

impl SandboxActivitySlot {
    fn with_activity(last_user_activity_ms: u64) -> Self {
        Self::with_activity_and_generation(last_user_activity_ms, 0)
    }

    fn with_activity_and_generation(last_user_activity_ms: u64, generation: u64) -> Self {
        Self {
            last_user_activity_ms: AtomicU64::new(last_user_activity_ms),
            active_user_leases: AtomicU64::new(0),
            generation: AtomicU64::new(generation),
        }
    }
}

/// RAII guard holding one active user data lease for a sandbox.
///
/// While alive, `active_user_leases > 0` blocks idle unload or destruction.
/// On drop, refreshes `last_user_activity_ms` before releasing the lease count.
#[derive(Debug)]
pub struct ActivityLeaseGuard {
    slot: Arc<SandboxActivitySlot>,
}

impl Drop for ActivityLeaseGuard {
    fn drop(&mut self) {
        let now_ms = current_unix_ms();
        if now_ms > 0 {
            self.slot
                .last_user_activity_ms
                .fetch_max(now_ms, Ordering::SeqCst);
        }
        let _ = self.slot.active_user_leases.fetch_update(
            Ordering::SeqCst,
            Ordering::SeqCst,
            |leases| Some(leases.saturating_sub(1)),
        );
    }
}

/// Volatile per-sandbox tracker for active user data leases and last user activity.
#[derive(Debug, Default)]
pub struct SandboxActivityTracker {
    slots: RwLock<HashMap<String, Arc<SandboxActivitySlot>>>,
}

impl SandboxActivityTracker {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    fn slot_for_read(&self, sandbox_id: &str) -> Option<Arc<SandboxActivitySlot>> {
        let slots = self
            .slots
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        slots.get(sandbox_id).cloned()
    }

    fn get_or_insert_slot(
        &self,
        sandbox_id: &str,
        initial_activity_ms: u64,
    ) -> Arc<SandboxActivitySlot> {
        if let Some(slot) = self.slot_for_read(sandbox_id) {
            return slot;
        }
        let mut slots = self
            .slots
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        Arc::clone(
            slots.entry(sandbox_id.to_owned()).or_insert_with(|| {
                Arc::new(SandboxActivitySlot::with_activity(initial_activity_ms))
            }),
        )
    }

    /// Acquire an active user data lease for `sandbox_id` and record activity at `now_ms`.
    #[must_use]
    pub fn begin_user_lease(&self, sandbox_id: &str, now_ms: u64) -> ActivityLeaseGuard {
        self.begin_user_lease_for_generation(sandbox_id, 0, now_ms)
    }

    /// Acquire an active user data lease for `sandbox_id` at a known runtime `generation`.
    #[must_use]
    pub fn begin_user_lease_for_generation(
        &self,
        sandbox_id: &str,
        generation: u64,
        now_ms: u64,
    ) -> ActivityLeaseGuard {
        let slot = self.get_or_insert_slot(sandbox_id, now_ms);
        if generation > 0 {
            slot.generation.fetch_max(generation, Ordering::SeqCst);
        }
        slot.active_user_leases.fetch_add(1, Ordering::SeqCst);
        if now_ms > 0 {
            slot.last_user_activity_ms
                .fetch_max(now_ms, Ordering::SeqCst);
        }
        ActivityLeaseGuard { slot }
    }

    /// Seed `last_user_activity_ms` when `now_ms > 0` and the sandbox has no recorded activity yet.
    pub fn seed_if_absent(&self, sandbox_id: &str, now_ms: u64) {
        if now_ms == 0 {
            return;
        }
        if let Some(slot) = self.slot_for_read(sandbox_id) {
            let _ = slot.last_user_activity_ms.compare_exchange(
                0,
                now_ms,
                Ordering::SeqCst,
                Ordering::SeqCst,
            );
            return;
        }
        let mut slots = self
            .slots
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        match slots.entry(sandbox_id.to_owned()) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(Arc::new(SandboxActivitySlot::with_activity(now_ms)));
            }
            std::collections::hash_map::Entry::Occupied(entry) => {
                let _ = entry.get().last_user_activity_ms.compare_exchange(
                    0,
                    now_ms,
                    Ordering::SeqCst,
                    Ordering::SeqCst,
                );
            }
        }
    }

    /// Cold-boot adoption for already-running sandboxes so host restart never
    /// triggers an immediate idle-pause avalanche.
    pub fn adopt_running_sandboxes(&self, sandbox_ids: &[String], boot_now_ms: u64) {
        let entries: Vec<(String, u64)> = sandbox_ids.iter().map(|id| (id.clone(), 0)).collect();
        self.adopt_running_sandboxes_with_generations(&entries, boot_now_ms);
    }

    /// Cold-boot adoption carrying each running sandbox's current runtime `generation`.
    pub fn adopt_running_sandboxes_with_generations(
        &self,
        entries: &[(String, u64)],
        boot_now_ms: u64,
    ) {
        if boot_now_ms == 0 || entries.is_empty() {
            return;
        }
        let mut slots = self
            .slots
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for (sandbox_id, generation) in entries {
            match slots.entry(sandbox_id.clone()) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(Arc::new(SandboxActivitySlot::with_activity_and_generation(
                        boot_now_ms,
                        *generation,
                    )));
                }
                std::collections::hash_map::Entry::Occupied(entry) => {
                    let slot = entry.get();
                    slot.last_user_activity_ms
                        .fetch_max(boot_now_ms, Ordering::SeqCst);
                    if *generation > 0 {
                        slot.generation.fetch_max(*generation, Ordering::SeqCst);
                    }
                }
            }
        }
    }

    /// Synchronize the running incarnation generation for `sandbox_id`.
    ///
    /// - If `now_ms == 0`, does nothing (never seeds zero).
    /// - If absent, inserts `(last_user_activity_ms = now_ms, generation)`.
    /// - If present with `generation == 0`, atomically adopts `generation`;
    ///   when `generation > 1` (resumed from unknown gen `0`), refreshes
    ///   `last_user_activity_ms` via `fetch_max(now_ms)`, otherwise preserves
    ///   any already-seeded timestamp.
    /// - If present with `0 < prev_gen < generation` (a freshly resumed
    ///   incarnation), advances `generation` and resets `last_user_activity_ms`
    ///   via `fetch_max(now_ms)` so the resumed sandbox gets a fresh idle grace
    ///   period instead of inheriting an expired timestamp.
    pub fn sync_running_generation(&self, sandbox_id: &str, generation: u64, now_ms: u64) {
        if now_ms == 0 {
            return;
        }
        let apply = |slot: &SandboxActivitySlot| {
            let mut prev = slot.generation.load(Ordering::SeqCst);
            loop {
                if prev == 0 {
                    match slot.generation.compare_exchange(
                        0,
                        generation,
                        Ordering::SeqCst,
                        Ordering::SeqCst,
                    ) {
                        Ok(_) => {
                            if generation > 1 {
                                slot.last_user_activity_ms
                                    .fetch_max(now_ms, Ordering::SeqCst);
                            } else {
                                let _ = slot.last_user_activity_ms.compare_exchange(
                                    0,
                                    now_ms,
                                    Ordering::SeqCst,
                                    Ordering::SeqCst,
                                );
                            }
                            break;
                        }
                        Err(current) => prev = current,
                    }
                } else if generation > prev {
                    match slot.generation.compare_exchange(
                        prev,
                        generation,
                        Ordering::SeqCst,
                        Ordering::SeqCst,
                    ) {
                        Ok(_) => {
                            slot.last_user_activity_ms
                                .fetch_max(now_ms, Ordering::SeqCst);
                            break;
                        }
                        Err(current) => prev = current,
                    }
                } else {
                    break;
                }
            }
        };
        if let Some(slot) = self.slot_for_read(sandbox_id) {
            apply(&slot);
            return;
        }
        let mut slots = self
            .slots
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        match slots.entry(sandbox_id.to_owned()) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(Arc::new(SandboxActivitySlot::with_activity_and_generation(
                    now_ms, generation,
                )));
            }
            std::collections::hash_map::Entry::Occupied(entry) => {
                apply(entry.get());
            }
        }
    }

    /// Remove tracking entries that are neither in `active_ids` nor holding an
    /// active user data lease.
    pub fn prune_inactive(&self, active_ids: &HashSet<&str>) {
        let mut slots = self
            .slots
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        slots.retain(|id, slot| {
            active_ids.contains(id.as_str()) || slot.active_user_leases.load(Ordering::SeqCst) > 0
        });
    }

    /// Remove volatile tracking state for a sandbox after unload/destroy.
    pub fn remove(&self, sandbox_id: &str) {
        let mut slots = self
            .slots
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        slots.remove(sandbox_id);
    }

    /// Evaluate the idle decision for `sandbox_id`, returning
    /// `(decision, last_activity_ms, active_user_leases)`.
    #[must_use]
    pub fn evaluate_idle_action(
        &self,
        sandbox_id: &str,
        phase_is_running: bool,
        has_pending_intent: bool,
        now_ms: u64,
        idle_timeout_ms: u64,
        on_timeout: TimeoutAction,
    ) -> (IdleTransitionDecision, u64, u64) {
        let (last_activity_ms, active_user_leases) = match self.slot_for_read(sandbox_id) {
            Some(slot) => {
                // Read leases before activity timestamp to pair with Drop ordering.
                let leases = slot.active_user_leases.load(Ordering::SeqCst);
                let last_ms = slot.last_user_activity_ms.load(Ordering::SeqCst);
                (last_ms, leases)
            }
            None => (0, 0),
        };
        let decision = decide_idle_action(
            phase_is_running,
            active_user_leases,
            has_pending_intent,
            now_ms,
            last_activity_ms,
            idle_timeout_ms,
            on_timeout,
        );
        (decision, last_activity_ms, active_user_leases)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decide_idle_action_covers_all_branches_and_guards() {
        assert_eq!(
            decide_idle_action(true, 0, false, 99, 100, 10, TimeoutAction::Pause),
            IdleTransitionDecision::RejectClockRegression
        );
        assert_eq!(
            decide_idle_action(false, 5, true, 99, 100, 0, TimeoutAction::Destroy),
            IdleTransitionDecision::RejectClockRegression
        );

        assert_eq!(
            decide_idle_action(true, 0, false, 500, 0, 10, TimeoutAction::Pause),
            IdleTransitionDecision::KeepRunning
        );
        assert_eq!(
            decide_idle_action(true, 0, false, 500, 0, 10, TimeoutAction::Destroy),
            IdleTransitionDecision::KeepRunning
        );

        assert_eq!(
            decide_idle_action(true, 0, false, 500, 100, 0, TimeoutAction::Destroy),
            IdleTransitionDecision::KeepRunning
        );
        assert_eq!(
            decide_idle_action(false, 0, false, 500, 100, 10, TimeoutAction::Destroy),
            IdleTransitionDecision::KeepRunning
        );
        assert_eq!(
            decide_idle_action(true, 0, true, 500, 100, 10, TimeoutAction::Destroy),
            IdleTransitionDecision::KeepRunning
        );

        assert_eq!(
            decide_idle_action(true, 1, false, 500, 100, 10, TimeoutAction::Pause),
            IdleTransitionDecision::KeepRunning
        );
        assert_eq!(
            decide_idle_action(true, 2, false, 500, 100, 10, TimeoutAction::Destroy),
            IdleTransitionDecision::KeepRunning
        );

        assert_eq!(
            decide_idle_action(true, 0, false, 199, 100, 100, TimeoutAction::Pause),
            IdleTransitionDecision::KeepRunning
        );

        assert_eq!(
            decide_idle_action(true, 0, false, 200, 100, 100, TimeoutAction::Pause),
            IdleTransitionDecision::TriggerSafeUnload
        );
        assert_eq!(
            decide_idle_action(true, 0, false, 200, 100, 100, TimeoutAction::Destroy),
            IdleTransitionDecision::TriggerDestroy
        );
    }

    #[test]
    fn pause_timeout_never_returns_trigger_destroy() {
        for now_ms in [0, 100, 200, u64::MAX] {
            for last_ms in [0, 100, 200] {
                for leases in [0, 1] {
                    for running in [false, true] {
                        for pending in [false, true] {
                            let decision = decide_idle_action(
                                running,
                                leases,
                                pending,
                                now_ms,
                                last_ms,
                                50,
                                TimeoutAction::Pause,
                            );
                            assert_ne!(decision, IdleTransitionDecision::TriggerDestroy);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn tracker_lease_guard_blocks_idle_and_refreshes_on_drop() {
        let tracker = SandboxActivityTracker::new();
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 1_000, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 0, 0)
        );

        let guard = tracker.begin_user_lease("sb-1", 1_000);
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 5_000, 100, TimeoutAction::Destroy),
            (IdleTransitionDecision::KeepRunning, 1_000, 1)
        );
        let guard2 = tracker.begin_user_lease("sb-1", 1_200);
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 5_000, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 1_200, 2)
        );

        drop(guard);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-1",
                true,
                false,
                u64::MAX,
                100,
                TimeoutAction::Destroy
            ),
            (
                IdleTransitionDecision::KeepRunning,
                tracker
                    .slot_for_read("sb-1")
                    .unwrap()
                    .last_user_activity_ms
                    .load(Ordering::SeqCst),
                1
            )
        );

        drop(guard2);
        let after_drop_ms = current_unix_ms();
        let (decision, last_ms, leases) = tracker.evaluate_idle_action(
            "sb-1",
            true,
            false,
            after_drop_ms.saturating_add(500),
            100,
            TimeoutAction::Pause,
        );
        assert_eq!(leases, 0);
        assert!(last_ms >= 1_200);
        assert_eq!(decision, IdleTransitionDecision::TriggerSafeUnload);

        tracker.remove("sb-1");
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 5_000, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 0, 0)
        );
    }

    #[test]
    fn tracker_seed_and_cold_boot_adopt() {
        let tracker = SandboxActivityTracker::new();
        tracker.seed_if_absent("sb-zero", 0);
        assert_eq!(
            tracker.evaluate_idle_action("sb-zero", true, false, 5_000, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 0, 0)
        );

        tracker.seed_if_absent("sb-1", 1_000);
        tracker.seed_if_absent("sb-1", 2_000);
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 1_050, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 1_000, 0)
        );
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 1_100, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::TriggerSafeUnload, 1_000, 0)
        );

        tracker.adopt_running_sandboxes(&["sb-1".to_owned(), "sb-2".to_owned()], 0);
        assert_eq!(
            tracker.evaluate_idle_action("sb-2", true, false, 5_000, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 0, 0)
        );

        tracker.adopt_running_sandboxes(&["sb-1".to_owned(), "sb-2".to_owned()], 10_000);
        assert_eq!(
            tracker.evaluate_idle_action("sb-1", true, false, 10_050, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 10_000, 0)
        );
        assert_eq!(
            tracker.evaluate_idle_action("sb-2", true, false, 10_050, 100, TimeoutAction::Destroy),
            (IdleTransitionDecision::KeepRunning, 10_000, 0)
        );
    }

    #[test]
    fn tracker_sync_running_generation_resets_idle_on_resume_and_prunes_inactive() {
        let tracker = SandboxActivityTracker::new();
        tracker.sync_running_generation("sb-zero", 1, 0);
        assert_eq!(
            tracker.evaluate_idle_action("sb-zero", true, false, 5_000, 100, TimeoutAction::Pause),
            (IdleTransitionDecision::KeepRunning, 0, 0)
        );

        // Initial generation 1 seeded at 1_000 expires at 2_000 with timeout 500.
        tracker.sync_running_generation("sb-resumed", 1, 1_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-resumed",
                true,
                false,
                2_000,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::TriggerSafeUnload, 1_000, 0)
        );
        // Same generation does not reset activity.
        tracker.sync_running_generation("sb-resumed", 1, 2_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-resumed",
                true,
                false,
                2_000,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::TriggerSafeUnload, 1_000, 0)
        );
        // Bumping generation (after Resume) resets activity timestamp to now_ms.
        tracker.sync_running_generation("sb-resumed", 2, 2_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-resumed",
                true,
                false,
                2_499,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::KeepRunning, 2_000, 0)
        );
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-resumed",
                true,
                false,
                2_500,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::TriggerSafeUnload, 2_000, 0)
        );

        // Existing generation-0 slot from begin_user_lease/adopt preserves its timestamp.
        tracker.adopt_running_sandboxes(&["sb-adopted".to_owned()], 3_000);
        tracker.sync_running_generation("sb-adopted", 1, 4_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-adopted",
                true,
                false,
                4_000,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::TriggerSafeUnload, 3_000, 0)
        );

        // Prune removes inactive unloaded entries while keeping active IDs and leased entries.
        let _lease = tracker.begin_user_lease("sb-leased", 4_000);
        tracker.sync_running_generation("sb-gone", 1, 1_000);
        let active: HashSet<&str> = ["sb-resumed"].into_iter().collect();
        tracker.prune_inactive(&active);
        assert!(tracker.slot_for_read("sb-resumed").is_some());
        assert!(tracker.slot_for_read("sb-leased").is_some());
        assert!(tracker.slot_for_read("sb-gone").is_none());
        assert!(tracker.slot_for_read("sb-adopted").is_none());
    }

    #[test]
    fn unknown_gen_resume_refreshes_grace_while_gen_one_and_explicit_gen_preserve_semantics() {
        let tracker = SandboxActivityTracker::new();

        // Unknown generation-0 slot resumed to generation >= 2 before any status poll
        // must refresh last_user_activity_ms so it does not pause immediately.
        tracker.adopt_running_sandboxes(&["sb-skip-poll".to_owned()], 1_000);
        tracker.sync_running_generation("sb-skip-poll", 2, 5_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-skip-poll",
                true,
                false,
                5_499,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::KeepRunning, 5_000, 0)
        );
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-skip-poll",
                true,
                false,
                5_500,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::TriggerSafeUnload, 5_000, 0)
        );

        // Cold-boot adoption carrying explicit generation 1 preserves boot_now_ms on sync(1).
        tracker.adopt_running_sandboxes_with_generations(&[("sb-boot-gen1".to_owned(), 1)], 2_000);
        tracker.sync_running_generation("sb-boot-gen1", 1, 3_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-boot-gen1",
                true,
                false,
                3_000,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::TriggerSafeUnload, 2_000, 0)
        );

        // Explicit generation lease records generation and blocks idle pause while active.
        let lease = tracker.begin_user_lease_for_generation("sb-gen-lease", 3, 4_000);
        assert_eq!(
            tracker.evaluate_idle_action(
                "sb-gen-lease",
                true,
                false,
                9_000,
                500,
                TimeoutAction::Pause
            ),
            (IdleTransitionDecision::KeepRunning, 4_000, 1)
        );
        drop(lease);
        // Same generation 3 after lease drop does not reset timestamp via sync(3).
        tracker.sync_running_generation("sb-gen-lease", 3, 10_000);
        let slot = tracker.slot_for_read("sb-gen-lease").unwrap();
        assert_eq!(slot.generation.load(Ordering::SeqCst), 3);
    }
}
