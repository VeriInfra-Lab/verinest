//! Flat-Combining group commit (`<= 32` decisions per Redis CAS) and
//! strictly linearizable two-wave read-only `snapshot()` coalescing onto a
//! single `READ_CONFIRM`.
use sandproof_center_store::authority::{
    AuthorityError, AuthorityState, BatchDecision, BatchItem, CenterAuthority,
};
use std::{
    collections::VecDeque,
    sync::{Arc, Condvar, Mutex},
};

/// Maximum pure decisions folded into a single `READ_CONFIRM` + `RedisLedger::commit` wave.
pub(crate) const MAX_BATCH_SIZE: usize = 32;

pub(in crate::business) trait BatchBackend<S> {
    fn snapshot_envelope(&mut self) -> Result<S, AuthorityError>;
    fn decide_batch(&mut self, items: Vec<BatchItem<S>>) -> Vec<Box<dyn FnOnce() + Send>>;
}

impl<S: AuthorityState + 'static> BatchBackend<S> for CenterAuthority<S> {
    fn snapshot_envelope(&mut self) -> Result<S, AuthorityError> {
        Self::snapshot_envelope(self)
    }

    fn decide_batch(&mut self, items: Vec<BatchItem<S>>) -> Vec<Box<dyn FnOnce() + Send>> {
        Self::decide_batch(self, items)
    }
}

type ReadSlot<S> = Arc<Mutex<Option<Result<S, AuthorityError>>>>;

/// Producer half of a coalesced read slot; auto-fills
/// `Err(AuthorityError::RecoveryRequired)` if dropped undelivered (e.g. during
/// a panic unwind inside `snapshot_envelope`), preventing follower deadlock.
struct ReadSlotSender<S> {
    slot: ReadSlot<S>,
    delivered: bool,
}

impl<S> ReadSlotSender<S> {
    fn new(slot: ReadSlot<S>) -> Self {
        Self {
            slot,
            delivered: false,
        }
    }

    fn deliver(mut self, result: Result<S, AuthorityError>) {
        self.delivered = true;
        if let Ok(mut guard) = self.slot.lock()
            && guard.is_none()
        {
            *guard = Some(result);
        }
    }
}

impl<S> Drop for ReadSlotSender<S> {
    fn drop(&mut self) {
        if !self.delivered
            && let Ok(mut guard) = self.slot.lock()
            && guard.is_none()
        {
            *guard = Some(Err(AuthorityError::RecoveryRequired));
        }
    }
}

struct CombinerQueue<S> {
    write_leader_active: bool,
    pending_writes: VecDeque<BatchItem<S>>,
    read_leader_active: bool,
    pending_reads: Vec<ReadSlotSender<S>>,
}

impl<S> Default for CombinerQueue<S> {
    fn default() -> Self {
        Self {
            write_leader_active: false,
            pending_writes: VecDeque::new(),
            read_leader_active: false,
            pending_reads: Vec::new(),
        }
    }
}

pub(in crate::business) struct BatchedAuthority<S, B> {
    pub(super) authority: Mutex<B>,
    combiner: Mutex<CombinerQueue<S>>,
    write_cond: Condvar,
    read_cond: Condvar,
}

impl<S, B> BatchedAuthority<S, B> {
    pub(super) fn new(authority: B) -> Self {
        Self {
            authority: Mutex::new(authority),
            combiner: Mutex::new(CombinerQueue::default()),
            write_cond: Condvar::new(),
            read_cond: Condvar::new(),
        }
    }

    pub(in crate::business) fn with_authority_locked<R>(
        &self,
        f: impl FnOnce(&mut B) -> Result<R, AuthorityError>,
    ) -> Result<R, AuthorityError> {
        let mut guard = self
            .authority
            .lock()
            .map_err(|_| AuthorityError::RecoveryRequired)?;
        f(&mut guard)
    }
}

impl<S: Clone + Send + 'static, B: BatchBackend<S>> BatchedAuthority<S, B> {
    /// Strictly linearizable two-wave read-only `snapshot()` coalescing:
    /// every coalesced reader is drained from `pending_reads` AFTER acquiring
    /// `self.authority` and strictly BEFORE `auth.snapshot_envelope()`
    /// (`READ_CONFIRM`) starts, guaranteeing `inv(R_i) < start(READ_CONFIRM)`.
    /// Readers arriving after wave 1 starts queue into `pending_reads` for wave 2.
    pub(super) fn snapshot(&self) -> Result<S, AuthorityError> {
        let slot: ReadSlot<S> = Arc::new(Mutex::new(None));
        let sender = ReadSlotSender::new(Arc::clone(&slot));
        let mut become_leader = {
            let mut queue = self
                .combiner
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            queue.pending_reads.push(sender);
            if queue.read_leader_active {
                false
            } else {
                queue.read_leader_active = true;
                true
            }
        };

        loop {
            if become_leader {
                self.run_read_wave();
                if let Some(result) = slot.lock().ok().and_then(|mut guard| guard.take()) {
                    return result;
                }
            }
            let mut queue = self
                .combiner
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            loop {
                if let Some(result) = slot.lock().ok().and_then(|mut guard| guard.take()) {
                    return result;
                }
                if !queue.read_leader_active && !queue.pending_reads.is_empty() {
                    queue.read_leader_active = true;
                    become_leader = true;
                    break;
                }
                queue = self
                    .read_cond
                    .wait(queue)
                    .map_err(|_| AuthorityError::RecoveryRequired)?;
            }
        }
    }

    fn run_read_wave(&self) {
        struct ReadLeaderGuard<'a, S, B> {
            owner: &'a BatchedAuthority<S, B>,
            active: bool,
        }
        impl<S, B> Drop for ReadLeaderGuard<'_, S, B> {
            fn drop(&mut self) {
                if !self.active {
                    return;
                }
                if let Ok(mut queue) = self.owner.combiner.lock() {
                    queue.read_leader_active = false;
                    self.owner.read_cond.notify_all();
                } else {
                    self.owner.read_cond.notify_all();
                }
            }
        }

        let mut guard = ReadLeaderGuard {
            owner: self,
            active: true,
        };
        // Declared AFTER `guard` so on any unwind inside `snapshot_envelope()`,
        // `wave_waiters` drops FIRST (filling every waiter's slot via
        // `ReadSlotSender::drop`) BEFORE `guard` clears `read_leader_active`
        // and calls `read_cond.notify_all()`.
        let wave_waiters: Vec<ReadSlotSender<S>>;
        let result = {
            let Ok(mut auth) = self.authority.lock() else {
                // Authority mutex is poisoned: drain pending readers so their
                // `ReadSlotSender::drop` immediately wakes them fail-closed.
                if let Ok(mut queue) = self.combiner.lock() {
                    let drained = std::mem::take(&mut queue.pending_reads);
                    drop(queue);
                    drop(drained);
                }
                return;
            };
            // Drain BEFORE `auth.snapshot_envelope()` starts so every coalesced
            // reader strictly satisfies `inv(R_i) < start(READ_CONFIRM)`.
            let Ok(mut queue) = self.combiner.lock() else {
                return;
            };
            wave_waiters = std::mem::take(&mut queue.pending_reads);
            drop(queue);
            if wave_waiters.is_empty() {
                drop(auth);
                if let Ok(mut queue) = self.combiner.lock() {
                    queue.read_leader_active = false;
                    guard.active = false;
                    self.read_cond.notify_all();
                }
                return;
            }
            auth.snapshot_envelope()
        };
        for waiter in wave_waiters {
            waiter.deliver(result.clone());
        }
        if let Ok(mut queue) = self.combiner.lock() {
            queue.read_leader_active = false;
            guard.active = false;
            self.read_cond.notify_all();
        }
    }

    /// Flat-Combining group commit: when no leader is active, this thread
    /// immediately becomes Leader (`K=1` zero extra latency); concurrent
    /// callers enqueue and fold up to [`MAX_BATCH_SIZE`] pure decisions into
    /// ONE `READ_CONFIRM` + ONE `RedisLedger::commit` (`1 × JSON encode` +
    /// `1 × EVAL scripts::CAS` = `1 × Redis AOF fsync`).
    pub(super) fn decide_batch<R, F>(&self, decision: F) -> Result<R, AuthorityError>
    where
        R: Send + 'static,
        F: FnOnce(&S) -> Result<BatchDecision<S, R>, AuthorityError> + Send + 'static,
    {
        let (item, slot) = BatchItem::new(decision);
        let mut initial_batch: Option<Vec<BatchItem<S>>> = {
            let mut queue = self
                .combiner
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            queue.pending_writes.push_back(item);
            if queue.write_leader_active {
                None
            } else {
                queue.write_leader_active = true;
                Some(drain_up_to(&mut queue.pending_writes, MAX_BATCH_SIZE))
            }
        };

        loop {
            if let Some(batch) = initial_batch.take() {
                self.run_write_wave(batch);
                if let Some(result) = slot.take() {
                    return result;
                }
            }
            let mut queue = self
                .combiner
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            loop {
                if let Some(result) = slot.take() {
                    return result;
                }
                if !queue.write_leader_active && !queue.pending_writes.is_empty() {
                    queue.write_leader_active = true;
                    initial_batch = Some(drain_up_to(&mut queue.pending_writes, MAX_BATCH_SIZE));
                    break;
                }
                queue = self
                    .write_cond
                    .wait(queue)
                    .map_err(|_| AuthorityError::RecoveryRequired)?;
            }
        }
    }

    fn run_write_wave(&self, batch: Vec<BatchItem<S>>) {
        struct WriteLeaderGuard<'a, S, B> {
            owner: &'a BatchedAuthority<S, B>,
            batch: Option<Vec<BatchItem<S>>>,
            active: bool,
        }
        impl<S, B> Drop for WriteLeaderGuard<'_, S, B> {
            fn drop(&mut self) {
                if let Some(remaining) = self.batch.take() {
                    for item in remaining {
                        item.abort_with(AuthorityError::RecoveryRequired);
                    }
                }
                if self.active {
                    if let Ok(mut queue) = self.owner.combiner.lock() {
                        queue.write_leader_active = false;
                        self.owner.write_cond.notify_all();
                    } else {
                        self.owner.write_cond.notify_all();
                    }
                }
            }
        }

        // Declared FIRST so on any unwind inside `auth.decide_batch(items)` or
        // `for deliver in deliveries`, every `BatchItem`/`BatchDeliveryFn` drops
        // FIRST (filling its `BatchSlot` via `SlotSender::drop`) BEFORE `guard`
        // clears `write_leader_active` and calls `write_cond.notify_all()`.
        let mut guard = WriteLeaderGuard {
            owner: self,
            batch: Some(batch),
            active: true,
        };
        let deliveries = {
            let Ok(mut auth) = self.authority.lock() else {
                return;
            };
            // Opportunistically absorb any callers that arrived while acquiring
            // `self.authority` (e.g. behind a prior wave or read) up to MAX_BATCH_SIZE.
            if let Some(items) = guard.batch.as_mut()
                && items.len() < MAX_BATCH_SIZE
                && let Ok(mut queue) = self.combiner.lock()
            {
                let room = MAX_BATCH_SIZE - items.len();
                items.extend(drain_up_to(&mut queue.pending_writes, room));
            }
            let Some(items) = guard.batch.take() else {
                return;
            };
            auth.decide_batch(items)
        };
        for deliver in deliveries {
            deliver();
        }
        if let Ok(mut queue) = self.combiner.lock() {
            queue.write_leader_active = false;
            guard.active = false;
            self.write_cond.notify_all();
        }
    }
}

fn drain_up_to<T>(queue: &mut VecDeque<T>, limit: usize) -> Vec<T> {
    let count = queue.len().min(limit);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        if let Some(item) = queue.pop_front() {
            out.push(item);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use sandproof_center_core::{CenterState, DecisionError};
    use sandproof_center_store::{ControlState, StoreError, authority::execute_batch};
    use serde::{Deserialize, Serialize};
    use std::sync::{
        Barrier,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    };

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    struct CounterState {
        values: Vec<u64>,
        required_bytes: usize,
    }

    impl ControlState for CounterState {
        const FORMAT_VERSION: u32 = 1;
        fn is_valid(&self) -> bool {
            true
        }
    }

    impl AuthorityState for CounterState {
        fn center(&self) -> &CenterState {
            unreachable!("pure counter mock")
        }
        fn with_center(&self, _center: CenterState) -> Self {
            self.clone()
        }
        fn required_block_bytes(&self) -> usize {
            self.required_bytes
        }
    }

    struct MockBackend {
        state: Arc<Mutex<CounterState>>,
        max_block_bytes: usize,
        read_confirm_calls: Arc<AtomicUsize>,
        commit_calls: Arc<AtomicUsize>,
        fail_commits: Arc<AtomicUsize>,
        panic_on_read: Arc<AtomicBool>,
        read_entered: Option<Arc<Barrier>>,
        read_gate: Option<Arc<Barrier>>,
        write_entered: Option<Arc<Barrier>>,
        write_gate: Option<Arc<Barrier>>,
    }

    impl BatchBackend<CounterState> for MockBackend {
        fn snapshot_envelope(&mut self) -> Result<CounterState, AuthorityError> {
            self.read_confirm_calls.fetch_add(1, Ordering::SeqCst);
            let observed = self.state.lock().unwrap().clone();
            if let Some(entered) = self.read_entered.take() {
                entered.wait();
            }
            if let Some(gate) = self.read_gate.take() {
                gate.wait();
            }
            assert!(
                !self.panic_on_read.swap(false, Ordering::SeqCst),
                "injected snapshot panic"
            );
            Ok(observed)
        }

        fn decide_batch(
            &mut self,
            items: Vec<BatchItem<CounterState>>,
        ) -> Vec<Box<dyn FnOnce() + Send>> {
            self.read_confirm_calls.fetch_add(1, Ordering::SeqCst);
            if let Some(entered) = self.write_entered.take() {
                entered.wait();
            }
            if let Some(gate) = self.write_gate.take() {
                gate.wait();
            }
            let initial = Ok(self.state.lock().unwrap().clone());
            let max_bytes = self.max_block_bytes;
            let commits = Arc::clone(&self.commit_calls);
            let fail = Arc::clone(&self.fail_commits);
            let shared_state = Arc::clone(&self.state);
            execute_batch(initial, max_bytes, items, |next| {
                commits.fetch_add(1, Ordering::SeqCst);
                if fail
                    .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1))
                    .is_ok()
                {
                    return Err(StoreError::OutcomeUnknown.into());
                }
                *shared_state.lock().unwrap() = next.clone();
                Ok(())
            })
        }
    }

    struct MockHandles {
        auth: Arc<BatchedAuthority<CounterState, MockBackend>>,
        state: Arc<Mutex<CounterState>>,
        reads: Arc<AtomicUsize>,
        commits: Arc<AtomicUsize>,
        fail: Arc<AtomicUsize>,
        panic_on_read: Arc<AtomicBool>,
    }

    fn mock_authority(
        max_block_bytes: usize,
        read_entered: Option<Arc<Barrier>>,
        read_gate: Option<Arc<Barrier>>,
        write_entered: Option<Arc<Barrier>>,
        write_gate: Option<Arc<Barrier>>,
    ) -> MockHandles {
        let state = Arc::new(Mutex::new(CounterState {
            values: Vec::new(),
            required_bytes: 128,
        }));
        let reads = Arc::new(AtomicUsize::new(0));
        let commits = Arc::new(AtomicUsize::new(0));
        let fail = Arc::new(AtomicUsize::new(0));
        let panic_on_read = Arc::new(AtomicBool::new(false));
        let backend = MockBackend {
            state: Arc::clone(&state),
            max_block_bytes,
            read_confirm_calls: Arc::clone(&reads),
            commit_calls: Arc::clone(&commits),
            fail_commits: Arc::clone(&fail),
            panic_on_read: Arc::clone(&panic_on_read),
            read_entered,
            read_gate,
            write_entered,
            write_gate,
        };
        MockHandles {
            auth: Arc::new(BatchedAuthority::new(backend)),
            state,
            reads,
            commits,
            fail,
            panic_on_read,
        }
    }

    #[test]
    fn group_commit_folds_concurrent_writers_and_isolates_errors_and_capacity() {
        let write_entered = Arc::new(Barrier::new(2));
        let write_gate = Arc::new(Barrier::new(2));
        let mock = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );

        // Start wave 1 (1 leader paused inside backend at write_gate).
        let auth_leader = Arc::clone(&mock.auth);
        let leader = std::thread::spawn(move || {
            auth_leader.decide_batch(|cur| {
                let mut next = cur.clone();
                next.values.push(0);
                Ok(BatchDecision::Commit(next, 0u64))
            })
        });
        write_entered.wait();

        // While wave 1 holds the backend, enqueue 32 followers (28 ok + 2 conflict + 1 oversized + 1 no-write).
        let mut followers = Vec::new();
        for idx in 1..=32u64 {
            let auth_f = Arc::clone(&mock.auth);
            followers.push(std::thread::spawn(move || {
                auth_f.decide_batch(move |cur| {
                    if idx == 10 || idx == 20 {
                        return Err(DecisionError::Conflict.into());
                    }
                    if idx == 15 {
                        let mut oversized = cur.clone();
                        oversized.required_bytes = 2048;
                        return Ok(BatchDecision::Commit(oversized, idx));
                    }
                    if idx == 25 {
                        return Ok(BatchDecision::NoWrite(idx));
                    }
                    let mut next = cur.clone();
                    next.values.push(idx);
                    Ok(BatchDecision::Commit(next, idx))
                })
            }));
        }

        // Wait until all 32 followers have enqueued in pending_writes, then release wave 1.
        loop {
            if mock.auth.combiner.lock().unwrap().pending_writes.len() == 32 {
                break;
            }
            std::thread::yield_now();
        }
        write_gate.wait();

        assert_eq!(leader.join().unwrap(), Ok(0));
        for (idx, handle) in followers.into_iter().enumerate() {
            let id = (idx + 1) as u64;
            let res = handle.join().unwrap();
            if id == 10 || id == 20 {
                assert_eq!(res, Err(DecisionError::Conflict.into()));
            } else if id == 15 {
                assert_eq!(res, Err(DecisionError::Capacity.into()));
            } else {
                assert_eq!(res, Ok(id));
            }
        }

        // 1 leader wave + 1 combined wave of 32 = exactly 2 READ_CONFIRM + 2 commits!
        assert_eq!(mock.reads.load(Ordering::SeqCst), 2);
        assert_eq!(mock.commits.load(Ordering::SeqCst), 2);
        let final_state = mock.auth.snapshot().unwrap();
        // 1 (leader) + 28 (accepted commits in wave 2) = 29 committed values.
        assert_eq!(final_state.values.len(), 29);
        assert!(!final_state.values.contains(&10));
        assert!(!final_state.values.contains(&15));
        assert!(!final_state.values.contains(&20));
        assert!(!final_state.values.contains(&25));
    }

    #[test]
    fn commit_failure_fails_closed_for_all_participants_in_wave() {
        let write_entered = Arc::new(Barrier::new(2));
        let write_gate = Arc::new(Barrier::new(2));
        let mock = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );
        // Fail both wave 1 (leader) and wave 2 (4 combined followers).
        mock.fail.store(2, Ordering::SeqCst);

        let auth_leader = Arc::clone(&mock.auth);
        let leader = std::thread::spawn(move || {
            auth_leader.decide_batch(|cur| {
                let mut next = cur.clone();
                next.values.push(1);
                Ok(BatchDecision::Commit(next, 1u64))
            })
        });
        write_entered.wait();

        let mut followers = Vec::new();
        for id in 2..=5u64 {
            let auth_f = Arc::clone(&mock.auth);
            followers.push(std::thread::spawn(move || {
                auth_f.decide_batch(move |cur| {
                    if id == 5 {
                        return Ok(BatchDecision::NoWrite(id));
                    }
                    let mut next = cur.clone();
                    next.values.push(id);
                    Ok(BatchDecision::Commit(next, id))
                })
            }));
        }

        loop {
            if mock.auth.combiner.lock().unwrap().pending_writes.len() == 4 {
                break;
            }
            std::thread::yield_now();
        }
        write_gate.wait();
        assert_eq!(
            leader.join().unwrap(),
            Err(StoreError::OutcomeUnknown.into())
        );

        for handle in followers {
            assert_eq!(
                handle.join().unwrap(),
                Err(StoreError::OutcomeUnknown.into())
            );
        }
        assert_eq!(mock.commits.load(Ordering::SeqCst), 2);
        assert!(mock.auth.snapshot().unwrap().values.is_empty());
    }

    #[test]
    fn queued_readers_behind_write_coalesce_onto_one_fresh_read_confirm() {
        let write_entered = Arc::new(Barrier::new(2));
        let write_gate = Arc::new(Barrier::new(2));
        let mock = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );

        // Hold `self.authority` inside a write that commits `[42]`.
        let auth_writer = Arc::clone(&mock.auth);
        let writer = std::thread::spawn(move || {
            auth_writer.decide_batch(|cur| {
                let mut next = cur.clone();
                next.values.push(42);
                Ok(BatchDecision::Commit(next, ()))
            })
        });
        write_entered.wait();

        // While the write holds `self.authority`, 16 readers invoke `snapshot()`.
        // Every reader arrives strictly before wave-1 `READ_CONFIRM` starts.
        let mut readers = Vec::new();
        for _ in 0..16 {
            let auth_r = Arc::clone(&mock.auth);
            readers.push(std::thread::spawn(move || auth_r.snapshot()));
        }

        // Wait until all 16 readers are queued (1 blocked on `authority.lock()` + 15 waiting).
        loop {
            let q = mock.auth.combiner.lock().unwrap();
            if q.read_leader_active && q.pending_reads.len() == 16 {
                break;
            }
            drop(q);
            std::thread::yield_now();
        }
        write_gate.wait();
        writer.join().unwrap().unwrap();

        for handle in readers {
            assert_eq!(handle.join().unwrap().unwrap().values, vec![42]);
        }
        // 1 READ_CONFIRM for the write + 1 coalesced READ_CONFIRM for all 16 readers.
        assert_eq!(mock.reads.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn late_reader_after_wave_one_starts_runs_wave_two_and_sees_newer_state() {
        let read_entered = Arc::new(Barrier::new(2));
        let read_gate = Arc::new(Barrier::new(2));
        let mock = mock_authority(
            1024,
            Some(Arc::clone(&read_entered)),
            Some(Arc::clone(&read_gate)),
            None,
            None,
        );
        mock.state.lock().unwrap().values = vec![1];

        // Wave-1 leader starts READ_CONFIRM (observes `[1]`), then pauses at read_gate.
        let auth_w1 = Arc::clone(&mock.auth);
        let wave1_reader = std::thread::spawn(move || auth_w1.snapshot());
        read_entered.wait();

        // Simulate external Redis state advance AFTER wave-1 READ_CONFIRM started.
        mock.state.lock().unwrap().values = vec![1, 2];

        // 4 late readers invoke `snapshot()` AFTER wave-1 already started.
        // Strict linearizability requires they NOT receive wave-1's stale `[1]`.
        let mut wave2_readers = Vec::new();
        for _ in 0..4 {
            let auth_r = Arc::clone(&mock.auth);
            wave2_readers.push(std::thread::spawn(move || auth_r.snapshot()));
        }
        loop {
            if mock.auth.combiner.lock().unwrap().pending_reads.len() == 4 {
                break;
            }
            std::thread::yield_now();
        }
        read_gate.wait();

        assert_eq!(wave1_reader.join().unwrap().unwrap().values, vec![1]);
        for handle in wave2_readers {
            assert_eq!(handle.join().unwrap().unwrap().values, vec![1, 2]);
        }
        // Wave 1 (1 reader) + coalesced Wave 2 (4 late readers) = exactly 2 READ_CONFIRMs.
        assert_eq!(mock.reads.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn write_wave_panic_wakes_all_followers_fail_closed_without_deadlock() {
        let write_entered = Arc::new(Barrier::new(2));
        let write_gate = Arc::new(Barrier::new(2));
        let mock = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );

        let auth_w1 = Arc::clone(&mock.auth);
        let wave1 = std::thread::spawn(move || {
            auth_w1.decide_batch(|cur| {
                let mut next = cur.clone();
                next.values.push(1);
                Ok(BatchDecision::Commit(next, 1u64))
            })
        });
        write_entered.wait();

        // Queue 4 wave-2 participants where item 3 panics inside its decision closure.
        let mut followers = Vec::new();
        for id in 2..=5u64 {
            let auth_f = Arc::clone(&mock.auth);
            followers.push(std::thread::spawn(move || {
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                    auth_f.decide_batch(move |cur| {
                        assert_ne!(id, 4, "injected panic inside batch decision");
                        let mut next = cur.clone();
                        next.values.push(id);
                        Ok(BatchDecision::Commit(next, id))
                    })
                }))
            }));
        }

        loop {
            if mock.auth.combiner.lock().unwrap().pending_writes.len() == 4 {
                break;
            }
            std::thread::yield_now();
        }
        write_gate.wait();
        assert_eq!(wave1.join().unwrap(), Ok(1));

        let mut panicked = 0usize;
        let mut failed_closed = 0usize;
        for handle in followers {
            match handle.join().unwrap() {
                Err(_) => panicked += 1,
                Ok(Err(AuthorityError::RecoveryRequired)) => failed_closed += 1,
                Ok(other) => panic!("unexpected follower outcome after wave panic: {other:?}"),
            }
        }
        assert_eq!(panicked, 1);
        assert_eq!(failed_closed, 3);
        // Subsequent callers against the poisoned authority also fail closed without hanging.
        assert_eq!(
            mock.auth
                .decide_batch(|cur| Ok(BatchDecision::NoWrite(cur.values.len()))),
            Err(AuthorityError::RecoveryRequired)
        );
    }

    #[test]
    fn read_wave_panic_wakes_all_readers_fail_closed_without_deadlock() {
        let write_entered = Arc::new(Barrier::new(2));
        let write_gate = Arc::new(Barrier::new(2));
        let mock = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );
        mock.panic_on_read.store(true, Ordering::SeqCst);

        let auth_w = Arc::clone(&mock.auth);
        let writer = std::thread::spawn(move || {
            auth_w.decide_batch(|cur| Ok(BatchDecision::NoWrite(cur.values.len())))
        });
        write_entered.wait();

        let mut readers = Vec::new();
        for _ in 0..5 {
            let auth_r = Arc::clone(&mock.auth);
            readers.push(std::thread::spawn(move || {
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || auth_r.snapshot()))
            }));
        }
        loop {
            let q = mock.auth.combiner.lock().unwrap();
            if q.read_leader_active && q.pending_reads.len() == 5 {
                break;
            }
            drop(q);
            std::thread::yield_now();
        }
        write_gate.wait();
        assert_eq!(writer.join().unwrap(), Ok(0));

        let mut panicked = 0usize;
        let mut failed_closed = 0usize;
        for handle in readers {
            match handle.join().unwrap() {
                Err(_) => panicked += 1,
                Ok(Err(AuthorityError::RecoveryRequired)) => failed_closed += 1,
                Ok(other) => panic!("unexpected reader outcome after read panic: {other:?}"),
            }
        }
        assert_eq!(panicked, 1);
        assert_eq!(failed_closed, 4);
        assert_eq!(mock.auth.snapshot(), Err(AuthorityError::RecoveryRequired));
    }

    #[test]
    fn nowrite_only_batch_skips_redis_commit() {
        let mock = mock_authority(1024, None, None, None, None);
        let res = mock
            .auth
            .decide_batch(|cur| Ok(BatchDecision::NoWrite(cur.values.len())))
            .unwrap();
        assert_eq!(res, 0);
        assert_eq!(mock.reads.load(Ordering::SeqCst), 1);
        assert_eq!(mock.commits.load(Ordering::SeqCst), 0);
    }
}
