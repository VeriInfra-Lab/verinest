//! Flat-Combining group commit (`<= 32` decisions per Redis CAS) and
//! read-only `snapshot()` coalescing onto a single `READ_CONFIRM`.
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

struct CombinerQueue<S> {
    write_leader_active: bool,
    pending_writes: VecDeque<BatchItem<S>>,
    read_leader_active: bool,
    pending_reads: Vec<ReadSlot<S>>,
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
    /// Coalesce concurrent read-only `snapshot()` callers onto one `READ_CONFIRM`.
    /// Strict linearizability: waiters are harvested while the read leader STILL
    /// holds `self.authority`, preventing any write from interleaving between
    /// `READ_CONFIRM` and waiter enrollment.
    pub(super) fn snapshot(&self) -> Result<S, AuthorityError> {
        struct ReadLeaderGuard<'a, S, B> {
            owner: &'a BatchedAuthority<S, B>,
            active: bool,
        }
        impl<S, B> Drop for ReadLeaderGuard<'_, S, B> {
            fn drop(&mut self) {
                if !self.active {
                    return;
                }
                let waiters = if let Ok(mut queue) = self.owner.combiner.lock() {
                    queue.read_leader_active = false;
                    std::mem::take(&mut queue.pending_reads)
                } else {
                    Vec::new()
                };
                for waiter in waiters {
                    if let Ok(mut guard) = waiter.lock()
                        && guard.is_none()
                    {
                        *guard = Some(Err(AuthorityError::RecoveryRequired));
                    }
                }
                if let Ok(_queue) = self.owner.combiner.lock() {
                    self.owner.read_cond.notify_all();
                }
            }
        }

        let waiter: Option<ReadSlot<S>> = {
            let mut queue = self
                .combiner
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            if queue.read_leader_active {
                let slot = Arc::new(Mutex::new(None));
                queue.pending_reads.push(Arc::clone(&slot));
                Some(slot)
            } else {
                queue.read_leader_active = true;
                None
            }
        };

        if let Some(slot) = waiter {
            let mut queue = self
                .combiner
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            loop {
                if let Some(result) = slot.lock().ok().and_then(|mut guard| guard.take()) {
                    return result;
                }
                queue = self
                    .read_cond
                    .wait(queue)
                    .map_err(|_| AuthorityError::RecoveryRequired)?;
            }
        }

        let mut guard = ReadLeaderGuard {
            owner: self,
            active: true,
        };
        let (result, waiters) = {
            let mut auth = self
                .authority
                .lock()
                .map_err(|_| AuthorityError::RecoveryRequired)?;
            let result = auth.snapshot_envelope();
            let waiters = {
                let mut queue = self
                    .combiner
                    .lock()
                    .map_err(|_| AuthorityError::RecoveryRequired)?;
                queue.read_leader_active = false;
                guard.active = false;
                std::mem::take(&mut queue.pending_reads)
            };
            (result, waiters)
        };
        if !waiters.is_empty() {
            for waiter in waiters {
                if let Ok(mut slot) = waiter.lock()
                    && slot.is_none()
                {
                    *slot = Some(result.clone());
                }
            }
            if let Ok(_queue) = self.combiner.lock() {
                self.read_cond.notify_all();
            }
        }
        result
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
        atomic::{AtomicUsize, Ordering},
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
        state: CounterState,
        max_block_bytes: usize,
        read_confirm_calls: Arc<AtomicUsize>,
        commit_calls: Arc<AtomicUsize>,
        fail_commits: Arc<AtomicUsize>,
        read_entered: Option<Arc<Barrier>>,
        read_gate: Option<Arc<Barrier>>,
        write_entered: Option<Arc<Barrier>>,
        write_gate: Option<Arc<Barrier>>,
    }

    impl BatchBackend<CounterState> for MockBackend {
        fn snapshot_envelope(&mut self) -> Result<CounterState, AuthorityError> {
            self.read_confirm_calls.fetch_add(1, Ordering::SeqCst);
            if let Some(entered) = self.read_entered.take() {
                entered.wait();
            }
            if let Some(gate) = self.read_gate.take() {
                gate.wait();
            }
            Ok(self.state.clone())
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
            let initial = Ok(self.state.clone());
            let max_bytes = self.max_block_bytes;
            let commits = Arc::clone(&self.commit_calls);
            let fail = Arc::clone(&self.fail_commits);
            execute_batch(initial, max_bytes, items, |next| {
                commits.fetch_add(1, Ordering::SeqCst);
                if fail
                    .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1))
                    .is_ok()
                {
                    return Err(StoreError::OutcomeUnknown.into());
                }
                self.state = next.clone();
                Ok(())
            })
        }
    }

    fn mock_authority(
        max_block_bytes: usize,
        read_entered: Option<Arc<Barrier>>,
        read_gate: Option<Arc<Barrier>>,
        write_entered: Option<Arc<Barrier>>,
        write_gate: Option<Arc<Barrier>>,
    ) -> (
        Arc<BatchedAuthority<CounterState, MockBackend>>,
        Arc<AtomicUsize>,
        Arc<AtomicUsize>,
        Arc<AtomicUsize>,
    ) {
        let reads = Arc::new(AtomicUsize::new(0));
        let commits = Arc::new(AtomicUsize::new(0));
        let fail = Arc::new(AtomicUsize::new(0));
        let backend = MockBackend {
            state: CounterState {
                values: Vec::new(),
                required_bytes: 128,
            },
            max_block_bytes,
            read_confirm_calls: Arc::clone(&reads),
            commit_calls: Arc::clone(&commits),
            fail_commits: Arc::clone(&fail),
            read_entered,
            read_gate,
            write_entered,
            write_gate,
        };
        (
            Arc::new(BatchedAuthority::new(backend)),
            reads,
            commits,
            fail,
        )
    }

    #[test]
    fn group_commit_folds_concurrent_writers_and_isolates_errors_and_capacity() {
        let write_entered = Arc::new(Barrier::new(2));
        let write_gate = Arc::new(Barrier::new(2));
        let (auth, reads, commits, _fail) = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );

        // Start wave 1 (1 leader paused inside backend at write_gate).
        let auth_leader = Arc::clone(&auth);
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
            let auth_f = Arc::clone(&auth);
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
            if auth.combiner.lock().unwrap().pending_writes.len() == 32 {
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
        assert_eq!(reads.load(Ordering::SeqCst), 2);
        assert_eq!(commits.load(Ordering::SeqCst), 2);
        let final_state = auth.snapshot().unwrap();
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
        let (auth, _reads, commits, fail) = mock_authority(
            1024,
            None,
            None,
            Some(Arc::clone(&write_entered)),
            Some(Arc::clone(&write_gate)),
        );
        // Fail both wave 1 (leader) and wave 2 (4 combined followers).
        fail.store(2, Ordering::SeqCst);

        let auth_leader = Arc::clone(&auth);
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
            let auth_f = Arc::clone(&auth);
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
            if auth.combiner.lock().unwrap().pending_writes.len() == 4 {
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
        assert_eq!(commits.load(Ordering::SeqCst), 2);
        assert!(auth.snapshot().unwrap().values.is_empty());
    }

    #[test]
    fn concurrent_snapshots_coalesce_onto_single_read_confirm() {
        let read_entered = Arc::new(Barrier::new(2));
        let read_gate = Arc::new(Barrier::new(2));
        let (auth, reads, _commits, _fail) = mock_authority(
            1024,
            Some(Arc::clone(&read_entered)),
            Some(Arc::clone(&read_gate)),
            None,
            None,
        );

        let auth_leader = Arc::clone(&auth);
        let leader = std::thread::spawn(move || auth_leader.snapshot());
        read_entered.wait();

        let mut followers = Vec::new();
        for _ in 0..15 {
            let auth_f = Arc::clone(&auth);
            followers.push(std::thread::spawn(move || auth_f.snapshot()));
        }

        loop {
            if auth.combiner.lock().unwrap().pending_reads.len() == 15 {
                break;
            }
            std::thread::yield_now();
        }
        read_gate.wait();

        let expected = leader.join().unwrap().unwrap();
        for handle in followers {
            assert_eq!(handle.join().unwrap().unwrap(), expected);
        }
        assert_eq!(reads.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn nowrite_only_batch_skips_redis_commit() {
        let (auth, reads, commits, _fail) = mock_authority(1024, None, None, None, None);
        let res = auth
            .decide_batch(|cur| Ok(BatchDecision::NoWrite(cur.values.len())))
            .unwrap();
        assert_eq!(res, 0);
        assert_eq!(reads.load(Ordering::SeqCst), 1);
        assert_eq!(commits.load(Ordering::SeqCst), 0);
    }
}
