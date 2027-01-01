//! Pure decision + durable commit assembly. No host RPC under this borrow.
use crate::{ControlState, Observed, RedisLedger, StoreError};
use sandproof_center_core::{CenterState, DecisionError, NodeRegistration};
use std::sync::{Arc, Mutex};

mod lifecycle;
mod window;

impl ControlState for CenterState {
    const FORMAT_VERSION: u32 = sandproof_protocol::internal::CENTER_STORE_FORMAT_VERSION;
    fn check_supported_profiles(&self) -> Result<(), StoreError> {
        if self.lifecycle_profile_version() != sandproof_center_core::LIFECYCLE_PROFILE_VERSION {
            return Err(StoreError::UnsupportedProfile);
        }
        Ok(())
    }
    fn is_valid(&self) -> bool {
        self.is_valid()
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthorityError {
    Store(StoreError),
    Decision(DecisionError),
    RecoveryRequired,
}
impl From<StoreError> for AuthorityError {
    fn from(e: StoreError) -> Self {
        Self::Store(e)
    }
}
impl From<DecisionError> for AuthorityError {
    fn from(e: DecisionError) -> Self {
        Self::Decision(e)
    }
}

/// A single authoritative envelope. The default keeps the existing pure
/// center interface; business envelopes replace only its center projection.
pub trait AuthorityState: ControlState + Clone {
    fn center(&self) -> &CenterState;
    #[must_use]
    fn with_center(&self, center: CenterState) -> Self;
    fn required_block_bytes(&self) -> usize;
}
impl AuthorityState for CenterState {
    fn center(&self) -> &CenterState {
        self
    }
    fn with_center(&self, center: CenterState) -> Self {
        center
    }
    fn required_block_bytes(&self) -> usize {
        self.required_authority_bytes()
    }
}
pub(crate) fn permits_attach(
    required_block_bytes: usize,
    max_block_bytes: usize,
    deployment_matches: bool,
) -> Result<(), StoreError> {
    if required_block_bytes > max_block_bytes || !deployment_matches {
        return Err(StoreError::Configuration);
    }
    Ok(())
}

pub(crate) fn permits_commit(
    required_block_bytes: usize,
    max_block_bytes: usize,
    has_observed: bool,
) -> Result<(), AuthorityError> {
    if required_block_bytes > max_block_bytes {
        return Err(DecisionError::Capacity.into());
    }
    if !has_observed {
        return Err(AuthorityError::RecoveryRequired);
    }
    Ok(())
}

pub(crate) fn recover_lifts_fence(reconnected: bool, read_ok: bool, reaffirmed: bool) -> bool {
    reconnected && read_ok && reaffirmed
}

/// Result of one pure decision folded inside [`CenterAuthority::decide_batch`].
pub enum BatchDecision<S, R> {
    /// State mutated (or requires durable CAS); advance accumulator and commit.
    Commit(S, R),
    /// Read-only / already-satisfied result confirmed by `READ_CONFIRM`; leaves
    /// accumulator untouched and does not force a Redis write on its own.
    NoWrite(R),
}

/// Thread-safe one-shot result slot returned alongside a [`BatchItem`].
pub struct BatchSlot<R>(Arc<Mutex<Option<Result<R, AuthorityError>>>>);

impl<R> Clone for BatchSlot<R> {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<R> BatchSlot<R> {
    fn fill(&self, value: Result<R, AuthorityError>) {
        if let Ok(mut guard) = self.0.lock()
            && guard.is_none()
        {
            *guard = Some(value);
        }
    }

    #[must_use]
    pub fn take(&self) -> Option<Result<R, AuthorityError>> {
        self.0.lock().ok().and_then(|mut guard| guard.take())
    }
}

/// Producer half of a [`BatchSlot`]; automatically fills
/// `Err(AuthorityError::RecoveryRequired)` on `Drop` if dropped undelivered
/// (e.g. during a panic unwind inside a decision closure or commit), ensuring
/// waiting followers never deadlock.
struct SlotSender<R> {
    slot: BatchSlot<R>,
    delivered: bool,
}

impl<R> SlotSender<R> {
    fn new(slot: BatchSlot<R>) -> Self {
        Self {
            slot,
            delivered: false,
        }
    }

    fn deliver(mut self, value: Result<R, AuthorityError>) {
        self.delivered = true;
        self.slot.fill(value);
    }
}

impl<R> Drop for SlotSender<R> {
    fn drop(&mut self) {
        if !self.delivered {
            self.slot.fill(Err(AuthorityError::RecoveryRequired));
        }
    }
}

pub type BatchCompleteFn = Box<dyn FnOnce(Result<(), AuthorityError>) + Send>;
pub type BatchDeliveryFn = Box<dyn FnOnce() + Send>;
type BatchRunFn<S> = Box<dyn FnOnce(Result<&S, AuthorityError>) -> BatchApplyOutcome<S> + Send>;

/// Type-erased outcome of folding a single participant inside a batch.
pub enum BatchApplyOutcome<S> {
    Commit { next: S, complete: BatchCompleteFn },
    NoWrite { complete: BatchCompleteFn },
    Rejected { complete: BatchDeliveryFn },
}

/// Type-erased pure decision participant for [`CenterAuthority::decide_batch`].
pub struct BatchItem<S> {
    run: BatchRunFn<S>,
}

impl<S> BatchItem<S> {
    pub fn new<R, F>(decision: F) -> (Self, BatchSlot<R>)
    where
        R: Send + 'static,
        F: FnOnce(&S) -> Result<BatchDecision<S, R>, AuthorityError> + Send + 'static,
    {
        let slot = BatchSlot(Arc::new(Mutex::new(None)));
        let sender = SlotSender::new(slot.clone());
        let item = Self {
            run: Box::new(move |current| match current {
                Err(error) => BatchApplyOutcome::Rejected {
                    complete: Box::new(move || sender.deliver(Err(error))),
                },
                Ok(state) => match decision(state) {
                    Ok(BatchDecision::Commit(next, value)) => BatchApplyOutcome::Commit {
                        next,
                        complete: Box::new(move |status| {
                            sender.deliver(status.map(|()| value));
                        }),
                    },
                    Ok(BatchDecision::NoWrite(value)) => BatchApplyOutcome::NoWrite {
                        complete: Box::new(move |status| {
                            sender.deliver(status.map(|()| value));
                        }),
                    },
                    Err(error) => BatchApplyOutcome::Rejected {
                        complete: Box::new(move || sender.deliver(Err(error))),
                    },
                },
            }),
        };
        (item, slot)
    }

    pub fn abort_with(self, error: AuthorityError) {
        if let BatchApplyOutcome::Rejected { complete } = (self.run)(Err(error)) {
            complete();
        }
    }

    #[must_use]
    pub fn apply(self, current: &S) -> BatchApplyOutcome<S> {
        (self.run)(Ok(current))
    }
}

/// Fold a batch of pure decisions against `initial`, checking `permits_commit`
/// per participant before advancing the accumulator, then run `commit_fn` at
/// most once if any participant mutated state. Returns completion closures to
/// execute post-commit (outside the authority lock).
pub fn execute_batch<S: AuthorityState + 'static>(
    initial: Result<S, AuthorityError>,
    max_block_bytes: usize,
    items: Vec<BatchItem<S>>,
    commit_fn: impl FnOnce(&S) -> Result<(), AuthorityError>,
) -> Vec<Box<dyn FnOnce() + Send>> {
    if items.is_empty() {
        return Vec::new();
    }
    let mut acc = match initial {
        Ok(state) => state,
        Err(error) => {
            return items
                .into_iter()
                .map(|item| Box::new(move || item.abort_with(error)) as Box<dyn FnOnce() + Send>)
                .collect();
        }
    };
    let mut any_mutated = false;
    let mut commit_completions: Vec<BatchCompleteFn> = Vec::new();
    let mut nowrite_completions: Vec<BatchCompleteFn> = Vec::new();
    let mut deliveries: Vec<BatchDeliveryFn> = Vec::with_capacity(items.len());
    for item in items {
        match item.apply(&acc) {
            BatchApplyOutcome::Commit { next, complete } => {
                match permits_commit(next.required_block_bytes(), max_block_bytes, true) {
                    Ok(()) => {
                        acc = next;
                        any_mutated = true;
                        commit_completions.push(complete);
                    }
                    Err(error) => {
                        deliveries.push(Box::new(move || complete(Err(error))));
                    }
                }
            }
            BatchApplyOutcome::NoWrite { complete } => {
                nowrite_completions.push(complete);
            }
            BatchApplyOutcome::Rejected { complete } => {
                deliveries.push(complete);
            }
        }
    }
    if any_mutated {
        let commit_result = commit_fn(&acc);
        for complete in commit_completions {
            deliveries.push(Box::new(move || complete(commit_result)));
        }
        for complete in nowrite_completions {
            deliveries.push(Box::new(move || complete(commit_result)));
        }
    } else {
        for complete in nowrite_completions {
            deliveries.push(Box::new(move || complete(Ok(()))));
        }
    }
    deliveries
}

pub struct CenterAuthority<S = CenterState> {
    ledger: RedisLedger<S>,
    observed: Option<Observed<S>>,
}
impl<S: AuthorityState> CenterAuthority<S> {
    /// Attaches an EXISTING block, never initializes from missing storage.
    /// # Errors
    /// Refuses insufficient full-future capacity or deployment mismatch.
    pub fn attach(mut ledger: RedisLedger<S>) -> Result<Self, AuthorityError> {
        let observed = ledger.read()?;
        Self::attach_observed(ledger, &observed)
    }
    /// Attaches an already-read and verified `Observed<S>` snapshot, pinning the
    /// reaffirmation CAS directly to that exact revision without a second read.
    /// # Errors
    /// Refuses insufficient full-future capacity or deployment mismatch.
    pub fn attach_observed(
        mut ledger: RedisLedger<S>,
        observed: &Observed<S>,
    ) -> Result<Self, AuthorityError> {
        permits_attach(
            observed.state().required_block_bytes(),
            ledger.max_block_bytes(),
            observed.state().center().deployment() == ledger.deployment(),
        )?;
        let observed = ledger.reaffirm(observed)?.into_observed();
        Ok(Self {
            ledger,
            observed: Some(observed),
        })
    }
    /// # Errors
    /// Unknown commit invalidates even cached reads until reconciliation.
    pub fn state(&self) -> Result<&CenterState, AuthorityError> {
        self.observed
            .as_ref()
            .map(|value| value.state().center())
            .ok_or(AuthorityError::RecoveryRequired)
    }
    /// Current confirmed revision of the observed authority block.
    /// # Errors
    /// Unknown commit invalidates even cached reads until reconciliation.
    pub fn revision(&self) -> Result<u64, AuthorityError> {
        self.observed
            .as_ref()
            .map(|value| value.revision().get())
            .ok_or(AuthorityError::RecoveryRequired)
    }
    /// Read-only confirmation against Redis without `HSET`, AOF `fsync`, or
    /// JSON decode on hit. Any mismatch or disconnect clears `observed` and
    /// raises the write fence.
    /// # Errors
    /// Storage failures invalidate even the previously observed view.
    fn confirm_observed(&mut self) -> Result<(), AuthorityError> {
        let observed = self
            .observed
            .as_ref()
            .ok_or(AuthorityError::RecoveryRequired)?;
        match self.ledger.read_confirm(observed) {
            Ok(()) => Ok(()),
            Err(error) => {
                self.observed = None;
                Err(error.into())
            }
        }
    }
    /// A public read/authorization view must be confirmed during this call,
    /// not taken from a pre-request cache. Uses read-only `READ_CONFIRM`
    /// (zero `HSET`, zero AOF `fsync`, zero JSON decode on hit). Any mismatch
    /// or disconnect clears `observed` and raises the write fence.
    /// # Errors
    /// Storage failures invalidate even the previously observed view.
    pub fn snapshot(&mut self) -> Result<CenterState, AuthorityError> {
        Ok(self.snapshot_envelope()?.center().clone())
    }
    /// Fresh durable view of both lifecycle and business metadata, never a
    /// business-only cache or a second Redis key. Uses read-only `READ_CONFIRM`.
    /// # Errors
    /// Any shared storage fault fences every projection of this authority.
    pub fn snapshot_envelope(&mut self) -> Result<S, AuthorityError> {
        self.confirm_observed()?;
        self.observed
            .as_ref()
            .map(|value| value.state().clone())
            .ok_or(AuthorityError::RecoveryRequired)
    }
    fn commit(&mut self, next: &S) -> Result<(), AuthorityError> {
        permits_commit(
            next.required_block_bytes(),
            self.ledger.max_block_bytes(),
            self.observed.is_some(),
        )?;
        let previous = self
            .observed
            .as_ref()
            .ok_or(AuthorityError::RecoveryRequired)?;
        match self.ledger.commit(previous, next) {
            Ok(committed) => {
                self.observed = Some(committed.into_observed());
                Ok(())
            }
            Err(error) => {
                self.observed = None;
                Err(error.into())
            }
        }
    }
    /// Apply one pure whole-envelope decision with the original CAS/unknown
    /// boundary. Callers must not perform external I/O in the decision.
    /// # Errors
    /// A rejected decision writes nothing; any commit error fences all views.
    pub fn decide<R>(
        &mut self,
        decision: impl FnOnce(&S) -> Result<(S, R), AuthorityError>,
    ) -> Result<R, AuthorityError> {
        let current = self
            .observed
            .as_ref()
            .ok_or(AuthorityError::RecoveryRequired)?
            .state();
        let (next, result) = decision(current)?;
        self.commit(&next)?;
        Ok(result)
    }

    /// Confirm the observed revision once via `READ_CONFIRM`, fold a batch of
    /// pure decisions sequentially against `&S` (free rollback on per-item `Err`
    /// or `permits_commit` capacity rejection), and run at most ONE durable
    /// `RedisLedger::commit` (`1 × JSON encode` + `1 × EVAL scripts::CAS` =
    /// `1 × Redis AOF fsync`). Returns completion closures to wake callers
    /// strictly after commit.
    pub fn decide_batch(&mut self, items: Vec<BatchItem<S>>) -> Vec<Box<dyn FnOnce() + Send>>
    where
        S: 'static,
    {
        if items.is_empty() {
            return Vec::new();
        }
        let initial = self.confirm_observed().and_then(|()| {
            self.observed
                .as_ref()
                .map(|value| value.state().clone())
                .ok_or(AuthorityError::RecoveryRequired)
        });
        let max_block_bytes = self.ledger.max_block_bytes();
        execute_batch(initial, max_block_bytes, items, |next| self.commit(next))
    }
    fn commit_center(&mut self, center: CenterState) -> Result<(), AuthorityError> {
        let current = self
            .observed
            .as_ref()
            .ok_or(AuthorityError::RecoveryRequired)?
            .state();
        self.commit(&current.with_center(center))
    }
    /// # Errors
    /// Trusted observation cannot change fixed identity or capacity.
    pub fn observe_node(&mut self, observation: NodeRegistration) -> Result<(), AuthorityError> {
        let next = self.state()?.observe_node(observation)?;
        self.commit_center(next)
    }
    /// # Errors
    /// Read/reconnect alone cannot lift an unknown-write fence: reaffirm durably.
    pub fn recover(&mut self) -> Result<(), AuthorityError> {
        self.observed = None;
        let reconnect_result = self.ledger.reconnect();
        let reconnected = reconnect_result.is_ok();
        let read_result = match reconnect_result {
            Ok(()) => self.ledger.read(),
            Err(error) => Err(error),
        };
        let read_ok = read_result.is_ok();
        let reaffirm_result = match read_result {
            Ok(observed) => match permits_attach(
                observed.state().required_block_bytes(),
                self.ledger.max_block_bytes(),
                observed.state().center().deployment() == self.ledger.deployment(),
            ) {
                Ok(()) => self.ledger.reaffirm(&observed),
                Err(error) => Err(error),
            },
            Err(error) => Err(error),
        };
        let reaffirmed = reaffirm_result.is_ok();
        match (
            recover_lifts_fence(reconnected, read_ok, reaffirmed),
            reaffirm_result,
        ) {
            (true, Ok(committed)) => {
                self.observed = Some(committed.into_observed());
                Ok(())
            }
            (_, Err(error)) => Err(error.into()),
            (false, Ok(_)) => Err(AuthorityError::RecoveryRequired),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recover_lifts_fence_requires_all_three_steps() {
        for reconnected in [false, true] {
            for read_ok in [false, true] {
                for reaffirmed in [false, true] {
                    assert_eq!(
                        recover_lifts_fence(reconnected, read_ok, reaffirmed),
                        reconnected && read_ok && reaffirmed
                    );
                }
            }
        }
    }

    #[test]
    fn read_confirm_script_is_read_only_and_avoids_tonumber_revision() {
        let script = crate::scripts::READ_CONFIRM;
        assert!(
            !script.contains("HSET"),
            "READ_CONFIRM must not mutate state"
        );
        assert!(
            !script.contains("SET "),
            "READ_CONFIRM must not mutate state"
        );
        assert!(
            !script.contains("DEL "),
            "READ_CONFIRM must not mutate state"
        );
        assert!(
            !script.contains("tonumber(ARGV[3])"),
            "revision must be compared as exact decimal string"
        );
        assert!(script.contains("HGET', KEYS[1], 'revision') ~= ARGV[3]"));
        assert!(script.contains("return 0"));
        assert!(script.contains("return 1"));
        assert!(script.contains("return 3"));
        assert!(script.contains("return 4"));
    }

    #[test]
    fn classify_read_confirm_maps_codes_strictly() {
        assert_eq!(
            crate::store::classify_read_confirm_response(Some(0)),
            Ok(())
        );
        assert_eq!(
            crate::store::classify_read_confirm_response(Some(1)),
            Err(StoreError::Missing)
        );
        assert_eq!(
            crate::store::classify_read_confirm_response(Some(3)),
            Err(StoreError::InvalidRecord)
        );
        assert_eq!(
            crate::store::classify_read_confirm_response(Some(4)),
            Err(StoreError::Conflict)
        );
        assert_eq!(
            crate::store::classify_read_confirm_response(Some(9)),
            Err(StoreError::Unavailable)
        );
        assert_eq!(
            crate::store::classify_read_confirm_response(None),
            Err(StoreError::Unavailable)
        );
    }

    #[test]
    fn lifecycle_persistence_replay_reaffirms_and_change_commits() {
        assert_eq!(
            lifecycle::decide_lifecycle_persistence(false),
            lifecycle::LifecyclePersistAction::ReaffirmOnly
        );
        assert_eq!(
            lifecycle::decide_lifecycle_persistence(true),
            lifecycle::LifecyclePersistAction::CommitNew
        );
    }
}
