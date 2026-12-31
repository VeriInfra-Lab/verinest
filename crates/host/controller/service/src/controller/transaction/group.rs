//! Flat-Combining Leader-Follower `GroupCommitJournal` with per-participant
//! `SAVEPOINT` fault isolation, batch tail-headroom accounting, and
//! pre-commit validation fallback.
//!
//! - When `!writer_active`, a caller immediately becomes the Leader (`K=1`
//!   zero-overhead path, zero Condvar wait).
//! - Concurrent hot-path writers (`record_lifecycle_intent`,
//!   `admit_lifecycle_create`, `flush_stutter_batch_and_advance`,
//!   `apply_lifecycle_renew`, `confirm_host_slot_release`,
//!   `close_lifecycle_window`, `confirm_lifecycle_terminal`,
//!   `refuse_lifecycle_create_capacity`) enqueue into `pending` (capped at
//!   `MAX_GROUP_BATCH = 32`, auto-capped to `1` when a single-step test
//!   `crash_hook` is installed unless explicitly overridden in multi-participant
//!   group-commit crash tests).
//! - The Leader opens **1 outer `BEGIN IMMEDIATE` `WorldTransaction`**, runs
//!   each participant inside `SAVEPOINT sp_part` enforcing per-participant
//!   `(max_transaction_inputs, max_transaction_bytes)`, rolls back failing or
//!   overflowing participants without aborting healthy peers, commits once
//!   (`1 × fdatasync`), atomically publishes `Arc<CommittedProjection>` to
//!   `WalReadService`, applies `PostCommitEffect`s, and wakes all batch callers
//!   strictly after physical commit succeeds.

use super::{
    super::{
        ControllerJournal, FlushStutterRequest, HostEvidence, HostSlotContext,
        PendingDataCredential, StutterReceipt, WalReadService, WorkflowBatchOutcome, allocators,
        bounded, lifecycle_inbox, workflow_tx,
    },
    WorldTransaction,
};
use crate::{
    AdmissionError, CrashInjector, CrashPoint, InternalAdmission, JournalError, LifecycleWorkState,
};
use sandbox_controller_core as core;
use sandproof_protocol::{
    WorkReceipt,
    lifecycle::{
        AcceptedLifecycleIntent, AuthenticatedCenterContext, ClosedLifecycleWindow,
        ConfirmedLifecycleResult, LifecycleOperation, LifecycleWindowClose,
        TerminalLifecycleObservation,
    },
};
use serde::{Serialize, de::DeserializeOwned};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};

pub(crate) const MAX_GROUP_BATCH: usize = 32;
/// Maximum adaptive linger window when concurrent contention is active (`K >= 2`).
/// Never incurred on idle / `N = 1` traffic (strictly `0 ms` wait when no
/// concurrent batch waiter is queued and no recent multi-participant batch occurred).
const ADAPTIVE_LINGER_WINDOW: std::time::Duration = std::time::Duration::from_millis(8);
/// Recent-burst memory window so staggered waves in a `K=64` burst coalesce
/// across phases without ever affecting idle / `N = 1` single-sandbox traffic.
const BURST_MEMORY_WINDOW: std::time::Duration = std::time::Duration::from_millis(150);

type CrashHook = Arc<dyn Fn(CrashPoint) -> Result<(), JournalError> + Send + Sync>;

/// Post-commit in-memory coordinator effects applied strictly AFTER physical
/// `SQLite` `COMMIT` succeeds (or `on_uncertain` on `CommitUncertain`).
#[derive(Clone, Debug)]
pub(crate) enum PostCommitEffect {
    RevokeSandbox(core::SandboxId),
    RevokeAll,
    InsertFreshActivation(core::SandboxId, core::Generation, core::Epoch),
    ClearSandboxRuntime(core::SandboxId),
    RemoveBranchPins(core::SandboxId),
}

pub(crate) type PostCommitCallback = Arc<dyn Fn(PostCommitEffect) + Send + Sync>;

/// Owned variant of `FlushStutterRequest` submitted to `GroupCommitJournal`.
pub(crate) struct FlushStutterOwned<E> {
    pub sandbox: core::SandboxId,
    pub preceding_receipt: Option<WorkReceipt<E>>,
    pub batch: Vec<StutterReceipt<E>>,
    pub publish_running_ms: Option<i64>,
    pub slot_release_ctx: Option<HostSlotContext>,
    pub allow_claim_next: bool,
    pub claim_transition: workflow_tx::ClaimTransitionFn,
    pub pending_credential: Option<PendingDataCredential>,
}

#[cfg(test)]
type TestWriteOpFn = Arc<
    dyn Fn(&rusqlite::Transaction<'_>) -> Result<(bool, Vec<PostCommitEffect>), JournalError>
        + Send
        + Sync,
>;

enum GroupWriteOp<E> {
    RecordLifecycleIntent {
        intent: Box<AcceptedLifecycleIntent>,
        context: AuthenticatedCenterContext,
        roster: Option<Box<crate::application::branching::BranchSnapshot>>,
    },
    AdmitLifecycleCreate {
        intent: Box<AcceptedLifecycleIntent>,
        context: AuthenticatedCenterContext,
        admission: Box<InternalAdmission>,
    },
    RefuseLifecycleCreateCapacity {
        intent: Box<AcceptedLifecycleIntent>,
        context: AuthenticatedCenterContext,
    },
    FlushStutterBatch(Box<FlushStutterOwned<E>>),
    ApplyLifecycleRenew {
        intent: Box<AcceptedLifecycleIntent>,
        context: AuthenticatedCenterContext,
        now_ms: i64,
        before_current: bool,
        before_terminal: bool,
        before_local: Option<crate::InternalLocalBinding>,
        shortening_to_expired: bool,
    },
    ConfirmHostSlotRelease {
        sandbox: core::SandboxId,
        context: HostSlotContext,
        backing: Option<crate::HostSaveBacking>,
    },
    ConfirmLifecycleTerminal {
        result: Box<TerminalLifecycleObservation>,
        context: AuthenticatedCenterContext,
    },
    CloseLifecycleWindow {
        request: Box<LifecycleWindowClose>,
        context: AuthenticatedCenterContext,
        local_sandbox: Option<core::SandboxId>,
    },
    #[cfg(test)]
    TestOp(TestWriteOpFn),
}

enum GroupWriteValue {
    WorkState(LifecycleWorkState),
    WorkflowBatch(WorkflowBatchOutcome),
    Renew((LifecycleWorkState, i64)),
    Unit,
    ConfirmedTerminal(ConfirmedLifecycleResult),
    ClosedWindow(ClosedLifecycleWindow),
}

enum GroupWriteError {
    Journal(JournalError),
    Admission(AdmissionError),
}

impl From<JournalError> for GroupWriteError {
    fn from(error: JournalError) -> Self {
        Self::Journal(error)
    }
}

impl From<AdmissionError> for GroupWriteError {
    fn from(error: AdmissionError) -> Self {
        Self::Admission(error)
    }
}

struct StagedSuccess {
    mutated: bool,
    observed_prior_mutation: bool,
    post_commit: Vec<PostCommitEffect>,
    on_uncertain: Vec<PostCommitEffect>,
}

enum WaitState<R> {
    Queued,
    ElectedLeader,
    Done(R),
}

struct ExclusiveWaitSlot {
    state: Mutex<WaitState<()>>,
    cv: Condvar,
}

impl ExclusiveWaitSlot {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            state: Mutex::new(WaitState::Queued),
            cv: Condvar::new(),
        })
    }

    fn wake_as_leader(&self) {
        if let Ok(mut guard) = self.state.lock() {
            *guard = WaitState::ElectedLeader;
            self.cv.notify_one();
        }
    }

    fn wait_for_turn(&self) -> Result<(), JournalError> {
        let mut guard = self
            .state
            .lock()
            .map_err(|_| JournalError::ControllerBusy)?;
        while matches!(*guard, WaitState::Queued) {
            guard = self
                .cv
                .wait(guard)
                .map_err(|_| JournalError::ControllerBusy)?;
        }
        Ok(())
    }
}

struct BatchSlot<E> {
    op: Mutex<GroupWriteOp<E>>,
    staged_ok: Mutex<Option<GroupWriteValue>>,
    staged_err: Mutex<Option<GroupWriteError>>,
    wait: Mutex<WaitState<Result<GroupWriteValue, GroupWriteError>>>,
    cv: Condvar,
}

impl<E> BatchSlot<E> {
    fn new(op: GroupWriteOp<E>) -> Arc<Self> {
        Arc::new(Self {
            op: Mutex::new(op),
            staged_ok: Mutex::new(None),
            staged_err: Mutex::new(None),
            wait: Mutex::new(WaitState::Queued),
            cv: Condvar::new(),
        })
    }

    fn clear_staged(&self) {
        if let Ok(mut g) = self.staged_ok.lock() {
            *g = None;
        }
        if let Ok(mut g) = self.staged_err.lock() {
            *g = None;
        }
    }

    fn commit_staged(&self) {
        let val = self.staged_ok.lock().ok().and_then(|mut g| g.take());
        let outcome = match val {
            Some(v) => Ok(v),
            None => Err(GroupWriteError::Journal(JournalError::ControllerBusy)),
        };
        if let Ok(mut g) = self.wait.lock() {
            *g = WaitState::Done(outcome);
            self.cv.notify_one();
        }
    }

    fn deliver_journal_error(&self, error: JournalError) {
        self.clear_staged();
        if let Ok(mut g) = self.wait.lock() {
            *g = WaitState::Done(Err(GroupWriteError::Journal(error)));
            self.cv.notify_one();
        }
    }

    fn deliver_if_pending(&self, error: JournalError) {
        self.clear_staged();
        if let Ok(mut g) = self.wait.lock()
            && !matches!(*g, WaitState::Done(_))
        {
            *g = WaitState::Done(Err(GroupWriteError::Journal(error)));
            self.cv.notify_one();
        }
    }

    fn deliver_staged_business_error(&self) {
        let err = self
            .staged_err
            .lock()
            .ok()
            .and_then(|mut g| g.take())
            .unwrap_or(GroupWriteError::Journal(JournalError::ControllerBusy));
        if let Ok(mut g) = self.wait.lock() {
            *g = WaitState::Done(Err(err));
            self.cv.notify_one();
        }
    }

    fn wake_as_leader(&self) {
        if let Ok(mut g) = self.wait.lock() {
            *g = WaitState::ElectedLeader;
            self.cv.notify_one();
        }
    }

    fn wait_or_lead(
        &self,
    ) -> Result<Option<Result<GroupWriteValue, GroupWriteError>>, JournalError> {
        let mut guard = self.wait.lock().map_err(|_| JournalError::ControllerBusy)?;
        loop {
            match std::mem::replace(&mut *guard, WaitState::Queued) {
                WaitState::Queued => {
                    guard = self
                        .cv
                        .wait(guard)
                        .map_err(|_| JournalError::ControllerBusy)?;
                }
                WaitState::ElectedLeader => return Ok(None),
                WaitState::Done(res) => return Ok(Some(res)),
            }
        }
    }

    fn take_done(&self) -> Result<GroupWriteValue, GroupWriteError> {
        let mut guard = self
            .wait
            .lock()
            .map_err(|_| GroupWriteError::Journal(JournalError::ControllerBusy))?;
        match std::mem::replace(&mut *guard, WaitState::Queued) {
            WaitState::Done(res) => res,
            _ => Err(GroupWriteError::Journal(JournalError::ControllerBusy)),
        }
    }
}

enum QueueEntry<E> {
    Batch(Arc<BatchSlot<E>>),
    Exclusive(Arc<ExclusiveWaitSlot>),
}

struct GroupQueue<E> {
    writer_active: bool,
    journal: Option<ControllerJournal>,
    pending: VecDeque<QueueEntry<E>>,
    next_commit_gen: u64,
    crash_hook: Option<CrashHook>,
    last_batch_len: usize,
    last_batch_finished: Option<std::time::Instant>,
    #[cfg(test)]
    test_min_batch: Option<usize>,
    #[cfg(test)]
    test_max_batch_override: Option<usize>,
}

struct BatchUnwindGuard<'a, E> {
    slots: Vec<Arc<BatchSlot<E>>>,
    readers: &'a WalReadService,
    armed: bool,
}

impl<E> Drop for BatchUnwindGuard<'_, E> {
    fn drop(&mut self) {
        if self.armed {
            if std::thread::panicking() {
                self.readers.mark_poisoned();
            }
            for slot in &self.slots {
                slot.deliver_if_pending(JournalError::ControllerBusy);
            }
        }
    }
}

struct LeaderGuard<'a, E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send> {
    group: &'a GroupCommitJournal<E>,
    journal: Option<ControllerJournal>,
    armed: bool,
}

impl<E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send> Drop
    for LeaderGuard<'_, E>
{
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        if let Ok(mut queue) = self.group.queue.lock() {
            if let Some(journal) = self.journal.take() {
                queue.journal = Some(journal);
            }
            if let Some(next) = queue.pending.pop_front() {
                match next {
                    QueueEntry::Batch(slot) => slot.wake_as_leader(),
                    QueueEntry::Exclusive(slot) => slot.wake_as_leader(),
                }
            } else {
                queue.writer_active = false;
            }
        }
    }
}

fn clone_sqlite_error(err: &rusqlite::Error) -> rusqlite::Error {
    match err {
        rusqlite::Error::SqliteFailure(code, msg) => {
            rusqlite::Error::SqliteFailure(*code, msg.clone())
        }
        _ => rusqlite::Error::InvalidQuery,
    }
}

fn clone_journal_error(err: &JournalError) -> JournalError {
    match err {
        JournalError::CommitUncertain(e) => JournalError::CommitUncertain(clone_sqlite_error(e)),
        JournalError::InjectedCrash(pt) => JournalError::InjectedCrash(*pt),
        JournalError::CorruptStore => JournalError::CorruptStore,
        JournalError::UnsupportedStore => JournalError::UnsupportedStore,
        JournalError::UnsupportedInput => JournalError::UnsupportedInput,
        JournalError::Conflict => JournalError::Conflict,
        JournalError::RevisionConflict => JournalError::RevisionConflict,
        JournalError::UnresolvedAction => JournalError::UnresolvedAction,
        JournalError::OperationFailed => JournalError::OperationFailed,
        JournalError::MaintenanceCapacity => JournalError::MaintenanceCapacity,
        JournalError::IdentifierExhausted => JournalError::IdentifierExhausted,
        JournalError::InvalidHostEvidence => JournalError::InvalidHostEvidence,
        JournalError::ObsoleteReceipt => JournalError::ObsoleteReceipt,
        JournalError::CredentialIndexPoisoned => JournalError::CredentialIndexPoisoned,
        JournalError::CaptureMaterialQuotaExceeded => JournalError::CaptureMaterialQuotaExceeded,
        JournalError::Sqlite(e) => JournalError::Sqlite(clone_sqlite_error(e)),
        _ => JournalError::ControllerBusy,
    }
}

struct HookCrashInjector(Option<CrashHook>);

impl CrashInjector for HookCrashInjector {
    fn hit(&mut self, point: CrashPoint) -> Result<(), JournalError> {
        match &self.0 {
            Some(hook) => hook(point),
            None => Ok(()),
        }
    }
}

fn current_inputs_since(
    tx: &WorldTransaction<'_>,
    input_start: u64,
) -> Result<(u64, u64), JournalError> {
    let cut = i64::try_from(input_start).map_err(|_| JournalError::MaintenanceCapacity)?;
    tx.query_row(
        "SELECT count(*), coalesce(sum(length(input_json)), 0) FROM controller_inputs WHERE sequence > ?1",
        [cut],
        |row| {
            let count: i64 = row.get(0)?;
            let bytes: i64 = row.get(1)?;
            Ok((
                u64::try_from(count)
                    .map_err(|_| rusqlite::Error::IntegralValueOutOfRange(0, count))?,
                u64::try_from(bytes)
                    .map_err(|_| rusqlite::Error::IntegralValueOutOfRange(1, bytes))?,
            ))
        },
    )
    .map_err(Into::into)
}

fn current_checkpoint_tail_usage(tx: &WorldTransaction<'_>) -> Result<(u64, u64), JournalError> {
    let cut: i64 = tx.query_row(
        "SELECT input_cut FROM controller_checkpoint WHERE id = 1",
        [],
        |row| row.get(0),
    )?;
    tx.query_row(
        "SELECT count(*), coalesce(sum(length(input_json)), 0) FROM controller_inputs WHERE sequence > ?1",
        [cut],
        |row| {
            let count: i64 = row.get(0)?;
            let bytes: i64 = row.get(1)?;
            Ok((
                u64::try_from(count)
                    .map_err(|_| rusqlite::Error::IntegralValueOutOfRange(0, count))?,
                u64::try_from(bytes)
                    .map_err(|_| rusqlite::Error::IntegralValueOutOfRange(1, bytes))?,
            ))
        },
    )
    .map_err(Into::into)
}

#[allow(clippy::too_many_lines)]
fn run_op_in_tx<E>(
    op: &GroupWriteOp<E>,
    namespace: &str,
    active_host_epoch: Option<&crate::capture::HostEpochObservation>,
    tx: &mut WorldTransaction<'_>,
) -> Result<(GroupWriteValue, StagedSuccess), GroupWriteError>
where
    E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send,
{
    match op {
        GroupWriteOp::RecordLifecycleIntent {
            intent,
            context,
            roster,
        } => {
            let (state, mutated) = lifecycle_inbox::record_lifecycle_with_roster_in_tx(
                tx,
                namespace,
                intent,
                context,
                roster.as_deref(),
            )?;
            let ends_access = matches!(
                intent.request.operation,
                LifecycleOperation::Destroy {} | LifecycleOperation::Unload { .. }
            );
            let mut post_commit = Vec::new();
            let mut on_uncertain = Vec::new();
            if ends_access {
                if state.current
                    && let Some(local) = state.local
                {
                    post_commit.push(PostCommitEffect::RevokeSandbox(local.sandbox));
                }
                on_uncertain.push(PostCommitEffect::RevokeAll);
            }
            Ok((
                GroupWriteValue::WorkState(state),
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit,
                    on_uncertain,
                },
            ))
        }
        GroupWriteOp::AdmitLifecycleCreate {
            intent,
            context,
            admission,
        } => {
            let (state, mutated) = lifecycle_inbox::admit_lifecycle_create_in_tx(
                tx,
                namespace,
                active_host_epoch,
                intent,
                context,
                (**admission).clone(),
            )?;
            Ok((
                GroupWriteValue::WorkState(state),
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit: Vec::new(),
                    on_uncertain: Vec::new(),
                },
            ))
        }
        GroupWriteOp::RefuseLifecycleCreateCapacity { intent, context } => {
            let (state, mutated) =
                lifecycle_inbox::refuse_lifecycle_create_capacity_in_tx(tx, intent, context)?;
            Ok((
                GroupWriteValue::WorkState(state),
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit: Vec::new(),
                    on_uncertain: Vec::new(),
                },
            ))
        }
        GroupWriteOp::FlushStutterBatch(owned) => {
            let req = FlushStutterRequest {
                sandbox: owned.sandbox,
                preceding_receipt: owned.preceding_receipt.as_ref(),
                batch: &owned.batch,
                publish_running_ms: owned.publish_running_ms,
                slot_release_ctx: owned.slot_release_ctx,
                allow_claim_next: owned.allow_claim_next,
                claim_transition: owned.claim_transition,
                pending_credential: owned.pending_credential.as_ref(),
            };
            let (outcome, should_commit) = workflow_tx::flush_stutter_batch_and_advance_in_tx(
                tx,
                namespace,
                active_host_epoch,
                &req,
            )?;
            let mut post_commit = Vec::new();
            if should_commit && owned.publish_running_ms.is_some() {
                let world = tx.world();
                if let Some(row) = world.sandbox_record(owned.sandbox)
                    && row.phase == core::Phase::Running
                    && !row.terminal
                {
                    post_commit.push(PostCommitEffect::InsertFreshActivation(
                        owned.sandbox,
                        row.generation,
                        row.epoch,
                    ));
                }
            }
            Ok((
                GroupWriteValue::WorkflowBatch(outcome),
                StagedSuccess {
                    mutated: should_commit,
                    observed_prior_mutation: false,
                    post_commit,
                    on_uncertain: Vec::new(),
                },
            ))
        }
        GroupWriteOp::ApplyLifecycleRenew {
            intent,
            context,
            now_ms,
            before_current,
            before_terminal,
            before_local,
            shortening_to_expired,
        } => {
            let ((state, effective_end), mutated) = lifecycle_inbox::apply_lifecycle_renew_in_tx(
                tx, namespace, intent, context, *now_ms,
            )?;
            let mut post_commit = Vec::new();
            let mut on_uncertain = Vec::new();
            if state.current
                && effective_end <= *now_ms
                && let Some(local) = state.local
            {
                post_commit.push(PostCommitEffect::RevokeSandbox(local.sandbox));
            }
            if *before_current
                && !*before_terminal
                && *shortening_to_expired
                && let Some(local) = *before_local
            {
                on_uncertain.push(PostCommitEffect::RevokeSandbox(local.sandbox));
            }
            Ok((
                GroupWriteValue::Renew((state, effective_end)),
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit,
                    on_uncertain,
                },
            ))
        }
        GroupWriteOp::ConfirmHostSlotRelease {
            sandbox,
            context,
            backing,
        } => {
            let mutated = bounded::confirm_host_slot_release_in_tx(
                tx,
                namespace,
                *context,
                backing.as_ref(),
            )?;
            Ok((
                GroupWriteValue::Unit,
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit: vec![PostCommitEffect::ClearSandboxRuntime(*sandbox)],
                    on_uncertain: Vec::new(),
                },
            ))
        }
        GroupWriteOp::ConfirmLifecycleTerminal { result, context } => {
            let (confirmed, mutated) =
                lifecycle_inbox::confirm_lifecycle_terminal_in_tx(tx, result, context)?;
            Ok((
                GroupWriteValue::ConfirmedTerminal(confirmed),
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit: Vec::new(),
                    on_uncertain: Vec::new(),
                },
            ))
        }
        GroupWriteOp::CloseLifecycleWindow {
            request,
            context,
            local_sandbox,
        } => {
            let (closed, mutated) =
                lifecycle_inbox::close_lifecycle_window_in_tx(tx, namespace, request, context)?;
            let mut post_commit = Vec::new();
            if let Some(sb) = *local_sandbox {
                post_commit.push(PostCommitEffect::RemoveBranchPins(sb));
            }
            Ok((
                GroupWriteValue::ClosedWindow(closed),
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit,
                    on_uncertain: Vec::new(),
                },
            ))
        }
        #[cfg(test)]
        GroupWriteOp::TestOp(f) => {
            let (mutated, post_commit) = f(tx)?;
            Ok((
                GroupWriteValue::Unit,
                StagedSuccess {
                    mutated,
                    observed_prior_mutation: false,
                    post_commit,
                    on_uncertain: Vec::new(),
                },
            ))
        }
    }
}

/// Flat-Combining Leader-Follower writer owning `ControllerJournal`.
pub(crate) struct GroupCommitJournal<
    E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send,
> {
    queue: Mutex<GroupQueue<E>>,
    queue_cv: Condvar,
    readers: Arc<WalReadService>,
    on_post_commit: PostCommitCallback,
    physical_commits: AtomicU64,
    wal_bytes_since_checkpoint: AtomicU64,
    #[cfg(test)]
    exclusive_acquires: AtomicU64,
    #[cfg(test)]
    adaptive_linger_waits: AtomicU64,
}

impl<E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send> GroupCommitJournal<E> {
    pub(crate) fn new(
        journal: ControllerJournal,
        readers: Arc<WalReadService>,
        on_post_commit: PostCommitCallback,
    ) -> Self {
        let initial_wal_bytes = journal
            .committed_world
            .wal_checkpoint_state()
            .get()
            .bytes_since_checkpoint;
        Self {
            queue: Mutex::new(GroupQueue {
                writer_active: false,
                journal: Some(journal),
                pending: VecDeque::new(),
                next_commit_gen: 1,
                crash_hook: None,
                last_batch_len: 0,
                last_batch_finished: None,
                #[cfg(test)]
                test_min_batch: None,
                #[cfg(test)]
                test_max_batch_override: None,
            }),
            queue_cv: Condvar::new(),
            readers,
            on_post_commit,
            physical_commits: AtomicU64::new(0),
            wal_bytes_since_checkpoint: AtomicU64::new(initial_wal_bytes),
            #[cfg(test)]
            exclusive_acquires: AtomicU64::new(0),
            #[cfg(test)]
            adaptive_linger_waits: AtomicU64::new(0),
        }
    }

    pub(crate) fn wal_bytes_since_checkpoint(&self) -> u64 {
        self.wal_bytes_since_checkpoint.load(Ordering::Relaxed)
    }

    #[cfg(test)]
    pub(crate) fn exclusive_acquire_count(&self) -> u64 {
        self.exclusive_acquires.load(Ordering::Relaxed)
    }

    #[cfg(test)]
    pub(crate) fn adaptive_linger_wait_count(&self) -> u64 {
        self.adaptive_linger_waits.load(Ordering::Relaxed)
    }

    pub(crate) fn set_crash_hook(&self, hook: Option<CrashHook>) {
        if let Ok(mut queue) = self.queue.lock() {
            queue.crash_hook = hook;
        }
    }

    #[cfg(test)]
    pub(crate) fn set_test_batch_bounds(&self, min_batch: Option<usize>, max_batch: Option<usize>) {
        if let Ok(mut queue) = self.queue.lock() {
            queue.test_min_batch = min_batch;
            queue.test_max_batch_override = max_batch;
            self.queue_cv.notify_all();
        }
    }

    /// Total physical `SQLite` `fdatasync` commits performed through this writer.
    #[must_use]
    pub(crate) fn physical_commit_count(&self) -> u64 {
        self.physical_commits.load(Ordering::Relaxed)
    }

    fn effective_max_batch(queue: &GroupQueue<E>) -> usize {
        #[cfg(test)]
        if let Some(override_max) = queue.test_max_batch_override {
            return override_max.clamp(1, MAX_GROUP_BATCH);
        }
        if queue.crash_hook.is_some() {
            // Preserve deterministic single-step crash tests by default.
            1
        } else {
            MAX_GROUP_BATCH
        }
    }

    // -------------------------------------------------------------------------
    // Typed hot-path batchable write entry points
    // -------------------------------------------------------------------------

    pub(crate) fn record_lifecycle_with_roster(
        &self,
        intent: AcceptedLifecycleIntent,
        context: AuthenticatedCenterContext,
        roster: Option<crate::application::branching::BranchSnapshot>,
    ) -> Result<LifecycleWorkState, JournalError> {
        match self.submit_op(GroupWriteOp::RecordLifecycleIntent {
            intent: Box::new(intent),
            context,
            roster: roster.map(Box::new),
        }) {
            Ok(GroupWriteValue::WorkState(state)) => Ok(state),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    pub(crate) fn admit_lifecycle_create(
        &self,
        intent: AcceptedLifecycleIntent,
        context: AuthenticatedCenterContext,
        admission: InternalAdmission,
    ) -> Result<LifecycleWorkState, AdmissionError> {
        match self.submit_op(GroupWriteOp::AdmitLifecycleCreate {
            intent: Box::new(intent),
            context,
            admission: Box::new(admission),
        }) {
            Ok(GroupWriteValue::WorkState(state)) => Ok(state),
            Err(GroupWriteError::Admission(err)) => Err(err),
            Err(GroupWriteError::Journal(err)) => Err(AdmissionError::from(err)),
            _ => Err(JournalError::ControllerBusy.into()),
        }
    }

    pub(crate) fn refuse_lifecycle_create_capacity(
        &self,
        intent: AcceptedLifecycleIntent,
        context: AuthenticatedCenterContext,
    ) -> Result<LifecycleWorkState, JournalError> {
        match self.submit_op(GroupWriteOp::RefuseLifecycleCreateCapacity {
            intent: Box::new(intent),
            context,
        }) {
            Ok(GroupWriteValue::WorkState(state)) => Ok(state),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    pub(crate) fn flush_stutter_batch_and_advance(
        &self,
        request: FlushStutterOwned<E>,
    ) -> Result<WorkflowBatchOutcome, JournalError> {
        match self.submit_op(GroupWriteOp::FlushStutterBatch(Box::new(request))) {
            Ok(GroupWriteValue::WorkflowBatch(outcome)) => Ok(outcome),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn apply_lifecycle_renew(
        &self,
        intent: AcceptedLifecycleIntent,
        context: AuthenticatedCenterContext,
        now_ms: i64,
        before_current: bool,
        before_terminal: bool,
        before_local: Option<crate::InternalLocalBinding>,
        shortening_to_expired: bool,
    ) -> Result<(LifecycleWorkState, i64), AdmissionError> {
        match self.submit_op(GroupWriteOp::ApplyLifecycleRenew {
            intent: Box::new(intent),
            context,
            now_ms,
            before_current,
            before_terminal,
            before_local,
            shortening_to_expired,
        }) {
            Ok(GroupWriteValue::Renew(pair)) => Ok(pair),
            Err(GroupWriteError::Admission(err)) => Err(err),
            Err(GroupWriteError::Journal(err)) => Err(AdmissionError::from(err)),
            _ => Err(JournalError::ControllerBusy.into()),
        }
    }

    pub(crate) fn confirm_host_slot_release(
        &self,
        sandbox: core::SandboxId,
        context: HostSlotContext,
        backing: Option<crate::HostSaveBacking>,
    ) -> Result<(), JournalError> {
        match self.submit_op(GroupWriteOp::ConfirmHostSlotRelease {
            sandbox,
            context,
            backing,
        }) {
            Ok(GroupWriteValue::Unit) => Ok(()),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    pub(crate) fn confirm_lifecycle_terminal(
        &self,
        result: TerminalLifecycleObservation,
        context: AuthenticatedCenterContext,
    ) -> Result<ConfirmedLifecycleResult, JournalError> {
        match self.submit_op(GroupWriteOp::ConfirmLifecycleTerminal {
            result: Box::new(result),
            context,
        }) {
            Ok(GroupWriteValue::ConfirmedTerminal(confirmed)) => Ok(confirmed),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    pub(crate) fn close_lifecycle_window(
        &self,
        request: LifecycleWindowClose,
        context: AuthenticatedCenterContext,
        local_sandbox: Option<core::SandboxId>,
    ) -> Result<ClosedLifecycleWindow, JournalError> {
        match self.submit_op(GroupWriteOp::CloseLifecycleWindow {
            request: Box::new(request),
            context,
            local_sandbox,
        }) {
            Ok(GroupWriteValue::ClosedWindow(closed)) => Ok(closed),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    #[cfg(test)]
    pub(crate) fn submit_test_op(
        &self,
        f: impl Fn(&rusqlite::Transaction<'_>) -> Result<(bool, Vec<PostCommitEffect>), JournalError>
        + Send
        + Sync
        + 'static,
    ) -> Result<(), JournalError> {
        match self.submit_op(GroupWriteOp::TestOp(Arc::new(f))) {
            Ok(GroupWriteValue::Unit) => Ok(()),
            Err(GroupWriteError::Journal(err)) => Err(err),
            _ => Err(JournalError::ControllerBusy),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn submit_op(&self, op: GroupWriteOp<E>) -> Result<GroupWriteValue, GroupWriteError> {
        let slot = BatchSlot::new(op);
        let become_leader = {
            let mut queue = self
                .queue
                .lock()
                .map_err(|_| GroupWriteError::Journal(JournalError::ControllerBusy))?;
            if queue.writer_active {
                queue
                    .pending
                    .push_back(QueueEntry::Batch(Arc::clone(&slot)));
                self.queue_cv.notify_all();
                false
            } else {
                queue.writer_active = true;
                true
            }
        };

        if !become_leader && let Some(result) = slot.wait_or_lead()? {
            return result;
        }

        let mut guard = LeaderGuard {
            group: self,
            journal: None,
            armed: true,
        };
        {
            let mut queue = self
                .queue
                .lock()
                .map_err(|_| GroupWriteError::Journal(JournalError::ControllerBusy))?;
            let journal = queue
                .journal
                .take()
                .ok_or(GroupWriteError::Journal(JournalError::ControllerBusy))?;
            guard.journal = Some(journal);
        }

        let mut batch: Vec<Arc<BatchSlot<E>>> = Vec::new();
        batch.push(Arc::clone(&slot));
        let crash_hook = {
            let mut queue = self
                .queue
                .lock()
                .map_err(|_| GroupWriteError::Journal(JournalError::ControllerBusy))?;
            let max_batch = Self::effective_max_batch(&queue);
            #[cfg(test)]
            let used_test_min_batch = if let Some(min_batch) = queue.test_min_batch {
                let target = min_batch.min(max_batch).saturating_sub(1);
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
                while queue.pending.len() < target {
                    let now = std::time::Instant::now();
                    if now >= deadline {
                        break;
                    }
                    let wait = deadline.saturating_duration_since(now);
                    let Ok((g, timeout)) = self.queue_cv.wait_timeout(queue, wait) else {
                        for p in &batch {
                            p.deliver_if_pending(JournalError::ControllerBusy);
                        }
                        return Err(GroupWriteError::Journal(JournalError::ControllerBusy));
                    };
                    queue = g;
                    if timeout.timed_out() {
                        break;
                    }
                }
                true
            } else {
                false
            };
            #[cfg(not(test))]
            let used_test_min_batch = false;
            let drain_leading_batches =
                |queue: &mut GroupQueue<E>, batch: &mut Vec<Arc<BatchSlot<E>>>, limit: usize| {
                    while batch.len() < limit {
                        match queue.pending.front() {
                            Some(QueueEntry::Batch(_)) => {
                                if let Some(QueueEntry::Batch(p)) = queue.pending.pop_front() {
                                    batch.push(p);
                                }
                            }
                            _ => break,
                        }
                    }
                };
            drain_leading_batches(&mut queue, &mut batch, max_batch);
            // Strictly concurrency-gated adaptive linger: ONLY wait up to
            // `ADAPTIVE_LINGER_WINDOW` when contention is proven (`batch.len() >= 2`
            // already queued OR a recent multi-participant batch finished within
            // `BURST_MEMORY_WINDOW`), never waiting on idle / `N = 1` traffic
            // (`0 ms` added latency) and never delaying a queued `Exclusive` barrier.
            let in_recent_burst = queue.last_batch_len >= 2
                && queue
                    .last_batch_finished
                    .is_some_and(|ts| ts.elapsed() < BURST_MEMORY_WINDOW);
            if !used_test_min_batch
                && batch.len() < max_batch
                && (batch.len() >= 2 || in_recent_burst)
                && !matches!(queue.pending.front(), Some(QueueEntry::Exclusive(_)))
            {
                #[cfg(test)]
                self.adaptive_linger_waits.fetch_add(1, Ordering::Relaxed);
                let deadline = std::time::Instant::now() + ADAPTIVE_LINGER_WINDOW;
                while batch.len() < max_batch
                    && !matches!(queue.pending.front(), Some(QueueEntry::Exclusive(_)))
                {
                    let now = std::time::Instant::now();
                    if now >= deadline {
                        break;
                    }
                    let wait = deadline.saturating_duration_since(now);
                    let Ok((g, timeout)) = self.queue_cv.wait_timeout(queue, wait) else {
                        for p in &batch {
                            p.deliver_if_pending(JournalError::ControllerBusy);
                        }
                        return Err(GroupWriteError::Journal(JournalError::ControllerBusy));
                    };
                    queue = g;
                    drain_leading_batches(&mut queue, &mut batch, max_batch);
                    if timeout.timed_out() {
                        break;
                    }
                }
            }
            queue.crash_hook.clone()
        };

        let batch_submitted_len = batch.len();

        // Declared AFTER `guard` so on leader unwind (or error before disarm)
        // every undelivered follower wakes fail-closed and `readers` is marked
        // poisoned on panic BEFORE `guard` restores `journal` and wakes the
        // next queued waiter.
        let mut unwind_guard = BatchUnwindGuard {
            slots: batch.clone(),
            readers: self.readers.as_ref(),
            armed: true,
        };

        let journal_mut = guard.journal.as_mut().expect("leader holds journal");
        let deferred = self.execute_batch(journal_mut, batch, crash_hook.as_ref());
        let executed_len = batch_submitted_len.saturating_sub(deferred.len());

        if let Ok(mut queue) = self.queue.lock() {
            queue.last_batch_len = executed_len;
            queue.last_batch_finished = Some(std::time::Instant::now());
            if !deferred.is_empty() {
                for p in deferred.into_iter().rev() {
                    queue.pending.push_front(QueueEntry::Batch(p));
                }
            }
        } else if !deferred.is_empty() {
            for p in deferred {
                p.deliver_if_pending(JournalError::ControllerBusy);
            }
        }
        unwind_guard.armed = false;
        drop(unwind_guard);
        drop(guard);
        slot.take_done()
    }

    /// Acquire exclusive ownership of `ControllerJournal` while preserving FIFO
    /// fairness with batchable writes. On drop, if the journal performed any
    /// `SQLite` write (or updated `active_host_epoch`), the guard atomically
    /// publishes a fresh `Arc<CommittedProjection>` to `WalReadService`.
    pub(crate) fn acquire_exclusive(&self) -> Result<ExclusiveJournalGuard<'_, E>, JournalError> {
        let mut wait_slot = None;
        let become_leader = {
            let mut queue = self
                .queue
                .lock()
                .map_err(|_| JournalError::ControllerBusy)?;
            if queue.writer_active {
                let slot = ExclusiveWaitSlot::new();
                queue
                    .pending
                    .push_back(QueueEntry::Exclusive(Arc::clone(&slot)));
                self.queue_cv.notify_all();
                wait_slot = Some(slot);
                false
            } else {
                queue.writer_active = true;
                true
            }
        };

        if !become_leader && let Some(slot) = wait_slot {
            slot.wait_for_turn()?;
        }

        // Guard leadership immediately so any error or unwind before
        // `ExclusiveJournalGuard` is returned restores `journal` and hands off
        // `writer_active` to the next queued waiter.
        let mut leader_guard = LeaderGuard {
            group: self,
            journal: None,
            armed: true,
        };
        let next_gen = {
            let mut queue = self
                .queue
                .lock()
                .map_err(|_| JournalError::ControllerBusy)?;
            let commit_gen = queue.next_commit_gen;
            queue.next_commit_gen = queue.next_commit_gen.saturating_add(1);
            let journal = queue.journal.take().ok_or(JournalError::ControllerBusy)?;
            leader_guard.journal = Some(journal);
            commit_gen
        };
        let (before_changes, before_epoch, before_wal_hdr_restarts) = {
            let journal = leader_guard.journal.as_ref().expect("leader holds journal");
            (
                journal.journal.connection.total_changes(),
                journal.active_host_epoch.clone(),
                journal
                    .committed_world
                    .wal_checkpoint_state()
                    .get()
                    .wal_hdr_restarts,
            )
        };
        self.readers.begin_commit(next_gen);
        #[cfg(test)]
        self.exclusive_acquires.fetch_add(1, Ordering::Relaxed);
        let journal = leader_guard.journal.take();
        leader_guard.armed = false;
        Ok(ExclusiveJournalGuard {
            group: self,
            journal,
            next_gen,
            before_changes,
            before_epoch,
            before_wal_hdr_restarts,
        })
    }

    /// Non-blocking exclusive acquisition used by idle background WAL
    /// checkpointing so it never inserts a `QueueEntry::Exclusive` barrier
    /// into an active `GroupCommitJournal` burst.
    pub(crate) fn try_acquire_exclusive(
        &self,
    ) -> Result<Option<ExclusiveJournalGuard<'_, E>>, JournalError> {
        let (next_gen, journal) = {
            let mut queue = self
                .queue
                .lock()
                .map_err(|_| JournalError::ControllerBusy)?;
            if queue.writer_active || !queue.pending.is_empty() {
                return Ok(None);
            }
            let Some(journal) = queue.journal.take() else {
                return Ok(None);
            };
            queue.writer_active = true;
            let commit_gen = queue.next_commit_gen;
            queue.next_commit_gen = queue.next_commit_gen.saturating_add(1);
            (commit_gen, journal)
        };
        let (before_changes, before_epoch, before_wal_hdr_restarts) = (
            journal.journal.connection.total_changes(),
            journal.active_host_epoch.clone(),
            journal
                .committed_world
                .wal_checkpoint_state()
                .get()
                .wal_hdr_restarts,
        );
        self.readers.begin_commit(next_gen);
        #[cfg(test)]
        self.exclusive_acquires.fetch_add(1, Ordering::Relaxed);
        Ok(Some(ExclusiveJournalGuard {
            group: self,
            journal: Some(journal),
            next_gen,
            before_changes,
            before_epoch,
            before_wal_hdr_restarts,
        }))
    }

    fn alloc_commit_gen(&self) -> u64 {
        if let Ok(mut queue) = self.queue.lock() {
            let commit_gen = queue.next_commit_gen;
            queue.next_commit_gen = queue.next_commit_gen.saturating_add(1);
            commit_gen
        } else {
            0
        }
    }

    #[allow(clippy::too_many_lines)]
    fn execute_batch(
        &self,
        journal: &mut ControllerJournal,
        participants: Vec<Arc<BatchSlot<E>>>,
        crash_hook: Option<&CrashHook>,
    ) -> Vec<Arc<BatchSlot<E>>> {
        enum BatchPhaseResult<E> {
            BeginErr(JournalError, Vec<Arc<BatchSlot<E>>>),
            AbortFatal {
                err: JournalError,
                current: Arc<BatchSlot<E>>,
                succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)>,
                failed_business: Vec<(Arc<BatchSlot<E>>, bool)>,
                failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)>,
                remaining: Vec<Arc<BatchSlot<E>>>,
            },
            SingleBusinessErr(Arc<BatchSlot<E>>),
            NoMutations {
                succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)>,
                failed_business: Vec<(Arc<BatchSlot<E>>, bool)>,
                failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)>,
                deferred: Vec<Arc<BatchSlot<E>>>,
            },
            BeforeCommitCrash {
                err: JournalError,
                succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)>,
                failed_business: Vec<(Arc<BatchSlot<E>>, bool)>,
                failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)>,
                deferred: Vec<Arc<BatchSlot<E>>>,
            },
            Committed {
                succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)>,
                failed_business: Vec<(Arc<BatchSlot<E>>, bool)>,
                failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)>,
                deferred: Vec<Arc<BatchSlot<E>>>,
            },
            CommitUncertain {
                err: rusqlite::Error,
                succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)>,
                failed_business: Vec<(Arc<BatchSlot<E>>, bool)>,
                failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)>,
                deferred: Vec<Arc<BatchSlot<E>>>,
            },
            ValidationErr {
                err: JournalError,
                mutating_count: usize,
                succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)>,
                failed_business: Vec<(Arc<BatchSlot<E>>, bool)>,
                failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)>,
                deferred: Vec<Arc<BatchSlot<E>>>,
            },
        }

        // Run checkpoint housekeeping (`write_checkpoint` / `drain_covered`)
        // strictly coordinated with `WalReadService` BEFORE `WorldTransaction::begin`
        // so any housekeeping `COMMIT` never bumps `PRAGMA data_version` on
        // concurrent readers while `in_flight_commit_gen == published_commit_gen`.
        let prep_result = (|| -> Result<(), JournalError> {
            let world = journal
                .committed_world
                .world_arc(&journal.journal.connection)?;
            let mut prep_gen: Option<u64> = None;
            let before_prep_changes = journal.journal.connection.total_changes();
            let before_prep_restarts = journal
                .committed_world
                .wal_checkpoint_state()
                .get()
                .wal_hdr_restarts;
            let res = super::super::checkpoint::prepare_write_with_hook(
                &mut journal.journal.connection,
                &world,
                &journal.committed_world,
                &mut || {
                    if prep_gen.is_none() {
                        let g = self.alloc_commit_gen();
                        self.readers.begin_commit(g);
                        prep_gen = Some(g);
                    }
                },
            );
            if let Some(g) = prep_gen {
                let after_changes = journal.journal.connection.total_changes();
                let after_restarts = journal
                    .committed_world
                    .wal_checkpoint_state()
                    .get()
                    .wal_hdr_restarts;
                if matches!(res, Err(JournalError::CorruptStore)) {
                    self.readers.mark_poisoned();
                } else if after_changes > before_prep_changes
                    || after_restarts != before_prep_restarts
                    || matches!(res, Err(JournalError::CommitUncertain(_)))
                {
                    if matches!(res, Err(JournalError::CommitUncertain(_))) {
                        journal.committed_world.invalidate();
                    }
                    match journal.build_projection(g) {
                        Ok(proj) => self.readers.publish_projection(proj),
                        Err(_) => self.readers.mark_poisoned(),
                    }
                } else {
                    self.readers.abort_commit_clean();
                }
            } else if matches!(res, Err(JournalError::CorruptStore)) {
                self.readers.mark_poisoned();
            }
            self.wal_bytes_since_checkpoint.store(
                journal
                    .committed_world
                    .wal_checkpoint_state()
                    .get()
                    .bytes_since_checkpoint,
                Ordering::Relaxed,
            );
            res
        })();
        if let Err(err) = prep_result {
            if matches!(err, JournalError::CorruptStore) {
                self.readers.mark_poisoned();
            }
            for p in participants {
                p.deliver_journal_error(clone_journal_error(&err));
            }
            return Vec::new();
        }

        let mut crashes = HookCrashInjector(crash_hook.cloned());
        let batch_len = participants.len();
        let before_total_changes = journal.journal.connection.total_changes();
        let before_wal_hdr_restarts = journal
            .committed_world
            .wal_checkpoint_state()
            .get()
            .wal_hdr_restarts;
        let next_gen = self.alloc_commit_gen();

        let finalize_no_commit = |journal: &ControllerJournal, readers: &WalReadService| {
            let wal_hdr_changed = journal
                .committed_world
                .wal_checkpoint_state()
                .get()
                .wal_hdr_restarts
                != before_wal_hdr_restarts;
            if journal.journal.connection.total_changes() > before_total_changes || wal_hdr_changed
            {
                match journal.build_projection(next_gen) {
                    Ok(proj) => readers.publish_projection(proj),
                    Err(_) => readers.mark_poisoned(),
                }
            } else {
                readers.abort_commit_clean();
            }
        };

        let phase: BatchPhaseResult<E> = 'tx_block: {
            let mut tx = match WorldTransaction::begin(
                &mut journal.journal.connection,
                &journal.committed_world,
            ) {
                Ok(tx) => tx,
                Err(err) => break 'tx_block BatchPhaseResult::BeginErr(err, participants),
            };

            let (
                has_capacity_policy,
                part_max_inputs,
                part_max_bytes,
                avail_tail_inputs,
                avail_tail_bytes,
            ) = match tx.cached_static_config().cloned() {
                Some(cfg) => {
                    let cap = cfg.maintenance.capacity.as_ref();
                    let p_in = cap.map_or(u64::MAX, |c| c.max_transaction_inputs);
                    let p_bytes = cap.map_or(u64::MAX, |c| c.max_transaction_bytes);
                    let (tail_c, tail_b) =
                        match journal.committed_world.tail_summary(tx.start_changes) {
                            Some(t) => (t.count, t.bytes),
                            None => match current_checkpoint_tail_usage(&tx) {
                                Ok(v) => v,
                                Err(err) => {
                                    drop(tx);
                                    break 'tx_block BatchPhaseResult::BeginErr(err, participants);
                                }
                            },
                        };
                    let avail_in = cfg.maintenance.max_tail_inputs.saturating_sub(tail_c);
                    let avail_b = cfg.maintenance.max_tail_bytes.saturating_sub(tail_b);
                    (cap.is_some(), p_in, p_bytes, avail_in, avail_b)
                }
                None => (false, u64::MAX, u64::MAX, u64::MAX, u64::MAX),
            };

            if batch_len > 1 {
                tx.set_batch_tail_headroom(avail_tail_inputs, avail_tail_bytes);
            }

            let namespace = journal.namespace.as_str();
            let active_host_epoch = journal.active_host_epoch.as_ref();
            let batch_input_start = tx.input_start;

            let mut succeeded: Vec<(Arc<BatchSlot<E>>, StagedSuccess)> = Vec::new();
            let mut failed_business: Vec<(Arc<BatchSlot<E>>, bool)> = Vec::new();
            let mut failed_journal: Vec<(Arc<BatchSlot<E>>, JournalError)> = Vec::new();
            let mut deferred: Vec<Arc<BatchSlot<E>>> = Vec::new();

            let run_slot = |slot: &BatchSlot<E>, tx: &mut WorldTransaction<'_>| {
                slot.clear_staged();
                let Ok(op_guard) = slot.op.lock() else {
                    if let Ok(mut g) = slot.staged_err.lock() {
                        *g = Some(GroupWriteError::Journal(JournalError::ControllerBusy));
                    }
                    return None;
                };
                match run_op_in_tx(&op_guard, namespace, active_host_epoch, tx) {
                    Ok((val, staged)) => {
                        if let Ok(mut g) = slot.staged_ok.lock() {
                            *g = Some(val);
                        }
                        Some(staged)
                    }
                    Err(err) => {
                        if let Ok(mut g) = slot.staged_err.lock() {
                            *g = Some(err);
                        }
                        None
                    }
                }
            };

            let mut early: Option<BatchPhaseResult<E>> = None;
            let mut batch_had_mutation = false;
            if batch_len == 1 {
                let p = participants.into_iter().next().expect("batch len 1");
                match run_slot(&p, &mut tx) {
                    Some(staged) => succeeded.push((p, staged)),
                    None => {
                        early = Some(BatchPhaseResult::SingleBusinessErr(p));
                    }
                }
            } else {
                let mut batch_in = 0_u64;
                let mut batch_b = 0_u64;
                let mut iter = participants.into_iter();
                while let Some(p) = iter.next() {
                    // Guarantee every subsequent participant enters its
                    // savepoint with the same full per-transaction tail
                    // headroom `(part_max_inputs, part_max_bytes)` that
                    // `prepare_write_with_hook` reserves for a standalone tx,
                    // deferring overflow cleanly so `require_input_room` never
                    // raises spurious `MaintenanceCapacity` mid-batch.
                    if has_capacity_policy
                        && !succeeded.is_empty()
                        && (avail_tail_inputs.saturating_sub(batch_in) < part_max_inputs
                            || avail_tail_bytes.saturating_sub(batch_b) < part_max_bytes)
                    {
                        deferred.push(p);
                        deferred.extend(iter);
                        break;
                    }
                    let part_input_start = match allocators::input_high_water(&tx) {
                        Ok(v) => v,
                        Err(err) => {
                            early = Some(BatchPhaseResult::AbortFatal {
                                err,
                                current: p,
                                succeeded: std::mem::take(&mut succeeded),
                                failed_business: std::mem::take(&mut failed_business),
                                failed_journal: std::mem::take(&mut failed_journal),
                                remaining: iter.collect(),
                            });
                            break;
                        }
                    };
                    let sp_snap = match tx.begin_savepoint("sp_part") {
                        Ok(s) => s,
                        Err(err) => {
                            early = Some(BatchPhaseResult::AbortFatal {
                                err,
                                current: p,
                                succeeded: std::mem::take(&mut succeeded),
                                failed_business: std::mem::take(&mut failed_business),
                                failed_journal: std::mem::take(&mut failed_journal),
                                remaining: iter.collect(),
                            });
                            break;
                        }
                    };

                    if let Some(mut staged) = run_slot(&p, &mut tx) {
                        let (p_in, p_b) = match current_inputs_since(&tx, part_input_start) {
                            Ok(v) => v,
                            Err(err) => {
                                let _ = tx.rollback_savepoint("sp_part", sp_snap);
                                p.clear_staged();
                                failed_journal.push((p, err));
                                continue;
                            }
                        };
                        if p_in > part_max_inputs || p_b > part_max_bytes {
                            if let Err(err) = tx.rollback_savepoint("sp_part", sp_snap) {
                                early = Some(BatchPhaseResult::AbortFatal {
                                    err,
                                    current: p,
                                    succeeded: std::mem::take(&mut succeeded),
                                    failed_business: std::mem::take(&mut failed_business),
                                    failed_journal: std::mem::take(&mut failed_journal),
                                    remaining: iter.collect(),
                                });
                                break;
                            }
                            p.clear_staged();
                            failed_journal.push((p, JournalError::MaintenanceCapacity));
                            continue;
                        }
                        let (b_in, b_b) = match current_inputs_since(&tx, batch_input_start) {
                            Ok(v) => v,
                            Err(err) => {
                                let _ = tx.rollback_savepoint("sp_part", sp_snap);
                                p.clear_staged();
                                failed_journal.push((p, err));
                                continue;
                            }
                        };
                        if (b_in > avail_tail_inputs || b_b > avail_tail_bytes)
                            && !succeeded.is_empty()
                        {
                            if let Err(err) = tx.rollback_savepoint("sp_part", sp_snap) {
                                early = Some(BatchPhaseResult::AbortFatal {
                                    err,
                                    current: p,
                                    succeeded: std::mem::take(&mut succeeded),
                                    failed_business: std::mem::take(&mut failed_business),
                                    failed_journal: std::mem::take(&mut failed_journal),
                                    remaining: iter.collect(),
                                });
                                break;
                            }
                            p.clear_staged();
                            deferred.push(p);
                            deferred.extend(iter);
                            break;
                        }
                        if let Err(err) = tx.release_savepoint("sp_part") {
                            early = Some(BatchPhaseResult::AbortFatal {
                                err,
                                current: p,
                                succeeded: std::mem::take(&mut succeeded),
                                failed_business: std::mem::take(&mut failed_business),
                                failed_journal: std::mem::take(&mut failed_journal),
                                remaining: iter.collect(),
                            });
                            break;
                        }
                        batch_in = b_in;
                        batch_b = b_b;
                        staged.observed_prior_mutation = batch_had_mutation;
                        if staged.mutated {
                            batch_had_mutation = true;
                        }
                        succeeded.push((p, staged));
                    } else {
                        if let Err(err) = tx.rollback_savepoint("sp_part", sp_snap) {
                            early = Some(BatchPhaseResult::AbortFatal {
                                err,
                                current: p,
                                succeeded: std::mem::take(&mut succeeded),
                                failed_business: std::mem::take(&mut failed_business),
                                failed_journal: std::mem::take(&mut failed_journal),
                                remaining: iter.collect(),
                            });
                            break;
                        }
                        failed_business.push((p, batch_had_mutation));
                    }
                }
            }

            if let Some(early_res) = early {
                drop(tx);
                early_res
            } else {
                let mutating_count = succeeded.iter().filter(|(_, s)| s.mutated).count();
                if mutating_count == 0 {
                    drop(tx);
                    BatchPhaseResult::NoMutations {
                        succeeded,
                        failed_business,
                        failed_journal,
                        deferred,
                    }
                } else if let Err(err) = crashes.hit(CrashPoint::BeforeCommit) {
                    drop(tx);
                    BatchPhaseResult::BeforeCommitCrash {
                        err,
                        succeeded,
                        failed_business,
                        failed_journal,
                        deferred,
                    }
                } else {
                    match (
                        allocators::input_high_water(&tx),
                        super::super::read_service::read_inbox_sha256(&tx),
                    ) {
                        (Ok(next_hw), Ok(next_sha)) => {
                            self.readers
                                .begin_commit_with_key(next_gen, next_hw, next_sha);
                        }
                        _ => self.readers.begin_commit(next_gen),
                    }
                    match tx.commit() {
                        Ok(()) => BatchPhaseResult::Committed {
                            succeeded,
                            failed_business,
                            failed_journal,
                            deferred,
                        },
                        Err(JournalError::CommitUncertain(err)) => {
                            BatchPhaseResult::CommitUncertain {
                                err,
                                succeeded,
                                failed_business,
                                failed_journal,
                                deferred,
                            }
                        }
                        Err(err) => BatchPhaseResult::ValidationErr {
                            err,
                            mutating_count,
                            succeeded,
                            failed_business,
                            failed_journal,
                            deferred,
                        },
                    }
                }
            }
        };

        // `tx` is completely dropped here; `journal` is free to rebuild
        // projections or run individual fallback transactions cleanly.
        match phase {
            BatchPhaseResult::BeginErr(err, all) => {
                if matches!(err, JournalError::CorruptStore) {
                    self.readers.mark_poisoned();
                } else {
                    finalize_no_commit(journal, &self.readers);
                }
                for p in all {
                    p.deliver_journal_error(clone_journal_error(&err));
                }
                Vec::new()
            }
            BatchPhaseResult::SingleBusinessErr(p) => {
                finalize_no_commit(journal, &self.readers);
                p.deliver_staged_business_error();
                Vec::new()
            }
            BatchPhaseResult::AbortFatal {
                err,
                current,
                succeeded,
                failed_business,
                failed_journal,
                remaining,
            } => {
                let is_corrupt = matches!(err, JournalError::CorruptStore);
                if is_corrupt {
                    self.readers.mark_poisoned();
                } else {
                    finalize_no_commit(journal, &self.readers);
                }
                current.deliver_journal_error(clone_journal_error(&err));
                for (sp, _) in succeeded {
                    sp.deliver_journal_error(clone_journal_error(&err));
                }
                for (fp, obs) in failed_business {
                    if is_corrupt || obs {
                        fp.deliver_journal_error(clone_journal_error(&err));
                    } else {
                        fp.deliver_staged_business_error();
                    }
                }
                for (fp, fe) in failed_journal {
                    if is_corrupt {
                        fp.deliver_journal_error(JournalError::CorruptStore);
                    } else {
                        fp.deliver_journal_error(fe);
                    }
                }
                for rem in remaining {
                    rem.deliver_journal_error(clone_journal_error(&err));
                }
                Vec::new()
            }
            BatchPhaseResult::NoMutations {
                succeeded,
                failed_business,
                failed_journal,
                deferred,
            } => {
                finalize_no_commit(journal, &self.readers);
                for (p, _) in succeeded {
                    p.commit_staged();
                }
                for (fp, _) in failed_business {
                    fp.deliver_staged_business_error();
                }
                for (fp, fe) in failed_journal {
                    fp.deliver_journal_error(fe);
                }
                deferred
            }
            BatchPhaseResult::BeforeCommitCrash {
                err,
                succeeded,
                failed_business,
                failed_journal,
                deferred,
            } => {
                finalize_no_commit(journal, &self.readers);
                for (p, s) in succeeded {
                    if s.mutated || s.observed_prior_mutation {
                        p.deliver_journal_error(clone_journal_error(&err));
                    } else {
                        p.commit_staged();
                    }
                }
                for (fp, obs) in failed_business {
                    if obs {
                        fp.deliver_journal_error(clone_journal_error(&err));
                    } else {
                        fp.deliver_staged_business_error();
                    }
                }
                for (fp, fe) in failed_journal {
                    fp.deliver_journal_error(fe);
                }
                deferred
            }
            BatchPhaseResult::Committed {
                succeeded,
                failed_business,
                failed_journal,
                deferred,
            } => {
                self.physical_commits.fetch_add(1, Ordering::Relaxed);
                self.wal_bytes_since_checkpoint.store(
                    journal
                        .committed_world
                        .wal_checkpoint_state()
                        .get()
                        .bytes_since_checkpoint,
                    Ordering::Relaxed,
                );
                match journal.build_projection(next_gen) {
                    Ok(proj) => self.readers.publish_projection(proj),
                    Err(_) => self.readers.mark_poisoned(),
                }
                let after_crash = crashes.hit(CrashPoint::AfterCommit);
                for (_, staged) in &succeeded {
                    for effect in &staged.post_commit {
                        (self.on_post_commit)(effect.clone());
                    }
                }
                match after_crash {
                    Ok(()) => {
                        for (p, _) in succeeded {
                            p.commit_staged();
                        }
                        for (fp, _) in failed_business {
                            fp.deliver_staged_business_error();
                        }
                    }
                    Err(err) => {
                        for (p, s) in succeeded {
                            if s.mutated || s.observed_prior_mutation {
                                p.deliver_journal_error(clone_journal_error(&err));
                            } else {
                                p.commit_staged();
                            }
                        }
                        for (fp, obs) in failed_business {
                            if obs {
                                fp.deliver_journal_error(clone_journal_error(&err));
                            } else {
                                fp.deliver_staged_business_error();
                            }
                        }
                    }
                }
                for (fp, fe) in failed_journal {
                    fp.deliver_journal_error(fe);
                }
                deferred
            }
            BatchPhaseResult::CommitUncertain {
                err,
                succeeded,
                failed_business,
                failed_journal,
                deferred,
            } => {
                journal.committed_world.invalidate();
                match journal.build_projection(next_gen) {
                    Ok(proj) => self.readers.publish_projection(proj),
                    Err(_) => self.readers.mark_poisoned(),
                }
                for (_, staged) in &succeeded {
                    if staged.mutated {
                        for effect in &staged.on_uncertain {
                            (self.on_post_commit)(effect.clone());
                        }
                    }
                }
                for (p, s) in succeeded {
                    if s.mutated || s.observed_prior_mutation {
                        p.deliver_journal_error(JournalError::CommitUncertain(clone_sqlite_error(
                            &err,
                        )));
                    } else {
                        p.commit_staged();
                    }
                }
                for (fp, obs) in failed_business {
                    if obs {
                        fp.deliver_journal_error(JournalError::CommitUncertain(
                            clone_sqlite_error(&err),
                        ));
                    } else {
                        fp.deliver_staged_business_error();
                    }
                }
                for (fp, fe) in failed_journal {
                    fp.deliver_journal_error(fe);
                }
                deferred
            }
            BatchPhaseResult::ValidationErr {
                err: validation_err,
                mutating_count,
                succeeded,
                failed_business,
                failed_journal,
                deferred,
            } => {
                if matches!(validation_err, JournalError::CorruptStore) {
                    self.readers.mark_poisoned();
                    for (p, _) in succeeded {
                        p.deliver_journal_error(JournalError::CorruptStore);
                    }
                    for (fp, _) in failed_business {
                        fp.deliver_journal_error(JournalError::CorruptStore);
                    }
                    for (fp, _) in failed_journal {
                        fp.deliver_journal_error(JournalError::CorruptStore);
                    }
                } else if mutating_count > 1 {
                    finalize_no_commit(journal, &self.readers);
                    let mut retry_business = Vec::new();
                    for (fp, obs) in failed_business {
                        if obs {
                            retry_business.push(fp);
                        } else {
                            fp.deliver_staged_business_error();
                        }
                    }
                    for (fp, fe) in failed_journal {
                        fp.deliver_journal_error(fe);
                    }
                    for (p, _) in succeeded {
                        p.clear_staged();
                        let _ = self.execute_batch(journal, vec![p], crash_hook);
                    }
                    for fp in retry_business {
                        fp.clear_staged();
                        let _ = self.execute_batch(journal, vec![fp], crash_hook);
                    }
                } else {
                    finalize_no_commit(journal, &self.readers);
                    for (p, s) in succeeded {
                        if s.mutated || s.observed_prior_mutation {
                            p.deliver_journal_error(clone_journal_error(&validation_err));
                        } else {
                            p.commit_staged();
                        }
                    }
                    for (fp, obs) in failed_business {
                        if obs {
                            fp.deliver_journal_error(clone_journal_error(&validation_err));
                        } else {
                            fp.deliver_staged_business_error();
                        }
                    }
                    for (fp, fe) in failed_journal {
                        fp.deliver_journal_error(fe);
                    }
                }
                deferred
            }
        }
    }
}

/// RAII exclusive guard over `ControllerJournal` owned by `GroupCommitJournal`.
pub(crate) struct ExclusiveJournalGuard<
    'a,
    E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send,
> {
    group: &'a GroupCommitJournal<E>,
    journal: Option<ControllerJournal>,
    next_gen: u64,
    before_changes: u64,
    before_epoch: Option<crate::capture::HostEpochObservation>,
    before_wal_hdr_restarts: u64,
}

impl<E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send> std::ops::Deref
    for ExclusiveJournalGuard<'_, E>
{
    type Target = ControllerJournal;

    fn deref(&self) -> &Self::Target {
        self.journal.as_ref().expect("exclusive journal live")
    }
}

impl<E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send> std::ops::DerefMut
    for ExclusiveJournalGuard<'_, E>
{
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.journal.as_mut().expect("exclusive journal live")
    }
}

impl<E: HostEvidence + Serialize + DeserializeOwned + PartialEq + Send> Drop
    for ExclusiveJournalGuard<'_, E>
{
    fn drop(&mut self) {
        let Some(journal) = self.journal.take() else {
            return;
        };
        if std::thread::panicking() {
            self.group.readers.mark_poisoned();
        } else {
            let after_changes = journal.journal.connection.total_changes();
            let wrote_sql = after_changes > self.before_changes;
            if wrote_sql {
                self.group.physical_commits.fetch_add(1, Ordering::Relaxed);
            }
            self.group.wal_bytes_since_checkpoint.store(
                journal
                    .committed_world
                    .wal_checkpoint_state()
                    .get()
                    .bytes_since_checkpoint,
                Ordering::Relaxed,
            );
            let epoch_changed = journal.active_host_epoch != self.before_epoch;
            let wal_hdr_changed = journal
                .committed_world
                .wal_checkpoint_state()
                .get()
                .wal_hdr_restarts
                != self.before_wal_hdr_restarts;
            if wrote_sql || epoch_changed || wal_hdr_changed {
                match journal.build_projection(self.next_gen) {
                    Ok(proj) => self.group.readers.publish_projection(proj),
                    Err(_) => self.group.readers.mark_poisoned(),
                }
            } else if journal
                .committed_world
                .check_identity(&journal.journal.connection)
                .is_err()
            {
                self.group.readers.mark_poisoned();
            } else {
                self.group.readers.abort_commit_clean();
            }
        }
        if let Ok(mut queue) = self.group.queue.lock() {
            queue.journal = Some(journal);
            if let Some(next) = queue.pending.pop_front() {
                match next {
                    QueueEntry::Batch(slot) => slot.wake_as_leader(),
                    QueueEntry::Exclusive(slot) => slot.wake_as_leader(),
                }
            } else {
                queue.writer_active = false;
            }
        }
    }
}
