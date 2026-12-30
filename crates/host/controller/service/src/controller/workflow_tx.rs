//! Fused single-transaction replay for stuttering-equivalence batches.
//!
//! All durable writes execute inside one `WorldTransaction` using the exact
//! same `apply_in_tx`, `claim_next_in_tx`, `claim_exact_in_tx`, `complete_in_tx`,
//! `publish_running_in_tx`, and `begin_host_slot_release_in_tx` helpers as the
//! standalone journal methods.

use super::{
    ControllerJournal, HostEvidence, HostSlotContext, admission, apply_in_tx, bounded,
    check_action_claimable, claim_exact_in_tx, claim_next_in_tx, complete_in_tx,
    select_claimable_in_conn, transaction,
};
use crate::{CrashInjector, CrashPoint, JournalError};
use rusqlite::{OptionalExtension, params};
use sandbox_controller_core as core;
use sandproof_protocol::{WorkAction, WorkOutcome, WorkReceipt};
use serde::{Serialize, de::DeserializeOwned};

const MAX_COALESCED_BATCH_STEPS: u64 = 16;

/// Crate-internal mirror of `stuttering::WorkflowBatchTransitionDecision` so
/// `workflow_tx` stays decoupled from the private `application::coordinator` module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClaimTransition {
    CoalesceNextStutter,
    CommitNextBarrier,
    FlushCurrentBatch,
    StopBlocked,
}

pub(crate) type ClaimTransitionFn = fn(
    &core::Command,
    core::Phase,
    bool,
    Option<core::capture::CaptureCommit>,
    bool,
    bool,
    bool,
    u64,
    u64,
) -> ClaimTransition;

/// Configured per-transaction input and byte budgets, or `u64::MAX` / `0` when unbounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(clippy::struct_field_names)]
pub(crate) struct TransactionInputBudget {
    pub max_inputs: u64,
    pub max_bytes: u64,
    pub max_single_input_bytes: u64,
}

impl TransactionInputBudget {
    /// Effective input count bound that satisfies both `max_inputs` and the
    /// conservative `max_bytes / max_single_input_bytes` byte bound used by
    /// `tx_has_input_room`.
    #[must_use]
    pub(crate) fn effective_max_inputs(self) -> u64 {
        match self.max_bytes.checked_div(self.max_single_input_bytes) {
            Some(bound) => self.max_inputs.min(bound),
            None => self.max_inputs,
        }
    }
}

pub(crate) type PreviewStutterAction = (Option<i64>, WorkAction<core::EffectId>, bool);

/// One in-flight stuttering command receipt paired with its `SQLite` `outbox.id`
/// (`Some(id)` when already persisted, `None` when speculatively previewed from
/// `sim_world` after an intervening simulated `Apply`) and `WorkAction`.
pub(crate) struct StutterReceipt<E> {
    pub outbox_id: Option<i64>,
    pub action: WorkAction<core::EffectId>,
    pub receipt: WorkReceipt<E>,
}

/// Request descriptor for atomically flushing a stuttering batch and advancing
/// through trailing pure steps / publication / next barrier claim.
pub(crate) struct FlushStutterRequest<'a, E> {
    pub sandbox: core::SandboxId,
    pub preceding_receipt: Option<&'a WorkReceipt<E>>,
    pub batch: &'a [StutterReceipt<E>],
    pub publish_running_ms: Option<i64>,
    pub slot_release_ctx: Option<HostSlotContext>,
    pub allow_claim_next: bool,
    pub claim_transition: ClaimTransitionFn,
}

/// Outcome of a single `flush_stutter_batch_and_advance` call.
pub(crate) enum WorkflowBatchOutcome {
    Claimed {
        action: Box<WorkAction<core::EffectId>>,
        committed: bool,
    },
    PausedCommitted {
        committed: bool,
    },
    Complete {
        progressed: bool,
        slot_release_began: bool,
        committed: bool,
    },
    Blocked {
        progressed: bool,
        committed: bool,
    },
    FlushedMidBatch {
        progressed: bool,
        committed: bool,
    },
}

impl WorkflowBatchOutcome {
    #[must_use]
    pub(crate) const fn committed(&self) -> bool {
        match self {
            Self::Claimed { committed, .. }
            | Self::PausedCommitted { committed }
            | Self::Complete { committed, .. }
            | Self::Blocked { committed, .. }
            | Self::FlushedMidBatch { committed, .. } => *committed,
        }
    }
}

/// Exact number of `controller_inputs` rows appended by `complete_in_tx` for a
/// receipt on `command` given the pre-complete `world`.
#[must_use]
pub(crate) fn receipt_input_cost<E: HostEvidence>(
    world: &core::World,
    receipt: &WorkReceipt<E>,
    command: &core::Command,
) -> u64 {
    match &receipt.outcome {
        WorkOutcome::ObservedSuccess(_)
            if core::capture::continuation::continuation_activation_pending(world, command)
                || !core::effect::command_result_present(world, command) =>
        {
            2
        }
        _ => 1,
    }
}

fn current_tx_input_usage(
    tx: &transaction::WorldTransaction<'_>,
) -> Result<(u64, u64), JournalError> {
    let cut = i64::try_from(tx.input_start).map_err(|_| JournalError::MaintenanceCapacity)?;
    tx.query_row(
        "SELECT count(*), coalesce(sum(length(input_json)), 0) FROM controller_inputs WHERE sequence > ?1",
        [cut],
        |row| {
            let count: i64 = row.get(0)?;
            let bytes: i64 = row.get(1)?;
            Ok((
                u64::try_from(count).map_err(|_| rusqlite::Error::IntegralValueOutOfRange(0, count))?,
                u64::try_from(bytes).map_err(|_| rusqlite::Error::IntegralValueOutOfRange(1, bytes))?,
            ))
        },
    )
    .map_err(Into::into)
}

fn tx_has_input_room(
    tx_inputs: u64,
    tx_bytes: u64,
    step_inputs: u64,
    max_inputs: u64,
    max_bytes: u64,
    max_single_input_bytes: u64,
) -> bool {
    let inputs_ok = tx_inputs
        .checked_add(step_inputs)
        .is_some_and(|total| total <= max_inputs);
    let bytes_est = step_inputs.saturating_mul(max_single_input_bytes);
    let bytes_ok = tx_bytes
        .checked_add(bytes_est)
        .is_some_and(|total| total <= max_bytes);
    inputs_ok && bytes_ok
}

fn is_late_terminal_activation_obsolete<E>(
    tx: &transaction::WorldTransaction<'_>,
    sandbox: core::SandboxId,
    receipt: &WorkReceipt<E>,
) -> Result<bool, JournalError> {
    let world = tx.world();
    if !world
        .sandbox_record(sandbox)
        .is_some_and(|record| record.terminal && matches!(record.phase, core::Phase::Revoking))
    {
        return Ok(false);
    }
    let attempt = i64::try_from(receipt.identity.attempt).map_err(|_| JournalError::Conflict)?;
    let action_json: Option<Vec<u8>> = tx
        .query_row(
            "SELECT action_json FROM outbox WHERE sandbox_id=?1 AND logical_action_id=?2 AND attempt=?3",
            params![
                receipt.identity.sandbox.as_str(),
                receipt.identity.logical_action.as_str(),
                attempt
            ],
            |row| row.get(0),
        )
        .optional()?;
    let Some(json) = action_json else {
        return Ok(false);
    };
    let action: WorkAction<core::EffectId> = serde_json::from_slice(&json)?;
    Ok(matches!(
        action.command.command(),
        core::Command::ActivateVm { sandbox: s, .. } if *s == sandbox
    ))
}

fn claim_matching_ready_in_tx(
    transaction: &transaction::WorldTransaction<'_>,
    namespace: &str,
    active_host_epoch: Option<&crate::capture::HostEpochObservation>,
    expected_action: &WorkAction<core::EffectId>,
) -> Result<Option<WorkAction<core::EffectId>>, JournalError> {
    let rows = {
        let mut query = transaction.prepare(
            "SELECT id, action_json FROM outbox WHERE sandbox_id=?1 AND dispatch_state='ready' ORDER BY id",
        )?;
        query
            .query_map([expected_action.identity.sandbox.as_str()], |row| {
                Ok((row.get::<_, i64>(0)?, row.get::<_, Vec<u8>>(1)?))
            })?
            .collect::<Result<Vec<_>, _>>()?
    };
    let mut matched: Option<(i64, WorkAction<core::EffectId>)> = None;
    for (id, json) in rows {
        let action: WorkAction<core::EffectId> = serde_json::from_slice(&json)?;
        action.identity.validate_version()?;
        let same_binding = action.identity.protocol_version
            == expected_action.identity.protocol_version
            && action.identity.owner == expected_action.identity.owner
            && action.identity.sandbox == expected_action.identity.sandbox
            && action.identity.operation == expected_action.identity.operation
            && action.identity.epoch == expected_action.identity.epoch
            && action.identity.generation == expected_action.identity.generation
            && action.identity.attempt == expected_action.identity.attempt
            && action.identity.resource == expected_action.identity.resource
            && action.command == expected_action.command;
        if same_binding {
            if matched.is_some() {
                return Ok(None);
            }
            matched = Some((id, action));
        }
    }
    let Some((outbox_id, action)) = matched else {
        return Ok(None);
    };
    let world = transaction.world();
    let Some(input) =
        check_action_claimable(transaction, active_host_epoch, &world, &action, true)?
    else {
        return Ok(None);
    };
    super::storage::apply(transaction, namespace, input)?;
    let changed = transaction.execute(
        "UPDATE outbox SET dispatch_state='dispatched' WHERE id=?1 AND dispatch_state='ready'",
        [outbox_id],
    )?;
    if changed != 1 {
        return Err(JournalError::Conflict);
    }
    Ok(Some(action))
}

fn capture_commit_for_world(
    world: &core::World,
    sandbox: core::SandboxId,
) -> Option<core::capture::CaptureCommit> {
    let record = world.sandbox_record(sandbox)?;
    let operation = record.current_operation?;
    let plan = world.operation_plan(core::OperationKey {
        sandbox,
        operation: operation.id,
    })?;
    plan.capture.map(core::capture::CaptureHandoff::commit)
}

impl ControllerJournal {
    /// Configured per-transaction input/byte budget, or unbounded defaults.
    /// # Errors
    /// Rejects changed writers or corrupt maintenance metadata.
    pub(crate) fn transaction_input_budget(&self) -> Result<TransactionInputBudget, JournalError> {
        self.committed_world
            .ensure_ready(&self.journal.connection)?;
        let policy = super::checkpoint::config(&self.journal.connection)?;
        Ok(match policy {
            Some(cfg) => match cfg.capacity {
                Some(cap) => TransactionInputBudget {
                    max_inputs: cap.max_transaction_inputs,
                    max_bytes: cap.max_transaction_bytes,
                    max_single_input_bytes: cfg.max_input_bytes,
                },
                None => TransactionInputBudget {
                    max_inputs: u64::MAX,
                    max_bytes: u64::MAX,
                    max_single_input_bytes: 0,
                },
            },
            None => TransactionInputBudget {
                max_inputs: u64::MAX,
                max_bytes: u64::MAX,
                max_single_input_bytes: 0,
            },
        })
    }

    /// Read-only lookup of the next claimable `'ready'` action for `sandbox`
    /// under `simulated_world`.
    ///
    /// First checks already-persisted `'ready'` `outbox` rows. If none matches
    /// and `simulated_world` has a newly derived `Ready` `CleanupVm` /
    /// `CleanupSlot` effect (created by an intervening simulated `Apply` in
    /// the current coalesced batch), synthesizes its `WorkAction` with
    /// `outbox_id = None` and a placeholder `logical_action` — never allocating
    /// speculative `SQLite` IDs or mutating the database. Startup/restore
    /// commands (`ConfigureNetwork`, `ApplyFilePolicy`) are intentionally
    /// excluded because `lifecycle_restore_action_work` looks up committed
    /// `inner.journal.world()` effects and restore requires exact `outbox`
    /// ordering (`PrepareVm -> ConfigureNetwork -> ActivateVm -> ApplyFilePolicy`).
    /// # Errors
    /// Rejects corrupt storage or unreadable lifecycle records.
    pub(crate) fn preview_ready_stutter_action(
        &self,
        sandbox: core::SandboxId,
        simulated_world: &core::World,
        excluded_outbox_ids: &[i64],
        excluded_commands: &[core::EffectId],
    ) -> Result<Option<PreviewStutterAction>, JournalError> {
        self.committed_world
            .ensure_ready(&self.journal.connection)?;
        let has_branch_freeze = self
            .lifecycle_capture_record(sandbox)?
            .is_some_and(|record| record.branch_freeze().is_some());
        // Strictly read-only transaction (never committed, rolled back on drop).
        let tx = self.journal.connection.unchecked_transaction()?;
        let rows = {
            let mut query = tx.prepare(
                "SELECT id, action_json FROM outbox WHERE dispatch_state='ready' ORDER BY id",
            )?;
            query
                .query_map([], |row| {
                    Ok((row.get::<_, i64>(0)?, row.get::<_, Vec<u8>>(1)?))
                })?
                .collect::<Result<Vec<_>, _>>()?
        };
        for (id, json) in rows {
            if excluded_outbox_ids.contains(&id) {
                continue;
            }
            let action: WorkAction<core::EffectId> = serde_json::from_slice(&json)?;
            action.identity.validate_version()?;
            if action.command.command().sandbox() != sandbox
                || excluded_commands.contains(&action.command)
            {
                continue;
            }
            if check_action_claimable(
                &tx,
                self.active_host_epoch.as_ref(),
                simulated_world,
                &action,
                false,
            )?
            .is_some()
            {
                return Ok(Some((Some(id), action, has_branch_freeze)));
            }
        }
        self.preview_speculative_stutter_action(
            &tx,
            sandbox,
            simulated_world,
            excluded_commands,
            has_branch_freeze,
        )
    }

    fn preview_speculative_stutter_action(
        &self,
        tx: &rusqlite::Connection,
        sandbox: core::SandboxId,
        simulated_world: &core::World,
        excluded_commands: &[core::EffectId],
        has_branch_freeze: bool,
    ) -> Result<Option<PreviewStutterAction>, JournalError> {
        // Speculatively preview a newly derived idempotent effect in `simulated_world`
        // so sequential post-Apply stuttering commands (e.g., CleanupVm -> CleanupSlot)
        // execute and commit inside ONE fused SQLite transaction.
        let Some(record) = simulated_world.sandbox_record(sandbox) else {
            return Ok(None);
        };
        let Some(operation) = record.current_operation else {
            return Ok(None);
        };
        for effect in simulated_world.effect_ids() {
            if effect.command().sandbox() != sandbox || excluded_commands.contains(effect) {
                continue;
            }
            if simulated_world.effect_status(effect) != Some(core::EffectStatus::Committed) {
                continue;
            }
            if !matches!(
                effect.command(),
                core::Command::CleanupVm { .. }
                    | core::Command::CleanupSlot { .. }
                    | core::Command::ConfigureNetwork {
                        policy: core::NetworkPolicy::DenyAll,
                        ..
                    }
            ) {
                continue;
            }
            let generation = match effect.command() {
                core::Command::CleanupVm { generation, .. }
                | core::Command::CleanupSlot { generation, .. }
                | core::Command::ConfigureNetwork { generation, .. } => *generation,
                _ => record.generation,
            };
            let action = WorkAction {
                identity: sandproof_protocol::ActionIdentity {
                    protocol_version: sandproof_protocol::PROTOCOL_VERSION,
                    owner: super::identity::owner_id(record.owner)?,
                    sandbox: super::identity::sandbox_id(&self.namespace, sandbox)?,
                    operation: super::identity::operation_id(
                        &self.namespace,
                        core::OperationKey {
                            sandbox,
                            operation: operation.id,
                        },
                    )?,
                    epoch: effect.command().epoch().unwrap_or(record.epoch),
                    generation,
                    logical_action: sandproof_protocol::LogicalActionId::try_from("speculative-0")?,
                    attempt: effect.attempt,
                    resource: super::identity::resource(&self.namespace, effect.command())?,
                },
                command: effect.clone(),
            };
            if check_action_claimable(
                tx,
                self.active_host_epoch.as_ref(),
                simulated_world,
                &action,
                false,
            )?
            .is_some()
            {
                return Ok(Some((None, action, has_branch_freeze)));
            }
        }
        Ok(None)
    }

    /// Replay an optional preceding barrier receipt, a coalesced stuttering
    /// batch, and trailing pure steps / publication / next barrier claim (plus
    /// optional fused `begin_host_slot_release`) inside ONE `WorldTransaction`.
    /// # Errors
    /// Rolls back the entire batch on any guard, evidence, or storage error.
    #[allow(clippy::too_many_lines)]
    pub(crate) fn flush_stutter_batch_and_advance<E>(
        &mut self,
        request: &FlushStutterRequest<'_, E>,
        crashes: &mut impl CrashInjector,
    ) -> Result<WorkflowBatchOutcome, JournalError>
    where
        E: HostEvidence + Serialize + DeserializeOwned + PartialEq,
    {
        let effective_slot_release_ctx = match request.slot_release_ctx {
            Some(ctx) if !self.host_slot_release_pinned(request.sandbox)? => Some(ctx),
            Some(_) | None => None,
        };
        let tx = transaction::WorldTransaction::begin(
            &mut self.journal.connection,
            &self.committed_world,
        )?;
        let tx_start_changes = tx.total_changes();
        let policy = super::checkpoint::config(&tx)?;
        let (max_inputs, max_bytes, max_single_input_bytes) = match policy {
            Some(ref cfg) => match cfg.capacity {
                Some(ref cap) => (
                    cap.max_transaction_inputs,
                    cap.max_transaction_bytes,
                    cfg.max_input_bytes,
                ),
                None => (u64::MAX, u64::MAX, 0),
            },
            None => (u64::MAX, u64::MAX, 0),
        };

        let mut progressed = false;
        let mut tx_inputs = 0_u64;
        let mut tx_bytes = 0_u64;
        let mut stop_after_commit = false;

        if let Some(receipt) = request.preceding_receipt {
            match complete_in_tx(&tx, &self.namespace, receipt) {
                Ok((_, changed)) => {
                    if changed {
                        let (c, b) = current_tx_input_usage(&tx)?;
                        tx_inputs = c;
                        tx_bytes = b;
                        progressed = true;
                    }
                    if !matches!(receipt.outcome, WorkOutcome::ObservedSuccess(_)) {
                        stop_after_commit = true;
                    }
                }
                Err(JournalError::ObsoleteReceipt)
                    if is_late_terminal_activation_obsolete(&tx, request.sandbox, receipt)? =>
                {
                    // F-1.3: idempotently discard a late ActivateVm receipt
                    // during terminal Revoking and continue advancing Revoking.
                }
                Err(error) => return Err(error),
            }
        }

        if !stop_after_commit {
            for item in request.batch {
                // Replay any intervening pure `Apply` steps required before claiming this item.
                loop {
                    let world = tx.world();
                    match core::workflow::next_step(&world, request.sandbox) {
                        core::workflow::WorkflowStep::Apply(input) => {
                            let is_paused_pub = matches!(
                                input.as_ref(),
                                core::ControllerInput::Publication(core::PublicationInput::Paused(
                                    ..
                                ))
                            );
                            if !tx_has_input_room(
                                tx_inputs,
                                tx_bytes,
                                1,
                                max_inputs,
                                max_bytes,
                                max_single_input_bytes,
                            ) {
                                stop_after_commit = true;
                                break;
                            }
                            apply_in_tx(&tx, &self.namespace, *input)?;
                            let (c, b) = current_tx_input_usage(&tx)?;
                            tx_inputs = c;
                            tx_bytes = b;
                            progressed = true;
                            if is_paused_pub {
                                tx.note_non_inbox_changes(
                                    tx.total_changes().saturating_sub(tx_start_changes),
                                );
                                crashes.hit(CrashPoint::BeforeCommit)?;
                                tx.commit()?;
                                crashes.hit(CrashPoint::AfterCommit)?;
                                return Ok(WorkflowBatchOutcome::PausedCommitted {
                                    committed: true,
                                });
                            }
                        }
                        core::workflow::WorkflowStep::Claim => break,
                        _ => {
                            stop_after_commit = true;
                            break;
                        }
                    }
                }
                if stop_after_commit {
                    break;
                }
                let pre_world = tx.world();
                let complete_cost =
                    receipt_input_cost(&pre_world, &item.receipt, item.action.command.command());
                let item_cost = 1_u64.saturating_add(complete_cost);
                if !tx_has_input_room(
                    tx_inputs,
                    tx_bytes,
                    item_cost,
                    max_inputs,
                    max_bytes,
                    max_single_input_bytes,
                ) {
                    stop_after_commit = true;
                    break;
                }
                let rebound_receipt: Option<WorkReceipt<E>> =
                    if let Some(outbox_id) = item.outbox_id {
                        if !claim_exact_in_tx(
                            &tx,
                            &self.namespace,
                            self.active_host_epoch.as_ref(),
                            outbox_id,
                            &item.action,
                        )? {
                            stop_after_commit = true;
                            break;
                        }
                        None
                    } else {
                        let Some(claimed) = claim_matching_ready_in_tx(
                            &tx,
                            &self.namespace,
                            self.active_host_epoch.as_ref(),
                            &item.action,
                        )?
                        else {
                            stop_after_commit = true;
                            break;
                        };
                        let mut rebound: WorkReceipt<E> =
                            serde_json::from_slice(&serde_json::to_vec(&item.receipt)?)?;
                        rebound.identity = claimed.identity;
                        Some(rebound)
                    };
                let receipt_to_complete = rebound_receipt.as_ref().unwrap_or(&item.receipt);
                let (_, changed) = complete_in_tx(&tx, &self.namespace, receipt_to_complete)?;
                let (c, b) = current_tx_input_usage(&tx)?;
                tx_inputs = c;
                tx_bytes = b;
                progressed = progressed || changed;
                if !matches!(item.receipt.outcome, WorkOutcome::ObservedSuccess(_)) {
                    stop_after_commit = true;
                    break;
                }
            }
        }

        if stop_after_commit {
            let committed = if progressed {
                tx.note_non_inbox_changes(tx.total_changes().saturating_sub(tx_start_changes));
                crashes.hit(CrashPoint::BeforeCommit)?;
                tx.commit()?;
                crashes.hit(CrashPoint::AfterCommit)?;
                true
            } else {
                false
            };
            return Ok(WorkflowBatchOutcome::FlushedMidBatch {
                progressed,
                committed,
            });
        }

        loop {
            let world = tx.world();
            match core::workflow::next_step(&world, request.sandbox) {
                core::workflow::WorkflowStep::Apply(input) => {
                    let is_paused_pub = matches!(
                        input.as_ref(),
                        core::ControllerInput::Publication(core::PublicationInput::Paused(..))
                    );
                    if !tx_has_input_room(
                        tx_inputs,
                        tx_bytes,
                        1,
                        max_inputs,
                        max_bytes,
                        max_single_input_bytes,
                    ) {
                        let committed = if progressed {
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            true
                        } else {
                            false
                        };
                        return Ok(WorkflowBatchOutcome::FlushedMidBatch {
                            progressed,
                            committed,
                        });
                    }
                    apply_in_tx(&tx, &self.namespace, *input)?;
                    let (c, b) = current_tx_input_usage(&tx)?;
                    tx_inputs = c;
                    tx_bytes = b;
                    progressed = true;
                    if is_paused_pub {
                        tx.note_non_inbox_changes(
                            tx.total_changes().saturating_sub(tx_start_changes),
                        );
                        crashes.hit(CrashPoint::BeforeCommit)?;
                        tx.commit()?;
                        crashes.hit(CrashPoint::AfterCommit)?;
                        return Ok(WorkflowBatchOutcome::PausedCommitted { committed: true });
                    }
                }
                core::workflow::WorkflowStep::PublishRunning => {
                    let Some(started_at_ms) = request.publish_running_ms else {
                        let committed = if progressed {
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            true
                        } else {
                            false
                        };
                        return Ok(WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed,
                        });
                    };
                    if !tx_has_input_room(
                        tx_inputs,
                        tx_bytes,
                        1,
                        max_inputs,
                        max_bytes,
                        max_single_input_bytes,
                    ) {
                        let committed = if progressed {
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            true
                        } else {
                            false
                        };
                        return Ok(WorkflowBatchOutcome::FlushedMidBatch {
                            progressed,
                            committed,
                        });
                    }
                    admission::publish_running_in_tx(
                        &tx,
                        &self.namespace,
                        request.sandbox,
                        started_at_ms,
                    )?;
                    let (c, b) = current_tx_input_usage(&tx)?;
                    tx_inputs = c;
                    tx_bytes = b;
                    progressed = true;
                }
                core::workflow::WorkflowStep::Claim => {
                    let has_input_room = tx_has_input_room(
                        tx_inputs,
                        tx_bytes,
                        1,
                        max_inputs,
                        max_bytes,
                        max_single_input_bytes,
                    );
                    let peeked = select_claimable_in_conn(
                        &tx,
                        self.active_host_epoch.as_ref(),
                        &world,
                        Some(request.sandbox),
                        false,
                    )?;
                    let Some((_, next_action, _)) = peeked else {
                        let committed = if progressed {
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            true
                        } else {
                            false
                        };
                        return Ok(WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed,
                        });
                    };
                    let Some(row) = world.sandbox_record(request.sandbox) else {
                        let committed = if progressed {
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            true
                        } else {
                            false
                        };
                        return Ok(WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed,
                        });
                    };
                    let decision = (request.claim_transition)(
                        next_action.command.command(),
                        row.phase,
                        row.terminal,
                        capture_commit_for_world(&world, request.sandbox),
                        request.allow_claim_next,
                        has_input_room,
                        progressed,
                        request.batch.len() as u64,
                        MAX_COALESCED_BATCH_STEPS,
                    );
                    match decision {
                        ClaimTransition::CoalesceNextStutter => {
                            // Yield back to the stuttering batch executor so newly derived
                            // post-Paused / idempotent steps (e.g., CleanupVm -> CleanupSlot,
                            // ConfigureNetwork(DenyAll)) execute and coalesce into one commit.
                            // FreezeVm and unprogressed barriers are classified as
                            // `CommitNextBarrier` inside pure `decide_workflow_batch_transition`.
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            return Ok(WorkflowBatchOutcome::FlushedMidBatch {
                                progressed: true,
                                committed: true,
                            });
                        }
                        ClaimTransition::FlushCurrentBatch => {
                            let committed = if progressed {
                                tx.note_non_inbox_changes(
                                    tx.total_changes().saturating_sub(tx_start_changes),
                                );
                                crashes.hit(CrashPoint::BeforeCommit)?;
                                tx.commit()?;
                                crashes.hit(CrashPoint::AfterCommit)?;
                                true
                            } else {
                                false
                            };
                            return Ok(WorkflowBatchOutcome::FlushedMidBatch {
                                progressed,
                                committed,
                            });
                        }
                        ClaimTransition::StopBlocked => {
                            let committed = if progressed {
                                tx.note_non_inbox_changes(
                                    tx.total_changes().saturating_sub(tx_start_changes),
                                );
                                crashes.hit(CrashPoint::BeforeCommit)?;
                                tx.commit()?;
                                crashes.hit(CrashPoint::AfterCommit)?;
                                true
                            } else {
                                false
                            };
                            return Ok(WorkflowBatchOutcome::Blocked {
                                progressed,
                                committed,
                            });
                        }
                        ClaimTransition::CommitNextBarrier => {}
                    }
                    let Some(action) = claim_next_in_tx(
                        &tx,
                        &self.namespace,
                        self.active_host_epoch.as_ref(),
                        Some(request.sandbox),
                    )?
                    else {
                        let committed = if progressed {
                            tx.note_non_inbox_changes(
                                tx.total_changes().saturating_sub(tx_start_changes),
                            );
                            crashes.hit(CrashPoint::BeforeCommit)?;
                            tx.commit()?;
                            crashes.hit(CrashPoint::AfterCommit)?;
                            true
                        } else {
                            false
                        };
                        return Ok(WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed,
                        });
                    };
                    tx.note_non_inbox_changes(tx.total_changes().saturating_sub(tx_start_changes));
                    crashes.hit(CrashPoint::BeforeCommit)?;
                    tx.commit()?;
                    crashes.hit(CrashPoint::AfterCommit)?;
                    return Ok(WorkflowBatchOutcome::Claimed {
                        action: Box::new(action),
                        committed: true,
                    });
                }
                core::workflow::WorkflowStep::Complete => {
                    let mut slot_release_began = false;
                    if let Some(ctx) = effective_slot_release_ctx
                        && tx_has_input_room(
                            tx_inputs,
                            tx_bytes,
                            1,
                            max_inputs,
                            max_bytes,
                            max_single_input_bytes,
                        )
                        && tx
                            .world()
                            .maintenance_state()
                            .and_then(|s| s.host_slot(ctx.position))
                            .is_some_and(|row| {
                                row.phase != core::maintenance::slots::HostSlotPhase::Free
                            })
                    {
                        bounded::begin_host_slot_release_in_tx(&tx, ctx)?;
                        slot_release_began = true;
                    }
                    let committed = if progressed || slot_release_began {
                        tx.note_non_inbox_changes(
                            tx.total_changes().saturating_sub(tx_start_changes),
                        );
                        crashes.hit(CrashPoint::BeforeCommit)?;
                        tx.commit()?;
                        crashes.hit(CrashPoint::AfterCommit)?;
                        true
                    } else {
                        false
                    };
                    return Ok(WorkflowBatchOutcome::Complete {
                        progressed,
                        slot_release_began,
                        committed,
                    });
                }
                core::workflow::WorkflowStep::Blocked => {
                    let committed = if progressed {
                        tx.note_non_inbox_changes(
                            tx.total_changes().saturating_sub(tx_start_changes),
                        );
                        crashes.hit(CrashPoint::BeforeCommit)?;
                        tx.commit()?;
                        crashes.hit(CrashPoint::AfterCommit)?;
                        true
                    } else {
                        false
                    };
                    return Ok(WorkflowBatchOutcome::Blocked {
                        progressed,
                        committed,
                    });
                }
            }
        }
    }
}
