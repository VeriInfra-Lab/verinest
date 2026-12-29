//! Fused single-transaction replay for stuttering-equivalence batches.
//!
//! All durable writes execute inside one `WorldTransaction` using the exact
//! same `apply_in_tx`, `claim_next_in_tx`, `claim_exact_in_tx`, `complete_in_tx`,
//! `publish_running_in_tx`, and `begin_host_slot_release_in_tx` helpers as the
//! standalone journal methods.

use super::{
    ControllerJournal, HostEvidence, HostSlotContext, admission, apply_in_tx, bounded, capacity,
    check_action_claimable, claim_exact_in_tx, claim_next_in_tx, complete_in_tx, transaction,
};
use crate::{CrashInjector, CrashPoint, JournalError};
use sandbox_controller_core as core;
use sandproof_protocol::{WorkAction, WorkOutcome, WorkReceipt};
use serde::{Serialize, de::DeserializeOwned};

/// One in-flight stuttering command receipt paired with its already-persisted
/// `SQLite` `outbox.id` and `WorkAction`.
pub(crate) struct StutterReceipt<E> {
    pub outbox_id: i64,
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

impl ControllerJournal {
    /// Configured `max_transaction_inputs` limit, or `u64::MAX` when unbounded.
    /// # Errors
    /// Rejects changed writers or corrupt maintenance metadata.
    pub(crate) fn max_transaction_inputs_limit(&self) -> Result<u64, JournalError> {
        self.committed_world
            .ensure_ready(&self.journal.connection)?;
        Ok(capacity::config(&self.journal.connection)?
            .map_or(u64::MAX, |cap| cap.max_transaction_inputs))
    }

    /// Read-only lookup of the next claimable ALREADY-PERSISTED `'ready'`
    /// `outbox` action for `sandbox` under `simulated_world`.
    ///
    /// Never allocates speculative `SQLite` IDs and never mutates the database.
    /// Returns `(outbox_id, action, has_branch_freeze)`.
    /// # Errors
    /// Rejects corrupt storage or unreadable lifecycle records.
    pub(crate) fn preview_ready_stutter_action(
        &self,
        sandbox: core::SandboxId,
        simulated_world: &core::World,
        excluded_outbox_ids: &[i64],
    ) -> Result<Option<(i64, WorkAction<core::EffectId>, bool)>, JournalError> {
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
            if action.command.command().sandbox() != sandbox {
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
                return Ok(Some((id, action, has_branch_freeze)));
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
            let (_, changed) = complete_in_tx(&tx, &self.namespace, receipt)?;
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
                if !claim_exact_in_tx(
                    &tx,
                    &self.namespace,
                    self.active_host_epoch.as_ref(),
                    item.outbox_id,
                    &item.action,
                )? {
                    stop_after_commit = true;
                    break;
                }
                let (_, changed) = complete_in_tx(&tx, &self.namespace, &item.receipt)?;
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
                        crashes.hit(CrashPoint::BeforeCommit)?;
                        tx.commit()?;
                        crashes.hit(CrashPoint::AfterCommit)?;
                        return Ok(WorkflowBatchOutcome::PausedCommitted { committed: true });
                    }
                }
                core::workflow::WorkflowStep::PublishRunning => {
                    let Some(started_at_ms) = request.publish_running_ms else {
                        let committed = if progressed {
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
                    if !request.allow_claim_next
                        || !tx_has_input_room(
                            tx_inputs,
                            tx_bytes,
                            1,
                            max_inputs,
                            max_bytes,
                            max_single_input_bytes,
                        )
                    {
                        let committed = if progressed {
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
                    let Some(action) = claim_next_in_tx(
                        &tx,
                        &self.namespace,
                        self.active_host_epoch.as_ref(),
                        Some(request.sandbox),
                    )?
                    else {
                        let committed = if progressed {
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
