//! Fused single-transaction replay for stuttering-equivalence batches.
//!
//! All durable writes execute inside one `WorldTransaction` using the exact
//! same `apply_in_tx`, `claim_next_in_tx`, `claim_exact_in_tx`, `complete_in_tx`,
//! `publish_running_in_tx`, and `begin_host_slot_release_in_tx` helpers as the
//! standalone journal methods.

use super::{
    HostEvidence, HostSlotContext, admission, apply_in_tx, bounded, check_action_claimable,
    claim_exact_in_tx, claim_next_in_tx, complete_in_tx, select_claimable_in_conn, transaction,
};
use crate::JournalError;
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

/// Pre-`PrepareVm` data credential prepared on the host outside any lock and
/// folded atomically into the first `flush_stutter_batch_and_advance` commit.
#[derive(Clone, Debug)]
pub(crate) struct PendingDataCredential {
    pub key: core::OperationKey,
    pub generation: core::Generation,
    pub options: crate::CreateOptions,
    pub launch_target: crate::application::LifecycleLaunchTarget,
    pub digest: [u8; 32],
    pub unclaimed: bool,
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
    pub pending_credential: Option<&'a PendingDataCredential>,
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

fn current_tx_input_usage_since(
    tx: &transaction::WorldTransaction<'_>,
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
    let world = transaction.world();
    // Strict FIFO outbox invariant: a speculative batch item may bind ONLY to
    // the FIRST claimable `ready` outbox row for this sandbox, never jumping
    // over an earlier claimable barrier (such as `ActivateVm` before
    // `ApplyFilePolicy`).
    let Some((outbox_id, action, _)) = select_claimable_in_conn(
        transaction,
        active_host_epoch,
        &world,
        Some(expected_action.command.command().sandbox()),
        false,
        None,
    )?
    else {
        return Ok(None);
    };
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
    if !same_binding {
        return Ok(None);
    }
    let mut sw_mut = (Vec::new(), 0_u64);
    let Some(input) = check_action_claimable(
        transaction,
        active_host_epoch,
        &world,
        &action,
        true,
        Some(&mut sw_mut),
    )?
    else {
        return Ok(None);
    };
    transaction.note_dirty_source_work(&sw_mut.0, sw_mut.1);
    super::storage::apply(transaction, namespace, input)?;
    let before_outbox = transaction.total_changes();
    let changed = transaction.execute(
        "UPDATE outbox SET dispatch_state='dispatched' WHERE id=?1 AND dispatch_state='ready'",
        [outbox_id],
    )?;
    if changed != 1 {
        return Err(JournalError::Conflict);
    }
    let outbox_delta = transaction.total_changes().saturating_sub(before_outbox);
    transaction.note_touched_sandbox(action.identity.sandbox.as_str());
    transaction.note_tracked_changes(outbox_delta);
    transaction.note_non_inbox_changes(outbox_delta);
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

#[allow(
    clippy::too_many_arguments,
    reason = "read-only preview takes simulated world and exclusion slices without touching writer state"
)]
pub(super) fn preview_ready_stutter_action_in_conn(
    tx: &rusqlite::Connection,
    namespace: &str,
    active_host_epoch: Option<&crate::capture::HostEpochObservation>,
    sandbox: core::SandboxId,
    simulated_world: &core::World,
    excluded_outbox_ids: &[i64],
    excluded_commands: &[core::EffectId],
    has_branch_freeze: bool,
) -> Result<Option<PreviewStutterAction>, JournalError> {
    let sandbox_str = super::identity::sandbox_id(namespace, sandbox)?;
    let rows = {
        let mut query = tx.prepare(
            "SELECT id, action_json FROM outbox WHERE sandbox_id=?1 AND dispatch_state='ready' ORDER BY id",
        )?;
        query
            .query_map([sandbox_str.as_str()], |row| {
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
        if check_action_claimable(tx, active_host_epoch, simulated_world, &action, false, None)?
            .is_some()
        {
            return Ok(Some((Some(id), action, has_branch_freeze)));
        }
    }
    preview_speculative_stutter_action_in_conn(
        tx,
        namespace,
        active_host_epoch,
        sandbox,
        simulated_world,
        excluded_commands,
        has_branch_freeze,
    )
}

fn speculative_action_for_effect(
    namespace: &str,
    sandbox: core::SandboxId,
    record: &core::SandboxRecord,
    operation: core::Operation,
    effect: &core::EffectId,
) -> Result<WorkAction<core::EffectId>, JournalError> {
    let generation = match effect.command() {
        core::Command::PrepareVm { generation, .. }
        | core::Command::AbortPrepare { generation, .. }
        | core::Command::ConfigureNetwork { generation, .. }
        | core::Command::ApplyFilePolicy { generation, .. }
        | core::Command::ActivateVm { generation, .. }
        | core::Command::FreezeVm { generation, .. }
        | core::Command::SealSnapshot { generation, .. }
        | core::Command::CommitSnapshot { generation, .. }
        | core::Command::StopVm { generation, .. }
        | core::Command::CleanupVm { generation, .. }
        | core::Command::CleanupSlot { generation, .. } => *generation,
        core::Command::InstallFence { .. } => record.generation,
    };
    Ok(WorkAction {
        identity: sandproof_protocol::ActionIdentity {
            protocol_version: sandproof_protocol::PROTOCOL_VERSION,
            owner: super::identity::owner_id(record.owner)?,
            sandbox: super::identity::sandbox_id(namespace, sandbox)?,
            operation: super::identity::operation_id(
                namespace,
                core::OperationKey {
                    sandbox,
                    operation: operation.id,
                },
            )?,
            epoch: effect.command().epoch().unwrap_or(record.epoch),
            generation,
            logical_action: sandproof_protocol::LogicalActionId::try_from("speculative-0")?,
            attempt: effect.attempt,
            resource: super::identity::resource(namespace, effect.command())?,
        },
        command: effect.clone(),
    })
}

fn speculative_command_preconditions_met(
    simulated_world: &core::World,
    sandbox: core::SandboxId,
    record: &core::SandboxRecord,
    command: &core::Command,
) -> bool {
    match command {
        core::Command::CleanupVm { .. } => true,
        core::Command::CleanupSlot { .. } => simulated_world
            .resource_index(sandbox)
            .vms
            .iter()
            .all(|vm| {
                simulated_world
                    .vm_record(*vm)
                    .is_some_and(|row| row.status == core::VmStatus::Reclaimed)
            }),
        core::Command::ConfigureNetwork {
            policy: core::NetworkPolicy::DenyAll,
            ..
        } => record
            .current_vm
            .and_then(|vm| simulated_world.vm_record(vm))
            .is_some_and(|row| row.status == core::VmStatus::Prepared),
        // On Resume (`restore.rs:observe_running_file_policy`), `ApplyFilePolicy`
        // strictly requires `LoadedSnapshotState::Running` (i.e. AFTER `ActivateVm`
        // completes and transitions `VmStatus::Prepared -> VmStatus::Executing`).
        core::Command::ApplyFilePolicy { .. } => record
            .current_vm
            .and_then(|vm| simulated_world.vm_record(vm))
            .is_some_and(|row| row.status == core::VmStatus::Executing),
        _ => false,
    }
}

fn preview_speculative_stutter_action_in_conn(
    tx: &rusqlite::Connection,
    namespace: &str,
    active_host_epoch: Option<&crate::capture::HostEpochObservation>,
    sandbox: core::SandboxId,
    simulated_world: &core::World,
    excluded_commands: &[core::EffectId],
    has_branch_freeze: bool,
) -> Result<Option<PreviewStutterAction>, JournalError> {
    let Some(record) = simulated_world.sandbox_record(sandbox) else {
        return Ok(None);
    };
    let Some(operation) = record.current_operation else {
        return Ok(None);
    };
    // `simulated_world.effect_ids()` is stored as a prepended cons-list (newest
    // first), so `.iter().rev()` matches `identity::new_actions` and SQLite
    // `outbox ORDER BY id` exact FIFO enqueue order (`worker::prepare_resources`
    // enqueues `ConfigureNetwork -> ActivateVm -> ApplyFilePolicy`). Stop at the
    // FIRST claimable `Committed` effect for `sandbox`: never jump over an
    // earlier claimable barrier (such as `ActivateVm`, `PrepareVm`,
    // `ConfigureNetwork(Ipv4)`, `StopVm`, `SealSnapshot`, or `CommitSnapshot`).
    for effect in simulated_world.effect_ids().iter().rev() {
        if effect.command().sandbox() != sandbox || excluded_commands.contains(effect) {
            continue;
        }
        if simulated_world.effect_status(effect) != Some(core::EffectStatus::Committed) {
            continue;
        }
        let action = speculative_action_for_effect(namespace, sandbox, record, operation, effect)?;
        if check_action_claimable(tx, active_host_epoch, simulated_world, &action, false, None)?
            .is_none()
        {
            continue;
        }
        if speculative_command_preconditions_met(simulated_world, sandbox, record, effect.command())
        {
            return Ok(Some((None, action, has_branch_freeze)));
        }
        return Ok(None);
    }
    Ok(None)
}

fn fold_pending_credential_in_tx(
    tx: &transaction::WorldTransaction<'_>,
    namespace: &str,
    cred: &PendingDataCredential,
) -> Result<bool, JournalError> {
    let sandbox = cred.key.sandbox;
    let stored_options = admission::read_create_options(tx, namespace, sandbox)
        .map_err(|_| JournalError::UnresolvedAction)?;
    if stored_options != cred.options {
        return Err(JournalError::UnresolvedAction);
    }
    let world = tx.world();
    if world.sandbox_record(sandbox).is_none_or(|record| {
        record.generation != cred.generation
            || record
                .current_operation
                .is_none_or(|operation| operation.id != cred.key.operation)
    }) {
        return Err(JournalError::UnresolvedAction);
    }
    let inbox = super::lifecycle_inbox::codec::load(tx)?;
    let target = super::lifecycle_inbox::lifecycle_launch_target_in_conn(
        tx,
        &world,
        namespace,
        inbox.as_ref(),
        cred.key,
    )?;
    if target != cred.launch_target {
        return Err(JournalError::UnresolvedAction);
    }
    match super::data_credentials::snapshot(tx, &world, namespace, sandbox, true)? {
        Some((stored_generation, stored))
            if stored_generation == cred.generation && stored == cred.digest =>
        {
            Ok(false)
        }
        None if cred.unclaimed => {
            match super::data_credentials::register_in_tx(
                tx,
                namespace,
                sandbox,
                cred.generation,
                cred.digest,
            )? {
                super::data_credentials::RegisterInTxOutcome::Inserted => Ok(true),
                super::data_credentials::RegisterInTxOutcome::Idempotent => Ok(false),
                super::data_credentials::RegisterInTxOutcome::NeedsPoison => {
                    Err(JournalError::CredentialIndexPoisoned)
                }
            }
        }
        Some(_) | None => Err(JournalError::UnresolvedAction),
    }
}

/// Core stuttering-batch execution inside an already-open `WorldTransaction`.
/// Does NOT call `tx.commit()`; returns `(outcome, should_commit)` so both
/// single-tx `ControllerJournal::flush_stutter_batch_and_advance` and
/// multi-participant `GroupCommitJournal` share the exact same logic.
#[allow(clippy::too_many_lines)]
pub(super) fn flush_stutter_batch_and_advance_in_tx<E>(
    tx: &transaction::WorldTransaction<'_>,
    namespace: &str,
    active_host_epoch: Option<&crate::capture::HostEpochObservation>,
    request: &FlushStutterRequest<'_, E>,
) -> Result<(WorkflowBatchOutcome, bool), JournalError>
where
    E: HostEvidence + Serialize + DeserializeOwned + PartialEq,
{
    let effective_slot_release_ctx = match request.slot_release_ctx {
        Some(ctx)
            if !bounded::host_slot_release_pinned_in_conn(
                tx,
                &tx.world(),
                namespace,
                request.sandbox,
            )? =>
        {
            Some(ctx)
        }
        Some(_) | None => None,
    };
    let part_input_start = super::allocators::input_high_water(tx)?;
    let policy = super::checkpoint::config(tx)?;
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
    if let Some(cred) = request.pending_credential
        && fold_pending_credential_in_tx(tx, namespace, cred)?
    {
        progressed = true;
    }

    let mut tx_inputs = 0_u64;
    let mut tx_bytes = 0_u64;
    let mut stop_after_commit = false;

    if let Some(receipt) = request.preceding_receipt {
        match complete_in_tx(tx, namespace, receipt) {
            Ok((_, changed)) => {
                if changed {
                    let (c, b) = current_tx_input_usage_since(tx, part_input_start)?;
                    tx_inputs = c;
                    tx_bytes = b;
                    progressed = true;
                }
                if !matches!(receipt.outcome, WorkOutcome::ObservedSuccess(_)) {
                    stop_after_commit = true;
                }
            }
            Err(JournalError::ObsoleteReceipt)
                if is_late_terminal_activation_obsolete(tx, request.sandbox, receipt)? => {}
            Err(error) => return Err(error),
        }
    }

    if !stop_after_commit {
        for item in request.batch {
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
                            stop_after_commit = true;
                            break;
                        }
                        apply_in_tx(tx, namespace, *input)?;
                        let (c, b) = current_tx_input_usage_since(tx, part_input_start)?;
                        tx_inputs = c;
                        tx_bytes = b;
                        progressed = true;
                        if is_paused_pub {
                            return Ok((
                                WorkflowBatchOutcome::PausedCommitted { committed: true },
                                true,
                            ));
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
            let rebound_receipt: Option<WorkReceipt<E>> = if let Some(outbox_id) = item.outbox_id {
                if !claim_exact_in_tx(tx, namespace, active_host_epoch, outbox_id, &item.action)? {
                    stop_after_commit = true;
                    break;
                }
                None
            } else {
                let Some(claimed) =
                    claim_matching_ready_in_tx(tx, namespace, active_host_epoch, &item.action)?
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
            let (_, changed) = complete_in_tx(tx, namespace, receipt_to_complete)?;
            let (c, b) = current_tx_input_usage_since(tx, part_input_start)?;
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
        return Ok((
            WorkflowBatchOutcome::FlushedMidBatch {
                progressed,
                committed: progressed,
            },
            progressed,
        ));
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
                    return Ok((
                        WorkflowBatchOutcome::FlushedMidBatch {
                            progressed,
                            committed: progressed,
                        },
                        progressed,
                    ));
                }
                apply_in_tx(tx, namespace, *input)?;
                let (c, b) = current_tx_input_usage_since(tx, part_input_start)?;
                tx_inputs = c;
                tx_bytes = b;
                progressed = true;
                if is_paused_pub {
                    return Ok((
                        WorkflowBatchOutcome::PausedCommitted { committed: true },
                        true,
                    ));
                }
            }
            core::workflow::WorkflowStep::PublishRunning => {
                let Some(started_at_ms) = request.publish_running_ms else {
                    return Ok((
                        WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed: progressed,
                        },
                        progressed,
                    ));
                };
                if !tx_has_input_room(
                    tx_inputs,
                    tx_bytes,
                    1,
                    max_inputs,
                    max_bytes,
                    max_single_input_bytes,
                ) {
                    return Ok((
                        WorkflowBatchOutcome::FlushedMidBatch {
                            progressed,
                            committed: progressed,
                        },
                        progressed,
                    ));
                }
                admission::publish_running_in_tx(tx, namespace, request.sandbox, started_at_ms)?;
                let (c, b) = current_tx_input_usage_since(tx, part_input_start)?;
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
                    tx,
                    active_host_epoch,
                    &world,
                    Some(request.sandbox),
                    false,
                    None,
                )?;
                let Some((_, next_action, _)) = peeked else {
                    return Ok((
                        WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed: progressed,
                        },
                        progressed,
                    ));
                };
                let Some(row) = world.sandbox_record(request.sandbox) else {
                    return Ok((
                        WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed: progressed,
                        },
                        progressed,
                    ));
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
                        return Ok((
                            WorkflowBatchOutcome::FlushedMidBatch {
                                progressed: true,
                                committed: true,
                            },
                            true,
                        ));
                    }
                    ClaimTransition::FlushCurrentBatch => {
                        return Ok((
                            WorkflowBatchOutcome::FlushedMidBatch {
                                progressed,
                                committed: progressed,
                            },
                            progressed,
                        ));
                    }
                    ClaimTransition::StopBlocked => {
                        return Ok((
                            WorkflowBatchOutcome::Blocked {
                                progressed,
                                committed: progressed,
                            },
                            progressed,
                        ));
                    }
                    ClaimTransition::CommitNextBarrier => {}
                }
                let Some(action) =
                    claim_next_in_tx(tx, namespace, active_host_epoch, Some(request.sandbox))?
                else {
                    return Ok((
                        WorkflowBatchOutcome::Blocked {
                            progressed,
                            committed: progressed,
                        },
                        progressed,
                    ));
                };
                return Ok((
                    WorkflowBatchOutcome::Claimed {
                        action: Box::new(action),
                        committed: true,
                    },
                    true,
                ));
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
                    bounded::begin_host_slot_release_in_tx(tx, ctx)?;
                    slot_release_began = true;
                }
                let should_commit = progressed || slot_release_began;
                return Ok((
                    WorkflowBatchOutcome::Complete {
                        progressed,
                        slot_release_began,
                        committed: should_commit,
                    },
                    should_commit,
                ));
            }
            core::workflow::WorkflowStep::Blocked => {
                return Ok((
                    WorkflowBatchOutcome::Blocked {
                        progressed,
                        committed: progressed,
                    },
                    progressed,
                ));
            }
        }
    }
}
