//! Pure stuttering-equivalence barrier classification and batch-flush decisions
//! for transaction fusion inside `advance_current_workflow`.
//!
//! All functions in this module are pure, deterministic, I/O-free, and avoid
//! closures or dynamic dispatch so they stay directly extractable with Aeneas.

use sandbox_controller_core as core;

/// Classification of a `core::Command` with respect to whether its dispatch
/// requires a durable `SQLite` commit barrier before physical host execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum CommandBarrierClass {
    /// Must commit `ready -> dispatched` in `SQLite` before calling the host.
    MustCommitBeforeExecute,
    /// Idempotent stuttering step eligible to execute in a coalesced batch
    /// and commit atomically with the next barrier or turn-end commit.
    CoalesceStutteringStep,
    /// Invalid command/phase/terminal/capture combination; never coalesce.
    RejectInvalid,
}

/// Decision for whether to keep accumulating a stuttering step in the current
/// in-memory batch or flush the accumulated batch through a durable commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum StutterBatchFlushDecision {
    AccumulateInBatch,
    FlushAndCommitBarrier,
}

/// Pure transition decision at `WorkflowStep::Claim` inside
/// `flush_stutter_batch_and_advance`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum WorkflowBatchTransitionDecision {
    CoalesceNextStutter,
    CommitNextBarrier,
    FlushCurrentBatch,
    StopBlocked,
}

/// Classify a command's barrier requirement from the current durable sandbox
/// state (`phase`, `sandbox_terminal`, and optional `capture_commit`).
#[allow(clippy::too_many_lines)]
pub(crate) fn classify_command_barrier(
    command: &core::Command,
    phase: core::Phase,
    sandbox_terminal: bool,
    capture_commit: Option<core::capture::CaptureCommit>,
) -> CommandBarrierClass {
    match command {
        core::Command::InstallFence {
            terminal: false, ..
        } => {
            if !sandbox_terminal && matches!(phase, core::Phase::Starting | core::Phase::Pausing) {
                CommandBarrierClass::CoalesceStutteringStep
            } else if sandbox_terminal && matches!(phase, core::Phase::Revoking) {
                CommandBarrierClass::MustCommitBeforeExecute
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::InstallFence { terminal: true, .. } => {
            if sandbox_terminal && matches!(phase, core::Phase::Revoking) {
                CommandBarrierClass::CoalesceStutteringStep
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::PrepareVm { .. }
        | core::Command::ConfigureNetwork {
            policy: core::NetworkPolicy::Ipv4 { .. },
            ..
        } => {
            if !sandbox_terminal && matches!(phase, core::Phase::Starting) {
                CommandBarrierClass::MustCommitBeforeExecute
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::ConfigureNetwork {
            policy: core::NetworkPolicy::DenyAll,
            ..
        }
        | core::Command::ApplyFilePolicy { .. } => {
            if !sandbox_terminal && matches!(phase, core::Phase::Starting) {
                CommandBarrierClass::CoalesceStutteringStep
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::ConfigureNetwork {
            policy: core::NetworkPolicy::StaticAllowlist(_),
            ..
        } => CommandBarrierClass::RejectInvalid,
        core::Command::ActivateVm { .. } => {
            if !sandbox_terminal && matches!(phase, core::Phase::Starting | core::Phase::Pausing) {
                CommandBarrierClass::MustCommitBeforeExecute
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::FreezeVm { .. } => {
            if !sandbox_terminal
                && matches!(phase, core::Phase::Pausing)
                && !matches!(
                    capture_commit,
                    Some(core::capture::CaptureCommit::Registered)
                )
            {
                CommandBarrierClass::CoalesceStutteringStep
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::SealSnapshot { .. } | core::Command::CommitSnapshot { .. } => {
            if !sandbox_terminal
                && matches!(phase, core::Phase::Pausing)
                && !matches!(
                    capture_commit,
                    Some(core::capture::CaptureCommit::Registered)
                )
            {
                CommandBarrierClass::MustCommitBeforeExecute
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::StopVm { .. } => {
            if (sandbox_terminal && matches!(phase, core::Phase::Revoking))
                || (!sandbox_terminal
                    && matches!(phase, core::Phase::Pausing)
                    && matches!(
                        capture_commit,
                        Some(core::capture::CaptureCommit::Registered)
                    ))
            {
                CommandBarrierClass::MustCommitBeforeExecute
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::AbortPrepare { .. } => {
            if sandbox_terminal && matches!(phase, core::Phase::Revoking) {
                CommandBarrierClass::MustCommitBeforeExecute
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
        core::Command::CleanupVm { .. } | core::Command::CleanupSlot { .. } => {
            if (!sandbox_terminal
                && matches!(phase, core::Phase::Paused)
                && matches!(
                    capture_commit,
                    Some(core::capture::CaptureCommit::Registered)
                ))
                || (sandbox_terminal
                    && matches!(phase, core::Phase::Revoking | core::Phase::Destroyed))
            {
                CommandBarrierClass::CoalesceStutteringStep
            } else {
                CommandBarrierClass::RejectInvalid
            }
        }
    }
}

/// Decide whether the next step can accumulate into the current stuttering
/// batch or must trigger a durable transaction commit barrier.
#[allow(clippy::fn_params_excessive_bools)]
pub(crate) fn decide_stutter_batch_flush(
    barrier: CommandBarrierClass,
    is_publication_or_end: bool,
    has_branch_freeze: bool,
    pending_inputs: u64,
    next_input_cost: u64,
    max_transaction_inputs: u64,
) -> StutterBatchFlushDecision {
    match barrier {
        CommandBarrierClass::CoalesceStutteringStep => {
            if is_publication_or_end || has_branch_freeze {
                return StutterBatchFlushDecision::FlushAndCommitBarrier;
            }
        }
        CommandBarrierClass::MustCommitBeforeExecute | CommandBarrierClass::RejectInvalid => {
            return StutterBatchFlushDecision::FlushAndCommitBarrier;
        }
    }
    match pending_inputs.checked_add(next_input_cost) {
        Some(total) if total <= max_transaction_inputs => {
            StutterBatchFlushDecision::AccumulateInBatch
        }
        Some(_) | None => StutterBatchFlushDecision::FlushAndCommitBarrier,
    }
}

/// Decide whether a `WorkflowStep::Claim` inside `flush_stutter_batch_and_advance`
/// should yield to coalesce the next stuttering step, commit the next barrier,
/// flush the current batch, or stop blocked.
///
/// Pre-commit `FreezeVm` (`is_freeze_vm == true`) and any step before progress
/// was recorded (`!progressed`) always commit `Dispatched` before host execution.
#[allow(clippy::fn_params_excessive_bools)]
pub(crate) fn decide_workflow_batch_transition(
    next_barrier_class: CommandBarrierClass,
    is_freeze_vm: bool,
    allow_claim_next: bool,
    has_input_room: bool,
    progressed: bool,
    batch_len: u64,
    max_batch_steps: u64,
) -> WorkflowBatchTransitionDecision {
    match next_barrier_class {
        CommandBarrierClass::RejectInvalid => WorkflowBatchTransitionDecision::StopBlocked,
        CommandBarrierClass::CoalesceStutteringStep
        | CommandBarrierClass::MustCommitBeforeExecute => {
            if !allow_claim_next {
                if progressed {
                    WorkflowBatchTransitionDecision::FlushCurrentBatch
                } else {
                    WorkflowBatchTransitionDecision::StopBlocked
                }
            } else if !has_input_room {
                WorkflowBatchTransitionDecision::FlushCurrentBatch
            } else {
                match next_barrier_class {
                    CommandBarrierClass::CoalesceStutteringStep => {
                        if !progressed || is_freeze_vm {
                            WorkflowBatchTransitionDecision::CommitNextBarrier
                        } else if batch_len < max_batch_steps {
                            WorkflowBatchTransitionDecision::CoalesceNextStutter
                        } else {
                            WorkflowBatchTransitionDecision::FlushCurrentBatch
                        }
                    }
                    CommandBarrierClass::MustCommitBeforeExecute => {
                        WorkflowBatchTransitionDecision::CommitNextBarrier
                    }
                    CommandBarrierClass::RejectInvalid => {
                        WorkflowBatchTransitionDecision::StopBlocked
                    }
                }
            }
        }
    }
}

/// Return `true` only when capture-end and original-continue polling applies.
#[must_use]
pub(crate) fn should_poll_capture_ends(phase: core::Phase, sandbox_terminal: bool) -> bool {
    !sandbox_terminal && matches!(phase, core::Phase::Pausing)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sandbox_controller_core::{
        Command, FilePolicyRef, FsId, ManifestDigest, NetSlotId, NetworkPolicy, PolicyDigest,
        SandboxId, SnapshotId, SnapshotManifestRef, VmId, capture::CaptureCommit,
    };

    const ALL_PHASES: [core::Phase; 6] = [
        core::Phase::Starting,
        core::Phase::Running,
        core::Phase::Pausing,
        core::Phase::Paused,
        core::Phase::Revoking,
        core::Phase::Destroyed,
    ];

    const ALL_COMMITS: [Option<CaptureCommit>; 4] = [
        None,
        Some(CaptureCommit::NotRegistered),
        Some(CaptureCommit::Unknown),
        Some(CaptureCommit::Registered),
    ];

    #[allow(clippy::too_many_lines)]
    fn sample_commands() -> Vec<Command> {
        let sandbox = SandboxId(1);
        let vm = VmId(2);
        let slot = NetSlotId(3);
        let workspace = FsId(4);
        let snapshot = SnapshotId(5);
        let manifest = SnapshotManifestRef {
            digest: ManifestDigest(6),
        };
        let generation = 1;
        let epoch = 1;
        let policy = FilePolicyRef {
            digest: PolicyDigest(7),
        };
        vec![
            Command::InstallFence {
                sandbox,
                epoch,
                terminal: false,
            },
            Command::InstallFence {
                sandbox,
                epoch,
                terminal: true,
            },
            Command::PrepareVm {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                source: None,
            },
            Command::ConfigureNetwork {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                policy: NetworkPolicy::DenyAll,
            },
            Command::ConfigureNetwork {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                policy: NetworkPolicy::Ipv4 {
                    internet_access: true,
                    allow_out: vec![],
                    deny_out: vec![],
                },
            },
            Command::ConfigureNetwork {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
                policy: NetworkPolicy::StaticAllowlist(vec![]),
            },
            Command::ApplyFilePolicy {
                sandbox,
                epoch,
                generation,
                workspace,
                policy,
            },
            Command::ActivateVm {
                sandbox,
                epoch,
                generation,
                vm,
            },
            Command::FreezeVm {
                sandbox,
                epoch,
                generation,
                vm,
            },
            Command::SealSnapshot {
                sandbox,
                epoch,
                generation,
                vm,
                workspace,
                snapshot,
                manifest,
            },
            Command::CommitSnapshot {
                sandbox,
                epoch,
                generation,
                snapshot,
                manifest,
            },
            Command::StopVm {
                sandbox,
                epoch,
                generation,
                vm,
            },
            Command::AbortPrepare {
                sandbox,
                epoch,
                generation,
                vm,
                slot,
            },
            Command::CleanupVm {
                sandbox,
                generation,
                vm,
            },
            Command::CleanupSlot {
                sandbox,
                generation,
                slot,
            },
        ]
    }

    fn expected_class(
        cmd: &Command,
        phase: core::Phase,
        terminal: bool,
        capture_commit: Option<CaptureCommit>,
    ) -> CommandBarrierClass {
        let registered = matches!(capture_commit, Some(CaptureCommit::Registered));
        match cmd {
            Command::InstallFence {
                terminal: false, ..
            } => {
                if !terminal && matches!(phase, core::Phase::Starting | core::Phase::Pausing) {
                    CommandBarrierClass::CoalesceStutteringStep
                } else if terminal && phase == core::Phase::Revoking {
                    CommandBarrierClass::MustCommitBeforeExecute
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::InstallFence { terminal: true, .. } => {
                if terminal && phase == core::Phase::Revoking {
                    CommandBarrierClass::CoalesceStutteringStep
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::PrepareVm { .. }
            | Command::ConfigureNetwork {
                policy: NetworkPolicy::Ipv4 { .. },
                ..
            } => {
                if !terminal && phase == core::Phase::Starting {
                    CommandBarrierClass::MustCommitBeforeExecute
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::ConfigureNetwork {
                policy: NetworkPolicy::DenyAll,
                ..
            }
            | Command::ApplyFilePolicy { .. } => {
                if !terminal && phase == core::Phase::Starting {
                    CommandBarrierClass::CoalesceStutteringStep
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::ConfigureNetwork {
                policy: NetworkPolicy::StaticAllowlist(_),
                ..
            } => CommandBarrierClass::RejectInvalid,
            Command::ActivateVm { .. } => {
                if !terminal && matches!(phase, core::Phase::Starting | core::Phase::Pausing) {
                    CommandBarrierClass::MustCommitBeforeExecute
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::FreezeVm { .. } => {
                if !terminal && phase == core::Phase::Pausing && !registered {
                    CommandBarrierClass::CoalesceStutteringStep
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::SealSnapshot { .. } | Command::CommitSnapshot { .. } => {
                if !terminal && phase == core::Phase::Pausing && !registered {
                    CommandBarrierClass::MustCommitBeforeExecute
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::StopVm { .. } => {
                if (terminal && phase == core::Phase::Revoking)
                    || (!terminal && phase == core::Phase::Pausing && registered)
                {
                    CommandBarrierClass::MustCommitBeforeExecute
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::AbortPrepare { .. } => {
                if terminal && phase == core::Phase::Revoking {
                    CommandBarrierClass::MustCommitBeforeExecute
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
            Command::CleanupVm { .. } | Command::CleanupSlot { .. } => {
                if (!terminal && phase == core::Phase::Paused && registered)
                    || (terminal && matches!(phase, core::Phase::Revoking | core::Phase::Destroyed))
                {
                    CommandBarrierClass::CoalesceStutteringStep
                } else {
                    CommandBarrierClass::RejectInvalid
                }
            }
        }
    }

    #[test]
    fn classify_command_barrier_exhaustive() {
        for cmd in &sample_commands() {
            for phase in ALL_PHASES {
                for terminal in [false, true] {
                    for commit in ALL_COMMITS {
                        assert_eq!(
                            classify_command_barrier(cmd, phase, terminal, commit),
                            expected_class(cmd, phase, terminal, commit),
                            "cmd={cmd:?} phase={phase:?} terminal={terminal} commit={commit:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn decide_stutter_batch_flush_matrix_and_overflow() {
        let barriers = [
            CommandBarrierClass::MustCommitBeforeExecute,
            CommandBarrierClass::CoalesceStutteringStep,
            CommandBarrierClass::RejectInvalid,
        ];
        for barrier in barriers {
            for is_pub in [false, true] {
                for has_branch in [false, true] {
                    for (pending, cost, max) in [
                        (0_u64, 3_u64, 4_u64),
                        (1, 3, 4),
                        (2, 3, 4),
                        (13, 3, 16),
                        (14, 3, 16),
                        (u64::MAX, 1, u64::MAX),
                        (u64::MAX - 2, 3, u64::MAX),
                    ] {
                        let expected =
                            if matches!(barrier, CommandBarrierClass::CoalesceStutteringStep)
                                && !is_pub
                                && !has_branch
                                && pending.checked_add(cost).is_some_and(|total| total <= max)
                            {
                                StutterBatchFlushDecision::AccumulateInBatch
                            } else {
                                StutterBatchFlushDecision::FlushAndCommitBarrier
                            };
                        assert_eq!(
                            decide_stutter_batch_flush(
                                barrier, is_pub, has_branch, pending, cost, max,
                            ),
                            expected
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn should_poll_capture_ends_exhaustive() {
        for phase in ALL_PHASES {
            for terminal in [false, true] {
                assert_eq!(
                    should_poll_capture_ends(phase, terminal),
                    !terminal && phase == core::Phase::Pausing
                );
            }
        }
    }

    #[test]
    fn decide_workflow_batch_transition_exhaustive() {
        let barriers = [
            CommandBarrierClass::RejectInvalid,
            CommandBarrierClass::CoalesceStutteringStep,
            CommandBarrierClass::MustCommitBeforeExecute,
        ];
        for barrier in barriers {
            for is_freeze_vm in [false, true] {
                for allow_claim_next in [false, true] {
                    for has_input_room in [false, true] {
                        for progressed in [false, true] {
                            for (batch_len, max_batch_steps) in
                                [(0_u64, 4_u64), (3, 4), (4, 4), (5, 4)]
                            {
                                let expected = match barrier {
                                    CommandBarrierClass::RejectInvalid => {
                                        WorkflowBatchTransitionDecision::StopBlocked
                                    }
                                    CommandBarrierClass::CoalesceStutteringStep
                                    | CommandBarrierClass::MustCommitBeforeExecute => {
                                        if !allow_claim_next {
                                            if progressed {
                                                WorkflowBatchTransitionDecision::FlushCurrentBatch
                                            } else {
                                                WorkflowBatchTransitionDecision::StopBlocked
                                            }
                                        } else if !has_input_room {
                                            WorkflowBatchTransitionDecision::FlushCurrentBatch
                                        } else if matches!(
                                            barrier,
                                            CommandBarrierClass::CoalesceStutteringStep
                                        ) {
                                            if !progressed || is_freeze_vm {
                                                WorkflowBatchTransitionDecision::CommitNextBarrier
                                            } else if batch_len < max_batch_steps {
                                                WorkflowBatchTransitionDecision::CoalesceNextStutter
                                            } else {
                                                WorkflowBatchTransitionDecision::FlushCurrentBatch
                                            }
                                        } else {
                                            WorkflowBatchTransitionDecision::CommitNextBarrier
                                        }
                                    }
                                };
                                assert_eq!(
                                    decide_workflow_batch_transition(
                                        barrier,
                                        is_freeze_vm,
                                        allow_claim_next,
                                        has_input_room,
                                        progressed,
                                        batch_len,
                                        max_batch_steps,
                                    ),
                                    expected,
                                    "barrier={barrier:?} freeze={is_freeze_vm} allow={allow_claim_next} room={has_input_room} prog={progressed} len={batch_len}/{max_batch_steps}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
