//! Deterministic crash-injection matrix covering all 12 `core::Command`
//! variants (`BeforeCommand` / `AfterCommand`) plus the two `host_slot`
//! release boundaries (`AfterBeginRelease` / `BeforeConfirmRelease`) with
//! real `SQLite` close/reopen and cold-start inventory contract checks.
#[allow(
    dead_code,
    reason = "shared original application fixture serves several executables"
)]
#[path = "support/lifecycle_application.rs"]
mod local;

use local::fixture::{State, TestClock, TestEpoch, TestHost};
use sandbox_controller_core::{self as core, maintenance::slots::HostSlotPhase};
use sandproof_controller_service::{
    ControllerJournal, CrashInjector, CrashPoint, HostEvidence, HostSlotContext, JournalError,
    NeverCrash, WorkerTransportError,
    application::{
        ApplicationConfig, ApplicationError, Clock, ControllerApplication, DataRelay, HostCapacity,
        HostSlots, LaunchConfiguration, TemplateArtifacts, WorkEvidence, WorkExecution,
        WorkRecovery, host_slot_requires_launch_options,
    },
    capture::{
        CaptureMaterialRetirementRequest, CaptureRequestEndObservation, CaptureRequestEndOutcome,
        CaptureWorkerBinding, CommittedCaptureExpectation, FullCaptureLaunchPermit,
        FullCaptureResult, FullCaptureWorkRequest, MaterialRetirementObservation,
        MaterialRetirementPermit, OriginalContinueExitObservation, OriginalContinueWorkRequest,
        PauseWorkRequest, PreparedFullCapture, RawSourceObservation, RestoreActivationPermit,
        RestoreCandidateExitObservation, RestoreWorkRequest, SourceObservationRequirement,
        SourceProcessIdentity,
    },
    physical_storage::{PhysicalPool, PhysicalStorageProfile},
    template_registry::CandidateVerification,
    templates::TemplateBinding,
};
use sandproof_protocol::{
    ResourceEvidence, ResourceRef, WorkAction, WorkOutcome, WorkReceipt,
    lifecycle::{
        AcceptedLifecycleIntent, ContentDigest, ExpectedSession, LifecycleOperation,
        VmCompatibility, WritableDrive,
    },
};
use sha2::{Digest as _, Sha256};
use std::{
    path::Path,
    sync::{Arc, Mutex, atomic::AtomicI64},
};

const PAYLOAD: &[u8] = b"verinest-deterministic-crash-matrix-payload-v1";
const MANIFEST_DIGEST: [u8; 32] = [88; 32];
const NAMESPACE: &str = "0123456789abcdef";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CommandCut {
    OpenFence,
    PrepareVm,
    ConfigureNetwork,
    ApplyFilePolicy,
    ActivateVm,
    FreezeVm,
    SealSnapshot,
    CommitSnapshot,
    PostCommitStopVm,
    PostCommitCleanupVm,
    PostCommitCleanupSlot,
    AbortPrepare,
    TerminalFence,
    TerminalStopVm,
    TerminalCleanupVm,
    TerminalCleanupSlot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CutPoint {
    BeforeCommand(CommandCut),
    AfterCommand(CommandCut),
    HostSlotAfterBeginRelease,
    HostSlotBeforeConfirmRelease,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct MatrixEvidence {
    resource: ResourceRef,
    command: core::Command,
    source: Option<SourceProcessIdentity>,
}

impl ResourceEvidence for MatrixEvidence {
    fn resource(&self) -> &ResourceRef {
        &self.resource
    }
}

impl HostEvidence for MatrixEvidence {
    fn validates(&self, command: &core::Command) -> bool {
        &self.command == command
    }

    fn source_process_identity(
        &self,
        command: &core::Command,
        resource: &ResourceRef,
    ) -> Option<SourceProcessIdentity> {
        (self.command == *command
            && self.resource == *resource
            && matches!(
                command,
                core::Command::PrepareVm { .. } | core::Command::ActivateVm { .. }
            ))
        .then(|| self.source.clone())
        .flatten()
    }

    fn capture_manifest_digest(&self, command: &core::Command) -> Option<ContentDigest> {
        (self.command == *command
            && matches!(
                command,
                core::Command::SealSnapshot { .. } | core::Command::CommitSnapshot { .. }
            ))
        .then_some(ContentDigest::from_sha256(MANIFEST_DIGEST))
    }

    fn capture_material_bytes(&self, command: &core::Command) -> Option<u64> {
        self.capture_manifest_digest(command)
            .map(|_| PAYLOAD.len() as u64)
    }
}

/// Unwind marker simulating a hard process abort (`SIGKILL`) directly out of a
/// host call so `advance_current_workflow` cannot execute
/// `flush_preceding_barrier_receipt` and all uncommitted in-memory state
/// (`sim_world`, `batch`, `pending_barrier_receipt`) is discarded.
#[derive(Debug)]
struct AbortUngracefulPanic;

/// Integration hook for W2's `sandbox_runtime::cgroup::clear_in_process_drained_cgroups_for_test()`.
/// Invoked on every simulated restart boundary in this matrix.
fn clear_drained_cgroups_on_restart() {
    #[cfg(target_os = "linux")]
    sandbox_runtime::clear_in_process_drained_cgroups_for_test();
}

#[derive(Default)]
#[allow(clippy::struct_excessive_bools, reason = "physical simulation flags")]
struct MatrixState {
    active_cut: Option<CutPoint>,
    abort_ungraceful: bool,
    cut_fired: bool,
    physical_open_fence: bool,
    physical_terminal_fence: bool,
    physical_prepared: bool,
    physical_networked: bool,
    physical_file_policy: bool,
    physical_activated: bool,
    physical_frozen: bool,
    physical_sealed: bool,
    physical_committed: bool,
    physical_vm_stopped: bool,
    physical_abort_prepared: bool,
    reclaimed_aborted_prepare: bool,
    physical_vm_cleaned: bool,
    physical_slot_closed: bool,
    physical_slot_phase: Option<HostSlotPhase>,
    fail_prepare_for_abort: bool,
    block_cleanup_for: Option<core::SandboxId>,
    reclaim_prepare_calls: usize,
    public_ipv4_ready: bool,
    saw_ipv4_configure_network: bool,
    restore_deny_all_calls: usize,
    plain_exec_deny_all_calls: usize,
    enforce_restore_running_file_policy: bool,
    restore_snapshot_running: bool,
    restore_host_invariant_faults: usize,
    restore_command_order: Vec<&'static str>,
    fail_first_speculative_restore_network_unknown: bool,
    is_fork_prepare: bool,
    fork_claimed_netns: bool,
    fail_first_fork_prepare_unknown: bool,
    fork_continue_calls: usize,
    user_payload_bytes: Vec<u8>,
    sealed_payload_bytes: Option<Vec<u8>>,
    committed_payload_bytes: Option<Vec<u8>>,
}

impl MatrixState {
    fn new(cut: CutPoint) -> Self {
        Self {
            active_cut: Some(cut),
            user_payload_bytes: PAYLOAD.to_vec(),
            ..Self::default()
        }
    }

    fn maybe_abort_ungraceful(&self) -> bool {
        self.abort_ungraceful
    }

    fn take_before(&mut self, cut: CommandCut) -> bool {
        if self.active_cut == Some(CutPoint::BeforeCommand(cut)) {
            self.active_cut = None;
            self.cut_fired = true;
            true
        } else {
            false
        }
    }

    fn take_after(&mut self, cut: CommandCut) -> bool {
        if self.active_cut == Some(CutPoint::AfterCommand(cut)) {
            self.active_cut = None;
            self.cut_fired = true;
            true
        } else {
            false
        }
    }

    fn take_slot_cut(&mut self, cut: CutPoint) -> bool {
        if self.active_cut == Some(cut) {
            self.active_cut = None;
            self.cut_fired = true;
            true
        } else {
            false
        }
    }

    fn mark_command_executed(&mut self, command: &core::Command) {
        match command {
            core::Command::InstallFence {
                terminal: false, ..
            } => self.physical_open_fence = true,
            core::Command::InstallFence { terminal: true, .. } => {
                self.physical_terminal_fence = true;
            }
            core::Command::PrepareVm { .. } => self.physical_prepared = true,
            core::Command::ConfigureNetwork { policy, .. } => {
                if matches!(policy, core::NetworkPolicy::Ipv4 { .. }) {
                    self.saw_ipv4_configure_network = true;
                }
                self.physical_networked = true;
            }
            core::Command::ApplyFilePolicy { .. } => self.physical_file_policy = true,
            core::Command::ActivateVm { .. } => self.physical_activated = true,
            core::Command::FreezeVm { .. } => self.physical_frozen = true,
            core::Command::SealSnapshot { .. } => {
                self.physical_sealed = true;
                self.sealed_payload_bytes = Some(self.user_payload_bytes.clone());
            }
            core::Command::CommitSnapshot { .. } => {
                self.physical_committed = true;
                self.committed_payload_bytes = self.sealed_payload_bytes.clone();
            }
            core::Command::StopVm { .. } => self.physical_vm_stopped = true,
            core::Command::AbortPrepare { .. } => self.physical_abort_prepared = true,
            core::Command::CleanupVm { .. } => self.physical_vm_cleaned = true,
            core::Command::CleanupSlot { .. } => self.physical_slot_closed = true,
        }
    }

    fn is_command_observed(&self, command: &core::Command) -> bool {
        match command {
            core::Command::InstallFence {
                terminal: false, ..
            } => self.physical_open_fence,
            core::Command::InstallFence { terminal: true, .. } => self.physical_terminal_fence,
            core::Command::PrepareVm { .. } => self.physical_prepared,
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::DenyAll,
                ..
            } => self.physical_prepared || self.physical_networked,
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::Ipv4 { .. } | core::NetworkPolicy::StaticAllowlist(_),
                ..
            } => self.physical_networked,
            core::Command::ApplyFilePolicy { .. } => {
                self.physical_prepared || self.physical_file_policy
            }
            core::Command::ActivateVm { .. } => self.physical_activated,
            core::Command::FreezeVm { .. } => self.physical_frozen,
            core::Command::SealSnapshot { .. } => self.physical_sealed,
            core::Command::CommitSnapshot { .. } => self.physical_committed,
            core::Command::StopVm { .. } => self.physical_vm_stopped,
            core::Command::AbortPrepare { .. } => self.physical_abort_prepared,
            core::Command::CleanupVm { .. } => self.physical_vm_cleaned,
            core::Command::CleanupSlot { .. } => self.physical_slot_closed,
        }
    }
}

fn classify_generic_command(command: &core::Command, terminal_phase: bool) -> CommandCut {
    match command {
        core::Command::InstallFence {
            terminal: false, ..
        } => CommandCut::OpenFence,
        core::Command::InstallFence { terminal: true, .. } => CommandCut::TerminalFence,
        core::Command::PrepareVm { .. } => CommandCut::PrepareVm,
        core::Command::ConfigureNetwork { .. } => CommandCut::ConfigureNetwork,
        core::Command::ApplyFilePolicy { .. } => CommandCut::ApplyFilePolicy,
        core::Command::ActivateVm { .. } => CommandCut::ActivateVm,
        core::Command::FreezeVm { .. } => CommandCut::FreezeVm,
        core::Command::SealSnapshot { .. } => CommandCut::SealSnapshot,
        core::Command::CommitSnapshot { .. } => CommandCut::CommitSnapshot,
        core::Command::AbortPrepare { .. } => CommandCut::AbortPrepare,
        core::Command::StopVm { .. } => {
            if terminal_phase {
                CommandCut::TerminalStopVm
            } else {
                CommandCut::PostCommitStopVm
            }
        }
        core::Command::CleanupVm { .. } => {
            if terminal_phase {
                CommandCut::TerminalCleanupVm
            } else {
                CommandCut::PostCommitCleanupVm
            }
        }
        core::Command::CleanupSlot { .. } => {
            if terminal_phase {
                CommandCut::TerminalCleanupSlot
            } else {
                CommandCut::PostCommitCleanupSlot
            }
        }
    }
}

struct MatrixPreparedCapture {
    action: WorkAction<core::EffectId>,
    binding: CaptureWorkerBinding,
    matrix: Arc<Mutex<MatrixState>>,
}

impl PreparedFullCapture<MatrixEvidence> for MatrixPreparedCapture {
    fn binding(&self) -> CaptureWorkerBinding {
        self.binding.clone()
    }

    fn release(
        self: Box<Self>,
        _permit: FullCaptureLaunchPermit,
    ) -> FullCaptureResult<MatrixEvidence> {
        let mut st = self.matrix.lock().unwrap();
        if st.take_before(CommandCut::SealSnapshot) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return FullCaptureResult::UnknownCapture;
        }
        st.mark_command_executed(self.action.command.command());
        if st.take_after(CommandCut::SealSnapshot) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return FullCaptureResult::UnknownCapture;
        }
        FullCaptureResult::Captured(MatrixHost::receipt(&self.action, None))
    }
}

struct MatrixHost {
    base: TestHost,
    matrix: Arc<Mutex<MatrixState>>,
    terminal_mode: bool,
}

impl MatrixHost {
    fn receipt(
        action: &WorkAction<core::EffectId>,
        source: Option<SourceProcessIdentity>,
    ) -> WorkReceipt<MatrixEvidence> {
        WorkReceipt {
            identity: action.identity.clone(),
            outcome: WorkOutcome::ObservedSuccess(MatrixEvidence {
                resource: action.identity.resource.clone(),
                command: action.command.command().clone(),
                source,
            }),
        }
    }
}

impl WorkEvidence for MatrixHost {
    type Evidence = MatrixEvidence;
}

impl WorkExecution for MatrixHost {
    fn propose_lifecycle_full(
        &self,
        pause: &PauseWorkRequest,
        source: &SourceObservationRequirement,
        has_frozen_roster: bool,
    ) -> Result<FullCaptureWorkRequest, ApplicationError> {
        self.base
            .propose_lifecycle_full(pause, source, has_frozen_roster)
    }

    fn prepare_lifecycle_capture_worker(
        &self,
        action: &WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &SourceObservationRequirement,
    ) -> Result<Box<dyn PreparedFullCapture<Self::Evidence>>, ApplicationError> {
        let binding = CaptureWorkerBinding::new(
            SourceProcessIdentity {
                pid: 2235,
                start_time_ticks: 6679,
                boot_id: "fixture-boot".into(),
            },
            ContentDigest::from_sha256([5; 32]),
        )
        .map_err(|_| ApplicationError::Busy)?;
        Ok(Box::new(MatrixPreparedCapture {
            action: action.clone(),
            binding,
            matrix: Arc::clone(&self.matrix),
        }))
    }

    fn execute_lifecycle_capture_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &SourceObservationRequirement,
        _worker: Option<&CaptureWorkerBinding>,
        committed: Option<&CommittedCaptureExpectation>,
    ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
        let cut = classify_generic_command(action.command.command(), false);
        let mut st = self.matrix.lock().unwrap();
        if matches!(
            action.command.command(),
            core::Command::StopVm { .. }
                | core::Command::CleanupVm { .. }
                | core::Command::CleanupSlot { .. }
        ) && committed.is_none()
        {
            return Err(WorkerTransportError::ConnectionLost);
        }
        if st.block_cleanup_for == Some(action.command.command().sandbox())
            && matches!(action.command.command(), core::Command::CleanupVm { .. })
        {
            return Err(WorkerTransportError::ConnectionLost);
        }
        if matches!(
            action.command.command(),
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::Ipv4 { .. },
                ..
            }
        ) {
            st.saw_ipv4_configure_network = true;
        }
        if st.take_before(cut) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(WorkerTransportError::ConnectionLost);
        }
        st.mark_command_executed(action.command.command());
        if st.take_after(cut) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(WorkerTransportError::ReplyLost);
        }
        Ok(Self::receipt(action, None))
    }

    #[allow(clippy::too_many_lines)]
    fn execute_lifecycle_restore_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _work: &RestoreWorkRequest,
        _activation: Option<&RestoreActivationPermit>,
    ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
        let cut = classify_generic_command(action.command.command(), self.terminal_mode);
        let mut st = self.matrix.lock().unwrap();
        if matches!(
            action.command.command(),
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::DenyAll,
                ..
            }
        ) {
            st.restore_deny_all_calls = st.restore_deny_all_calls.saturating_add(1);
        }
        if matches!(
            action.command.command(),
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::Ipv4 { .. },
                ..
            }
        ) {
            st.saw_ipv4_configure_network = true;
        }
        if st.enforce_restore_running_file_policy {
            let label = match action.command.command() {
                core::Command::PrepareVm { .. } => Some("PrepareVm"),
                core::Command::ConfigureNetwork { .. } => Some("ConfigureNetwork"),
                core::Command::ActivateVm { .. } => Some("ActivateVm"),
                core::Command::ApplyFilePolicy { .. } => Some("ApplyFilePolicy"),
                _ => None,
            };
            if let Some(label) = label {
                st.restore_command_order.push(label);
            }
            if matches!(
                action.command.command(),
                core::Command::ConfigureNetwork { .. }
            ) && st.fail_first_speculative_restore_network_unknown
            {
                st.fail_first_speculative_restore_network_unknown = false;
                return Ok(WorkReceipt {
                    identity: action.identity.clone(),
                    outcome: WorkOutcome::Unknown {
                        reason: sandproof_protocol::UnknownReason::ObservationUnavailable,
                        last_observation: None,
                    },
                });
            }
            if matches!(
                action.command.command(),
                core::Command::ConfigureNetwork { .. }
            ) && st.restore_snapshot_running
            {
                st.restore_host_invariant_faults =
                    st.restore_host_invariant_faults.saturating_add(1);
                return Ok(WorkReceipt {
                    identity: action.identity.clone(),
                    outcome: WorkOutcome::Unknown {
                        reason: sandproof_protocol::UnknownReason::ObservationUnavailable,
                        last_observation: None,
                    },
                });
            }
            if matches!(
                action.command.command(),
                core::Command::ApplyFilePolicy { .. }
            ) && !st.restore_snapshot_running
            {
                st.restore_host_invariant_faults =
                    st.restore_host_invariant_faults.saturating_add(1);
                return Ok(WorkReceipt {
                    identity: action.identity.clone(),
                    outcome: WorkOutcome::Unknown {
                        reason: sandproof_protocol::UnknownReason::ObservationUnavailable,
                        last_observation: None,
                    },
                });
            }
        }
        if st.take_before(cut) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(WorkerTransportError::ConnectionLost);
        }
        st.mark_command_executed(action.command.command());
        if st.enforce_restore_running_file_policy {
            match action.command.command() {
                core::Command::PrepareVm { .. } => st.restore_snapshot_running = false,
                core::Command::ActivateVm { .. } => st.restore_snapshot_running = true,
                _ => {}
            }
        }
        if st.take_after(cut) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(WorkerTransportError::ReplyLost);
        }
        drop(st);
        let source = self.base.0.lock().unwrap().source.clone();
        Ok(Self::receipt(action, source))
    }

    fn execute(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> Result<WorkReceipt<Self::Evidence>, WorkerTransportError> {
        let cut = classify_generic_command(action.command.command(), self.terminal_mode);
        let mut st = self.matrix.lock().unwrap();
        if matches!(
            action.command.command(),
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::DenyAll,
                ..
            }
        ) {
            st.plain_exec_deny_all_calls = st.plain_exec_deny_all_calls.saturating_add(1);
        }
        if st.fail_first_fork_prepare_unknown
            && matches!(
                action.command.command(),
                core::Command::PrepareVm { source: None, .. }
            )
        {
            st.fail_first_fork_prepare_unknown = false;
            st.fork_claimed_netns = true;
            return Ok(WorkReceipt {
                identity: action.identity.clone(),
                outcome: WorkOutcome::Unknown {
                    reason: sandproof_protocol::UnknownReason::ObservationUnavailable,
                    last_observation: None,
                },
            });
        }
        if st.fail_prepare_for_abort
            && matches!(action.command.command(), core::Command::PrepareVm { .. })
        {
            st.fail_prepare_for_abort = false;
            return Ok(WorkReceipt {
                identity: action.identity.clone(),
                outcome: WorkOutcome::DefinitiveFailure {
                    code: sandproof_protocol::FailureCode::PolicyRejected,
                    retryable: false,
                    partial: None,
                },
            });
        }
        if matches!(
            action.command.command(),
            core::Command::ConfigureNetwork {
                policy: core::NetworkPolicy::Ipv4 { .. },
                ..
            }
        ) {
            st.saw_ipv4_configure_network = true;
        }
        if st.take_before(cut) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(WorkerTransportError::ConnectionLost);
        }
        st.mark_command_executed(action.command.command());
        if st.take_after(cut) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(WorkerTransportError::ReplyLost);
        }
        drop(st);
        let source = self.base.0.lock().unwrap().source.clone();
        Ok(Self::receipt(action, source))
    }

    fn retire_lifecycle_material(
        &self,
        request: &CaptureMaterialRetirementRequest,
        plan: &[u8],
        _permit: &MaterialRetirementPermit,
    ) -> Result<MaterialRetirementObservation, ApplicationError> {
        let work_binding = request
            .binding_digest()
            .map_err(|_| ApplicationError::Invalid)?;
        let plan_binding = ContentDigest::from_sha256(Sha256::digest(plan).into());
        Ok(MaterialRetirementObservation {
            work_binding,
            plan_binding,
        })
    }
}

impl WorkRecovery for MatrixHost {
    fn prepare_lifecycle_material_retirement(
        &self,
        _request: &CaptureMaterialRetirementRequest,
    ) -> Result<Vec<u8>, ApplicationError> {
        Ok(b"crash-matrix-material-retirement-plan".to_vec())
    }
    fn observe_lifecycle_original_continue_exit(
        &self,
        action: &WorkAction<core::EffectId>,
        work: &OriginalContinueWorkRequest,
    ) -> Option<OriginalContinueExitObservation> {
        self.base
            .observe_lifecycle_original_continue_exit(action, work)
    }

    fn observe_lifecycle_restore_exit(
        &self,
        action: &WorkAction<core::EffectId>,
        work: &RestoreWorkRequest,
    ) -> Option<RestoreCandidateExitObservation> {
        self.base.observe_lifecycle_restore_exit(action, work)
    }

    fn observe_lifecycle_capture_request_end(
        &self,
        action: &WorkAction<core::EffectId>,
        full: &FullCaptureWorkRequest,
        source: &SourceObservationRequirement,
        worker: &CaptureWorkerBinding,
    ) -> Option<CaptureRequestEndObservation> {
        if !self.matrix.lock().unwrap().physical_sealed {
            return None;
        }
        Some(CaptureRequestEndObservation {
            action: action.clone(),
            full_work_binding: full.binding_digest().ok()?,
            worker: worker.clone(),
            source: source.source.clone(),
            outcome: CaptureRequestEndOutcome::Returned { http_status: 204 },
        })
    }

    fn observe_lifecycle_capture_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &SourceObservationRequirement,
        _worker: Option<&CaptureWorkerBinding>,
        committed: Option<&CommittedCaptureExpectation>,
    ) -> Option<WorkReceipt<Self::Evidence>> {
        let st = self.matrix.lock().unwrap();
        let command = action.command.command();
        if matches!(
            command,
            core::Command::StopVm { .. }
                | core::Command::CleanupVm { .. }
                | core::Command::CleanupSlot { .. }
        ) && committed.is_none()
        {
            return None;
        }
        st.is_command_observed(command)
            .then(|| Self::receipt(action, None))
    }

    fn observe_lifecycle_restore_action(
        &self,
        action: &WorkAction<core::EffectId>,
        _work: &RestoreWorkRequest,
    ) -> Option<WorkReceipt<Self::Evidence>> {
        let st = self.matrix.lock().unwrap();
        let command = action.command.command();
        if matches!(command, core::Command::PrepareVm { .. })
            && !st.physical_prepared
            && st.reclaimed_aborted_prepare
        {
            return Some(WorkReceipt {
                identity: action.identity.clone(),
                outcome: WorkOutcome::DefinitiveFailure {
                    code: sandproof_protocol::FailureCode::PolicyRejected,
                    retryable: false,
                    partial: None,
                },
            });
        }
        if matches!(command, core::Command::ApplyFilePolicy { .. })
            && st.enforce_restore_running_file_policy
            && !st.restore_snapshot_running
        {
            return None;
        }
        st.is_command_observed(command).then(|| {
            let source = self.base.0.lock().unwrap().source.clone();
            Self::receipt(action, source)
        })
    }

    fn continue_unlaunched_restore_prepare(
        &self,
        action: &WorkAction<core::EffectId>,
        _work: &RestoreWorkRequest,
    ) -> Result<Option<WorkReceipt<Self::Evidence>>, ApplicationError> {
        let mut st = self.matrix.lock().unwrap();
        if st.physical_prepared {
            return Ok(None);
        }
        st.mark_command_executed(action.command.command());
        drop(st);
        let source = self.base.0.lock().unwrap().source.clone();
        Ok(Some(Self::receipt(action, source)))
    }

    fn is_unlaunched_fork_prepare(&self, action: &WorkAction<core::EffectId>) -> bool {
        matches!(
            action.command.command(),
            core::Command::PrepareVm { source: None, .. }
        ) && self.matrix.lock().unwrap().is_fork_prepare
    }

    fn continue_unlaunched_fork_prepare(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> Result<Option<WorkReceipt<Self::Evidence>>, ApplicationError> {
        let mut st = self.matrix.lock().unwrap();
        if !st.is_fork_prepare || st.physical_prepared {
            return Ok(None);
        }
        st.fork_continue_calls += 1;
        st.fork_claimed_netns = false;
        st.mark_command_executed(action.command.command());
        drop(st);
        let source = self.base.0.lock().unwrap().source.clone();
        Ok(Some(Self::receipt(action, source)))
    }

    fn observe(&self, action: &WorkAction<core::EffectId>) -> Option<WorkReceipt<Self::Evidence>> {
        let st = self.matrix.lock().unwrap();
        let command = action.command.command();
        if st.fork_claimed_netns && matches!(command, core::Command::PrepareVm { source: None, .. })
        {
            return None;
        }
        if matches!(command, core::Command::PrepareVm { .. })
            && !st.physical_prepared
            && st.reclaimed_aborted_prepare
        {
            return Some(WorkReceipt {
                identity: action.identity.clone(),
                outcome: WorkOutcome::DefinitiveFailure {
                    code: sandproof_protocol::FailureCode::PolicyRejected,
                    retryable: false,
                    partial: None,
                },
            });
        }
        st.is_command_observed(command).then(|| {
            let source = self.base.0.lock().unwrap().source.clone();
            Self::receipt(action, source)
        })
    }

    fn reclaim_incomplete_open_fence(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        self.matrix.lock().unwrap().physical_open_fence = true;
        Ok(())
    }

    fn reclaim_incomplete_prepare(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        let mut st = self.matrix.lock().unwrap();
        st.reclaim_prepare_calls += 1;
        if !st.physical_prepared {
            st.reclaimed_aborted_prepare = true;
            st.physical_abort_prepared = true;
            st.physical_vm_cleaned = true;
            st.physical_slot_closed = true;
        }
        Ok(())
    }

    fn reclaim_incomplete_network(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        self.matrix.lock().unwrap().physical_networked = true;
        Ok(())
    }

    fn reclaim_incomplete_activation(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        self.matrix.lock().unwrap().physical_activated = true;
        Ok(())
    }

    fn reclaim_incomplete_terminal_fence(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        self.matrix.lock().unwrap().physical_terminal_fence = true;
        Ok(())
    }

    fn reclaim_incomplete_stop(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        self.matrix.lock().unwrap().physical_vm_stopped = true;
        Ok(())
    }

    fn reclaim_incomplete_abort_prepare(
        &self,
        _action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        self.matrix.lock().unwrap().physical_abort_prepared = true;
        Ok(())
    }

    fn reclaim_incomplete_cleanup(
        &self,
        action: &WorkAction<core::EffectId>,
    ) -> Result<(), ApplicationError> {
        if !matches!(action.command.command(), core::Command::CleanupVm { .. }) {
            return Err(ApplicationError::Busy);
        }
        self.matrix.lock().unwrap().physical_vm_cleaned = true;
        Ok(())
    }
}

impl HostSlots for MatrixHost {
    fn bind_host_slot(
        &self,
        context: &HostSlotContext,
        may_install: bool,
    ) -> Result<(), ApplicationError> {
        self.base.bind_host_slot(context, may_install)?;
        self.matrix.lock().unwrap().physical_slot_phase = Some(HostSlotPhase::Occupied);
        Ok(())
    }

    fn release_host_slot(&self, context: &HostSlotContext) -> Result<(), ApplicationError> {
        {
            let mut st = self.matrix.lock().unwrap();
            if st.take_slot_cut(CutPoint::HostSlotAfterBeginRelease) {
                let ungraceful = st.maybe_abort_ungraceful();
                drop(st);
                if ungraceful {
                    std::panic::panic_any(AbortUngracefulPanic);
                }
                return Err(ApplicationError::Busy);
            }
        }
        self.base.release_host_slot(context)?;
        let mut st = self.matrix.lock().unwrap();
        st.physical_slot_phase = Some(HostSlotPhase::Free);
        if st.take_slot_cut(CutPoint::HostSlotBeforeConfirmRelease) {
            let ungraceful = st.maybe_abort_ungraceful();
            drop(st);
            if ungraceful {
                std::panic::panic_any(AbortUngracefulPanic);
            }
            return Err(ApplicationError::Busy);
        }
        Ok(())
    }

    fn release_lifecycle_host_slot(
        &self,
        context: &HostSlotContext,
        _full: &FullCaptureWorkRequest,
        _source: &SourceObservationRequirement,
        _committed: &CommittedCaptureExpectation,
    ) -> Result<(), ApplicationError> {
        self.release_host_slot(context)
    }
}

impl DataRelay for MatrixHost {
    fn acquire_data_gate(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        generation: core::Generation,
    ) -> Result<Option<std::fs::File>, ApplicationError> {
        self.base.acquire_data_gate(sandbox, vm, generation)
    }

    fn acquire_checkpoint_gate(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        generation: core::Generation,
    ) -> Result<Option<std::fs::File>, ApplicationError> {
        self.base.acquire_checkpoint_gate(sandbox, vm, generation)
    }

    fn data_gate_drained(&self, context: &HostSlotContext) -> Result<bool, ApplicationError> {
        self.base.data_gate_drained(context)
    }
}

impl HostCapacity for MatrixHost {
    fn observe_lifecycle_source(
        &self,
        requirement: &SourceObservationRequirement,
    ) -> Result<RawSourceObservation, WorkerTransportError> {
        self.base.observe_lifecycle_source(requirement)
    }

    fn observe_host_epoch(
        &self,
        requirement: &sandproof_controller_service::capture::HostEpochRequirement,
    ) -> Result<sandproof_controller_service::capture::HostEpochObservation, WorkerTransportError>
    {
        self.base.observe_host_epoch(requirement)
    }

    fn available_disk_bytes(&self) -> Result<u64, ApplicationError> {
        self.base.available_disk_bytes()
    }

    fn available_compute(&self) -> Result<(u64, u64), ApplicationError> {
        self.base.available_compute()
    }

    fn public_ipv4_ready(&self) -> Result<bool, ApplicationError> {
        Ok(self.matrix.lock().unwrap().public_ipv4_ready)
    }

    fn validate_physical_storage(
        &self,
        profile: &PhysicalStorageProfile,
        pool: &PhysicalPool,
    ) -> Result<(), ApplicationError> {
        self.base.validate_physical_storage(profile, pool)
    }
}

impl LaunchConfiguration for MatrixHost {
    fn put_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        secret: &str,
    ) -> Result<(), ApplicationError> {
        self.base.put_secret(sandbox, generation, secret)
    }

    fn has_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> Result<bool, ApplicationError> {
        self.base.has_secret(sandbox, generation)
    }

    fn token_for(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> Result<String, ApplicationError> {
        self.base.token_for(sandbox, generation)
    }

    fn put_bound_launch_config(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        secret: &str,
        options: &sandproof_controller_service::CreateOptions,
    ) -> Result<(), ApplicationError> {
        self.base
            .put_bound_launch_config(sandbox, generation, secret, options)
    }

    fn has_bound_launch_config(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        options: &sandproof_controller_service::CreateOptions,
    ) -> Result<bool, ApplicationError> {
        self.base
            .has_bound_launch_config(sandbox, generation, options)
    }
}

impl TemplateArtifacts for MatrixHost {
    fn validate_template(&self, template: &TemplateBinding) -> Result<(), ApplicationError> {
        self.base.validate_template(template)
    }

    fn cache_candidate_verification(
        &self,
        template: &TemplateBinding,
        verification: &CandidateVerification,
    ) {
        self.base
            .cache_candidate_verification(template, verification);
    }
}

fn base_state() -> Arc<Mutex<State>> {
    Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }))
}

fn open_app(
    db: &Path,
    base: Arc<Mutex<State>>,
    matrix: Arc<Mutex<MatrixState>>,
    provision: bool,
    terminal_mode: bool,
) -> ControllerApplication<MatrixHost> {
    open_app_with_slots(db, base, matrix, provision, terminal_mode, 64)
}

fn open_app_with_slots(
    db: &Path,
    base: Arc<Mutex<State>>,
    matrix: Arc<Mutex<MatrixState>>,
    provision: bool,
    terminal_mode: bool,
    slots: u64,
) -> ControllerApplication<MatrixHost> {
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(db, NAMESPACE, slots, 2 * 1024 * 1024, reserve);
    let mut journal =
        ControllerJournal::open_complete(db, NAMESPACE, host_cfg, local::maintenance(), 0).unwrap();
    if provision {
        journal
            .initialize_lifecycle_inbox(local::config(), local::source_limits(), &mut NeverCrash)
            .unwrap();
    }
    let app_config = ApplicationConfig {
        public_ipv4_enabled: false,
        limits: sandproof_controller_service::AdmissionLimits {
            max_active_global: slots,
            max_active_per_tenant: slots,
            max_disk_bytes_global: reserve + 2 * 1024 * 1024,
            max_disk_bytes_per_tenant: 2 * 1024 * 1024,
            cleanup_reserve_bytes: reserve,
            max_timeout_secs: 300,
            max_lifetime_secs: 300,
            startup_timeout_secs: 300,
        },
        disk_bytes: 4096,
        file_policy_digest: core::PolicyDigest(1),
        cpu_count: 1,
        memory_mb: 128,
        disk_size_mb: 1,
        envd_version: "fixed-envd".into(),
        domain: "example.invalid".into(),
    };
    ControllerApplication::new(
        journal,
        MatrixHost {
            base: TestHost(base),
            matrix,
            terminal_mode,
        },
        app_config,
    )
    .with_clock(Arc::new(TestClock(AtomicI64::new(10))) as Arc<dyn Clock>)
}

fn verify_cold_start_inventory_contract(
    db: &Path,
    physical_slot_phase: Option<HostSlotPhase>,
    cut: CutPoint,
) {
    verify_cold_start_inventory_contract_with_slots(db, physical_slot_phase, cut, 64);
}

fn verify_cold_start_inventory_contract_with_slots(
    db: &Path,
    physical_slot_phase: Option<HostSlotPhase>,
    cut: CutPoint,
    slots: u64,
) {
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(db, NAMESPACE, slots, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(db, NAMESPACE, host_cfg, local::maintenance(), 0).unwrap();
    let durable = journal.host_slot_inventory().unwrap();
    for (_, durable_phase) in durable {
        let valid_pair = matches!(
            (durable_phase, physical_slot_phase),
            (
                HostSlotPhase::Occupied,
                None | Some(HostSlotPhase::Occupied | HostSlotPhase::Free)
            ) | (
                HostSlotPhase::Releasing,
                Some(HostSlotPhase::Occupied | HostSlotPhase::Releasing | HostSlotPhase::Free)
            ) | (HostSlotPhase::Free, Some(HostSlotPhase::Free))
        );
        assert!(
            valid_pair,
            "{cut:?}: unexpected (durable={durable_phase:?}, physical={physical_slot_phase:?})"
        );
        assert_eq!(
            host_slot_requires_launch_options(durable_phase, physical_slot_phase),
            physical_slot_phase == Some(HostSlotPhase::Occupied),
            "{cut:?}: launch option predicate mismatch for ({durable_phase:?}, {physical_slot_phase:?})"
        );
    }
}

fn prepare_unload(
    app: &ControllerApplication<MatrixHost>,
    base: &Mutex<State>,
    create: &AcceptedLifecycleIntent,
) -> AcceptedLifecycleIntent {
    let context = local::context();
    let mut unload = create.clone();
    unload.accepted_version = 2;
    unload.request.binding.expected = ExpectedSession::Version(1);
    unload.request.binding.key.sequence = 2.try_into().unwrap();
    unload.request.operation = LifecycleOperation::Unload {
        source_incarnation: 101.try_into().unwrap(),
        capture: 1.try_into().unwrap(),
    };
    app.record_lifecycle_intent(&unload, &context).unwrap();
    let question = app
        .prepare_lifecycle_source_work(&unload, &context)
        .unwrap();
    base.lock().unwrap().source_probe = Some(Box::new(|r| {
        Ok(RawSourceObservation {
            work_binding: r.work_binding,
            resource: r.resource.clone(),
            source: r.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 100,
            disk_bytes: 4096,
        })
    }));
    let source = app
        .observe_lifecycle_source_work(&question.work, &context)
        .unwrap();
    base.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
        pause: source.work.pause_request().unwrap(),
        compatibility: VmCompatibility {
            snapshot_format: 1,
            tool: ContentDigest::from_sha256([1; 32]),
            cpu: ContentDigest::from_sha256([2; 32]),
            devices: ContentDigest::from_sha256([3; 32]),
            image_configuration: ContentDigest::from_sha256([4; 32]),
            writable_drives: vec![WritableDrive {
                drive_id: "rootfs".try_into().unwrap(),
                jail_relative_path: "rootfs.ext4".into(),
            }],
        },
        state_bytes: 4096,
        memory_bytes: 4096,
        disk_bytes: 4096,
        api_timeout_ms: 1000,
        worker_timeout_ms: 1000,
    });
    unload
}

#[test]
#[allow(clippy::too_many_lines, reason = "create-path crash matrix loop")]
fn create_path_before_and_after_execute_cuts_converge_without_leaks() {
    let commands = [
        CommandCut::OpenFence,
        CommandCut::PrepareVm,
        CommandCut::ConfigureNetwork,
        CommandCut::ApplyFilePolicy,
        CommandCut::ActivateVm,
    ];
    for cmd in commands {
        for cut in [CutPoint::BeforeCommand(cmd), CutPoint::AfterCommand(cmd)] {
            let dir = tempfile::tempdir().unwrap();
            let db = dir.path().join("controller.db");
            let base = base_state();
            let mut initial = MatrixState::new(cut);
            initial.abort_ungraceful = true;
            let matrix = Arc::new(Mutex::new(initial));
            let create = local::request();
            let context = local::context();
            {
                let app = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), true, false);
                app.record_lifecycle_intent(&create, &context).unwrap();
                app.establish_lifecycle_host_epoch().unwrap();
                let _ = run_catching_ungraceful(|| {
                    let _ = app.advance_lifecycle_create_with_verification(
                        &create,
                        &context,
                        Some(local::fixture::template()),
                        local::fixture::compute(),
                        None,
                    );
                });
            }
            clear_drained_cgroups_on_restart();
            assert!(
                matrix.lock().unwrap().cut_fired,
                "{cut:?}: fault cut must actually fire during Create"
            );
            let physical_phase = matrix.lock().unwrap().physical_slot_phase;
            verify_cold_start_inventory_contract(&db, physical_phase, cut);

            let reopened = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), false, false);
            reopened.establish_lifecycle_host_epoch().unwrap();
            reopened.recover_on_startup().unwrap();
            for _ in 0..4 {
                reopened
                    .advance_lifecycle_create_with_verification(
                        &create,
                        &context,
                        Some(local::fixture::template()),
                        local::fixture::compute(),
                        None,
                    )
                    .unwrap();
                let work = reopened.lifecycle_work_state(&create, &context).unwrap();
                if let Some(local_binding) = work.local {
                    reopened
                        .advance_current_workflow(local_binding.sandbox)
                        .unwrap();
                }
            }
            drop(reopened);
            let reserve = local::CLEANUP_BYTES + 1000;
            let host_cfg = local::fixture::complete_fixture::host(
                &db,
                NAMESPACE,
                64,
                2 * 1024 * 1024,
                reserve,
            );
            let journal =
                ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
                    .unwrap();
            let world = journal.world().unwrap();
            let work_state = {
                drop(journal);
                let check_app = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), false, false);
                check_app.lifecycle_work_state(&create, &context).unwrap()
            };
            let phase = work_state
                .local
                .as_ref()
                .and_then(|b| world.sandbox_record(b.sandbox))
                .map(|r| r.phase);
            assert!(
                matches!(phase, Some(core::Phase::Running | core::Phase::Destroyed)),
                "{cut:?}: Create must converge to Running or Destroyed, got {phase:?}"
            );
            if phase == Some(core::Phase::Destroyed) {
                let host_cfg = local::fixture::complete_fixture::host(
                    &db,
                    NAMESPACE,
                    64,
                    2 * 1024 * 1024,
                    reserve,
                );
                let journal = ControllerJournal::open_complete(
                    &db,
                    NAMESPACE,
                    host_cfg,
                    local::maintenance(),
                    0,
                )
                .unwrap();
                assert!(
                    journal
                        .host_slot_inventory()
                        .unwrap()
                        .iter()
                        .all(|(_, p)| *p == HostSlotPhase::Free),
                    "{cut:?}: Destroyed Create must leave zero occupied host slots"
                );
            }
        }
    }
}

#[test]
#[allow(clippy::too_many_lines, reason = "pause-path crash matrix loop")]
fn pause_unload_path_before_and_after_execute_cuts_preserve_data_and_free_slot() {
    let mut cuts = Vec::new();
    for cmd in [
        CommandCut::OpenFence,
        CommandCut::FreezeVm,
        CommandCut::SealSnapshot,
        CommandCut::CommitSnapshot,
        CommandCut::PostCommitStopVm,
        CommandCut::PostCommitCleanupVm,
        CommandCut::PostCommitCleanupSlot,
    ] {
        cuts.push(CutPoint::BeforeCommand(cmd));
        cuts.push(CutPoint::AfterCommand(cmd));
    }
    cuts.push(CutPoint::HostSlotAfterBeginRelease);
    cuts.push(CutPoint::HostSlotBeforeConfirmRelease);

    for cut in cuts {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let matrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            ..MatrixState::default()
        }));
        let create = local::request();
        let context = local::context();
        let unload;
        {
            let app = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), true, false);
            app.record_lifecycle_intent(&create, &context).unwrap();
            app.establish_lifecycle_host_epoch().unwrap();
            app.advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap();
            // Arm the cut AFTER Create finishes so Pause's own OpenFence (C-1) is hit.
            {
                let mut st = matrix.lock().unwrap();
                st.active_cut = Some(cut);
                st.abort_ungraceful = true;
            }
            unload = prepare_unload(&app, &base, &create);
            let _ = run_catching_ungraceful(|| {
                let _ =
                    app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node);
                // Under PR-6 fast-commit, advance_recorded_lifecycle_unload may return
                // right after PublicationInput::Paused; advance background reclaim so
                // post-commit cleanup/release cuts actually fire.
                if !matrix.lock().unwrap().cut_fired
                    && let Ok(work) = app.lifecycle_work_state(&unload, &context)
                    && let Some(local_binding) = work.local
                {
                    for _ in 0..4 {
                        if matrix.lock().unwrap().cut_fired {
                            break;
                        }
                        let _ = app.advance_current_workflow(local_binding.sandbox);
                    }
                }
            });
        }
        clear_drained_cgroups_on_restart();
        assert!(
            matrix.lock().unwrap().cut_fired,
            "{cut:?}: fault cut must actually fire during Pause/Unload"
        );
        let physical_phase = matrix.lock().unwrap().physical_slot_phase;
        verify_cold_start_inventory_contract(&db, physical_phase, cut);

        let reopened = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), false, false);
        reopened.recover_on_startup().unwrap();
        let pre_commit_barrier_before = matches!(
            cut,
            CutPoint::BeforeCommand(CommandCut::SealSnapshot | CommandCut::CommitSnapshot)
        );
        for _ in 0..4 {
            if reopened
                .observe_lifecycle_unloaded(&unload, &context)
                .unwrap()
                .outcome
                .unloaded()
                .is_some()
            {
                break;
            }
            let res =
                reopened.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node);
            if pre_commit_barrier_before {
                assert!(
                    matches!(res, Ok(false) | Err(ApplicationError::OutcomeUnknown)),
                    "{cut:?}: unresolved pre-commit barrier must fail closed with Ok(false) or OutcomeUnknown, got {res:?}"
                );
                break;
            }
            if res.unwrap() {
                break;
            }
        }
        // Drain any background CleanupVm -> CleanupSlot -> ConfirmRelease deferred after fast-commit.
        if !pre_commit_barrier_before {
            let work = reopened.lifecycle_work_state(&unload, &context).unwrap();
            if let Some(local_binding) = work.local {
                for _ in 0..8 {
                    if reopened.pending_workflows().unwrap().is_empty() {
                        break;
                    }
                    reopened
                        .advance_current_workflow(local_binding.sandbox)
                        .unwrap();
                }
            }
        }
        let obs = reopened
            .observe_lifecycle_unloaded(&unload, &context)
            .unwrap();
        let st = matrix.lock().unwrap();
        assert_eq!(
            st.user_payload_bytes, PAYLOAD,
            "{cut:?}: source payload must never be corrupted"
        );
        if let Some(facts) = obs.outcome.unloaded() {
            assert_eq!(
                facts.manifest_digest,
                ContentDigest::from_sha256(MANIFEST_DIGEST),
                "{cut:?}: Unloaded manifest digest must match committed snapshot"
            );
            assert_eq!(
                facts.material_bytes,
                PAYLOAD.len() as u64,
                "{cut:?}: Unloaded material bytes must match committed payload"
            );
            assert_eq!(
                st.committed_payload_bytes.as_deref(),
                Some(PAYLOAD),
                "{cut:?}: Unloaded outcome must have exact 0 B loss committed snapshot bytes"
            );
            assert!(
                reopened
                    .lifecycle_pending_unloads(&unload.request.binding.node)
                    .unwrap()
                    .is_empty(),
                "{cut:?}: completed Unload must not stay pending"
            );
            drop(st);
            drop(reopened);
            assert_all_slots_free_and_settled(&db, 64, &format!("{cut:?}"));
        }
    }
}

fn run_abort_prepare_cut(cut: CutPoint) {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let mut initial = MatrixState::new(cut);
    initial.fail_prepare_for_abort = true;
    initial.abort_ungraceful = true;
    let matrix = Arc::new(Mutex::new(initial));
    let create = local::request();
    let context = local::context();
    let sandbox_id;
    {
        let app = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), true, true);
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        let _ = run_catching_ungraceful(|| {
            let _ = app.advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            );
        });
        sandbox_id = app
            .lifecycle_work_state(&create, &context)
            .unwrap()
            .local
            .unwrap()
            .sandbox;
    }
    clear_drained_cgroups_on_restart();
    assert!(
        matrix.lock().unwrap().cut_fired,
        "{cut:?}: AbortPrepare cut must actually fire"
    );
    let physical_phase = matrix.lock().unwrap().physical_slot_phase;
    verify_cold_start_inventory_contract(&db, physical_phase, cut);

    let reopened = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), false, true);
    reopened.recover_on_startup().unwrap();
    for _ in 0..4 {
        reopened.accept_due_work().unwrap();
        reopened.advance_current_workflow(sandbox_id).unwrap();
    }
    assert!(
        reopened.pending_workflows().unwrap().is_empty(),
        "{cut:?}: zero leaked workflows after AbortPrepare recovery"
    );
    drop(reopened);
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(&db, NAMESPACE, 64, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
            .unwrap();
    assert!(
        journal.uncertain_actions().unwrap().is_empty(),
        "{cut:?}: zero uncertain actions after AbortPrepare recovery"
    );
    assert!(
        journal
            .host_slot_inventory()
            .unwrap()
            .iter()
            .all(|(_, p)| *p == HostSlotPhase::Free),
        "{cut:?}: zero occupied host slots after AbortPrepare recovery"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn abort_prepare_and_terminal_destroy_cuts_converge_with_zero_leaked_resources() {
    for cut in [
        CutPoint::BeforeCommand(CommandCut::AbortPrepare),
        CutPoint::AfterCommand(CommandCut::AbortPrepare),
    ] {
        run_abort_prepare_cut(cut);
    }
    let cuts = [
        CutPoint::BeforeCommand(CommandCut::TerminalFence),
        CutPoint::AfterCommand(CommandCut::TerminalFence),
        CutPoint::BeforeCommand(CommandCut::TerminalStopVm),
        CutPoint::AfterCommand(CommandCut::TerminalStopVm),
        CutPoint::BeforeCommand(CommandCut::TerminalCleanupVm),
        CutPoint::AfterCommand(CommandCut::TerminalCleanupVm),
        CutPoint::BeforeCommand(CommandCut::TerminalCleanupSlot),
        CutPoint::AfterCommand(CommandCut::TerminalCleanupSlot),
        CutPoint::HostSlotAfterBeginRelease,
        CutPoint::HostSlotBeforeConfirmRelease,
    ];
    for cut in cuts {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let mut initial = MatrixState::new(cut);
        initial.abort_ungraceful = true;
        initial.public_ipv4_ready = true;
        let matrix = Arc::new(Mutex::new(initial));
        let create = local::request();
        let context = local::context();
        let mut destroy = create.clone();
        destroy.accepted_version = 2;
        destroy.request.binding.expected = ExpectedSession::Version(1);
        destroy.request.binding.key.sequence = 2.try_into().unwrap();
        destroy.request.operation = LifecycleOperation::Destroy {};
        let sandbox_id;
        {
            let app = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), true, false);
            app.record_lifecycle_intent(&create, &context).unwrap();
            app.establish_lifecycle_host_epoch().unwrap();
            let work = app
                .advance_lifecycle_create_with_verification(
                    &create,
                    &context,
                    Some(local::fixture::template()),
                    local::fixture::compute(),
                    None,
                )
                .unwrap();
            sandbox_id = work.local.unwrap().sandbox;
            drop(app);
            let term_app = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), false, true);
            term_app
                .record_lifecycle_intent(&destroy, &context)
                .unwrap();
            let _ = run_catching_ungraceful(|| {
                let _ = term_app.accept_due_work();
                let _ = term_app.advance_current_workflow(sandbox_id);
            });
        }
        clear_drained_cgroups_on_restart();
        assert!(
            matrix.lock().unwrap().cut_fired,
            "{cut:?}: terminal Destroy cut must actually fire"
        );
        let physical_phase = matrix.lock().unwrap().physical_slot_phase;
        verify_cold_start_inventory_contract(&db, physical_phase, cut);

        let reopened = open_app(&db, Arc::clone(&base), Arc::clone(&matrix), false, true);
        reopened.recover_on_startup().unwrap();
        for _ in 0..4 {
            reopened.accept_due_work().unwrap();
            reopened.advance_current_workflow(sandbox_id).unwrap();
        }
        assert!(
            reopened
                .lifecycle_destroy_cleaned(&destroy, &context)
                .unwrap(),
            "{cut:?}: terminal Destroy must converge to Cleaned after recovery"
        );
        assert!(
            reopened.pending_workflows().unwrap().is_empty(),
            "{cut:?}: zero leaked workflows after Destroy recovery"
        );
        drop(reopened);
        let reserve = local::CLEANUP_BYTES + 1000;
        let host_cfg =
            local::fixture::complete_fixture::host(&db, NAMESPACE, 64, 2 * 1024 * 1024, reserve);
        let journal =
            ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
                .unwrap();
        assert!(
            journal.uncertain_actions().unwrap().is_empty(),
            "{cut:?}: zero uncertain actions after Destroy recovery"
        );
        assert!(
            journal
                .host_slot_inventory()
                .unwrap()
                .iter()
                .all(|(_, p)| *p == HostSlotPhase::Free),
            "{cut:?}: zero occupied host slots after Destroy recovery"
        );
    }
}

fn assert_all_slots_free_and_settled(db: &Path, slots: u64, label: &str) {
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(db, NAMESPACE, slots, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(db, NAMESPACE, host_cfg, local::maintenance(), 0).unwrap();
    assert!(
        journal.uncertain_actions().unwrap().is_empty(),
        "{label}: zero uncertain actions expected after recovery"
    );
    assert!(
        journal
            .host_slot_inventory()
            .unwrap()
            .iter()
            .all(|(_, p)| *p == HostSlotPhase::Free),
        "{label}: all physical host slots must converge to Free"
    );
}

#[test]
fn fast_commit_unloaded_crash_before_cleanup_and_release_converges_without_leaks() {
    let cut = CutPoint::BeforeCommand(CommandCut::PostCommitCleanupVm);
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState::new(cut)));
    let create = local::request();
    let context = local::context();
    let unload;
    let sandbox_id;
    {
        let app = open_app_with_slots(&db, Arc::clone(&base), Arc::clone(&matrix), true, false, 4);
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        let created = app
            .advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap();
        sandbox_id = created.local.unwrap().sandbox;
        unload = prepare_unload(&app, &base, &create);
        assert!(
            app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                .unwrap()
        );
        let early_obs = app.observe_lifecycle_unloaded(&unload, &context).unwrap();
        let early = early_obs
            .outcome
            .unloaded()
            .expect("PR-6 fast-commit must return Unloaded immediately after Paused publication");
        assert_eq!(
            early.manifest_digest,
            ContentDigest::from_sha256(MANIFEST_DIGEST)
        );
        assert_eq!(early.material_bytes, PAYLOAD.len() as u64);
        assert!(
            app.lifecycle_pending_unloads(&unload.request.binding.node)
                .unwrap()
                .is_empty(),
            "fast-committed Unload must not remain pending"
        );
        // Trigger crash cut on CleanupVm right after UnloadedFacts is returned.
        let _ = app.advance_current_workflow(sandbox_id);
    }
    assert!(
        matrix.lock().unwrap().cut_fired,
        "CleanupVm crash cut must fire after fast-commit Unloaded"
    );
    let physical_phase = matrix.lock().unwrap().physical_slot_phase;
    verify_cold_start_inventory_contract_with_slots(&db, physical_phase, cut, 4);

    let reopened =
        open_app_with_slots(&db, Arc::clone(&base), Arc::clone(&matrix), false, false, 4);
    let persisted_obs = reopened
        .observe_lifecycle_unloaded(&unload, &context)
        .unwrap();
    let persisted = persisted_obs
        .outcome
        .unloaded()
        .expect("reopened store must retain fast-committed Unloaded facts");
    assert_eq!(
        persisted.manifest_digest,
        ContentDigest::from_sha256(MANIFEST_DIGEST)
    );
    assert_eq!(persisted.material_bytes, PAYLOAD.len() as u64);
    reopened.recover_on_startup().unwrap();
    for _ in 0..8 {
        if reopened.pending_workflows().unwrap().is_empty() {
            break;
        }
        reopened.advance_current_workflow(sandbox_id).unwrap();
    }
    assert!(reopened.pending_workflows().unwrap().is_empty());
    assert_eq!(
        matrix.lock().unwrap().committed_payload_bytes.as_deref(),
        Some(PAYLOAD)
    );
    drop(reopened);
    assert_all_slots_free_and_settled(&db, 4, "fast-commit-0ms-crash");
}

#[test]
fn cross_sandbox_create_succeeds_while_paused_sandbox_has_pending_reclaim() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState {
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let context = local::context();
    let create_a = local::request();
    let app = open_app_with_slots(&db, Arc::clone(&base), Arc::clone(&matrix), true, false, 4);
    app.record_lifecycle_intent(&create_a, &context).unwrap();
    app.establish_lifecycle_host_epoch().unwrap();
    let sandbox_a = app
        .advance_lifecycle_create_with_verification(
            &create_a,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap()
        .sandbox;

    matrix.lock().unwrap().block_cleanup_for = Some(sandbox_a);
    let unload_a = prepare_unload(&app, &base, &create_a);
    assert!(
        app.advance_recorded_lifecycle_unload(&unload_a, &unload_a.request.binding.node)
            .unwrap()
    );
    let _ = app.advance_current_workflow(sandbox_a);
    assert!(
        app.observe_lifecycle_unloaded(&unload_a, &context)
            .unwrap()
            .outcome
            .unloaded()
            .is_some(),
        "sandbox A must report Unloaded while its physical CleanupVm is still blocked"
    );

    // Sandbox B must be created and reach Running immediately while A's reclaim is pending.
    let mut create_b = create_a.clone();
    create_b.request.binding.session = "session-b".try_into().unwrap();
    create_b.request.binding.key.sequence = 3.try_into().unwrap();
    create_b.retention.slot = 2;
    app.record_lifecycle_intent(&create_b, &context).unwrap();
    let sandbox_b = app
        .advance_lifecycle_create_with_verification(
            &create_b,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap()
        .sandbox;
    assert_ne!(sandbox_a, sandbox_b);

    // Unblock sandbox A's physical reclaim and verify A's slot frees cleanly.
    matrix.lock().unwrap().block_cleanup_for = None;
    for _ in 0..8 {
        if app.pending_workflows().unwrap().is_empty() {
            break;
        }
        app.advance_current_workflow(sandbox_a).unwrap();
    }
    drop(app);
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
            .unwrap();
    let world = journal.world().unwrap();
    assert_eq!(
        world.sandbox_record(sandbox_a).unwrap().phase,
        core::Phase::Paused
    );
    assert_eq!(
        world.sandbox_record(sandbox_b).unwrap().phase,
        core::Phase::Running
    );
    let inventory = journal.host_slot_inventory().unwrap();
    assert!(
        inventory
            .iter()
            .any(|(ctx, phase)| ctx.binding.sandbox == sandbox_a && *phase == HostSlotPhase::Free),
        "sandbox A host slot must converge to Free"
    );
    assert!(
        inventory
            .iter()
            .any(|(ctx, phase)| ctx.binding.sandbox == sandbox_b
                && *phase == HostSlotPhase::Occupied),
        "sandbox B host slot must remain Occupied and Running"
    );
}

#[test]
fn rapid_pause_then_immediate_resume_on_multi_slot_drains_reclaim_without_collision() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState::new(CutPoint::BeforeCommand(
        CommandCut::PostCommitCleanupVm,
    ))));
    let context = local::context();
    let create = local::request();
    let app = open_app_with_slots(&db, Arc::clone(&base), Arc::clone(&matrix), true, false, 4);
    app.record_lifecycle_intent(&create, &context).unwrap();
    app.establish_lifecycle_host_epoch().unwrap();
    let sandbox = app
        .advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap()
        .sandbox;

    let unload = prepare_unload(&app, &base, &create);
    assert!(
        app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
            .unwrap()
    );
    assert!(
        app.observe_lifecycle_unloaded(&unload, &context)
            .unwrap()
            .outcome
            .unloaded()
            .is_some(),
        "PR-6 fast-commit must return Unloaded immediately before CleanupVm"
    );

    // 0ms after fast-commit Unloaded, record and advance Resume.
    let mut resume = create;
    resume.accepted_version = 3;
    resume.request.binding.expected = ExpectedSession::Version(2);
    resume.request.binding.key.sequence = 3.try_into().unwrap();
    resume.request.operation = LifecycleOperation::Resume {
        source_incarnation: 101.try_into().unwrap(),
        capture: 1.try_into().unwrap(),
        manifest_digest: ContentDigest::from_sha256(MANIFEST_DIGEST),
        target_incarnation: 102.try_into().unwrap(),
    };
    app.record_lifecycle_intent(&resume, &context).unwrap();
    for _ in 0..8 {
        let _ = app.advance_recorded_lifecycle_resume(
            &resume,
            &resume.request.binding.node,
            local::fixture::compute(),
        );
        if app
            .lifecycle_pending_resumes(&resume.request.binding.node)
            .unwrap()
            .is_empty()
        {
            break;
        }
    }
    assert!(
        app.lifecycle_pending_resumes(&resume.request.binding.node)
            .unwrap()
            .is_empty(),
        "rapid Resume after fast-commit Pause must drain reclaim and complete"
    );
    drop(app);
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
            .unwrap();
    let world = journal.world().unwrap();
    let row = world.sandbox_record(sandbox).unwrap();
    assert_eq!(row.phase, core::Phase::Running);
    assert_eq!(row.generation, 2);
    assert!(journal.uncertain_actions().unwrap().is_empty());
    let occupied: Vec<_> = journal
        .host_slot_inventory()
        .unwrap()
        .into_iter()
        .filter(|(_, phase)| *phase != HostSlotPhase::Free)
        .collect();
    assert_eq!(occupied.len(), 1);
    assert_eq!(occupied[0].0.binding.sandbox, sandbox);
    assert_eq!(occupied[0].1, HostSlotPhase::Occupied);
}

fn maintenance_with_tx_inputs(
    max_tx_inputs: u64,
) -> sandproof_controller_service::MaintenanceConfig {
    let mut cfg = local::maintenance();
    let mut cap = cfg.capacity.expect("capacity config");
    cap.max_transaction_inputs = max_tx_inputs;
    cap.max_transaction_bytes = max_tx_inputs * cfg.max_input_bytes;
    cfg.capacity = Some(cap);
    cfg
}

fn open_app_with_tx_inputs(
    db: &Path,
    base: Arc<Mutex<State>>,
    matrix: Arc<Mutex<MatrixState>>,
    provision: bool,
    terminal_mode: bool,
    slots: u64,
    max_tx_inputs: u64,
) -> ControllerApplication<MatrixHost> {
    open_app_with_tx_inputs_and_ipv4(
        db,
        base,
        matrix,
        provision,
        terminal_mode,
        slots,
        max_tx_inputs,
        false,
    )
}

#[allow(clippy::too_many_arguments, clippy::fn_params_excessive_bools)]
fn open_app_with_tx_inputs_and_ipv4(
    db: &Path,
    base: Arc<Mutex<State>>,
    matrix: Arc<Mutex<MatrixState>>,
    provision: bool,
    terminal_mode: bool,
    slots: u64,
    max_tx_inputs: u64,
    public_ipv4_enabled: bool,
) -> ControllerApplication<MatrixHost> {
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(db, NAMESPACE, slots, 2 * 1024 * 1024, reserve);
    let mut journal = ControllerJournal::open_complete(
        db,
        NAMESPACE,
        host_cfg,
        maintenance_with_tx_inputs(max_tx_inputs),
        0,
    )
    .unwrap();
    if provision {
        journal
            .initialize_lifecycle_inbox(local::config(), local::source_limits(), &mut NeverCrash)
            .unwrap();
    }
    let app_config = ApplicationConfig {
        public_ipv4_enabled,
        limits: sandproof_controller_service::AdmissionLimits {
            max_active_global: slots,
            max_active_per_tenant: slots,
            max_disk_bytes_global: reserve + 2 * 1024 * 1024,
            max_disk_bytes_per_tenant: 2 * 1024 * 1024,
            cleanup_reserve_bytes: reserve,
            max_timeout_secs: 300,
            max_lifetime_secs: 300,
            startup_timeout_secs: 300,
        },
        disk_bytes: 4096,
        file_policy_digest: core::PolicyDigest(1),
        cpu_count: 1,
        memory_mb: 128,
        disk_size_mb: 1,
        envd_version: "fixed-envd".into(),
        domain: "example.invalid".into(),
    };
    ControllerApplication::new(
        journal,
        MatrixHost {
            base: TestHost(base),
            matrix,
            terminal_mode,
        },
        app_config,
    )
    .with_clock(Arc::new(TestClock(AtomicI64::new(10))) as Arc<dyn Clock>)
}

#[test]
#[allow(clippy::too_many_lines)]
fn transaction_fusion_commit_counts_at_16_and_legacy_4() {
    let mut counts_16 = None;
    let mut counts_4 = None;
    for max_tx_inputs in [16_u64, 4_u64] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let matrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            ..MatrixState::default()
        }));
        let context = local::context();
        let create = local::request();
        let app = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            true,
            false,
            4,
            max_tx_inputs,
        );
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        let sandbox = app
            .advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap()
            .local
            .unwrap()
            .sandbox;
        let create_commits = app.last_advance_sqlite_commits();

        let unload = prepare_unload(&app, &base, &create);
        assert!(
            app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                .unwrap()
        );
        let pause_commits = app.last_advance_sqlite_commits();
        assert!(
            app.observe_lifecycle_unloaded(&unload, &context)
                .unwrap()
                .outcome
                .unloaded()
                .is_some()
        );

        let mut resume = create.clone();
        resume.accepted_version = 3;
        resume.request.binding.expected = ExpectedSession::Version(2);
        resume.request.binding.key.sequence = 3.try_into().unwrap();
        resume.request.operation = LifecycleOperation::Resume {
            source_incarnation: 101.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            manifest_digest: ContentDigest::from_sha256(MANIFEST_DIGEST),
            target_incarnation: 102.try_into().unwrap(),
        };
        app.record_lifecycle_intent(&resume, &context).unwrap();
        let mut resume_commits = 0_u64;
        for _ in 0..8 {
            app.advance_recorded_lifecycle_resume(
                &resume,
                &resume.request.binding.node,
                local::fixture::compute(),
            )
            .unwrap();
            resume_commits = resume_commits.saturating_add(app.last_advance_sqlite_commits());
            if app
                .lifecycle_pending_resumes(&resume.request.binding.node)
                .unwrap()
                .is_empty()
            {
                break;
            }
        }
        assert!(
            app.lifecycle_pending_resumes(&resume.request.binding.node)
                .unwrap()
                .is_empty()
        );

        // Fresh sandbox for Destroy measurement (single-operation budget fits max_operations=3).
        let destroy_dir = tempfile::tempdir().unwrap();
        let ddb = destroy_dir.path().join("controller.db");
        let dbase = base_state();
        let dmatrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            ..MatrixState::default()
        }));
        let dapp = open_app_with_tx_inputs(
            &ddb,
            Arc::clone(&dbase),
            Arc::clone(&dmatrix),
            true,
            false,
            4,
            max_tx_inputs,
        );
        dapp.record_lifecycle_intent(&create, &context).unwrap();
        dapp.establish_lifecycle_host_epoch().unwrap();
        let dsandbox = dapp
            .advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap()
            .local
            .unwrap()
            .sandbox;
        drop(dapp);
        let term_app = open_app_with_tx_inputs(
            &ddb,
            Arc::clone(&dbase),
            Arc::clone(&dmatrix),
            false,
            true,
            4,
            max_tx_inputs,
        );
        let mut destroy = create;
        destroy.accepted_version = 2;
        destroy.request.binding.expected = ExpectedSession::Version(1);
        destroy.request.binding.key.sequence = 2.try_into().unwrap();
        destroy.request.operation = LifecycleOperation::Destroy {};
        term_app
            .record_lifecycle_intent(&destroy, &context)
            .unwrap();
        assert!(term_app.accept_due_work().is_ok());
        assert!(term_app.advance_current_workflow(dsandbox).unwrap());
        let destroy_commits = term_app.last_advance_sqlite_commits();
        assert!(
            term_app
                .lifecycle_destroy_cleaned(&destroy, &context)
                .unwrap()
        );
        eprintln!(
            "PR-7 commit counts (max_tx_inputs={max_tx_inputs}): create={create_commits} pause_fg={pause_commits} resume={resume_commits} destroy={destroy_commits} sandbox={sandbox:?}"
        );
        if max_tx_inputs == 16 {
            assert!(create_commits <= 4, "create_commits={create_commits}");
            assert!(resume_commits <= 4, "resume_commits={resume_commits}");
            assert!(pause_commits <= 6, "pause_commits={pause_commits}");
            assert!(destroy_commits <= 6, "destroy_commits={destroy_commits}");
            counts_16 = Some((
                create_commits,
                pause_commits,
                resume_commits,
                destroy_commits,
            ));
        } else {
            counts_4 = Some((
                create_commits,
                pause_commits,
                resume_commits,
                destroy_commits,
            ));
        }
    }
    let (c16, p16, r16, d16) = counts_16.unwrap();
    let (c4, p4, r4, d4) = counts_4.unwrap();
    assert!(c16 < c4, "expected create commits {c16} < {c4}");
    assert!(p16 < p4, "expected pause commits {p16} < {p4}");
    assert!(r16 < r4, "expected resume commits {r16} < {r4}");
    assert!(d16 < d4, "expected destroy commits {d16} < {d4}");
}

#[test]
#[allow(clippy::too_many_lines)]
fn mid_batch_stuttering_crash_cuts_recover_cleanly_at_16() {
    for cmd in [
        CommandCut::OpenFence,
        CommandCut::ConfigureNetwork,
        CommandCut::ApplyFilePolicy,
    ] {
        for cut in [CutPoint::BeforeCommand(cmd), CutPoint::AfterCommand(cmd)] {
            let dir = tempfile::tempdir().unwrap();
            let db = dir.path().join("controller.db");
            let base = base_state();
            let matrix = Arc::new(Mutex::new(MatrixState::new(cut)));
            let create = local::request();
            let context = local::context();
            {
                let app = open_app_with_tx_inputs(
                    &db,
                    Arc::clone(&base),
                    Arc::clone(&matrix),
                    true,
                    false,
                    4,
                    16,
                );
                app.record_lifecycle_intent(&create, &context).unwrap();
                app.establish_lifecycle_host_epoch().unwrap();
                let _ = app.advance_lifecycle_create_with_verification(
                    &create,
                    &context,
                    Some(local::fixture::template()),
                    local::fixture::compute(),
                    None,
                );
            }
            assert!(
                matrix.lock().unwrap().cut_fired,
                "{cut:?} (16): fault cut must fire"
            );
            let reopened = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                false,
                false,
                4,
                16,
            );
            reopened.establish_lifecycle_host_epoch().unwrap();
            reopened.recover_on_startup().unwrap();
            for _ in 0..4 {
                reopened
                    .advance_lifecycle_create_with_verification(
                        &create,
                        &context,
                        Some(local::fixture::template()),
                        local::fixture::compute(),
                        None,
                    )
                    .unwrap();
                let work = reopened.lifecycle_work_state(&create, &context).unwrap();
                if let Some(local_binding) = work.local {
                    reopened
                        .advance_current_workflow(local_binding.sandbox)
                        .unwrap();
                }
            }
            let work = reopened.lifecycle_work_state(&create, &context).unwrap();
            let sandbox = work.local.unwrap().sandbox;
            drop(reopened);
            let reserve = local::CLEANUP_BYTES + 1000;
            let host_cfg =
                local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
            let journal = ControllerJournal::open_complete(
                &db,
                NAMESPACE,
                host_cfg,
                maintenance_with_tx_inputs(16),
                0,
            )
            .unwrap();
            let phase = journal
                .world()
                .unwrap()
                .sandbox_record(sandbox)
                .unwrap()
                .phase;
            assert_eq!(
                phase,
                core::Phase::Running,
                "{cut:?} (16): must recover to Running"
            );
            assert!(journal.uncertain_actions().unwrap().is_empty());
        }
    }

    for cmd in [
        CommandCut::FreezeVm,
        CommandCut::PostCommitCleanupVm,
        CommandCut::PostCommitCleanupSlot,
    ] {
        for cut in [CutPoint::BeforeCommand(cmd), CutPoint::AfterCommand(cmd)] {
            let dir = tempfile::tempdir().unwrap();
            let db = dir.path().join("controller.db");
            let base = base_state();
            let matrix = Arc::new(Mutex::new(MatrixState::new(cut)));
            let create = local::request();
            let context = local::context();
            let unload;
            {
                let app = open_app_with_tx_inputs(
                    &db,
                    Arc::clone(&base),
                    Arc::clone(&matrix),
                    true,
                    false,
                    4,
                    16,
                );
                app.record_lifecycle_intent(&create, &context).unwrap();
                app.establish_lifecycle_host_epoch().unwrap();
                let sandbox = app
                    .advance_lifecycle_create_with_verification(
                        &create,
                        &context,
                        Some(local::fixture::template()),
                        local::fixture::compute(),
                        None,
                    )
                    .unwrap()
                    .local
                    .unwrap()
                    .sandbox;
                unload = prepare_unload(&app, &base, &create);
                let _ =
                    app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node);
                for _ in 0..4 {
                    if matrix.lock().unwrap().cut_fired {
                        break;
                    }
                    let _ = app.advance_current_workflow(sandbox);
                }
            }
            assert!(
                matrix.lock().unwrap().cut_fired,
                "{cut:?} (16): pause stuttering cut must fire"
            );
            let reopened = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                false,
                false,
                4,
                16,
            );
            reopened.establish_lifecycle_host_epoch().unwrap();
            reopened.recover_on_startup().unwrap();
            for _ in 0..4 {
                if reopened
                    .observe_lifecycle_unloaded(&unload, &context)
                    .unwrap()
                    .outcome
                    .unloaded()
                    .is_some()
                {
                    break;
                }
                if reopened
                    .advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                    .unwrap()
                {
                    break;
                }
            }
            let work = reopened.lifecycle_work_state(&unload, &context).unwrap();
            if let Some(local_binding) = work.local {
                for _ in 0..8 {
                    if reopened.pending_workflows().unwrap().is_empty() {
                        break;
                    }
                    reopened
                        .advance_current_workflow(local_binding.sandbox)
                        .unwrap();
                }
            }
            let obs = reopened
                .observe_lifecycle_unloaded(&unload, &context)
                .unwrap();
            let facts = obs.outcome.unloaded().expect("unloaded outcome");
            assert_eq!(
                facts.manifest_digest,
                ContentDigest::from_sha256(MANIFEST_DIGEST)
            );
            assert_eq!(facts.material_bytes, PAYLOAD.len() as u64);
            let st = matrix.lock().unwrap();
            assert_eq!(st.committed_payload_bytes.as_deref(), Some(PAYLOAD));
            drop(st);
            drop(reopened);
            let reserve = local::CLEANUP_BYTES + 1000;
            let host_cfg =
                local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
            let journal = ControllerJournal::open_complete(
                &db,
                NAMESPACE,
                host_cfg,
                maintenance_with_tx_inputs(16),
                0,
            )
            .unwrap();
            assert!(journal.uncertain_actions().unwrap().is_empty());
            assert!(
                journal
                    .host_slot_inventory()
                    .unwrap()
                    .iter()
                    .all(|(_, p)| *p == HostSlotPhase::Free)
            );
        }
    }

    for cmd in [
        CommandCut::TerminalFence,
        CommandCut::TerminalCleanupVm,
        CommandCut::TerminalCleanupSlot,
    ] {
        for cut in [CutPoint::BeforeCommand(cmd), CutPoint::AfterCommand(cmd)] {
            let dir = tempfile::tempdir().unwrap();
            let db = dir.path().join("controller.db");
            let base = base_state();
            let matrix = Arc::new(Mutex::new(MatrixState::new(cut)));
            let create = local::request();
            let context = local::context();
            let mut destroy = create.clone();
            destroy.accepted_version = 2;
            destroy.request.binding.expected = ExpectedSession::Version(1);
            destroy.request.binding.key.sequence = 2.try_into().unwrap();
            destroy.request.operation = LifecycleOperation::Destroy {};
            let sandbox;
            {
                let app = open_app_with_tx_inputs(
                    &db,
                    Arc::clone(&base),
                    Arc::clone(&matrix),
                    true,
                    false,
                    4,
                    16,
                );
                app.record_lifecycle_intent(&create, &context).unwrap();
                app.establish_lifecycle_host_epoch().unwrap();
                sandbox = app
                    .advance_lifecycle_create_with_verification(
                        &create,
                        &context,
                        Some(local::fixture::template()),
                        local::fixture::compute(),
                        None,
                    )
                    .unwrap()
                    .local
                    .unwrap()
                    .sandbox;
                drop(app);
                let term_app = open_app_with_tx_inputs(
                    &db,
                    Arc::clone(&base),
                    Arc::clone(&matrix),
                    false,
                    true,
                    4,
                    16,
                );
                term_app
                    .record_lifecycle_intent(&destroy, &context)
                    .unwrap();
                let _ = term_app.accept_due_work();
                let _ = term_app.advance_current_workflow(sandbox);
            }
            assert!(
                matrix.lock().unwrap().cut_fired,
                "{cut:?} (16): terminal stuttering cut must fire"
            );
            let reopened = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                false,
                true,
                4,
                16,
            );
            reopened.recover_on_startup().unwrap();
            for _ in 0..8 {
                if reopened
                    .lifecycle_destroy_cleaned(&destroy, &context)
                    .unwrap()
                {
                    break;
                }
                reopened.advance_current_workflow(sandbox).unwrap();
            }
            assert!(
                reopened
                    .lifecycle_destroy_cleaned(&destroy, &context)
                    .unwrap(),
                "{cut:?} (16): must converge to Destroy Cleaned"
            );
            drop(reopened);
            let reserve = local::CLEANUP_BYTES + 1000;
            let host_cfg =
                local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
            let journal = ControllerJournal::open_complete(
                &db,
                NAMESPACE,
                host_cfg,
                maintenance_with_tx_inputs(16),
                0,
            )
            .unwrap();
            assert!(journal.uncertain_actions().unwrap().is_empty());
            assert!(
                journal
                    .host_slot_inventory()
                    .unwrap()
                    .iter()
                    .all(|(_, p)| *p == HostSlotPhase::Free)
            );
        }
    }
}

struct OneShotCrashInjector {
    target: CrashPoint,
    fired: bool,
}

impl OneShotCrashInjector {
    fn new(target: CrashPoint) -> Self {
        Self {
            target,
            fired: false,
        }
    }
}

impl CrashInjector for OneShotCrashInjector {
    fn hit(&mut self, point: CrashPoint) -> Result<(), JournalError> {
        if !self.fired && point == self.target {
            self.fired = true;
            return Err(JournalError::InjectedCrash(point));
        }
        Ok(())
    }
}

fn run_catching_ungraceful<F: FnOnce()>(f: F) -> bool {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(()) => false,
        Err(payload) => {
            if payload.is::<AbortUngracefulPanic>() {
                true
            } else {
                std::panic::resume_unwind(payload);
            }
        }
    }
}

fn make_resume_intent(create: &AcceptedLifecycleIntent) -> AcceptedLifecycleIntent {
    let mut resume = create.clone();
    resume.accepted_version = 3;
    resume.request.binding.expected = ExpectedSession::Version(2);
    resume.request.binding.key.sequence = 3.try_into().unwrap();
    resume.request.operation = LifecycleOperation::Resume {
        source_incarnation: 101.try_into().unwrap(),
        capture: 1.try_into().unwrap(),
        manifest_digest: ContentDigest::from_sha256(MANIFEST_DIGEST),
        target_incarnation: 102.try_into().unwrap(),
    };
    resume
}

#[test]
#[allow(clippy::too_many_lines)]
fn ungraceful_abort_cuts_across_pause_open_fence_and_resume_path() {
    // 1) Pause OpenFence (C-1) Before/After ungraceful abort.
    for cut in [
        CutPoint::BeforeCommand(CommandCut::OpenFence),
        CutPoint::AfterCommand(CommandCut::OpenFence),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let matrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            ..MatrixState::default()
        }));
        let create = local::request();
        let context = local::context();
        let unload;
        {
            let app = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                true,
                false,
                4,
                16,
            );
            app.record_lifecycle_intent(&create, &context).unwrap();
            app.establish_lifecycle_host_epoch().unwrap();
            app.advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap();
            {
                let mut st = matrix.lock().unwrap();
                st.active_cut = Some(cut);
                st.abort_ungraceful = true;
            }
            unload = prepare_unload(&app, &base, &create);
            let aborted = run_catching_ungraceful(|| {
                let _ =
                    app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node);
            });
            assert!(
                aborted,
                "C-1 {cut:?}: ungraceful abort must unwind out of host call"
            );
        }
        assert!(matrix.lock().unwrap().cut_fired);
        clear_drained_cgroups_on_restart();
        let reopened = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            false,
            false,
            4,
            16,
        );
        reopened.establish_lifecycle_host_epoch().unwrap();
        reopened.recover_on_startup().unwrap();
        for _ in 0..8 {
            if reopened
                .observe_lifecycle_unloaded(&unload, &context)
                .unwrap()
                .outcome
                .unloaded()
                .is_some()
            {
                break;
            }
            reopened
                .advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                .unwrap();
        }
        let work = reopened.lifecycle_work_state(&unload, &context).unwrap();
        if let Some(local_binding) = work.local {
            for _ in 0..8 {
                if reopened.pending_workflows().unwrap().is_empty() {
                    break;
                }
                reopened
                    .advance_current_workflow(local_binding.sandbox)
                    .unwrap();
            }
        }
        let obs = reopened
            .observe_lifecycle_unloaded(&unload, &context)
            .unwrap();
        assert!(
            obs.outcome.unloaded().is_some(),
            "C-1 {cut:?}: Pause OpenFence ungraceful cut must converge to Unloaded"
        );
        assert_eq!(
            matrix.lock().unwrap().committed_payload_bytes.as_deref(),
            Some(PAYLOAD)
        );
        drop(reopened);
        let reserve = local::CLEANUP_BYTES + 1000;
        let host_cfg =
            local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
        let journal = ControllerJournal::open_complete(
            &db,
            NAMESPACE,
            host_cfg,
            maintenance_with_tx_inputs(16),
            0,
        )
        .unwrap();
        assert!(journal.uncertain_actions().unwrap().is_empty());
        assert!(
            journal
                .host_slot_inventory()
                .unwrap()
                .iter()
                .all(|(_, p)| *p == HostSlotPhase::Free),
            "c1-ungraceful-{cut:?}: all physical host slots must converge to Free"
        );
    }

    // 2) Full Resume path ungraceful cuts (PrepareVm, ConfigureNetwork, ApplyFilePolicy, ActivateVm).
    for cmd in [
        CommandCut::PrepareVm,
        CommandCut::ConfigureNetwork,
        CommandCut::ApplyFilePolicy,
        CommandCut::ActivateVm,
    ] {
        for cut in [CutPoint::BeforeCommand(cmd), CutPoint::AfterCommand(cmd)] {
            let dir = tempfile::tempdir().unwrap();
            let db = dir.path().join("controller.db");
            let base = base_state();
            let matrix = Arc::new(Mutex::new(MatrixState {
                user_payload_bytes: PAYLOAD.to_vec(),
                ..MatrixState::default()
            }));
            let create = local::request();
            let context = local::context();
            let resume = make_resume_intent(&create);
            let sandbox;
            {
                let app = open_app_with_tx_inputs(
                    &db,
                    Arc::clone(&base),
                    Arc::clone(&matrix),
                    true,
                    false,
                    4,
                    16,
                );
                app.record_lifecycle_intent(&create, &context).unwrap();
                app.establish_lifecycle_host_epoch().unwrap();
                sandbox = app
                    .advance_lifecycle_create_with_verification(
                        &create,
                        &context,
                        Some(local::fixture::template()),
                        local::fixture::compute(),
                        None,
                    )
                    .unwrap()
                    .local
                    .unwrap()
                    .sandbox;
                let unload = prepare_unload(&app, &base, &create);
                assert!(
                    app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                        .unwrap()
                );
                // Drain Gen-1 background reclaim cleanly before arming Gen-2 Resume cut.
                for _ in 0..8 {
                    if app.pending_workflows().unwrap().is_empty() {
                        break;
                    }
                    app.advance_current_workflow(sandbox).unwrap();
                }
                {
                    let mut st = matrix.lock().unwrap();
                    st.physical_open_fence = false;
                    st.physical_prepared = false;
                    st.physical_networked = false;
                    st.physical_file_policy = false;
                    st.physical_activated = false;
                    st.active_cut = Some(cut);
                    st.abort_ungraceful = true;
                    st.cut_fired = false;
                }
                app.record_lifecycle_intent(&resume, &context).unwrap();
                let aborted = run_catching_ungraceful(|| {
                    for _ in 0..4 {
                        let _ = app.advance_recorded_lifecycle_resume(
                            &resume,
                            &resume.request.binding.node,
                            local::fixture::compute(),
                        );
                    }
                });
                assert!(
                    aborted,
                    "Resume {cut:?}: ungraceful abort must unwind out of host call"
                );
            }
            assert!(
                matrix.lock().unwrap().cut_fired,
                "Resume {cut:?}: cut must fire"
            );
            clear_drained_cgroups_on_restart();
            let reopened = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                false,
                false,
                4,
                16,
            );
            reopened.establish_lifecycle_host_epoch().unwrap();
            reopened.recover_on_startup().unwrap();
            for _ in 0..8 {
                if reopened
                    .lifecycle_pending_resumes(&resume.request.binding.node)
                    .unwrap()
                    .is_empty()
                {
                    break;
                }
                reopened
                    .advance_recorded_lifecycle_resume(
                        &resume,
                        &resume.request.binding.node,
                        local::fixture::compute(),
                    )
                    .unwrap();
                reopened.advance_current_workflow(sandbox).unwrap();
            }
            drop(reopened);
            let reserve = local::CLEANUP_BYTES + 1000;
            let host_cfg =
                local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
            let journal = ControllerJournal::open_complete(
                &db,
                NAMESPACE,
                host_cfg,
                maintenance_with_tx_inputs(16),
                0,
            )
            .unwrap();
            let world = journal.world().unwrap();
            let row = world.sandbox_record(sandbox).unwrap();
            assert!(
                matches!(row.phase, core::Phase::Running | core::Phase::Destroyed),
                "Resume {cut:?}: must recover to Running or Destroyed, got {:?}",
                row.phase
            );
        }
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn c3_resume_prepare_vm_under_destroy_converges_unlaunched_and_launched() {
    for already_launched in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let matrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            ..MatrixState::default()
        }));
        let create = local::request();
        let context = local::context();
        let resume = make_resume_intent(&create);
        let mut destroy = create.clone();
        destroy.accepted_version = 4;
        destroy.request.binding.expected = ExpectedSession::Version(3);
        destroy.request.binding.key.sequence = 4.try_into().unwrap();
        destroy.request.operation = LifecycleOperation::Destroy {};
        let sandbox;
        {
            let app = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                true,
                false,
                4,
                16,
            );
            app.record_lifecycle_intent(&create, &context).unwrap();
            app.establish_lifecycle_host_epoch().unwrap();
            sandbox = app
                .advance_lifecycle_create_with_verification(
                    &create,
                    &context,
                    Some(local::fixture::template()),
                    local::fixture::compute(),
                    None,
                )
                .unwrap()
                .local
                .unwrap()
                .sandbox;
            let unload = prepare_unload(&app, &base, &create);
            assert!(
                app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                    .unwrap()
            );
            for _ in 0..8 {
                if app.pending_workflows().unwrap().is_empty() {
                    break;
                }
                app.advance_current_workflow(sandbox).unwrap();
            }
            {
                let mut st = matrix.lock().unwrap();
                st.physical_open_fence = false;
                st.physical_prepared = false;
                st.physical_networked = false;
                st.physical_file_policy = false;
                st.physical_activated = false;
                st.physical_terminal_fence = false;
                st.physical_vm_stopped = false;
                st.physical_vm_cleaned = false;
                st.physical_slot_closed = false;
                st.reclaimed_aborted_prepare = false;
                st.reclaim_prepare_calls = 0;
                st.active_cut = Some(if already_launched {
                    CutPoint::AfterCommand(CommandCut::PrepareVm)
                } else {
                    CutPoint::BeforeCommand(CommandCut::PrepareVm)
                });
                st.abort_ungraceful = true;
                st.cut_fired = false;
            }
            app.record_lifecycle_intent(&resume, &context).unwrap();
            let aborted = run_catching_ungraceful(|| {
                let _ = app.advance_recorded_lifecycle_resume(
                    &resume,
                    &resume.request.binding.node,
                    local::fixture::compute(),
                );
            });
            assert!(
                aborted,
                "C-3 already_launched={already_launched}: must abort during Resume PrepareVm"
            );
        }
        clear_drained_cgroups_on_restart();
        // Reopen and record Destroy while Resume PrepareVm is Dispatched/uncertain.
        let reopened = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            false,
            true,
            4,
            16,
        );
        reopened.establish_lifecycle_host_epoch().unwrap();
        reopened
            .record_lifecycle_intent(&destroy, &context)
            .unwrap();
        for _ in 0..8 {
            if reopened.pending_workflows().unwrap().is_empty() {
                break;
            }
            reopened.advance_current_workflow(sandbox).unwrap();
        }
        let (reclaim_calls, reclaimed_aborted) = {
            let st = matrix.lock().unwrap();
            (st.reclaim_prepare_calls, st.reclaimed_aborted_prepare)
        };
        assert!(
            reopened.pending_workflows().unwrap().is_empty(),
            "C-3 already_launched={already_launched}: zero pending workflows expected after recovery"
        );
        if !already_launched {
            assert!(
                reclaim_calls >= 1 && reclaimed_aborted,
                "C-3 unlaunched Resume PrepareVm under Revoking must invoke reclaim_incomplete_prepare and tombstone"
            );
        }
        drop(reopened);
        let reserve = local::CLEANUP_BYTES + 1000;
        let host_cfg =
            local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
        let journal = ControllerJournal::open_complete(
            &db,
            NAMESPACE,
            host_cfg,
            maintenance_with_tx_inputs(16),
            0,
        )
        .unwrap();
        let world = journal.world().unwrap();
        let row = world.sandbox_record(sandbox).unwrap();
        assert_eq!(
            row.phase,
            core::Phase::Destroyed,
            "C-3 already_launched={already_launched}: must converge to Destroyed"
        );
        assert!(row.terminal);
        if already_launched {
            assert!(
                world.effect_ids().iter().any(|e| {
                    e.command().sandbox() == sandbox
                        && matches!(e.command(), core::Command::StopVm { generation: 2, .. })
                        && matches!(
                            world.effect_status(e),
                            Some(core::EffectStatus::Acknowledged(_))
                        )
                }),
                "C-3 already_launched=true: record_late_startup must run and acknowledge gen-2 StopVm"
            );
        }
        assert!(journal.uncertain_actions().unwrap().is_empty());
        assert!(
            journal
                .host_slot_inventory()
                .unwrap()
                .iter()
                .all(|(_, p)| *p == HostSlotPhase::Free),
            "c3-launched-{already_launched}: all physical host slots must converge to Free"
        );
    }
}

#[test]
fn journal_crash_injector_before_and_after_commit_roundtrip() {
    for target in [CrashPoint::BeforeCommit, CrashPoint::AfterCommit] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let reserve = local::CLEANUP_BYTES + 1000;
        let create = local::request();
        let context = local::context();
        {
            let host_cfg =
                local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
            let mut journal = ControllerJournal::open_complete(
                &db,
                NAMESPACE,
                host_cfg,
                maintenance_with_tx_inputs(16),
                0,
            )
            .unwrap();
            journal
                .initialize_lifecycle_inbox(
                    local::config(),
                    local::source_limits(),
                    &mut NeverCrash,
                )
                .unwrap();
            let mut injector = OneShotCrashInjector::new(target);
            let err = journal
                .record_lifecycle_intent(&create, &context, &mut injector)
                .unwrap_err();
            assert!(injector.fired, "{target:?}: crash injector must fire");
            assert!(
                matches!(err, JournalError::InjectedCrash(p) if p == target),
                "expected InjectedCrash({target:?}), got {err:?}"
            );
        }
        clear_drained_cgroups_on_restart();
        // Reopen from disk and verify exact BeforeCommit rollback vs AfterCommit durability.
        let host_cfg =
            local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
        let mut reopened = ControllerJournal::open_complete(
            &db,
            NAMESPACE,
            host_cfg,
            maintenance_with_tx_inputs(16),
            0,
        )
        .unwrap();
        let pending = reopened
            .lifecycle_pending_creates(&create.request.binding.node)
            .unwrap();
        match target {
            CrashPoint::BeforeCommit => {
                assert!(
                    pending.is_empty(),
                    "BeforeCommit crash must roll back uncommitted intent"
                );
                // Re-recording must succeed cleanly.
                let state = reopened
                    .record_lifecycle_intent(&create, &context, &mut NeverCrash)
                    .unwrap();
                assert!(state.current);
            }
            CrashPoint::AfterCommit => {
                assert_eq!(
                    pending.len(),
                    1,
                    "AfterCommit crash must preserve committed intent"
                );
                // Replaying must be idempotent.
                let state = reopened
                    .record_lifecycle_intent(&create, &context, &mut NeverCrash)
                    .unwrap();
                assert!(state.current);
            }
            _ => unreachable!(),
        }
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn background_reclaim_commit_count_and_dual_gen_interleaved_abort() {
    // Part A: verify bounded SQLite commit count for coalesced background reclaim.
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState {
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let create = local::request();
    let context = local::context();
    let app = open_app_with_tx_inputs(
        &db,
        Arc::clone(&base),
        Arc::clone(&matrix),
        true,
        false,
        4,
        16,
    );
    app.record_lifecycle_intent(&create, &context).unwrap();
    app.establish_lifecycle_host_epoch().unwrap();
    let sandbox = app
        .advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap()
        .sandbox;
    let unload = prepare_unload(&app, &base, &create);
    assert!(
        app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
            .unwrap()
    );
    let mut bg_reclaim_commits = 0_u64;
    for _ in 0..8 {
        if app.pending_workflows().unwrap().is_empty() {
            break;
        }
        app.advance_current_workflow(sandbox).unwrap();
        bg_reclaim_commits = bg_reclaim_commits.saturating_add(app.last_advance_sqlite_commits());
    }
    assert!(
        bg_reclaim_commits <= 3,
        "expected coalesced post-fast-commit reclaim commits (StopVm + coalesced CleanupVm/CleanupSlot/BeginRelease + ConfirmRelease <= 3), got {bg_reclaim_commits}"
    );
    assert!(app.pending_workflows().unwrap().is_empty());

    // Part B: dual-generation interleaved Fast-Commit Paused + inbox Resume + mid-reclaim abort.
    let dir2 = tempfile::tempdir().unwrap();
    let db2 = dir2.path().join("controller.db");
    let base2 = base_state();
    let matrix2 = Arc::new(Mutex::new(MatrixState {
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let resume = make_resume_intent(&create);
    let sandbox2;
    {
        let app2 = open_app_with_tx_inputs(
            &db2,
            Arc::clone(&base2),
            Arc::clone(&matrix2),
            true,
            false,
            4,
            16,
        );
        app2.record_lifecycle_intent(&create, &context).unwrap();
        app2.establish_lifecycle_host_epoch().unwrap();
        sandbox2 = app2
            .advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap()
            .local
            .unwrap()
            .sandbox;
        let unload2 = prepare_unload(&app2, &base2, &create);
        assert!(
            app2.advance_recorded_lifecycle_unload(&unload2, &unload2.request.binding.node)
                .unwrap()
        );
        {
            let mut st = matrix2.lock().unwrap();
            st.active_cut = Some(CutPoint::BeforeCommand(CommandCut::PostCommitCleanupSlot));
            st.abort_ungraceful = true;
        }
        app2.record_lifecycle_intent(&resume, &context).unwrap();
        let aborted = run_catching_ungraceful(|| {
            let _ = app2.advance_recorded_lifecycle_resume(
                &resume,
                &resume.request.binding.node,
                local::fixture::compute(),
            );
        });
        assert!(
            aborted,
            "dual-gen interleaved cut must abort during background CleanupSlot"
        );
    }
    clear_drained_cgroups_on_restart();
    let reopened2 = open_app_with_tx_inputs(
        &db2,
        Arc::clone(&base2),
        Arc::clone(&matrix2),
        false,
        false,
        4,
        16,
    );
    reopened2.establish_lifecycle_host_epoch().unwrap();
    reopened2.recover_on_startup().unwrap();
    for _ in 0..8 {
        if reopened2
            .lifecycle_pending_resumes(&resume.request.binding.node)
            .unwrap()
            .is_empty()
        {
            break;
        }
        reopened2
            .advance_recorded_lifecycle_resume(
                &resume,
                &resume.request.binding.node,
                local::fixture::compute(),
            )
            .unwrap();
        reopened2.advance_current_workflow(sandbox2).unwrap();
    }
    assert!(
        reopened2
            .lifecycle_pending_resumes(&resume.request.binding.node)
            .unwrap()
            .is_empty(),
        "dual-gen interleaved Resume must converge cleanly after mid-reclaim crash"
    );
    assert_eq!(
        matrix2.lock().unwrap().committed_payload_bytes.as_deref(),
        Some(PAYLOAD)
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn workflow_tx_crash_hook_before_and_after_commit_roundtrip() {
    for target in [CrashPoint::BeforeCommit, CrashPoint::AfterCommit] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let matrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            ..MatrixState::default()
        }));
        let create = local::request();
        let context = local::context();
        let armed = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let armed_hook = Arc::clone(&armed);
        let fired = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let fired_hook = Arc::clone(&fired);
        let sandbox;
        {
            let app = open_app_with_tx_inputs(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                true,
                false,
                4,
                16,
            )
            .with_crash_hook(Arc::new(move |point| {
                if armed_hook.load(std::sync::atomic::Ordering::SeqCst)
                    && point == target
                    && !fired_hook.swap(true, std::sync::atomic::Ordering::SeqCst)
                {
                    return Err(JournalError::InjectedCrash(point));
                }
                Ok(())
            }));
            app.record_lifecycle_intent(&create, &context).unwrap();
            app.establish_lifecycle_host_epoch().unwrap();
            // Arm strictly before `workflow_tx` execution so the crash fires inside
            // `flush_stutter_batch_and_advance`, NOT during `record_lifecycle_intent`.
            armed.store(true, std::sync::atomic::Ordering::SeqCst);
            let result = app.advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            );
            assert!(
                result.is_err(),
                "workflow_tx {target:?}: injected crash hook must abort commit"
            );
            sandbox = app
                .lifecycle_work_state(&create, &context)
                .unwrap()
                .local
                .map(|b| b.sandbox);
        }
        assert!(
            fired.load(std::sync::atomic::Ordering::SeqCst),
            "workflow_tx {target:?}: crash hook must actually fire"
        );
        clear_drained_cgroups_on_restart();
        let reopened = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            false,
            false,
            4,
            16,
        );
        reopened.establish_lifecycle_host_epoch().unwrap();
        reopened.recover_on_startup().unwrap();
        let resolved_sandbox = if let Some(id) = sandbox {
            for _ in 0..8 {
                if reopened.pending_workflows().unwrap().is_empty() {
                    break;
                }
                reopened.advance_current_workflow(id).unwrap();
            }
            id
        } else {
            // `BeforeCommit` rolled back admission cleanly; replay must converge to Running.
            assert_eq!(target, CrashPoint::BeforeCommit);
            let work = reopened
                .advance_lifecycle_create_with_verification(
                    &create,
                    &context,
                    Some(local::fixture::template()),
                    local::fixture::compute(),
                    None,
                )
                .unwrap();
            let id = work.local.unwrap().sandbox;
            for _ in 0..8 {
                if reopened.pending_workflows().unwrap().is_empty() {
                    break;
                }
                reopened.advance_current_workflow(id).unwrap();
            }
            id
        };
        let reserve = local::CLEANUP_BYTES + 1000;
        let host_cfg =
            local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
        drop(reopened);
        let journal = ControllerJournal::open_complete(
            &db,
            NAMESPACE,
            host_cfg,
            maintenance_with_tx_inputs(16),
            0,
        )
        .unwrap();
        let world = journal.world().unwrap();
        let row = world.sandbox_record(resolved_sandbox).unwrap();
        assert!(
            matches!(row.phase, core::Phase::Running | core::Phase::Destroyed),
            "workflow_tx {target:?}: must converge to Running or Destroyed, got {:?}",
            row.phase
        );
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn configure_network_ipv4_ungraceful_abort_cuts_converge_without_leaks() {
    for cut in [
        CutPoint::BeforeCommand(CommandCut::ConfigureNetwork),
        CutPoint::AfterCommand(CommandCut::ConfigureNetwork),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let mut initial = MatrixState::new(cut);
        initial.abort_ungraceful = true;
        initial.public_ipv4_ready = true;
        let matrix = Arc::new(Mutex::new(initial));
        // Build a REAL `NetworkPolicy::Ipv4` create request (`allow_internet_access: Some(true)`),
        // NOT `local::request()` which sets `allow_internet_access: Some(false)` (`DenyAll`).
        let mut create = local::request();
        let options = sandproof_controller_service::CreateOptions {
            networking: Some(sandproof_controller_service::CreateNetworking {
                allow_internet_access: Some(true),
                network: None,
            }),
            ..sandproof_controller_service::CreateOptions::default()
        };
        if let LifecycleOperation::Create {
            create: ref mut binding,
            ..
        } = create.request.operation
        {
            binding.options = serde_json::to_vec(&options).unwrap();
        }
        let context = local::context();
        let sandbox;
        {
            let app = open_app_with_tx_inputs_and_ipv4(
                &db,
                Arc::clone(&base),
                Arc::clone(&matrix),
                true,
                false,
                4,
                16,
                true,
            );
            app.record_lifecycle_intent(&create, &context).unwrap();
            app.establish_lifecycle_host_epoch().unwrap();
            let mut inner_err = None;
            let aborted = run_catching_ungraceful(|| {
                let res = app.advance_lifecycle_create_with_verification(
                    &create,
                    &context,
                    Some(local::fixture::template()),
                    local::fixture::compute(),
                    None,
                );
                if let Err(err) = res {
                    inner_err = Some(err);
                }
            });
            let (cut_fired, saw_ipv4) = {
                let st = matrix.lock().unwrap();
                (st.cut_fired, st.saw_ipv4_configure_network)
            };
            assert!(
                aborted,
                "ConfigureNetwork(Ipv4) {cut:?}: ungraceful abort must unwind (err={inner_err:?}, cut_fired={cut_fired}, saw_ipv4={saw_ipv4})"
            );
            sandbox = app
                .lifecycle_work_state(&create, &context)
                .unwrap()
                .local
                .unwrap()
                .sandbox;
        }
        assert!(matrix.lock().unwrap().cut_fired);
        clear_drained_cgroups_on_restart();
        let reopened = open_app_with_tx_inputs_and_ipv4(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            false,
            false,
            4,
            16,
            true,
        );
        reopened.establish_lifecycle_host_epoch().unwrap();
        reopened.recover_on_startup().unwrap();
        for _ in 0..8 {
            if reopened.pending_workflows().unwrap().is_empty() {
                break;
            }
            reopened.advance_current_workflow(sandbox).unwrap();
        }
        assert!(
            matrix.lock().unwrap().saw_ipv4_configure_network,
            "ConfigureNetwork(Ipv4) {cut:?}: test MUST execute a real NetworkPolicy::Ipv4 command"
        );
        assert!(
            reopened.pending_workflows().unwrap().is_empty(),
            "ConfigureNetwork(Ipv4) {cut:?}: zero pending workflows expected"
        );
        drop(reopened);
        let reserve = local::CLEANUP_BYTES + 1000;
        let host_cfg =
            local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
        let journal = ControllerJournal::open_complete(
            &db,
            NAMESPACE,
            host_cfg,
            maintenance_with_tx_inputs(16),
            0,
        )
        .unwrap();
        let phase = journal
            .world()
            .unwrap()
            .sandbox_record(sandbox)
            .unwrap()
            .phase;
        assert!(
            matches!(phase, core::Phase::Running | core::Phase::Destroyed),
            "ConfigureNetwork(Ipv4) {cut:?}: must recover to Running or Destroyed, got {phase:?}"
        );
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn paused_fast_commit_reclaim_with_queued_destroy_dual_gen_abort() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState {
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let create = local::request();
    let context = local::context();
    let mut destroy = create.clone();
    destroy.accepted_version = 3;
    destroy.request.binding.expected = ExpectedSession::Version(2);
    destroy.request.binding.key.sequence = 3.try_into().unwrap();
    destroy.request.operation = LifecycleOperation::Destroy {};
    let sandbox;
    {
        let app = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            true,
            false,
            4,
            16,
        );
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        sandbox = app
            .advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap()
            .local
            .unwrap()
            .sandbox;
        let unload = prepare_unload(&app, &base, &create);
        assert!(
            app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                .unwrap()
        );
        // Arm ungraceful crash mid-reclaim while queued Destroy arrives.
        {
            let mut st = matrix.lock().unwrap();
            st.active_cut = Some(CutPoint::BeforeCommand(CommandCut::PostCommitCleanupVm));
            st.abort_ungraceful = true;
        }
        // Recording Destroy while Unload's background reclaim is still active
        // must fail closed with `UnresolvedAction` (until reclaim drains); record
        // again with `.unwrap()` after draining Paused reclaim below.
        let pre_destroy = app.record_lifecycle_intent(&destroy, &context);
        assert!(
            matches!(pre_destroy, Err(JournalError::UnresolvedAction)),
            "pre-crash Destroy record while reclaim is unresolved must return UnresolvedAction: {pre_destroy:?}"
        );
        let aborted = run_catching_ungraceful(|| {
            let _ = app.advance_current_workflow(sandbox);
        });
        assert!(
            aborted,
            "dual-gen queued Destroy cut must abort during background CleanupVm"
        );
    }
    clear_drained_cgroups_on_restart();
    let reopened = open_app_with_tx_inputs(
        &db,
        Arc::clone(&base),
        Arc::clone(&matrix),
        false,
        true,
        4,
        16,
    );
    reopened.establish_lifecycle_host_epoch().unwrap();
    reopened.recover_on_startup().unwrap();
    // 1. Drain Paused background reclaim cleanly first.
    for _ in 0..8 {
        if reopened.pending_workflows().unwrap().is_empty() {
            break;
        }
        reopened.advance_current_workflow(sandbox).unwrap();
    }
    // 2. Strictly record + execute Destroy and assert Phase::Destroyed && lifecycle_destroy_cleaned == true.
    reopened
        .record_lifecycle_intent(&destroy, &context)
        .unwrap();
    for _ in 0..8 {
        reopened.accept_due_work().unwrap();
        if reopened.pending_workflows().unwrap().is_empty() {
            break;
        }
        reopened.advance_current_workflow(sandbox).unwrap();
    }
    assert!(
        reopened.pending_workflows().unwrap().is_empty(),
        "dual-gen queued Destroy must converge cleanly after mid-reclaim crash"
    );
    assert_eq!(
        matrix.lock().unwrap().committed_payload_bytes.as_deref(),
        Some(PAYLOAD)
    );
    drop(reopened);
    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
    let journal = ControllerJournal::open_complete(
        &db,
        NAMESPACE,
        host_cfg.clone(),
        maintenance_with_tx_inputs(16),
        0,
    )
    .unwrap();
    assert_eq!(
        journal
            .world()
            .unwrap()
            .sandbox_record(sandbox)
            .unwrap()
            .phase,
        core::Phase::Destroyed,
        "dual-gen-paused-destroy: sandbox must reach Phase::Destroyed"
    );
    assert!(
        journal.uncertain_actions().unwrap().is_empty(),
        "dual-gen-paused-destroy: zero uncertain actions expected"
    );
    assert!(
        journal
            .host_slot_inventory()
            .unwrap()
            .iter()
            .all(|(_, p)| *p == HostSlotPhase::Free),
        "dual-gen-paused-destroy: all host slots must be free"
    );
    drop(journal);
    // Retire captured snapshot material and assert `lifecycle_destroy_cleaned == true`.
    let retire_app = open_app_with_tx_inputs(
        &db,
        Arc::clone(&base),
        Arc::clone(&matrix),
        false,
        true,
        4,
        16,
    );
    retire_app.establish_lifecycle_host_epoch().unwrap();
    let _ = retire_app.maintain().unwrap();
    assert!(
        retire_app
            .lifecycle_destroy_cleaned(&destroy, &context)
            .unwrap(),
        "dual-gen queued Destroy must report lifecycle_destroy_cleaned == true"
    );
    drop(retire_app);
    let journal = ControllerJournal::open_complete(
        &db,
        NAMESPACE,
        host_cfg,
        maintenance_with_tx_inputs(16),
        0,
    )
    .unwrap();
    assert!(
        journal.uncertain_actions().unwrap().is_empty(),
        "dual-gen-paused-destroy: zero uncertain actions expected after retirement"
    );
    assert!(
        journal
            .host_slot_inventory()
            .unwrap()
            .iter()
            .all(|(_, p)| *p == HostSlotPhase::Free),
        "dual-gen-paused-destroy: all host slots must remain free after retirement"
    );
}

#[test]
fn speculative_resume_configure_network_deny_all_uses_restore_world_override() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState {
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let create = local::request();
    let context = local::context();
    let resume = make_resume_intent(&create);
    let app = open_app_with_tx_inputs(
        &db,
        Arc::clone(&base),
        Arc::clone(&matrix),
        true,
        false,
        4,
        16,
    );
    app.record_lifecycle_intent(&create, &context).unwrap();
    app.establish_lifecycle_host_epoch().unwrap();
    let sandbox = app
        .advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap()
        .sandbox;
    let unload = prepare_unload(&app, &base, &create);
    assert!(
        app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
            .unwrap()
    );
    for _ in 0..8 {
        if app.pending_workflows().unwrap().is_empty() {
            break;
        }
        app.advance_current_workflow(sandbox).unwrap();
    }
    // Reset counters before Resume so only Resume's ConfigureNetwork(DenyAll) is counted.
    {
        let mut st = matrix.lock().unwrap();
        st.restore_deny_all_calls = 0;
        st.plain_exec_deny_all_calls = 0;
    }
    app.record_lifecycle_intent(&resume, &context).unwrap();
    for _ in 0..8 {
        if app
            .lifecycle_pending_resumes(&resume.request.binding.node)
            .unwrap()
            .is_empty()
        {
            break;
        }
        app.advance_recorded_lifecycle_resume(
            &resume,
            &resume.request.binding.node,
            local::fixture::compute(),
        )
        .unwrap();
        app.advance_current_workflow(sandbox).unwrap();
    }
    assert!(
        app.lifecycle_pending_resumes(&resume.request.binding.node)
            .unwrap()
            .is_empty(),
        "Resume must complete cleanly"
    );
    let (restore_calls, plain_calls) = {
        let st = matrix.lock().unwrap();
        (st.restore_deny_all_calls, st.plain_exec_deny_all_calls)
    };
    assert_eq!(
        restore_calls, 1,
        "Resume ConfigureNetwork(DenyAll) must route through execute_lifecycle_restore_action"
    );
    assert_eq!(
        plain_calls, 0,
        "Resume ConfigureNetwork(DenyAll) must NEVER fall through to plain host.execute()"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn resume_enforces_activate_before_apply_file_policy_without_host_invariant_livelock() {
    for inject_speculative_unknown in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("controller.db");
        let base = base_state();
        let matrix = Arc::new(Mutex::new(MatrixState {
            user_payload_bytes: PAYLOAD.to_vec(),
            enforce_restore_running_file_policy: true,
            fail_first_speculative_restore_network_unknown: inject_speculative_unknown,
            ..MatrixState::default()
        }));
        let create = local::request();
        let context = local::context();
        let resume = make_resume_intent(&create);
        let app = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            true,
            false,
            4,
            16,
        );
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        let sandbox = app
            .advance_lifecycle_create_with_verification(
                &create,
                &context,
                Some(local::fixture::template()),
                local::fixture::compute(),
                None,
            )
            .unwrap()
            .local
            .unwrap()
            .sandbox;
        let unload = prepare_unload(&app, &base, &create);
        assert!(
            app.advance_recorded_lifecycle_unload(&unload, &unload.request.binding.node)
                .unwrap()
        );
        for _ in 0..8 {
            if app.pending_workflows().unwrap().is_empty() {
                break;
            }
            app.advance_current_workflow(sandbox).unwrap();
        }
        {
            let mut st = matrix.lock().unwrap();
            st.physical_prepared = false;
            st.physical_networked = false;
            st.physical_activated = false;
            st.physical_file_policy = false;
            st.restore_snapshot_running = false;
            st.restore_command_order.clear();
            st.restore_host_invariant_faults = 0;
        }
        app.record_lifecycle_intent(&resume, &context).unwrap();
        for _ in 0..12 {
            if app
                .lifecycle_pending_resumes(&resume.request.binding.node)
                .unwrap()
                .is_empty()
            {
                break;
            }
            app.advance_recorded_lifecycle_resume(
                &resume,
                &resume.request.binding.node,
                local::fixture::compute(),
            )
            .unwrap();
            app.advance_current_workflow(sandbox).unwrap();
        }
        assert!(
            app.lifecycle_pending_resumes(&resume.request.binding.node)
                .unwrap()
                .is_empty(),
            "Resume must complete cleanly without livelock (inject_speculative_unknown={inject_speculative_unknown})"
        );
        let (faults, order) = {
            let st = matrix.lock().unwrap();
            (
                st.restore_host_invariant_faults,
                st.restore_command_order.clone(),
            )
        };
        assert_eq!(
            faults, 0,
            "Resume must incur 0 HostInvariant faults (order={order:?}, inject_speculative_unknown={inject_speculative_unknown})"
        );
        let expected_order: &[&str] = if inject_speculative_unknown {
            &[
                "PrepareVm",
                "ConfigureNetwork",
                "ConfigureNetwork",
                "ActivateVm",
                "ApplyFilePolicy",
            ]
        } else {
            &[
                "PrepareVm",
                "ConfigureNetwork",
                "ActivateVm",
                "ApplyFilePolicy",
            ]
        };
        assert_eq!(
            order.as_slice(),
            expected_order,
            "Resume must execute ConfigureNetwork while Paused and ApplyFilePolicy strictly AFTER ActivateVm"
        );
        let observed = app.observe_lifecycle_resume(&resume, &context).unwrap();
        assert!(
            matches!(
                observed.readiness,
                sandproof_protocol::lifecycle::CurrentResumeReadiness::Observed { .. }
            ),
            "Resume must be Observed after completion: {observed:?}"
        );
    }
}

#[test]
fn fork_prepare_unknown_with_claimed_netns_auto_heals_to_running() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState {
        is_fork_prepare: true,
        fail_first_fork_prepare_unknown: true,
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let create = local::request();
    let context = local::context();

    let sandbox = {
        let app = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            true,
            false,
            4,
            16,
        );
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        let started = app.advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        );
        // The first pass leaves PrepareVm in OutcomeUnknown with a claimed netns.
        let _ = started;
        app.pending_workflows()
            .unwrap()
            .into_iter()
            .next()
            .unwrap()
            .0
    };
    {
        let st = matrix.lock().unwrap();
        assert!(
            st.fork_claimed_netns,
            "test must simulate claimed netns after Unknown"
        );
        assert!(
            !st.physical_prepared,
            "VM must not yet be physically prepared"
        );
        assert_eq!(st.reclaim_prepare_calls, 0);
    }

    // Cold restart: recovery::reclaim_uncertain_actions must defer fork prepare,
    // and execution::reconcile_current_actions must call continue_unlaunched_fork_prepare
    // to clean the claimed netns and converge the sandbox to Running.
    clear_drained_cgroups_on_restart();
    let app = open_app_with_tx_inputs(
        &db,
        Arc::clone(&base),
        Arc::clone(&matrix),
        false,
        false,
        4,
        16,
    );
    let _ = app.recover_on_startup().unwrap();
    assert_eq!(
        matrix.lock().unwrap().reclaim_prepare_calls,
        0,
        "recover_on_startup must defer unlaunched Fork PrepareVm instead of tombstoning it"
    );
    app.establish_lifecycle_host_epoch().unwrap();
    for _ in 0..8 {
        if app.pending_workflows().unwrap().is_empty() {
            break;
        }
        app.advance_current_workflow(sandbox).unwrap();
    }
    let st = matrix.lock().unwrap();
    assert_eq!(
        st.reclaim_prepare_calls, 0,
        "unlaunched Mode 1 Fork PrepareVm must never tombstone via reclaim_incomplete_prepare"
    );
    assert_eq!(
        st.fork_continue_calls, 1,
        "reconcile_current_actions must invoke continue_unlaunched_fork_prepare exactly once"
    );
    assert!(
        !st.fork_claimed_netns,
        "claimed netns must be cleaned during fork continue"
    );
    drop(st);
    drop(app);

    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
            .unwrap();
    let world = journal.world().unwrap();
    let record = world.sandbox_record(sandbox).unwrap();
    assert_eq!(record.phase, core::Phase::Running);
    assert!(!record.terminal);
    assert!(journal.uncertain_actions().unwrap().is_empty());
}

#[test]
fn fork_prepare_unknown_under_terminal_revoking_reclaims_without_relaunch() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let base = base_state();
    let matrix = Arc::new(Mutex::new(MatrixState {
        is_fork_prepare: true,
        fail_first_fork_prepare_unknown: true,
        user_payload_bytes: PAYLOAD.to_vec(),
        ..MatrixState::default()
    }));
    let create = local::request();
    let context = local::context();
    let mut destroy = create.clone();
    destroy.accepted_version = 2;
    destroy.request.binding.expected = ExpectedSession::Version(1);
    destroy.request.binding.key.sequence = 2.try_into().unwrap();
    destroy.request.operation = LifecycleOperation::Destroy {};

    let sandbox = {
        let app = open_app_with_tx_inputs(
            &db,
            Arc::clone(&base),
            Arc::clone(&matrix),
            true,
            false,
            4,
            16,
        );
        app.record_lifecycle_intent(&create, &context).unwrap();
        app.establish_lifecycle_host_epoch().unwrap();
        let _ = app.advance_lifecycle_create_with_verification(
            &create,
            &context,
            Some(local::fixture::template()),
            local::fixture::compute(),
            None,
        );
        let sb = app
            .pending_workflows()
            .unwrap()
            .into_iter()
            .next()
            .unwrap()
            .0;
        app.record_lifecycle_intent(&destroy, &context).unwrap();
        sb
    };
    assert!(matrix.lock().unwrap().fork_claimed_netns);

    // Cold restart with terminal Revoking: must reclaim without relaunching.
    clear_drained_cgroups_on_restart();
    let app = open_app_with_tx_inputs(
        &db,
        Arc::clone(&base),
        Arc::clone(&matrix),
        false,
        true,
        4,
        16,
    );
    for _ in 0..10 {
        if app.pending_workflows().unwrap().is_empty() {
            break;
        }
        let _ = app.advance_current_workflow(sandbox);
    }
    let st = matrix.lock().unwrap();
    assert_eq!(
        st.fork_continue_calls, 0,
        "terminal Revoking Fork PrepareVm must never call continue_unlaunched_fork_prepare"
    );
    assert!(
        st.reclaim_prepare_calls >= 1,
        "terminal Revoking Fork PrepareVm must reclaim via reclaim_incomplete_prepare"
    );
    drop(st);
    drop(app);

    let reserve = local::CLEANUP_BYTES + 1000;
    let host_cfg =
        local::fixture::complete_fixture::host(&db, NAMESPACE, 4, 2 * 1024 * 1024, reserve);
    let journal =
        ControllerJournal::open_complete(&db, NAMESPACE, host_cfg, local::maintenance(), 0)
            .unwrap();
    let world = journal.world().unwrap();
    let record = world.sandbox_record(sandbox).unwrap();
    assert!(record.terminal);
    assert_eq!(record.phase, core::Phase::Destroyed);
}
