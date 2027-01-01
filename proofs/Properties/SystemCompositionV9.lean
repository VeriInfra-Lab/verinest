import Qedup
import Proofs.Models.LifecycleKernel
import Proofs.Properties.PauseContinueSafety
import Proofs.Properties.ResumeLineageSafety
import Proofs.Properties.MaterialRetentionSafety
import Proofs.Properties.FastCommitLazyReclaim.FastCommitLazyReclaim
import Proofs.Properties.StutteringCoalescing.StutteringCoalescing
import Proofs.Properties.ConsolidatedPrepareIntent.ConsolidatedPrepareIntent
import Proofs.Properties.PauseDispatchAlignment
import Proofs.Properties.CrossServiceLiveness.CrossServiceLiveness
import Proofs.Properties.HostRuntimeSafety
import Proofs.Properties.ExternalBridgeEquiv
import Proofs.Properties.Mode2BranchdIsolationSafety
import Proofs.Properties.SystemRefinement.Contract
import Proofs.Units.CenterCore.Leaf.Proof.Leaf
import Proofs.Units.CenterCore.LifecycleState.Proof.LifecycleState
import Proofs.Units.CenterCore.Proof.NextLifecycleVersion
import Proofs.Units.CenterCore.ValidityProof.Proof.ValidityProof
import Proofs.Units.CenterService.AutoResume.Proof.AutoResume
import Proofs.Units.CenterService.LifecycleDispatch.Proof.LifecycleDispatch
import Proofs.Units.ControllerCore.AccessGate.Proof.AccessGate
import Proofs.Units.ControllerCore.CoreSteps.Proof.CoreSteps
import Proofs.Units.ControllerCore.Maintenance.Proof.SlotsFull
import Proofs.Units.ControllerCore.NetworkPolicy.Proof.NetworkPolicy
import Proofs.Units.ControllerCore.Promote.Proof.Promote
import Proofs.Units.ControllerCore.StateMachine.Proof.StateMachine
import Proofs.Units.ControllerCore.TerminalCleanup.Proof.TerminalCleanup
import Proofs.Units.ControllerCore.WorkflowEffects.Proof.WorkflowEffects
import Proofs.Units.ControllerService.CoordinatorFlow.Proof.CoordinatorFlow
import Proofs.Units.ControllerService.CrashDispatch.Proof.CrashDispatch
import Proofs.Units.ControllerService.DeltaBoxGuard.Proof.DeltaBoxGuard
import Proofs.Units.ControllerService.FullCapture.Proof.FullCapture
import Proofs.Units.ControllerService.LifecycleInbox.Proof.LifecycleInbox
import Proofs.Units.ControllerService.Retirement.Proof.Retirement
import Proofs.Units.ControllerService.StartupInventory.Proof.StartupInventory
import Proofs.Units.GuestService.SessionAuth.Proof.SessionAuth
import Proofs.Units.HostNode.Inventory.Proof.Inventory
import Proofs.Units.HostNode.PrewarmPool.Proof.PrewarmPool
import Proofs.Units.HostNode.Recovery.Proof.Recovery
import Proofs.Units.HostService.IdlePolicy.Proof.IdlePolicy
import Proofs.Units.HostService.Scheduler.Proof.Scheduler
import Proofs.Units.Protocol.Lifecycle.Proof.Lifecycle
import Proofs.Units.SandboxRuntime.EgressFirewall.Proof.EgressFirewall
import Proofs.Units.SandboxRuntime.JailerPolicy.Proof.JailerPolicy
import Proofs.Units.SandboxRuntime.RetirementPlan.Proof.RetirementPlan
import Proofs.Units.SandboxRuntime.TemplateRestore.Proof.TemplateRestore

/-!
# V9 Top-Level System Composition (`SystemCompositionV9`)

Assembles the pure control-plane, lifecycle protocol, center dispatch/reconcile routing, main
host-controller state machine, host-runtime decision & retirement verification, concurrent
write-drain, DeltaBox kernel-mode guard, V4 terminal cleanup, multi-tenant access/anti-SSRF/
dual-layer egress/non-root jailer, Mode 2 `sandproof-branchd` isolation, and state-machine
stuttering refinement verification kernel (`L3:KernelProved`, 0 unresolved internal boundaries)
across 11 verified Rust crates, partitioned cleanly into **two disjoint SOSP safety classes**
(each verified property conjoined once):
1. **`V9CrashSafeLifecyclePersistence`**: `LC-G1..G4`, `LC_BoundedConvergence`,
   `SystemRefinement` (including `V9RefinementLazyReclaimConvergence`),
   `CrossServiceLiveness` (including `CrossServiceFastCommitUnloadConvergence` and
   `FastCommitLazyReclaimMaster`), `V9HostRuntimePersistenceSafety`,
   `V9ExternalBridgePersistenceSafety`, `V9CenterValiditySafety`,
   `V9CenterLifecycleStateSafety`, `V9CenterServiceDispatchSafety`,
   `V9ProtocolLifecycleSafety`, `V9ControllerStateMachineSafety`,
   `V9ControllerCoreStepsSafety`, `V9ControllerWorkflowEffectsSafety`,
   `V9ControllerCoordinatorFlowSafety`, `V9ControllerLifecycleInboxSafety`,
   `V9StartupInventoryCompletenessSafety`, `V9CrashDispatchRoutingSafety`,
   `V9DeltaBoxAndCleanupSafety`, `V9PromoteSafety`, `V9RuntimeTemplateRestoreSafety`,
   `V9RuntimeRetirementSafety`, `V9HostSchedulerSafety`, and `V9HostPrewarmPoolSafety`;
2. **`V9IsolationAndAccessContainment`**: multi-tenant `AccessGate` (14 unique specs) +
   canonical `StateMachine.AuthorizedIff`, anti-SSRF `NetworkPolicy` (9), dual-layer
   `EgressFirewall` (11), non-root `JailerPolicy` (6), anti-SyncJack `PromoteDiff` (3),
   3 `Sr*Ipv4*` cross-crate firewall bridges, `V9HostRuntimeIsolationSafety`, and
   `Mode2BranchdIsolationSafety`.

`V9SystemCompositionMaster` is defined as
`V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment`.

For the explicit TCB-parameterized end-to-end refinement envelope (linking `ConcreteTcbStar` and
Mode 2 isolation to ONLY the 12 pure external OS/VMM/DB/crypto contracts: 10 Mode 1 + 2 Mode 2,
with zero Rust-code placeholders), see `Proofs.Properties.EndToEndTcbEnvelope`.
-/

namespace Proofs.Properties.SystemCompositionV9

open Proofs.Models.LifecycleKernel
open Proofs.Properties.PauseContinueSafety
open Proofs.Properties.ResumeLineageSafety
open Proofs.Properties.MaterialRetentionSafety
open Proofs.Properties.FastCommitLazyReclaim
open Proofs.Properties.StutteringCoalescing
open Proofs.Properties.ConsolidatedPrepareIntent
open Proofs.Properties.PauseDispatchAlignment
open Proofs.Properties.CrossServiceLiveness
open Proofs.Properties.HostRuntimeSafety
open Proofs.Properties.ExternalBridgeEquiv
open Proofs.Properties.Mode2BranchdIsolationSafety
open Proofs.Properties.SystemRefinement
open Proofs.Units.CenterCore
open Proofs.Units.CenterCore.Leaf
open Proofs.Units.CenterCore.LifecycleState
open Proofs.Units.CenterCore.ValidityProof
open Proofs.Units.CenterService.AutoResume
open Proofs.Units.CenterService.LifecycleDispatch
open Proofs.Units.ControllerCore.AccessGate
open Proofs.Units.ControllerCore.CoreSteps
open Proofs.Units.ControllerCore.Maintenance
open Proofs.Units.ControllerCore.NetworkPolicy
open Proofs.Units.ControllerCore.Promote
open Proofs.Units.ControllerCore.StateMachine
open Proofs.Units.ControllerCore.TerminalCleanup
open Proofs.Units.ControllerCore.WorkflowEffects
open Proofs.Units.ControllerService.CoordinatorFlow
open Proofs.Units.ControllerService.CrashDispatch
open Proofs.Units.ControllerService.DeltaBoxGuard
open Proofs.Units.ControllerService.FullCapture
open Proofs.Units.ControllerService.LifecycleInbox
open Proofs.Units.ControllerService.Retirement
open Proofs.Units.ControllerService.StartupInventory
open Proofs.Units.GuestService.SessionAuth
open Proofs.Units.HostNode.Inventory
open Proofs.Units.HostNode.PrewarmPool
open Proofs.Units.HostNode.Recovery
open Proofs.Units.HostService.IdlePolicy
open Proofs.Units.HostService.Scheduler
open Proofs.Units.Protocol.Lifecycle
open Proofs.Units.SandboxRuntime.EgressFirewall
open Proofs.Units.SandboxRuntime.JailerPolicy
open Proofs.Units.SandboxRuntime.RetirementPlan
open Proofs.Units.SandboxRuntime.TemplateRestore

/-- V1 Center lifecycle version monotonicity & full state/node/tenant/quota/selection validity
guards (`L3:KernelProved`, retiring the obsolete `.unmodeled` `CenterCore/Validity.lean`). -/
@[qedup.property id := "v9_center_validity_safety",
  uses := [
    "unit:center_core#next_lifecycle_version_stale",
    "unit:center_core#next_lifecycle_version_exhausted",
    "unit:center_core#next_lifecycle_version_increments",
    "unit:center_core::validity_proof#check_center_bounds_sound",
    "unit:center_core::validity_proof#check_center_bounds_rejects_highwater_overflow",
    "unit:center_core::validity_proof#check_allocation_input_guards",
    "unit:center_core::validity_proof#reserve_allocation_numbers_monotone_and_safe",
    "unit:center_core::validity_proof#check_node_entry_valid_iff",
    "unit:center_core::validity_proof#check_node_entry_valid_fail_closed",
    "unit:center_core::validity_proof#check_tenant_entry_valid_iff",
    "unit:center_core::validity_proof#check_state_validity_gates_iff",
    "unit:center_core::validity_proof#check_state_validity_gates_fail_closed",
    "unit:center_core::validity_proof#check_allocation_quotas_enforced",
    "unit:center_core::validity_proof#check_node_candidate_ready_iff",
    "unit:center_core::validity_proof#check_node_candidate_ready_rejects_stale_or_unready",
    "unit:center_core::validity_proof#check_node_candidate_eligible_iff",
    "unit:center_core::validity_proof#decide_select_node_empty_error_classification"
  ],
  stack := "pure_lean"]
def V9CenterValiditySafety : Prop :=
  NextLifecycleVersionStale ∧
  NextLifecycleVersionExhausted ∧
  NextLifecycleVersionIncrements ∧
  CheckCenterBoundsSound ∧
  CheckCenterBoundsRejectsHighwaterOverflow ∧
  CheckAllocationInputGuards ∧
  ReserveAllocationNumbersMonotoneAndSafe ∧
  CheckNodeEntryValidIff ∧
  CheckNodeEntryValidFailClosed ∧
  CheckTenantEntryValidIff ∧
  CheckStateValidityGatesIff ∧
  CheckStateValidityGatesFailClosed ∧
  CheckAllocationQuotasEnforced ∧
  CheckNodeCandidateReadyIff ∧
  CheckNodeCandidateReadyRejectsStaleOrUnready ∧
  CheckNodeCandidateEligibleIff ∧
  DecideSelectNodeEmptyErrorClassification

@[qedup.proof of := V9CenterValiditySafety]
theorem v9_center_validity_safety_ok : V9CenterValiditySafety :=
  ⟨next_lifecycle_version_stale_ok,
   next_lifecycle_version_exhausted_ok,
   next_lifecycle_version_increments_ok,
   check_center_bounds_sound_ok,
   check_center_bounds_rejects_highwater_overflow_ok,
   check_allocation_input_guards_ok,
   reserve_allocation_numbers_monotone_and_safe_ok,
   check_node_entry_valid_iff_ok,
   check_node_entry_valid_fail_closed_ok,
   check_tenant_entry_valid_iff_ok,
   check_state_validity_gates_iff_ok,
   check_state_validity_gates_fail_closed_ok,
   check_allocation_quotas_enforced_ok,
   check_node_candidate_ready_iff_ok,
   check_node_candidate_ready_rejects_stale_or_unready_ok,
   check_node_candidate_eligible_iff_ok,
   decide_select_node_empty_error_classification_ok⟩

/-- V4 terminal cleanup/quiescence/ledger guards + V5 DeltaBox kernel-mode no-op & active
non-bypass guards (`L3:KernelProved`, retiring all 4 `.manual` `DeltaBoxNoOp` placeholders). -/
@[qedup.property id := "v9_deltabox_and_cleanup_safety",
  uses := [
    "unit:controller_core::terminal_cleanup#check_terminal_record_cleanup_rejects_down_or_missing",
    "unit:controller_core::terminal_cleanup#check_terminal_record_cleanup_rejects_non_terminal",
    "unit:controller_core::terminal_cleanup#check_terminal_record_cleanup_iff",
    "unit:controller_core::terminal_cleanup#check_terminal_fence_closed_rejects_unclosed",
    "unit:controller_core::terminal_cleanup#check_terminal_fence_closed_iff",
    "unit:controller_core::terminal_cleanup#check_quiescence_certificate_rejects_mismatch_or_unconfirmed",
    "unit:controller_core::terminal_cleanup#check_quiescence_certificate_iff",
    "unit:controller_core::terminal_cleanup#terminal_ledger_rejects_id_mismatch",
    "unit:controller_core::terminal_cleanup#terminal_ledger_iff",
    "unit:controller_service::delta_box_guard#decide_recording_unload_kernel_mode_noop",
    "unit:controller_service::delta_box_guard#decide_recording_unload_active_deltabox_no_bypass",
    "unit:controller_service::delta_box_guard#decide_window_terminal_kernel_mode_noop",
    "unit:controller_service::delta_box_guard#decide_window_terminal_fenced_exit_veto_no_bypass",
    "unit:controller_service::delta_box_guard#decide_window_terminal_preserve_and_branch_no_bypass",
    "unit:controller_service::delta_box_guard#decide_native_retirement_kernel_mode_noop",
    "unit:controller_service::delta_box_guard#decide_native_retirement_active_fence_no_bypass",
    "unit:controller_service::delta_box_guard#decide_bounded_save_exit_kernel_mode_noop",
    "unit:controller_service::delta_box_guard#decide_bounded_save_exit_active_backing_no_bypass"
  ],
  stack := "pure_lean"]
def V9DeltaBoxAndCleanupSafety : Prop :=
  CheckTerminalRecordCleanupRejectsDownOrMissing ∧
  CheckTerminalRecordCleanupRejectsNonTerminal ∧
  CheckTerminalRecordCleanupIff ∧
  CheckTerminalFenceClosedRejectsUnclosed ∧
  CheckTerminalFenceClosedIff ∧
  CheckQuiescenceCertificateRejectsMismatchOrUnconfirmed ∧
  CheckQuiescenceCertificateIff ∧
  TerminalLedgerRejectsIdMismatch ∧
  TerminalLedgerIff ∧
  DecideRecordingUnloadKernelModeNoOp ∧
  DecideRecordingUnloadActiveDeltaboxNoBypass ∧
  DecideWindowTerminalKernelModeNoOp ∧
  DecideWindowTerminalFencedExitVetoNoBypass ∧
  DecideWindowTerminalPreserveAndBranchNoBypass ∧
  DecideNativeRetirementKernelModeNoOp ∧
  DecideNativeRetirementActiveFenceNoBypass ∧
  DecideBoundedSaveExitKernelModeNoOp ∧
  DecideBoundedSaveExitActiveBackingNoBypass

@[qedup.proof of := V9DeltaBoxAndCleanupSafety]
theorem v9_deltabox_and_cleanup_safety_ok : V9DeltaBoxAndCleanupSafety :=
  ⟨check_terminal_record_cleanup_rejects_down_or_missing_ok,
   check_terminal_record_cleanup_rejects_non_terminal_ok,
   check_terminal_record_cleanup_iff_ok,
   check_terminal_fence_closed_rejects_unclosed_ok,
   check_terminal_fence_closed_iff_ok,
   check_quiescence_certificate_rejects_mismatch_or_unconfirmed_ok,
   check_quiescence_certificate_iff_ok,
   terminal_ledger_rejects_id_mismatch_ok,
   terminal_ledger_iff_ok,
   decide_recording_unload_kernel_mode_noop_ok,
   decide_recording_unload_active_deltabox_no_bypass_ok,
   decide_window_terminal_kernel_mode_noop_ok,
   decide_window_terminal_fenced_exit_veto_no_bypass_ok,
   decide_window_terminal_preserve_and_branch_no_bypass_ok,
   decide_native_retirement_kernel_mode_noop_ok,
   decide_native_retirement_active_fence_no_bypass_ok,
   decide_bounded_save_exit_kernel_mode_noop_ok,
   decide_bounded_save_exit_active_backing_no_bypass_ok⟩

/-- V3 `sandproof-protocol` lifecycle wire/authority/observation/manifest/promote-request
invariants (`L3:KernelProved`, 0 external axioms; anti-SyncJack `PromoteDiff*` guards live in
`V9EgressAndJailerSafety` under `V9IsolationAndAccessContainment`). -/
@[qedup.property id := "v9_protocol_lifecycle_safety",
  uses := [
    "unit:protocol::lifecycle#incarnation_id_checked_next_spec",
    "unit:protocol::lifecycle#retention_binding_valid_for_iff",
    "unit:protocol::lifecycle#expected_accepted_version_spec",
    "unit:protocol::lifecycle#validate_lifecycle_request_guards",
    "unit:protocol::lifecycle#validate_accepted_intent_guards",
    "unit:protocol::lifecycle#is_terminal_result_requires_cleaned_destroy",
    "unit:protocol::lifecycle#closed_window_matches_iff",
    "unit:protocol::lifecycle#unload_matches_request_spec",
    "unit:protocol::lifecycle#facts_match_resumed_lineage_iff",
    "unit:protocol::lifecycle#facts_match_resumed_renewal_guards",
    "unit:protocol::lifecycle#resume_observation_guards",
    "unit:protocol::lifecycle#is_sdk_renewal_guards",
    "unit:protocol::lifecycle#create_observation_guards",
    "unit:protocol::lifecycle#manifest_file_and_drive_bounds_spec",
    "unit:protocol::lifecycle#validate_public_promote_request_exhaustive"
  ],
  stack := "pure_lean"]
def V9ProtocolLifecycleSafety : Prop :=
  IncarnationIdCheckedNextSpec ∧
  RetentionBindingValidForIff ∧
  ExpectedAcceptedVersionSpec ∧
  ValidateLifecycleRequestGuards ∧
  ValidateAcceptedIntentGuards ∧
  IsTerminalResultRequiresCleanedDestroy ∧
  ClosedWindowMatchesIff ∧
  UnloadMatchesRequestSpec ∧
  FactsMatchResumedLineageIff ∧
  FactsMatchResumedRenewalGuards ∧
  ResumeObservationGuards ∧
  IsSdkRenewalGuards ∧
  CreateObservationGuards ∧
  ManifestFileAndDriveBoundsSpec ∧
  ValidatePublicPromoteRequestExhaustive

@[qedup.proof of := V9ProtocolLifecycleSafety]
theorem v9_protocol_lifecycle_safety_ok : V9ProtocolLifecycleSafety :=
  ⟨incarnation_id_checked_next_spec_ok,
   retention_binding_valid_for_iff_ok,
   expected_accepted_version_spec_ok,
   validate_lifecycle_request_guards_ok,
   validate_accepted_intent_guards_ok,
   is_terminal_result_requires_cleaned_destroy_ok,
   closed_window_matches_iff_ok,
   unload_matches_request_spec_ok,
   facts_match_resumed_lineage_iff_ok,
   facts_match_resumed_renewal_guards_ok,
   resume_observation_guards_ok,
   is_sdk_renewal_guards_ok,
   create_observation_guards_ok,
   manifest_file_and_drive_bounds_spec_ok,
   validate_public_promote_request_exhaustive_ok⟩

/-- Center orchestration (`sandproof-center-service`) lifecycle dispatch, retry, reconcile,
and wait-loop routing invariants (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_center_service_dispatch_safety",
  uses := [
    "unit:center_service::lifecycle_dispatch#decide_renewal_checkpoint_route_exact",
    "unit:center_service::lifecycle_dispatch#decide_create_observation_readiness_fail_closed",
    "unit:center_service::lifecycle_dispatch#decide_create_observation_finalize_iff",
    "unit:center_service::lifecycle_dispatch#decide_unload_admission_guards",
    "unit:center_service::lifecycle_dispatch#decide_unload_retry_replay_and_bounds",
    "unit:center_service::lifecycle_dispatch#decide_query_projection_running_iff",
    "unit:center_service::lifecycle_dispatch#decide_lifecycle_background_pending_iff",
    "unit:center_service::lifecycle_dispatch#decide_reconcile_target_routing",
    "unit:center_service::lifecycle_dispatch#decide_reconcile_unload_observation_iff",
    "unit:center_service::lifecycle_dispatch#decide_reconcile_terminal_observation_iff",
    "unit:center_service::lifecycle_dispatch#decide_reconcile_terminal_observation_not_ready_iff",
    "unit:center_service::lifecycle_dispatch#decide_reconcile_terminal_confirm_iff",
    "unit:center_service::lifecycle_dispatch#decide_wait_running_step_iff",
    "unit:center_service::lifecycle_dispatch#decide_wait_terminal_absent_iff",
    "unit:center_service::lifecycle_dispatch#decide_wait_terminal_present_iff"
  ],
  stack := "pure_lean"]
def V9CenterServiceDispatchSafety : Prop :=
  DecideRenewalCheckpointRouteExact ∧
  DecideCreateObservationReadinessFailClosed ∧
  DecideCreateObservationFinalizeIff ∧
  DecideUnloadAdmissionGuards ∧
  DecideUnloadRetryReplayAndBounds ∧
  DecideQueryProjectionRunningIff ∧
  DecideLifecycleBackgroundPendingIff ∧
  DecideReconcileTargetRouting ∧
  DecideReconcileUnloadObservationIff ∧
  DecideReconcileTerminalObservationIff ∧
  DecideReconcileTerminalObservationNotReadyIff ∧
  DecideReconcileTerminalConfirmIff ∧
  DecideWaitRunningStepIff ∧
  DecideWaitTerminalAbsentIff ∧
  DecideWaitTerminalPresentIff

@[qedup.proof of := V9CenterServiceDispatchSafety]
theorem v9_center_service_dispatch_safety_ok : V9CenterServiceDispatchSafety :=
  ⟨decide_renewal_checkpoint_route_exact_ok,
   decide_create_observation_readiness_fail_closed_ok,
   decide_create_observation_finalize_iff_ok,
   decide_unload_admission_guards_ok,
   decide_unload_retry_replay_and_bounds_ok,
   decide_query_projection_running_iff_ok,
   decide_lifecycle_background_pending_iff_ok,
   decide_reconcile_target_routing_ok,
   decide_reconcile_unload_observation_iff_ok,
   decide_reconcile_terminal_observation_iff_ok,
   decide_reconcile_terminal_observation_not_ready_iff_ok,
   decide_reconcile_terminal_confirm_iff_ok,
   decide_wait_running_step_iff_ok,
   decide_wait_terminal_absent_iff_ok,
   decide_wait_terminal_present_iff_ok⟩

/-- V4 `sandbox-controller-core` main state-machine transitions, publication gates, and
scheduler abort-dispatch guards (`L3:KernelProved`, 0 external axioms; canonical
`StateMachine.AuthorizedIff` lives in `V9AccessGateAndNetworkPolicySafety` under
`V9IsolationAndAccessContainment`). -/
@[qedup.property id := "v9_controller_state_machine_safety",
  uses := [
    "unit:controller_core::state_machine#inferred_effect_origin_spec",
    "unit:controller_core::state_machine#supersede_ready_check_iff",
    "unit:controller_core::state_machine#begin_pause_transitions_to_pausing",
    "unit:controller_core::state_machine#begin_kill_sets_revoking_and_closes_authority",
    "unit:controller_core::state_machine#handle_kill_rejects_destroyed_or_terminal",
    "unit:controller_core::state_machine#handle_publish_running_contract",
    "unit:controller_core::state_machine#handle_publish_paused_contract",
    "unit:controller_core::state_machine#publish_destroyed_closure_guard_rejects_unclosed",
    "unit:controller_core::state_machine#publish_destroyed_marks_destroyed_terminal_and_closed",
    "unit:controller_core::state_machine#handle_publish_destroyed_contract",
    "unit:controller_core::state_machine#handle_publish_failure_contract",
    "unit:controller_core::state_machine#not_current_vm_check_iff",
    "unit:controller_core::state_machine#not_current_slot_check_iff",
    "unit:controller_core::state_machine#abort_dispatch_command_allowed_only_permits_abort_commands",
    "unit:controller_core::maintenance#slots_bind_ok_iff",
    "unit:controller_core::maintenance#slots_begin_release_ok_iff",
    "unit:controller_core::maintenance#slots_confirm_release_ok_iff",
    "unit:controller_core::maintenance#slots_check_occupied_ok_iff"
  ],
  stack := "pure_lean"]
def V9ControllerStateMachineSafety : Prop :=
  InferredEffectOriginSpec ∧
  SupersedeReadyCheckIff ∧
  BeginPauseTransitionsToPausing ∧
  BeginKillSetsRevokingAndClosesAuthority ∧
  HandleKillRejectsDestroyedOrTerminal ∧
  HandlePublishRunningContract ∧
  HandlePublishPausedContract ∧
  PublishDestroyedClosureGuardRejectsUnclosed ∧
  PublishDestroyedMarksDestroyedTerminalAndClosed ∧
  HandlePublishDestroyedContract ∧
  HandlePublishFailureContract ∧
  NotCurrentVmCheckIff ∧
  NotCurrentSlotCheckIff ∧
  AbortDispatchCommandAllowedOnlyPermitsAbortCommands ∧
  SlotsBindOkIff ∧
  SlotsBeginReleaseOkIff ∧
  SlotsConfirmReleaseOkIff ∧
  SlotsCheckOccupiedOkIff

@[qedup.proof of := V9ControllerStateMachineSafety]
theorem v9_controller_state_machine_safety_ok : V9ControllerStateMachineSafety :=
  ⟨inferred_effect_origin_spec_ok,
   supersede_ready_check_iff_ok,
   begin_pause_transitions_to_pausing_ok,
   begin_kill_sets_revoking_and_closes_authority_ok,
   handle_kill_rejects_destroyed_or_terminal_ok,
   handle_publish_running_contract_ok,
   handle_publish_paused_contract_ok,
   publish_destroyed_closure_guard_rejects_unclosed_ok,
   publish_destroyed_marks_destroyed_terminal_and_closed_ok,
   handle_publish_destroyed_contract_ok,
   handle_publish_failure_contract_ok,
   not_current_vm_check_iff_ok,
   not_current_slot_check_iff_ok,
   abort_dispatch_command_allowed_only_permits_abort_commands_ok,
   slots_bind_ok_iff_ok,
   slots_begin_release_ok_iff_ok,
   slots_confirm_release_ok_iff_ok,
   slots_check_occupied_ok_iff_ok⟩

/-- V6 `sandbox-runtime` physical retirement manifest, birth-identity anti-reuse, claim-dir,
O(1) vs `/proc` probe-mode selection, and observation completeness invariants
(`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_runtime_retirement_safety",
  uses := [
    "unit:sandbox_runtime::retirement_plan#claim_dir_identity_matches_iff",
    "unit:sandbox_runtime::retirement_plan#retired_file_birth_matches_iff",
    "unit:sandbox_runtime::retirement_plan#retired_file_entry_valid_iff",
    "unit:sandbox_runtime::retirement_plan#permits_unlaunched_namespace_absence_iff",
    "unit:sandbox_runtime::retirement_plan#validate_retirement_manifest_iff",
    "unit:sandbox_runtime::retirement_plan#retirement_paths_absent_iff",
    "unit:sandbox_runtime::retirement_plan#namespace_holder_matches_iff",
    "unit:sandbox_runtime::retirement_plan#retirement_physical_clear_iff",
    "unit:sandbox_runtime::retirement_plan#retirement_observation_ok_iff",
    "unit:sandbox_runtime::retirement_plan#permits_released_save_backing_iff",
    "unit:sandbox_runtime::retirement_plan#checked_record_read_limit_bounds",
    "unit:sandbox_runtime::retirement_plan#checked_u64_from_usize_bounds",
    "unit:sandbox_runtime::retirement_plan#base_template_never_retired",
    "unit:sandbox_runtime::retirement_plan#decide_retirement_probe_mode_fast_iff",
    "unit:sandbox_runtime::retirement_plan#decide_retirement_probe_mode_legacy_iff",
    "unit:sandbox_runtime::retirement_plan#decide_retirement_probe_mode_no_private_netns_iff",
    "unit:sandbox_runtime::retirement_plan#decide_retirement_probe_mode_private_netns_requires_removed_iff",
    "unit:sandbox_runtime::retirement_plan#decide_pre_delete_netns_probe_mode_fast_iff",
    "unit:sandbox_runtime::retirement_plan#decide_pre_delete_netns_probe_mode_legacy_iff"
  ],
  stack := "pure_lean"]
def V9RuntimeRetirementSafety : Prop :=
  ClaimDirIdentityMatchesIff ∧
  RetiredFileBirthMatchesIff ∧
  RetiredFileEntryValidIff ∧
  PermitsUnlaunchedNamespaceAbsenceIff ∧
  ValidateRetirementManifestIff ∧
  RetirementPathsAbsentIff ∧
  NamespaceHolderMatchesIff ∧
  RetirementPhysicalClearIff ∧
  RetirementObservationOkIff ∧
  PermitsReleasedSaveBackingIff ∧
  CheckedRecordReadLimitBounds ∧
  CheckedU64FromUsizeBounds ∧
  BaseTemplateNeverRetired ∧
  DecideRetirementProbeModeFastIff ∧
  DecideRetirementProbeModeLegacyIff ∧
  DecideRetirementProbeModeNoPrivateNetnsIff ∧
  DecideRetirementProbeModePrivateNetnsRequiresRemovedIff ∧
  DecidePreDeleteNetnsProbeModeFastIff ∧
  DecidePreDeleteNetnsProbeModeLegacyIff

@[qedup.proof of := V9RuntimeRetirementSafety]
theorem v9_runtime_retirement_safety_ok : V9RuntimeRetirementSafety :=
  ⟨claim_dir_identity_matches_iff_ok,
   retired_file_birth_matches_iff_ok,
   retired_file_entry_valid_iff_ok,
   permits_unlaunched_namespace_absence_iff_ok,
   validate_retirement_manifest_iff_ok,
   retirement_paths_absent_iff_ok,
   namespace_holder_matches_iff_ok,
   retirement_physical_clear_iff_ok,
   retirement_observation_ok_iff_ok,
   permits_released_save_backing_iff_ok,
   checked_record_read_limit_bounds_ok,
   checked_u64_from_usize_bounds_ok,
   base_template_never_retired_ok,
   decide_retirement_probe_mode_fast_iff_ok,
   decide_retirement_probe_mode_legacy_iff_ok,
   decide_retirement_probe_mode_no_private_netns_iff_ok,
   decide_retirement_probe_mode_private_netns_requires_removed_iff_ok,
   decide_pre_delete_netns_probe_mode_fast_iff_ok,
   decide_pre_delete_netns_probe_mode_legacy_iff_ok⟩

/-- Cross-layer Mode 2 -> Mode 1 `Promote` pure state-machine safety, deletion-order
enforcement, exhaustive crash recovery, and zero-loss inductive invariant (`L3:KernelProved`,
0 external axioms). -/
@[qedup.property id := "v9_promote_safety",
  uses := [
    "unit:controller_core::promote#begin_promote_pin_winner_spec",
    "unit:controller_core::promote#begin_promote_mode1_apply_spec",
    "unit:controller_core::promote#commit_promote_mode1_spec",
    "unit:controller_core::promote#decide_promote_delete_mode2_winner_iff",
    "unit:controller_core::promote#settle_promote_delete_winner_spec",
    "unit:controller_core::promote#recover_promote_after_crash_exhaustive",
    "unit:controller_core::promote#winner_recoverable_before_or_after_crash"
  ],
  stack := "pure_lean"]
def V9PromoteSafety : Prop :=
  BeginPromotePinWinnerSpec ∧
  BeginPromoteMode1ApplySpec ∧
  CommitPromoteMode1Spec ∧
  DecidePromoteDeleteMode2WinnerIff ∧
  SettlePromoteDeleteWinnerSpec ∧
  RecoverPromoteAfterCrashExhaustive ∧
  WinnerRecoverableBeforeOrAfterCrash

@[qedup.proof of := V9PromoteSafety]
theorem v9_promote_safety_ok : V9PromoteSafety :=
  ⟨begin_promote_pin_winner_spec_ok,
   begin_promote_mode1_apply_spec_ok,
   commit_promote_mode1_spec_ok,
   decide_promote_delete_mode2_winner_iff_ok,
   settle_promote_delete_winner_spec_ok,
   recover_promote_after_crash_exhaustive_ok,
   winner_recoverable_before_or_after_crash_ok⟩

/-- V4 `sandbox-controller-core` remaining state machine (effect dispatch/timeout, scheduler
abort-prepare, C7 Create/Resume abort coverage, worker fences, workflow reclamation & H6 pause
step) (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_controller_workflow_effects_safety",
  uses := [
    "unit:controller_core::workflow_effects#command_result_present_iff",
    "unit:controller_core::workflow_effects#effect_outcome_valid_iff",
    "unit:controller_core::workflow_effects#is_startup_command_iff",
    "unit:controller_core::workflow_effects#startup_dispatch_revoked_iff",
    "unit:controller_core::workflow_effects#handle_effect_dispatch_contract",
    "unit:controller_core::workflow_effects#handle_effect_timeout_contract",
    "unit:controller_core::workflow_effects#stoppable_vm_status_iff",
    "unit:controller_core::workflow_effects#handle_schedule_abort_prepare_contract",
    "unit:controller_core::workflow_effects#prepare_abort_dispatch_allowed_iff",
    "unit:controller_core::workflow_effects#startup_effect_in_current_abort_iff",
    "unit:controller_core::workflow_effects#activation_in_current_abort_iff",
    "unit:controller_core::workflow_effects#activation_stop_iff",
    "unit:controller_core::workflow_effects#activation_stop_covered_iff",
    "unit:controller_core::workflow_effects#fence_can_advance_iff",
    "unit:controller_core::workflow_effects#revocation_phase_iff",
    "unit:controller_core::workflow_effects#operation_is_compensating_iff",
    "unit:controller_core::workflow_effects#vm_reclaimed_iff",
    "unit:controller_core::workflow_effects#slot_reclaimed_iff",
    "unit:controller_core::workflow_effects#vm_needs_stop_iff",
    "unit:controller_core::workflow_effects#pause_step_h6_contract"
  ],
  stack := "pure_lean"]
def V9ControllerWorkflowEffectsSafety : Prop :=
  CommandResultPresentIff ∧
  EffectOutcomeValidIff ∧
  IsStartupCommandIff ∧
  StartupDispatchRevokedIff ∧
  HandleEffectDispatchContract ∧
  HandleEffectTimeoutContract ∧
  StoppableVmStatusIff ∧
  HandleScheduleAbortPrepareContract ∧
  PrepareAbortDispatchAllowedIff ∧
  StartupEffectInCurrentAbortIff ∧
  ActivationInCurrentAbortIff ∧
  ActivationStopIff ∧
  ActivationStopCoveredIff ∧
  FenceCanAdvanceIff ∧
  RevocationPhaseIff ∧
  OperationIsCompensatingIff ∧
  VmReclaimedIff ∧
  SlotReclaimedIff ∧
  VmNeedsStopIff ∧
  PauseStepH6Contract

@[qedup.proof of := V9ControllerWorkflowEffectsSafety]
theorem v9_controller_workflow_effects_safety_ok : V9ControllerWorkflowEffectsSafety :=
  ⟨command_result_present_iff_ok,
   effect_outcome_valid_iff_ok,
   is_startup_command_iff_ok,
   startup_dispatch_revoked_iff_ok,
   handle_effect_dispatch_contract_ok,
   handle_effect_timeout_contract_ok,
   stoppable_vm_status_iff_ok,
   handle_schedule_abort_prepare_contract_ok,
   prepare_abort_dispatch_allowed_iff_ok,
   startup_effect_in_current_abort_iff_ok,
   activation_in_current_abort_iff_ok,
   activation_stop_iff_ok,
   activation_stop_covered_iff_ok,
   fence_can_advance_iff_ok,
   revocation_phase_iff_ok,
   operation_is_compensating_iff_ok,
   vm_reclaimed_iff_ok,
   slot_reclaimed_iff_ok,
   vm_needs_stop_iff_ok,
   pause_step_h6_contract_ok⟩

/-- V1 `sandproof-center-core` lifecycle validation, renewal confirmation, resume placement,
and unloaded capture progression guards (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_center_lifecycle_state_safety",
  uses := [
    "unit:center_core::lifecycle_state#valid_predecessor_effective_end_exact",
    "unit:center_core::lifecycle_state#valid_unload_observation_lifetime_exact",
    "unit:center_core::lifecycle_state#valid_renew_followup_core_exact",
    "unit:center_core::lifecycle_state#valid_create_record_core_exact",
    "unit:center_core::lifecycle_state#valid_create_refusal_session_exact",
    "unit:center_core::lifecycle_state#valid_version_link_fields_exact",
    "unit:center_core::lifecycle_state#valid_renewal_checkpoint_core_exact",
    "unit:center_core::lifecycle_state#decide_confirm_renewal_exact",
    "unit:center_core::lifecycle_state#resume_node_reachable_exact",
    "unit:center_core::lifecycle_state#resume_node_fits_free_exact",
    "unit:center_core::lifecycle_state#next_capture_step_exact",
    "unit:center_core::lifecycle_state#next_capture_value_exact",
    "unit:center_core::lifecycle_state#resumed_renew_facts_match_prior_exact",
    "unit:center_core::lifecycle_state#permits_unload_record_clock_domain_exact",
    "unit:center_core::lifecycle_state#permits_followup_operation_slot_exact",
    "unit:center_core::lifecycle_state#decide_settled_cycle_compaction_exhaustive",
    "unit:center_core::lifecycle_state#valid_compacted_version_link_exact",
    "unit:center_core::lifecycle_state#next_capture_with_highwater_monotone",
    "unit:center_core::leaf#running_incarnation_characterization",
    "unit:center_core::leaf#sandbox_phase_of_exhaustive",
    "unit:center_core::leaf#sandbox_phase_unload_variants",
    "unit:center_core::lifecycle_state#permits_fork_snapshot_admission_exhaustive",
    "unit:center_core::lifecycle_state#permits_fork_snapshot_admission_preserves_parent_unloaded"
  ],
  stack := "pure_lean"]
def V9CenterLifecycleStateSafety : Prop :=
  ValidPredecessorEffectiveEndExact ∧
  ValidUnloadObservationLifetimeExact ∧
  ValidRenewFollowupCoreExact ∧
  ValidCreateRecordCoreExact ∧
  ValidCreateRefusalSessionExact ∧
  ValidVersionLinkFieldsExact ∧
  ValidRenewalCheckpointCoreExact ∧
  DecideConfirmRenewalExact ∧
  ResumeNodeReachableExact ∧
  ResumeNodeFitsFreeExact ∧
  NextCaptureStepExact ∧
  NextCaptureValueExact ∧
  ResumedRenewFactsMatchPriorExact ∧
  PermitsUnloadRecordClockDomainExact ∧
  PermitsFollowupOperationSlotExact ∧
  DecideSettledCycleCompactionExhaustive ∧
  ValidCompactedVersionLinkExact ∧
  NextCaptureWithHighwaterMonotone ∧
  RunningIncarnationCharacterization ∧
  SandboxPhaseOfExhaustive ∧
  SandboxPhaseUnloadVariants ∧
  PermitsForkSnapshotAdmissionExhaustive ∧
  PermitsForkSnapshotAdmissionPreservesParentUnloaded

@[qedup.proof of := V9CenterLifecycleStateSafety]
theorem v9_center_lifecycle_state_safety_ok : V9CenterLifecycleStateSafety :=
  ⟨valid_predecessor_effective_end_exact_ok,
   valid_unload_observation_lifetime_exact_ok,
   valid_renew_followup_core_exact_ok,
   valid_create_record_core_exact_ok,
   valid_create_refusal_session_exact_ok,
   valid_version_link_fields_exact_ok,
   valid_renewal_checkpoint_core_exact_ok,
   decide_confirm_renewal_exact_ok,
   resume_node_reachable_exact_ok,
   resume_node_fits_free_exact_ok,
   next_capture_step_exact_ok,
   next_capture_value_exact_ok,
   resumed_renew_facts_match_prior_exact_ok,
   permits_unload_record_clock_domain_exact_ok,
   permits_followup_operation_slot_exact_ok,
   decide_settled_cycle_compaction_exhaustive_ok,
   valid_compacted_version_link_exact_ok,
   next_capture_with_highwater_monotone_ok,
   running_incarnation_characterization_ok,
   sandbox_phase_of_exhaustive_ok,
   sandbox_phase_unload_variants_ok,
   permits_fork_snapshot_admission_exhaustive_ok,
   permits_fork_snapshot_admission_preserves_parent_unloaded_ok⟩

/-- V5 `sandproof-controller-service` lifecycle inbox bounds, SQLite row/codec guards,
native retirement readiness, full-capture reservation, and local access/checkpoint routing
(`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_controller_lifecycle_inbox_safety",
  uses := [
    "unit:controller_service::lifecycle_inbox#config_bounds_valid_iff",
    "unit:controller_service::lifecycle_inbox#retention_slot_decision_classified",
    "unit:controller_service::lifecycle_inbox#sessions_conflict_iff",
    "unit:controller_service::lifecycle_inbox#sql_i64_iff",
    "unit:controller_service::lifecycle_inbox#source_work_rows_valid_iff",
    "unit:controller_service::lifecycle_inbox#inbox_row_bounds_valid_iff",
    "unit:controller_service::lifecycle_inbox#compute_charged_bytes_classified",
    "unit:controller_service::lifecycle_inbox#permits_native_retirement_ready_iff",
    "unit:controller_service::lifecycle_inbox#native_retirement_receipt_valid_iff",
    "unit:controller_service::lifecycle_inbox#full_capture_reservation_iff",
    "unit:controller_service::lifecycle_inbox#unload_cleanup_matches_capture_iff",
    "unit:controller_service::lifecycle_inbox#native_post_continuation_readiness_classified",
    "unit:controller_service::lifecycle_inbox#decide_lifecycle_local_access_classified",
    "unit:controller_service::lifecycle_inbox#decide_checkpoint_route_classified",
    "unit:controller_service::lifecycle_inbox#decide_lifecycle_capacity_slots_exact",
    "unit:controller_service::lifecycle_inbox#unload_completed_locally_iff",
    "unit:controller_service::full_capture#unloaded_fast_commit_ready_iff",
    "unit:controller_service::lifecycle_inbox#unload_execution_committed_locally_iff",
    "unit:controller_service::lifecycle_inbox#permits_destroy_recording_iff",
    "unit:controller_service::lifecycle_inbox#available_resource_exact",
    "unit:controller_service::full_capture#permits_protected_dispatch_allows_terminal_stop",
    "unit:controller_service::retirement#permits_parent_material_retirement_with_fork_pins_iff",
    "unit:controller_service::retirement#permits_parent_material_retirement_blocks_nonzero_fork_pins"
  ],
  stack := "pure_lean"]
def V9ControllerLifecycleInboxSafety : Prop :=
  ConfigBoundsValidIff ∧
  RetentionSlotDecisionClassified ∧
  SessionsConflictIff ∧
  SqlI64Iff ∧
  SourceWorkRowsValidIff ∧
  InboxRowBoundsValidIff ∧
  ComputeChargedBytesClassified ∧
  PermitsNativeRetirementReadyIff ∧
  NativeRetirementReceiptValidIff ∧
  FullCaptureReservationIff ∧
  UnloadCleanupMatchesCaptureIff ∧
  NativePostContinuationReadinessClassified ∧
  DecideLifecycleLocalAccessClassified ∧
  DecideCheckpointRouteClassified ∧
  DecideLifecycleCapacitySlotsExact ∧
  UnloadCompletedLocallyIff ∧
  UnloadedFastCommitReadyIff ∧
  UnloadExecutionCommittedLocallyIff ∧
  PermitsDestroyRecordingIff ∧
  AvailableResourceExact ∧
  PermitsProtectedDispatchAllowsTerminalStop ∧
  PermitsParentMaterialRetirementWithForkPinsIff ∧
  PermitsParentMaterialRetirementBlocksNonzeroForkPins

@[qedup.proof of := V9ControllerLifecycleInboxSafety]
theorem v9_controller_lifecycle_inbox_safety_ok : V9ControllerLifecycleInboxSafety :=
  ⟨config_bounds_valid_iff_ok,
   retention_slot_decision_classified_ok,
   sessions_conflict_iff_ok,
   sql_i64_iff_ok,
   source_work_rows_valid_iff_ok,
   inbox_row_bounds_valid_iff_ok,
   compute_charged_bytes_classified_ok,
   permits_native_retirement_ready_iff_ok,
   native_retirement_receipt_valid_iff_ok,
   full_capture_reservation_iff_ok,
   unload_cleanup_matches_capture_iff_ok,
   native_post_continuation_readiness_classified_ok,
   decide_lifecycle_local_access_classified_ok,
   decide_checkpoint_route_classified_ok,
   decide_lifecycle_capacity_slots_exact_ok,
   unload_completed_locally_iff_ok,
   unloaded_fast_commit_ready_iff_ok,
   unload_execution_committed_locally_iff_ok,
   permits_destroy_recording_iff_ok,
   available_resource_exact_ok,
   permits_protected_dispatch_allows_terminal_stop_ok,
   permits_parent_material_retirement_with_fork_pins_iff_ok,
   permits_parent_material_retirement_blocks_nonzero_fork_pins_ok⟩

/-- V6 `sandbox-runtime` template-snapshot restore ordering state machine (H11: intent before
load, loaded persisted before activate, strict monotonicity) (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_runtime_template_restore_safety",
  uses := [
    "unit:sandbox_runtime::template_restore#validate_template_spec_iff",
    "unit:sandbox_runtime::template_restore#advance_template_restore_exhaustive",
    "unit:sandbox_runtime::template_restore#template_restore_forbids_load_before_intent",
    "unit:sandbox_runtime::template_restore#template_restore_forbids_activate_before_loaded_persisted",
    "unit:sandbox_runtime::template_restore#permits_template_activate_iff",
    "unit:sandbox_runtime::template_restore#template_restore_strictly_monotone"
  ],
  stack := "pure_lean"]
def V9RuntimeTemplateRestoreSafety : Prop :=
  ValidateTemplateSpecIff ∧
  AdvanceTemplateRestoreExhaustive ∧
  TemplateRestoreForbidsLoadBeforeIntent ∧
  TemplateRestoreForbidsActivateBeforeLoadedPersisted ∧
  PermitsTemplateActivateIff ∧
  TemplateRestoreStrictlyMonotone

@[qedup.proof of := V9RuntimeTemplateRestoreSafety]
theorem v9_runtime_template_restore_safety_ok : V9RuntimeTemplateRestoreSafety :=
  ⟨validate_template_spec_iff_ok,
   advance_template_restore_exhaustive_ok,
   template_restore_forbids_load_before_intent_ok,
   template_restore_forbids_activate_before_loaded_persisted_ok,
   permits_template_activate_iff_ok,
   template_restore_strictly_monotone_ok⟩

/-- V5 `sandproof-controller-service` coordinator execution, branch-freeze, unlaunched-abort,
and recovery identity guards (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_controller_coordinator_flow_safety",
  uses := [
    "unit:controller_service::coordinator_flow#decide_branch_freeze_action_exhaustive",
    "unit:controller_service::coordinator_flow#permits_unlaunched_abort_iff",
    "unit:controller_service::coordinator_flow#matches_cleanup_identity_iff",
    "unit:controller_service::coordinator_flow#matches_capture_action_identity_iff",
    "unit:controller_service::coordinator_flow#permits_host_slot_binding_iff",
    "unit:controller_service::coordinator_flow#needs_effect_recovery_iff",
    "unit:controller_service::coordinator_flow#matches_reclaim_target_iff",
    "unit:controller_service::coordinator_flow#permits_workflow_resource_reclaimed_iff",
    "unit:controller_service::coordinator_flow#reconcile_dispatched_post_commit_action_exhaustive",
    "unit:controller_service::coordinator_flow#host_slot_requires_launch_options_iff",
    "unit:controller_service::coordinator_flow#classify_pending_workflow_cleanup_iff",
    "unit:controller_service::coordinator_flow#classify_command_barrier_exhaustive",
    "unit:controller_service::coordinator_flow#decide_stutter_batch_flush_iff",
    "unit:controller_service::coordinator_flow#decide_workflow_batch_transition_exhaustive",
    "unit:controller_service::coordinator_flow#should_poll_capture_ends_iff"
  ],
  stack := "pure_lean"]
def V9ControllerCoordinatorFlowSafety : Prop :=
  DecideBranchFreezeActionExhaustive ∧
  PermitsUnlaunchedAbortIff ∧
  MatchesCleanupIdentityIff ∧
  MatchesCaptureActionIdentityIff ∧
  PermitsHostSlotBindingIff ∧
  NeedsEffectRecoveryIff ∧
  MatchesReclaimTargetIff ∧
  PermitsWorkflowResourceReclaimedIff ∧
  ReconcileDispatchedPostCommitActionExhaustive ∧
  HostSlotRequiresLaunchOptionsIff ∧
  ClassifyPendingWorkflowCleanupIff ∧
  ClassifyCommandBarrierExhaustive ∧
  DecideStutterBatchFlushIff ∧
  DecideWorkflowBatchTransitionExhaustive ∧
  ShouldPollCaptureEndsIff

@[qedup.proof of := V9ControllerCoordinatorFlowSafety]
theorem v9_controller_coordinator_flow_safety_ok : V9ControllerCoordinatorFlowSafety :=
  ⟨decide_branch_freeze_action_exhaustive_ok,
   permits_unlaunched_abort_iff_ok,
   matches_cleanup_identity_iff_ok,
   matches_capture_action_identity_iff_ok,
   permits_host_slot_binding_iff_ok,
   needs_effect_recovery_iff_ok,
   matches_reclaim_target_iff_ok,
   permits_workflow_resource_reclaimed_iff_ok,
   reconcile_dispatched_post_commit_action_exhaustive_ok,
   host_slot_requires_launch_options_iff_ok,
   classify_pending_workflow_cleanup_iff_ok,
   classify_command_barrier_exhaustive_ok,
   decide_stutter_batch_flush_iff_ok,
   decide_workflow_batch_transition_exhaustive_ok,
   should_poll_capture_ends_iff_ok⟩

/-- Cold-start host-slot inventory completeness across `sandproof-controller-service`
(`startup_inventory`) and `sandproof-node` (`linux::inventory`), proving exact admission
of all 6 legal WAL lag pairs and 100% launch-option agreement (`L3:KernelProved`,
0 external axioms). -/
@[qedup.property id := "v9_startup_inventory_completeness_safety",
  uses := [
    "unit:controller_service::startup_inventory#host_slot_contexts_equal_iff",
    "unit:controller_service::startup_inventory#classify_slot_record_uniqueness_exhaustive",
    "unit:controller_service::startup_inventory#classify_observed_slot_ownership_exhaustive",
    "unit:controller_service::startup_inventory#audit_host_slot_context_pair_exhaustive",
    "unit:controller_service::startup_inventory#audit_host_slot_context_pair_rejects_non_monotone_and_mismatch",
    "unit:controller_service::startup_inventory#startup_slot_launch_action_exhaustive",
    "unit:controller_service::startup_inventory#audit_observed_slot_state_exhaustive",
    "unit:controller_service::startup_inventory#audit_observed_slot_state_lazy_query_resolves",
    "unit:controller_service::startup_inventory#audit_observed_slot_state_guards_destroyed_and_reclaimed",
    "unit:host_node::inventory#classify_physical_slot_record_exhaustive",
    "unit:host_node::inventory#decide_inventory_launch_lookup_exhaustive",
    "unit:host_node::inventory#node_inventory_launch_agreement",
    "unit:host_node::inventory#crash_startup_admission_completeness",
    "unit:host_node::inventory#crash_startup_admission_completeness_rejects_invalid_lag"
  ],
  stack := "pure_lean"]
def V9StartupInventoryCompletenessSafety : Prop :=
  HostSlotContextsEqualIff ∧
  ClassifySlotRecordUniquenessExhaustive ∧
  ClassifyObservedSlotOwnershipExhaustive ∧
  AuditHostSlotContextPairExhaustive ∧
  AuditHostSlotContextPairRejectsNonMonotoneAndMismatch ∧
  StartupSlotLaunchActionExhaustive ∧
  AuditObservedSlotStateExhaustive ∧
  AuditObservedSlotStateLazyQueryResolves ∧
  AuditObservedSlotStateGuardsDestroyedAndReclaimed ∧
  ClassifyPhysicalSlotRecordExhaustive ∧
  DecideInventoryLaunchLookupExhaustive ∧
  NodeInventoryLaunchAgreement ∧
  CrashStartupAdmissionCompleteness ∧
  CrashStartupAdmissionCompletenessRejectsInvalidLag

@[qedup.proof of := V9StartupInventoryCompletenessSafety]
theorem v9_startup_inventory_completeness_safety_ok : V9StartupInventoryCompletenessSafety :=
  ⟨host_slot_contexts_equal_iff_ok,
   classify_slot_record_uniqueness_exhaustive_ok,
   classify_observed_slot_ownership_exhaustive_ok,
   audit_host_slot_context_pair_exhaustive_ok,
   audit_host_slot_context_pair_rejects_non_monotone_and_mismatch_ok,
   startup_slot_launch_action_exhaustive_ok,
   audit_observed_slot_state_exhaustive_ok,
   audit_observed_slot_state_lazy_query_resolves_ok,
   audit_observed_slot_state_guards_destroyed_and_reclaimed_ok,
   classify_physical_slot_record_exhaustive_ok,
   decide_inventory_launch_lookup_exhaustive_ok,
   node_inventory_launch_agreement_ok,
   crash_startup_admission_completeness_ok,
   crash_startup_admission_completeness_rejects_invalid_lag_ok⟩

/-- All-12-command `Dispatched` crash-dispatch routing table across `execution.rs` and
`recovery.rs` (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_crash_dispatch_routing_safety",
  uses := [
    "unit:controller_service::crash_dispatch#open_fence_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#terminal_fence_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#prepare_vm_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#configure_network_deny_all_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#configure_network_ipv4_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#configure_network_static_allowlist_rejected_iff",
    "unit:controller_service::crash_dispatch#activate_vm_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#freeze_vm_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#apply_file_policy_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#seal_snapshot_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#commit_snapshot_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#stop_vm_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#abort_prepare_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#cleanup_vm_and_slot_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#no_unsafe_redispatch",
    "unit:controller_service::crash_dispatch#deny_all_and_file_policy_always_observe_only",
    "unit:controller_service::crash_dispatch#terminal_startup_never_resumed_or_reclaimed",
    "unit:controller_service::crash_dispatch#post_commit_and_terminal_cleanup_exact",
    "unit:controller_service::crash_dispatch#startup_commands_crash_progress",
    "unit:controller_service::crash_dispatch#pause_and_terminal_commands_crash_progress",
    "unit:controller_service::crash_dispatch#all12_commands_crash_progress"
  ],
  stack := "pure_lean"]
def V9CrashDispatchRoutingSafety : Prop :=
  OpenFenceCrashRouteExhaustive ∧
  TerminalFenceCrashRouteExhaustive ∧
  PrepareVmCrashRouteExhaustive ∧
  ConfigureNetworkDenyAllCrashRouteExhaustive ∧
  ConfigureNetworkIpv4CrashRouteExhaustive ∧
  ConfigureNetworkStaticAllowlistRejectedIff ∧
  ActivateVmCrashRouteExhaustive ∧
  FreezeVmCrashRouteExhaustive ∧
  ApplyFilePolicyCrashRouteExhaustive ∧
  SealSnapshotCrashRouteExhaustive ∧
  CommitSnapshotCrashRouteExhaustive ∧
  StopVmCrashRouteExhaustive ∧
  AbortPrepareCrashRouteExhaustive ∧
  CleanupVmAndSlotCrashRouteExhaustive ∧
  NoUnsafeRedispatch ∧
  DenyAllAndFilePolicyAlwaysObserveOnly ∧
  TerminalStartupNeverResumedOrReclaimed ∧
  PostCommitAndTerminalCleanupExact ∧
  StartupCommandsCrashProgress ∧
  PauseAndTerminalCommandsCrashProgress ∧
  All12CommandsCrashProgress

@[qedup.proof of := V9CrashDispatchRoutingSafety]
theorem v9_crash_dispatch_routing_safety_ok : V9CrashDispatchRoutingSafety :=
  ⟨open_fence_crash_route_exhaustive_ok,
   terminal_fence_crash_route_exhaustive_ok,
   prepare_vm_crash_route_exhaustive_ok,
   configure_network_deny_all_crash_route_exhaustive_ok,
   configure_network_ipv4_crash_route_exhaustive_ok,
   configure_network_static_allowlist_rejected_iff_ok,
   activate_vm_crash_route_exhaustive_ok,
   freeze_vm_crash_route_exhaustive_ok,
   apply_file_policy_crash_route_exhaustive_ok,
   seal_snapshot_crash_route_exhaustive_ok,
   commit_snapshot_crash_route_exhaustive_ok,
   stop_vm_crash_route_exhaustive_ok,
   abort_prepare_crash_route_exhaustive_ok,
   cleanup_vm_and_slot_crash_route_exhaustive_ok,
   no_unsafe_redispatch_ok,
   deny_all_and_file_policy_always_observe_only_ok,
   terminal_startup_never_resumed_or_reclaimed_ok,
   post_commit_and_terminal_cleanup_exact_ok,
   startup_commands_crash_progress_ok,
   pause_and_terminal_commands_crash_progress_ok,
   all12_commands_crash_progress_ok⟩

/-- `sandproof-host-service` scheduler quiescence, non-empty progress, drain priority,
and maintenance non-self-wake invariants (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_host_scheduler_safety",
  uses := [
    "unit:host_service::scheduler#sandbox_needs_scheduling_iff",
    "unit:host_service::scheduler#classify_candidate_exhaustive",
    "unit:host_service::scheduler#decide_scheduler_tick_sleep_iff",
    "unit:host_service::scheduler#decide_scheduler_tick_drain_iff",
    "unit:host_service::scheduler#decide_scheduler_tick_dispatch_iff",
    "unit:host_service::scheduler#scheduler_quiescence",
    "unit:host_service::scheduler#scheduler_progress",
    "unit:host_service::scheduler#scheduler_drain_priority_and_non_starvation",
    "unit:host_service::scheduler#decide_worker_wake_exhaustive",
    "unit:host_service::scheduler#maintenance_never_self_wakes",
    "unit:host_service::scheduler#decide_resume_candidate_scheduling_classified"
  ],
  stack := "pure_lean"]
def V9HostSchedulerSafety : Prop :=
  SandboxNeedsSchedulingIff ∧
  ClassifyCandidateExhaustive ∧
  DecideSchedulerTickSleepIff ∧
  DecideSchedulerTickDrainIff ∧
  DecideSchedulerTickDispatchIff ∧
  SchedulerQuiescence ∧
  SchedulerProgress ∧
  SchedulerDrainPriorityAndNonStarvation ∧
  DecideWorkerWakeExhaustive ∧
  MaintenanceNeverSelfWakes ∧
  DecideResumeCandidateSchedulingClassified

@[qedup.proof of := V9HostSchedulerSafety]
theorem v9_host_scheduler_safety_ok : V9HostSchedulerSafety :=
  ⟨sandbox_needs_scheduling_iff_ok,
   classify_candidate_exhaustive_ok,
   decide_scheduler_tick_sleep_iff_ok,
   decide_scheduler_tick_drain_iff_ok,
   decide_scheduler_tick_dispatch_iff_ok,
   scheduler_quiescence_ok,
   scheduler_progress_ok,
   scheduler_drain_priority_and_non_starvation_ok,
   decide_worker_wake_exhaustive_ok,
   maintenance_never_self_wakes_ok,
   decide_resume_candidate_scheduling_classified_ok⟩

/-- `sandproof-node` fresh-empty prewarmed slot pool, H-2 unlaunched-intent startup
reclamation, template fast-create eligibility, and non-restore `Create` prepare-reclaim
classification invariants (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_host_prewarm_pool_safety",
  uses := [
    "unit:host_node::prewarm_pool#prewarm_claim_exhaustive",
    "unit:host_node::prewarm_pool#prewarm_never_reuses_dirty_tenant_slot",
    "unit:host_node::prewarm_pool#prewarm_rejects_stale_boot_or_epoch",
    "unit:host_node::prewarm_pool#prewarm_replenish_bounded_and_quiescent",
    "unit:host_node::prewarm_pool#prewarm_startup_reclaim_safety",
    "unit:host_node::prewarm_pool#prewarm_startup_active_binding_overrides_intent",
    "unit:host_node::prewarm_pool#prewarm_and_durable_inventory_disjoint",
    "unit:host_node::prewarm_pool#template_fast_create_eligibility_iff",
    "unit:host_node::recovery#classify_create_prepare_reclaim_exhaustive",
    "unit:host_node::recovery#classify_create_prepare_reclaim_never_stops_running_or_unknown",
    "unit:host_node::recovery#fork_network_reclaim_state_allowed_iff"
  ],
  stack := "pure_lean"]
def V9HostPrewarmPoolSafety : Prop :=
  PrewarmClaimExhaustive ∧
  PrewarmNeverReusesDirtyTenantSlot ∧
  PrewarmRejectsStaleBootOrEpoch ∧
  PrewarmReplenishBoundedAndQuiescent ∧
  PrewarmStartupReclaimSafety ∧
  PrewarmStartupActiveBindingOverridesIntent ∧
  PrewarmAndDurableInventoryDisjoint ∧
  TemplateFastCreateEligibilityIff ∧
  ClassifyCreatePrepareReclaimExhaustive ∧
  ClassifyCreatePrepareReclaimNeverStopsRunningOrUnknown ∧
  ForkNetworkReclaimStateAllowedIff

@[qedup.proof of := V9HostPrewarmPoolSafety]
theorem v9_host_prewarm_pool_safety_ok : V9HostPrewarmPoolSafety :=
  ⟨prewarm_claim_exhaustive_ok,
   prewarm_never_reuses_dirty_tenant_slot_ok,
   prewarm_rejects_stale_boot_or_epoch_ok,
   prewarm_replenish_bounded_and_quiescent_ok,
   prewarm_startup_reclaim_safety_ok,
   prewarm_startup_active_binding_overrides_intent_ok,
   prewarm_and_durable_inventory_disjoint_ok,
   template_fast_create_eligibility_iff_ok,
   classify_create_prepare_reclaim_exhaustive_ok,
   classify_create_prepare_reclaim_never_stops_running_or_unknown_ok,
   fork_network_reclaim_state_allowed_iff_ok⟩

/-- Top-level `sandbox_controller_core` dispatcher contracts (all 21 verified specs covering
`request::handle`, `scheduler::handle_scheduler`, `effect::handle_effect`,
`worker::handle_worker`, `publication::handle_publication`,
`capture::continuation::{prepare_original_continue, publish_original_continued}`, and
`recovery_monitor::handle_runtime`) (`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_controller_core_steps_safety",
  uses := [
    "unit:controller_core::core_steps#handle_request_create_contract",
    "unit:controller_core::core_steps#handle_request_pause_contract",
    "unit:controller_core::core_steps#handle_request_resume_contract",
    "unit:controller_core::core_steps#handle_request_kill_contract",
    "unit:controller_core::core_steps#handle_request_compensate_contract",
    "unit:controller_core::core_steps#handle_scheduler_preserves_sandbox_and_vms",
    "unit:controller_core::core_steps#handle_effect_preserves_sandbox_and_vms",
    "unit:controller_core::core_steps#handle_worker_install_fence_contract",
    "unit:controller_core::core_steps#handle_worker_prepare_vm_contract",
    "unit:controller_core::core_steps#handle_worker_configure_network_contract",
    "unit:controller_core::core_steps#handle_worker_apply_file_policy_contract",
    "unit:controller_core::core_steps#handle_worker_activate_vm_contract",
    "unit:controller_core::core_steps#handle_worker_freeze_vm_contract",
    "unit:controller_core::core_steps#handle_worker_seal_snapshot_contract",
    "unit:controller_core::core_steps#handle_worker_commit_snapshot_contract",
    "unit:controller_core::core_steps#handle_worker_stop_vm_contract",
    "unit:controller_core::core_steps#handle_worker_cleanup_contract",
    "unit:controller_core::core_steps#handle_publication_contract",
    "unit:controller_core::core_steps#prepare_original_continue_contract",
    "unit:controller_core::core_steps#publish_original_continued_contract",
    "unit:controller_core::core_steps#handle_runtime_contract"
  ],
  stack := "pure_lean"]
def V9ControllerCoreStepsSafety : Prop :=
  HandleRequestCreateContract ∧
  HandleRequestPauseContract ∧
  HandleRequestResumeContract ∧
  HandleRequestKillContract ∧
  HandleRequestCompensateContract ∧
  HandleSchedulerPreservesSandboxAndVms ∧
  HandleEffectPreservesSandboxAndVms ∧
  HandleWorkerInstallFenceContract ∧
  HandleWorkerPrepareVmContract ∧
  HandleWorkerConfigureNetworkContract ∧
  HandleWorkerApplyFilePolicyContract ∧
  HandleWorkerActivateVmContract ∧
  HandleWorkerFreezeVmContract ∧
  HandleWorkerSealSnapshotContract ∧
  HandleWorkerCommitSnapshotContract ∧
  HandleWorkerStopVmContract ∧
  HandleWorkerCleanupContract ∧
  HandlePublicationContract ∧
  PrepareOriginalContinueContract ∧
  PublishOriginalContinuedContract ∧
  HandleRuntimeContract

@[qedup.proof of := V9ControllerCoreStepsSafety]
theorem v9_controller_core_steps_safety_ok : V9ControllerCoreStepsSafety :=
  ⟨handle_request_create_contract_proof,
   handle_request_pause_contract_proof,
   handle_request_resume_contract_proof,
   handle_request_kill_contract_proof,
   handle_request_compensate_contract_proof,
   handle_scheduler_preserves_sandbox_and_vms_proof,
   handle_effect_preserves_sandbox_and_vms_proof,
   handle_worker_install_fence_contract_proof,
   handle_worker_prepare_vm_contract_proof,
   handle_worker_configure_network_contract_proof,
   handle_worker_apply_file_policy_contract_proof,
   handle_worker_activate_vm_contract_proof,
   handle_worker_freeze_vm_contract_proof,
   handle_worker_seal_snapshot_contract_proof,
   handle_worker_commit_snapshot_contract_proof,
   handle_worker_stop_vm_contract_proof,
   handle_worker_cleanup_contract_proof,
   handle_publication_contract_proof,
   prepare_original_continue_contract_proof,
   publish_original_continued_contract_proof,
   handle_runtime_contract_proof⟩

/-- M4 (#1351 S1+S2): Multi-tenant access & phase/capability non-interference (`AccessGate`,
16 unique theorems + canonical `StateMachine.AuthorizedIff`) plus unbypassable
`PLATFORM_DENY_IPV4` anti-SSRF floor (`NetworkPolicy`, 9 theorems). -/
@[qedup.property id := "v9_access_gate_and_network_policy_safety",
  uses := [
    "unit:controller_core::access_gate#handle_file_write_rejects_non_running",
    "unit:controller_core::access_gate#handle_file_write_rejects_wrong_generation",
    "unit:controller_core::access_gate#handle_file_read_rejects_non_running_or_terminal",
    "unit:controller_core::access_gate#handle_file_write_rejects_non_running_or_terminal",
    "unit:controller_core::access_gate#handle_exec_rejects_non_running_or_terminal",
    "unit:controller_core::access_gate#handle_ingress_rejects_non_running_or_terminal",
    "unit:controller_core::access_gate#handle_egress_rejects_non_running_or_terminal",
    "unit:controller_core::state_machine#authorized_iff",
    "unit:controller_core::access_gate#handle_exec_rejects_foreign_tenant",
    "unit:controller_core::access_gate#handle_file_read_guards",
    "unit:controller_core::access_gate#handle_file_write_rejects_foreign_tenant",
    "unit:controller_core::access_gate#handle_ingress_rejects_foreign_tenant",
    "unit:controller_core::access_gate#handle_exec_capability_iff",
    "unit:controller_core::access_gate#handle_ingress_capability_iff",
    "unit:controller_core::access_gate#handle_file_read_capability_iff",
    "unit:controller_core::access_gate#handle_file_write_capability_iff",
    "unit:controller_core::access_gate#egress_admission_gate_iff",
    "unit:controller_core::network_policy#ipv4_cidr_contains_invalid_prefix_false",
    "unit:controller_core::network_policy#ipv4_cidr_contains_uncanonical_network_false",
    "unit:controller_core::network_policy#ipv4_cidr_zero_prefix_matches_all",
    "unit:controller_core::network_policy#canonicalize_ipv4_cidr_sound",
    "unit:controller_core::network_policy#platform_protected_blocks_cloud_imds",
    "unit:controller_core::network_policy#platform_protected_blocks_private_and_sibling_ranges",
    "unit:controller_core::network_policy#decide_ipv4_egress_platform_unbypassable",
    "unit:controller_core::network_policy#decide_ipv4_egress_exact_precedence",
    "unit:controller_core::network_policy#decide_ipv4_egress_deny_all_empty"
  ],
  stack := "pure_lean"]
def V9AccessGateAndNetworkPolicySafety : Prop :=
  -- S1: Multi-tenant access, phase, generation, and capability guards
  (HandleFileWriteRejectsNonRunning ∧
   HandleFileWriteRejectsWrongGeneration ∧
   HandleFileReadRejectsNonRunningOrTerminal ∧
   HandleFileWriteRejectsNonRunningOrTerminal ∧
   HandleExecRejectsNonRunningOrTerminal ∧
   HandleIngressRejectsNonRunningOrTerminal ∧
   HandleEgressRejectsNonRunningOrTerminal ∧
   Proofs.Units.ControllerCore.StateMachine.AuthorizedIff ∧
   HandleExecRejectsForeignTenant ∧
   HandleFileReadGuards ∧
   HandleFileWriteRejectsForeignTenant ∧
   HandleIngressRejectsForeignTenant ∧
   HandleExecCapabilityIff ∧
   HandleIngressCapabilityIff ∧
   HandleFileReadCapabilityIff ∧
   HandleFileWriteCapabilityIff ∧
   EgressAdmissionGateIff) ∧
  -- S2: Anti-SSRF & unbypassable PLATFORM_DENY_IPV4 floor
  (Ipv4CidrContainsInvalidPrefixFalse ∧
   Ipv4CidrContainsUncanonicalNetworkFalse ∧
   Ipv4CidrZeroPrefixMatchesAll ∧
   CanonicalizeIpv4CidrSound ∧
   PlatformProtectedBlocksCloudImds ∧
   PlatformProtectedBlocksPrivateAndSiblingRanges ∧
   DecideIpv4EgressPlatformUnbypassable ∧
   DecideIpv4EgressExactPrecedence ∧
   DecideIpv4EgressDenyAllEmpty)

@[qedup.proof of := V9AccessGateAndNetworkPolicySafety]
theorem v9_access_gate_and_network_policy_safety_ok : V9AccessGateAndNetworkPolicySafety :=
  ⟨⟨handle_file_write_rejects_non_running_ok,
    handle_file_write_rejects_wrong_generation_ok,
    handle_file_read_rejects_non_running_or_terminal_ok,
    handle_file_write_rejects_non_running_or_terminal_ok,
    handle_exec_rejects_non_running_or_terminal_ok,
    handle_ingress_rejects_non_running_or_terminal_ok,
    handle_egress_rejects_non_running_or_terminal_ok,
    Proofs.Units.ControllerCore.StateMachine.authorized_iff_ok,
    handle_exec_rejects_foreign_tenant_ok,
    handle_file_read_guards_ok,
    handle_file_write_rejects_foreign_tenant_ok,
    handle_ingress_rejects_foreign_tenant_ok,
    handle_exec_capability_iff_ok,
    handle_ingress_capability_iff_ok,
    handle_file_read_capability_iff_ok,
    handle_file_write_capability_iff_ok,
    egress_admission_gate_iff_ok⟩,
   ⟨ipv4_cidr_contains_invalid_prefix_false_ok,
    ipv4_cidr_contains_uncanonical_network_false_ok,
    ipv4_cidr_zero_prefix_matches_all_ok,
    canonicalize_ipv4_cidr_sound_ok,
    platform_protected_blocks_cloud_imds_ok,
    platform_protected_blocks_private_and_sibling_ranges_ok,
    decide_ipv4_egress_platform_unbypassable_ok,
    decide_ipv4_egress_exact_precedence_ok,
    decide_ipv4_egress_deny_all_empty_ok⟩⟩

/-- M4 (#1351 S3+S4): Dual-layer firewall IR compiler soundness / anti-IPv6-bypass / root forward
anti-spoof / disjoint CGNAT `/30` subnets (`EgressFirewall`, 11 theorems), non-root `jailer` launch &
MMDS SHA-512 auth & jail witness guards (`JailerPolicy`, 6 theorems), M1 anti-SyncJack
`PromoteDiff` guards, V6 `BundleIntegrity` + `StopIdentity`, and Mode 2 `sandproof-branchd`. -/
@[qedup.property id := "v9_egress_and_jailer_safety",
  uses := [
    "unit:sandbox_runtime::egress_firewall#compile_guest_rejects_empty_host_boundary",
    "unit:sandbox_runtime::egress_firewall#compiled_guest_rules_always_drop_ipv6_and_other",
    "unit:sandbox_runtime::egress_firewall#compiled_guest_rules_always_drop_platform_protected",
    "unit:sandbox_runtime::egress_firewall#compiled_guest_rules_always_drop_host_local",
    "unit:sandbox_runtime::egress_firewall#compiled_guest_rules_refines_network_policy",
    "unit:sandbox_runtime::egress_firewall#compiled_guest_rules_deny_all_drops_all",
    "unit:sandbox_runtime::egress_firewall#eval_root_forward_rules_empty_drops",
    "unit:sandbox_runtime::egress_firewall#compiled_root_rules_always_drop_ipv6_spoof_local_and_platform",
    "unit:sandbox_runtime::egress_firewall#compiled_root_rules_refines_guard",
    "unit:sandbox_runtime::egress_firewall#eval_root_forward_guard_blocks_ipv6_spoof_local_and_platform",
    "unit:sandbox_runtime::egress_firewall#uplink_subnet_disjoint_and_in_cgnat_pool",
    "unit:sandbox_runtime::jailer_policy#decide_jailer_launch_forbids_root_uid_or_gid",
    "unit:sandbox_runtime::jailer_policy#decide_jailer_launch_limits_exhaustive",
    "unit:sandbox_runtime::jailer_policy#decide_mmds_auth_config_networked_requires_sha512",
    "unit:sandbox_runtime::jailer_policy#decide_mmds_auth_config_unnetworked_forbids_orphan_hash",
    "unit:sandbox_runtime::jailer_policy#accepts_jail_witness_forbids_root_or_group_world_bits",
    "unit:sandbox_runtime::jailer_policy#accepts_jail_witness_record_iff",
    "unit:protocol::lifecycle#promote_diff_entry_exhaustive",
    "unit:protocol::lifecycle#promote_diff_forbids_symlink_escape",
    "unit:protocol::lifecycle#promote_diff_quota_monotone",
    "prop:external_bridge_equiv#sr_ipv4_cidr_contains_bridge_equiv",
    "prop:external_bridge_equiv#sr_platform_deny_ipv4_bridge_equiv",
    "prop:external_bridge_equiv#sr_platform_protected_ipv4_bridge_equiv",
    "unit:guest_service::session_auth#decide_guest_activation_identity_exhaustive",
    "unit:guest_service::session_auth#decide_guest_activation_identity_rejects_stale_or_template_seal",
    "prop:host_runtime_safety#v9_host_runtime_isolation_safety",
    "prop:mode2_branchd_isolation_safety#mode2_branchd_isolation_safety"
  ],
  stack := "pure_lean"]
def V9EgressAndJailerSafety : Prop :=
  -- S3: Dual-layer firewall IR compiler soundness, anti-IPv6-bypass & disjoint /30 pool
  (CompileGuestRejectsEmptyHostBoundary ∧
   CompiledGuestRulesAlwaysDropIpv6AndOther ∧
   CompiledGuestRulesAlwaysDropPlatformProtected ∧
   CompiledGuestRulesAlwaysDropHostLocal ∧
   CompiledGuestRulesRefinesNetworkPolicy ∧
   CompiledGuestRulesDenyAllDropsAll ∧
   EvalRootForwardRulesEmptyDrops ∧
   CompiledRootRulesAlwaysDropIpv6SpoofLocalAndPlatform ∧
   CompiledRootRulesRefinesGuard ∧
   EvalRootForwardGuardBlocksIpv6SpoofLocalAndPlatform ∧
   UplinkSubnetDisjointAndInCgnatPool) ∧
  -- S4: Non-root jailer launch limits, MMDS SHA-512 auth & jail witness
  (DecideJailerLaunchForbidsRootUidOrGid ∧
   DecideJailerLaunchLimitsExhaustive ∧
   DecideMmdsAuthConfigNetworkedRequiresSha512 ∧
   DecideMmdsAuthConfigUnnetworkedForbidsOrphanHash ∧
   AcceptsJailWitnessForbidsRootOrGroupWorldBits ∧
   AcceptsJailWitnessRecordIff) ∧
  -- Existing security foundations (M1 anti-SyncJack, Sr*Ipv4* bridges, Guest activation auth, V6 tamper/Merkle/stop identity, Mode 2 isolation)
  (PromoteDiffEntryExhaustive ∧
   PromoteDiffForbidsSymlinkEscape ∧
   PromoteDiffQuotaMonotone ∧
   SrIpv4CidrContainsBridgeEquiv ∧
   SrPlatformDenyIpv4BridgeEquiv ∧
   SrPlatformProtectedIpv4BridgeEquiv ∧
   DecideGuestActivationIdentityExhaustive ∧
   DecideGuestActivationIdentityRejectsStaleOrTemplateSeal ∧
   V9HostRuntimeIsolationSafety ∧
   Mode2BranchdIsolationSafety)

@[qedup.proof of := V9EgressAndJailerSafety]
theorem v9_egress_and_jailer_safety_ok : V9EgressAndJailerSafety :=
  ⟨⟨compile_guest_rejects_empty_host_boundary_ok,
    compiled_guest_rules_always_drop_ipv6_and_other_ok,
    compiled_guest_rules_always_drop_platform_protected_ok,
    compiled_guest_rules_always_drop_host_local_ok,
    compiled_guest_rules_refines_network_policy_ok,
    compiled_guest_rules_deny_all_drops_all_ok,
    eval_root_forward_rules_empty_drops_ok,
    compiled_root_rules_always_drop_ipv6_spoof_local_and_platform_ok,
    compiled_root_rules_refines_guard_ok,
    eval_root_forward_guard_blocks_ipv6_spoof_local_and_platform_ok,
    uplink_subnet_disjoint_and_in_cgnat_pool_ok⟩,
   ⟨decide_jailer_launch_forbids_root_uid_or_gid_ok,
    decide_jailer_launch_limits_exhaustive_ok,
    decide_mmds_auth_config_networked_requires_sha512_ok,
    decide_mmds_auth_config_unnetworked_forbids_orphan_hash_ok,
    accepts_jail_witness_forbids_root_or_group_world_bits_ok,
    accepts_jail_witness_record_iff_ok⟩,
   ⟨promote_diff_entry_exhaustive_ok,
    promote_diff_forbids_symlink_escape_ok,
    promote_diff_quota_monotone_ok,
    sr_ipv4_cidr_contains_bridge_equiv,
    sr_platform_deny_ipv4_bridge_equiv,
    sr_platform_protected_ipv4_bridge_equiv,
    decide_guest_activation_identity_exhaustive_ok,
    decide_guest_activation_identity_rejects_stale_or_template_seal_ok,
    v9_host_runtime_isolation_safety_ok,
    mode2_branchd_isolation_safety_ok⟩⟩

/-- M3 idle $0 safe auto-pause (`sandproof_host_service::data_gateway::activity`) and
singleflight transparent auto-resume (`sandproof_center_service::auto_resume`) safety guards
(`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_idle_auto_pause_and_auto_resume_safety",
  uses := [
    "unit:host_service::idle_policy#decide_idle_action_exhaustive",
    "unit:host_service::idle_policy#active_lease_forbids_idle_unload",
    "unit:host_service::idle_policy#clock_regression_fails_closed",
    "unit:host_service::idle_policy#default_timeout_never_destroys",
    "unit:host_service::idle_policy#uninitialized_activity_stays_running",
    "unit:center_service::auto_resume#decide_auto_resume_gate_exhaustive",
    "unit:center_service::auto_resume#singleflight_prevents_duplicate_resume",
    "unit:center_service::auto_resume#terminal_session_never_auto_resumed",
    "unit:center_service::auto_resume#unloading_waits_before_resume",
    "unit:center_service::auto_resume#session_phase_to_auto_resume_kind_exhaustive"
  ],
  stack := "pure_lean"]
def V9IdleAutoPauseAndAutoResumeSafety : Prop :=
  DecideIdleActionExhaustive ∧
  ActiveLeaseForbidsIdleUnload ∧
  ClockRegressionFailsClosed ∧
  DefaultTimeoutNeverDestroys ∧
  UninitializedActivityStaysRunning ∧
  DecideAutoResumeGateExhaustive ∧
  SingleflightPreventsDuplicateResume ∧
  TerminalSessionNeverAutoResumed ∧
  UnloadingWaitsBeforeResume ∧
  SessionPhaseToAutoResumeKindExhaustive

@[qedup.proof of := V9IdleAutoPauseAndAutoResumeSafety]
theorem v9_idle_auto_pause_and_auto_resume_safety_ok : V9IdleAutoPauseAndAutoResumeSafety :=
  ⟨decide_idle_action_exhaustive_ok,
   active_lease_forbids_idle_unload_ok,
   clock_regression_fails_closed_ok,
   default_timeout_never_destroys_ok,
   uninitialized_activity_stays_running_ok,
   decide_auto_resume_gate_exhaustive_ok,
   singleflight_prevents_duplicate_resume_ok,
   terminal_session_never_auto_resumed_ok,
   unloading_waits_before_resume_ok,
   session_phase_to_auto_resume_kind_exhaustive_ok⟩

/-- Cross-crate lifecycle/protocol external bridge equivalences (5 properties in Class 1;
the 3 `Sr*Ipv4*` firewall bridges live in Class 2 `V9EgressAndJailerSafety`). -/
@[qedup.property id := "v9_external_bridge_persistence_safety",
  uses := [
    "prop:external_bridge_equiv#effect_id_command_bridge_equiv",
    "prop:external_bridge_equiv#incarnation_id_checked_next_bridge_equiv",
    "prop:external_bridge_equiv#capture_handoff_commit_bridge_spec",
    "prop:external_bridge_equiv#capture_handoff_may_stop_original_bridge_spec",
    "prop:external_bridge_equiv#unload_outcome_continued_bridge_spec"
  ],
  stack := "pure_lean"]
def V9ExternalBridgePersistenceSafety : Prop :=
  EffectIdCommandBridgeEquiv ∧
  IncarnationIdCheckedNextBridgeEquiv ∧
  CaptureHandoffCommitBridgeSpec ∧
  CaptureHandoffMayStopOriginalBridgeSpec ∧
  UnloadOutcomeContinuedBridgeSpec

@[qedup.proof of := V9ExternalBridgePersistenceSafety]
theorem v9_external_bridge_persistence_safety_ok : V9ExternalBridgePersistenceSafety :=
  ⟨effect_id_command_bridge_equiv,
   incarnation_id_checked_next_bridge_equiv,
   capture_handoff_commit_bridge_spec,
   capture_handoff_may_stop_original_bridge_spec,
   unload_outcome_continued_bridge_spec⟩

/-- PR-7 + PR-8 Phase-2 decouplings bundle uniting `StutteringCoalescingMaster` and
`ConsolidatedPrepareIntentCleanupCompleteness` (PR-6 `FastCommitLazyReclaimMaster` is included
once inside `CrossServiceFastCommitUnloadConvergence` in `CrossServiceLivenessMaster`).
(`L3:KernelProved`, 0 external axioms). -/
@[qedup.property id := "v9_phase2_decouplings_bundle",
  uses := [
    "prop:stuttering_coalescing::stuttering_coalescing#stuttering_coalescing_master",
    "prop:consolidated_prepare_intent::consolidated_prepare_intent#consolidated_prepare_intent_cleanup_completeness",
    "prop:pause_dispatch_alignment#begin_pause_enqueued_commands_covered"
  ],
  stack := "pure_lean"]
def V9Phase2DecouplingsBundle : Prop :=
  StutteringCoalescingMaster ∧
  ConsolidatedPrepareIntentCleanupCompleteness ∧
  BeginPauseEnqueuedCommandsCovered

@[qedup.proof of := V9Phase2DecouplingsBundle]
theorem v9_phase2_decouplings_bundle_ok : V9Phase2DecouplingsBundle :=
  ⟨stuttering_coalescing_master_ok,
   consolidated_prepare_intent_cleanup_completeness_ok,
   begin_pause_enqueued_commands_covered_ok⟩

/-- Safety Class 1: Crash-Safe Lifecycle Persistence (`L3:KernelProved`, 0 external axioms).
Assembles `LifecycleKernel` (`LC-G4`, bounded transition-state liveness & convergence;
`LC-G1..G3` live once in `V9PauseContinueSafety`, `V9ResumeLineageSafety`, and
`V9MaterialRetentionSafety`), `SystemRefinement` (including `V9RefinementLazyReclaimConvergence`),
`CrossServiceLiveness` (including `CrossServiceFastCommitUnloadConvergence` and
`FastCommitLazyReclaimMaster`), `V9HostRuntimePersistenceSafety`,
`V9ExternalBridgePersistenceSafety`, `V9Phase2DecouplingsBundle`, and all verified
center/protocol/controller/runtime/host lifecycle persistence modules (32 `uses` entries, within
Lean 4.31's 32-element literal limit; each property conjoined once). -/
@[qedup.property id := "v9_crash_safe_lifecycle_persistence",
  uses := [
    "model:lifecycle_kernel#lc_bounded_convergence_step",
    "model:lifecycle_kernel#lc_bounded_convergence",
    "prop:pause_continue_safety#v9_pause_continue_safety",
    "prop:resume_lineage_safety#v9_resume_lineage_safety",
    "prop:material_retention_safety#v9_material_retention_safety",
    "prop:material_retention_safety#v9_lc_g4_historical_unload_preserves_active_connection",
    "prop:system_refinement#v9_refinement_abstraction_sound",
    "prop:system_refinement#v9_refinement_core_step_simulates_kernel",
    "prop:system_refinement#v9_refinement_core_trace_safety",
    "prop:system_refinement#v9_refinement_lazy_reclaim_convergence",
    "prop:cross_service_liveness::cross_service_liveness#cross_service_liveness_master",
    "prop:host_runtime_safety#v9_host_runtime_persistence_safety",
    "prop:system_composition_v9#v9_external_bridge_persistence_safety",
    "prop:system_composition_v9#v9_center_validity_safety",
    "prop:system_composition_v9#v9_center_lifecycle_state_safety",
    "prop:system_composition_v9#v9_center_service_dispatch_safety",
    "prop:system_composition_v9#v9_protocol_lifecycle_safety",
    "prop:system_composition_v9#v9_controller_state_machine_safety",
    "prop:system_composition_v9#v9_controller_core_steps_safety",
    "prop:system_composition_v9#v9_controller_workflow_effects_safety",
    "prop:system_composition_v9#v9_controller_coordinator_flow_safety",
    "prop:system_composition_v9#v9_controller_lifecycle_inbox_safety",
    "prop:system_composition_v9#v9_startup_inventory_completeness_safety",
    "prop:system_composition_v9#v9_crash_dispatch_routing_safety",
    "prop:system_composition_v9#v9_deltabox_and_cleanup_safety",
    "prop:system_composition_v9#v9_promote_safety",
    "prop:system_composition_v9#v9_runtime_template_restore_safety",
    "prop:system_composition_v9#v9_runtime_retirement_safety",
    "prop:system_composition_v9#v9_host_scheduler_safety",
    "prop:system_composition_v9#v9_host_prewarm_pool_safety",
    "prop:system_composition_v9#v9_idle_auto_pause_and_auto_resume_safety",
    "prop:system_composition_v9#v9_phase2_decouplings_bundle"
  ],
  stack := "pure_lean"]
def V9CrashSafeLifecyclePersistence : Prop :=
  (LC_G4_DestroyAbsorbingAndMonotone ∧
   LC_Liveness_PausingExitsInOneStep ∧ LC_Liveness_PausedCanResume ∧
   LC_BoundedConvergenceStep ∧ LC_BoundedConvergence) ∧
  V9PauseContinueSafety ∧
  V9ResumeLineageSafety ∧
  V9MaterialRetentionSafety ∧
  V9LcG4HistoricalUnloadPreservesActiveConnection ∧
  V9RefinementAbstractionSound ∧
  V9RefinementCoreStepSimulatesKernel ∧
  V9RefinementCoreTraceSafety ∧
  V9RefinementLazyReclaimConvergence ∧
  CrossServiceLivenessMaster ∧
  V9HostRuntimePersistenceSafety ∧
  V9ExternalBridgePersistenceSafety ∧
  V9CenterValiditySafety ∧
  V9CenterLifecycleStateSafety ∧
  V9CenterServiceDispatchSafety ∧
  V9ProtocolLifecycleSafety ∧
  V9ControllerStateMachineSafety ∧
  V9ControllerCoreStepsSafety ∧
  V9ControllerWorkflowEffectsSafety ∧
  V9ControllerCoordinatorFlowSafety ∧
  V9ControllerLifecycleInboxSafety ∧
  V9StartupInventoryCompletenessSafety ∧
  V9CrashDispatchRoutingSafety ∧
  V9DeltaBoxAndCleanupSafety ∧
  V9PromoteSafety ∧
  V9RuntimeTemplateRestoreSafety ∧
  V9RuntimeRetirementSafety ∧
  V9HostSchedulerSafety ∧
  V9HostPrewarmPoolSafety ∧
  V9IdleAutoPauseAndAutoResumeSafety ∧
  V9Phase2DecouplingsBundle

@[qedup.proof of := V9CrashSafeLifecyclePersistence]
theorem v9_crash_safe_lifecycle_persistence_ok : V9CrashSafeLifecyclePersistence :=
  ⟨⟨lc_g4_destroy_absorbing_and_monotone_ok,
    lc_liveness_pausing_exits_in_one_step_ok, lc_liveness_paused_can_resume_ok,
    lc_bounded_convergence_step_ok, lc_bounded_convergence_ok⟩,
   v9_pause_continue_safety_ok,
   v9_resume_lineage_safety_ok,
   v9_material_retention_safety_ok,
   v9_lc_g4_historical_unload_preserves_active_connection_ok,
   v9_refinement_abstraction_sound_ok,
   v9_refinement_core_step_simulates_kernel_ok,
   v9_refinement_core_trace_safety_ok,
   v9_refinement_lazy_reclaim_convergence_ok,
   cross_service_liveness_master_ok,
   v9_host_runtime_persistence_safety_ok,
   v9_external_bridge_persistence_safety_ok,
   v9_center_validity_safety_ok,
   v9_center_lifecycle_state_safety_ok,
   v9_center_service_dispatch_safety_ok,
   v9_protocol_lifecycle_safety_ok,
   v9_controller_state_machine_safety_ok,
   v9_controller_core_steps_safety_ok,
   v9_controller_workflow_effects_safety_ok,
   v9_controller_coordinator_flow_safety_ok,
   v9_controller_lifecycle_inbox_safety_ok,
   v9_startup_inventory_completeness_safety_ok,
   v9_crash_dispatch_routing_safety_ok,
   v9_deltabox_and_cleanup_safety_ok,
   v9_promote_safety_ok,
   v9_runtime_template_restore_safety_ok,
   v9_runtime_retirement_safety_ok,
   v9_host_scheduler_safety_ok,
   v9_host_prewarm_pool_safety_ok,
   v9_idle_auto_pause_and_auto_resume_safety_ok,
   v9_phase2_decouplings_bundle_ok⟩

/-- Safety Class 2: Isolation and Access Containment (`L3:KernelProved`, 0 external axioms).
Assembles multi-tenant `AccessGate` (14 unique specs) + canonical `StateMachine.AuthorizedIff`,
anti-SSRF `NetworkPolicy` (9), dual-layer `EgressFirewall` (11), non-root `JailerPolicy` (6),
anti-SyncJack `PromoteDiff` (3), 3 `Sr*Ipv4*` firewall bridges, `V9HostRuntimeIsolationSafety`,
and `Mode2BranchdIsolationSafety` (each property conjoined once). -/
@[qedup.property id := "v9_isolation_and_access_containment",
  uses := [
    "prop:system_composition_v9#v9_access_gate_and_network_policy_safety",
    "prop:system_composition_v9#v9_egress_and_jailer_safety"
  ],
  stack := "pure_lean"]
def V9IsolationAndAccessContainment : Prop :=
  V9AccessGateAndNetworkPolicySafety ∧
  V9EgressAndJailerSafety

@[qedup.proof of := V9IsolationAndAccessContainment]
theorem v9_isolation_and_access_containment_ok : V9IsolationAndAccessContainment :=
  ⟨v9_access_gate_and_network_policy_safety_ok,
   v9_egress_and_jailer_safety_ok⟩

/-- Top-level pure `L3:KernelProved` master theorem partitioning all verified properties across
11 crates into two disjoint SOSP safety classes (`V9CrashSafeLifecyclePersistence ∧
V9IsolationAndAccessContainment`) with zero duplicate conjuncts. -/
@[qedup.property id := "v9_system_composition_master",
  uses := [
    "prop:system_composition_v9#v9_crash_safe_lifecycle_persistence",
    "prop:system_composition_v9#v9_isolation_and_access_containment"
  ],
  stack := "pure_lean"]
def V9SystemCompositionMaster : Prop :=
  V9CrashSafeLifecyclePersistence ∧
  V9IsolationAndAccessContainment

@[qedup.proof of := V9SystemCompositionMaster]
theorem v9_system_composition_master_ok : V9SystemCompositionMaster :=
  ⟨v9_crash_safe_lifecycle_persistence_ok,
   v9_isolation_and_access_containment_ok⟩

end Proofs.Properties.SystemCompositionV9
