import Qedup
import Proofs.Properties.SystemRefinement.State
import Proofs.Properties.SystemRefinement.Steps
import Proofs.Properties.SystemRefinement.Simulates

/-!
# V9 State-Machine Stuttering Refinement (`SystemRefinement.Contract`)

Thin re-export umbrella preserving `Proofs.Properties.SystemRefinement.Contract` and stable
`prop:system_refinement#*` qedup property identifiers for downstream importers
(`SystemCompositionV9`, `EndToEndTcbEnvelope`, `ReachabilityWitness`):
- `State.lean`: type aliases, cross-crate projections, `ConcreteWorld`, `abstractState`, `ConcreteInv`
- `Steps.lean`: `ConcreteCoreStep` and `ConcreteCoreStar`
- `Simulates.lean`: `ExtractedPreservationHelpers` and the `*_impl` proof bodies
-/

namespace Proofs.Properties.SystemRefinement

open Proofs.Models.LifecycleKernel
open Proofs.Units.ControllerCore.CoreSteps

/-- **Theorem 1 (`L3:KernelProved`)**: Soundness of the abstraction function — every concrete
state satisfying `ConcreteInv` maps to a `KernelSafe` abstract state (`LC-G1 ∧ LC-G2 ∧ LC-G3 ∧ LC-G4`). -/
@[qedup.property id := "v9_refinement_abstraction_sound",
  uses := [
    "unit:controller_core::promote#recover_promote_after_crash_exhaustive",
    "unit:controller_core::promote#winner_recoverable_before_or_after_crash"
  ],
  stack := "pure_lean"]
def V9RefinementAbstractionSound : Prop :=
  ∀ (w : ConcreteWorld), ConcreteInv w → KernelSafe (abstractState w)

@[qedup.proof of := V9RefinementAbstractionSound]
theorem v9_refinement_abstraction_sound_ok : V9RefinementAbstractionSound :=
  v9_refinement_abstraction_sound_impl

/-- Helper grouping the 21 top-level `sandbox_controller_core` dispatcher contracts used by
`v9_refinement_core_step_simulates_kernel_ok`. -/
@[qedup.property id := "v9_refinement_dispatcher_contracts",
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
def V9RefinementDispatcherContracts : Prop :=
  HandleRequestCreateContract ∧
  HandleRequestPauseContract ∧ HandleRequestResumeContract ∧ HandleRequestKillContract ∧
  HandleRequestCompensateContract ∧ HandleSchedulerPreservesSandboxAndVms ∧
  HandleEffectPreservesSandboxAndVms ∧ HandleWorkerInstallFenceContract ∧
  HandleWorkerPrepareVmContract ∧ HandleWorkerConfigureNetworkContract ∧
  HandleWorkerApplyFilePolicyContract ∧ HandleWorkerActivateVmContract ∧
  HandleWorkerFreezeVmContract ∧ HandleWorkerSealSnapshotContract ∧
  HandleWorkerCommitSnapshotContract ∧ HandleWorkerStopVmContract ∧
  HandleWorkerCleanupContract ∧ HandlePublicationContract ∧
  PrepareOriginalContinueContract ∧ PublishOriginalContinuedContract ∧ HandleRuntimeContract

@[qedup.proof of := V9RefinementDispatcherContracts]
theorem v9_refinement_dispatcher_contracts_ok : V9RefinementDispatcherContracts :=
  ⟨handle_request_create_contract_proof,
   handle_request_pause_contract_proof, handle_request_resume_contract_proof,
   handle_request_kill_contract_proof, handle_request_compensate_contract_proof,
   handle_scheduler_preserves_sandbox_and_vms_proof, handle_effect_preserves_sandbox_and_vms_proof,
   handle_worker_install_fence_contract_proof, handle_worker_prepare_vm_contract_proof,
   handle_worker_configure_network_contract_proof, handle_worker_apply_file_policy_contract_proof,
   handle_worker_activate_vm_contract_proof, handle_worker_freeze_vm_contract_proof,
   handle_worker_seal_snapshot_contract_proof, handle_worker_commit_snapshot_contract_proof,
   handle_worker_stop_vm_contract_proof, handle_worker_cleanup_contract_proof,
   handle_publication_contract_proof, prepare_original_continue_contract_proof,
   publish_original_continued_contract_proof, handle_runtime_contract_proof⟩

/-- **Theorem 2 (`L3:KernelProved`)**: Single-step stuttering simulation — every concrete
core step invokes a real extracted Rust dispatcher, preserves `ConcreteInv`, and simulates
either an abstract `KernelStep` or a stuttering step (`abstractState w' = abstractState w`). -/
@[qedup.property id := "v9_refinement_core_step_simulates_kernel",
  uses := [
    "prop:system_refinement#v9_refinement_dispatcher_contracts",
    "unit:controller_core::pause_continue#ordinary_failure_revokes_unregistered_capture",
    "unit:controller_core::pause_commit#capture_handoff_may_stop_iff",
    "unit:controller_core::pause_commit#capture_handoff_observe_after_revoked_cannot_stop",
    "unit:controller_core::state_machine#handle_publish_paused_contract",
    "unit:controller_core::state_machine#handle_publish_running_contract",
    "unit:controller_core::state_machine#handle_publish_destroyed_contract",
    "unit:controller_core::state_machine#handle_publish_failure_contract",
    "unit:controller_service::data_drain#decide_pre_freeze_drain_iff",
    "unit:controller_service::full_capture#row_ready_for_unloaded_iff",
    "unit:center_core::transitions#unload_outcome_lifetime_valid_unloaded_iff",
    "unit:center_store::ledger#permits_commit_start_blocks_fenced",
    "unit:controller_service::restore_claim#permits_resume_claim_iff",
    "unit:center_core::transitions#permits_resume_admission_guards",
    "unit:sandbox_runtime::restore_lineage#load_request_paused_only_iff",
    "unit:controller_service::restore_claim#decide_activation_claim_write_once_barrier",
    "unit:controller_service::retirement#permits_terminal_retirement_iff",
    "unit:center_store::authority#recover_lifts_fence_requires_reaffirm",
    "unit:controller_core::promote#begin_promote_pin_winner_spec",
    "unit:controller_core::promote#begin_promote_mode1_apply_spec",
    "unit:controller_core::promote#commit_promote_mode1_spec",
    "unit:controller_core::promote#decide_promote_delete_mode2_winner_iff",
    "unit:controller_core::promote#settle_promote_delete_winner_spec",
    "unit:controller_core::promote#winner_recoverable_before_or_after_crash"
  ],
  stack := "pure_lean"]
def V9RefinementCoreStepSimulatesKernel : Prop :=
  ∀ (w w' : ConcreteWorld),
    ConcreteInv w →
    ConcreteCoreStep w w' →
    ConcreteInv w' ∧
    (KernelStep (abstractState w) (abstractState w') ∨ abstractState w' = abstractState w)

@[qedup.proof of := V9RefinementCoreStepSimulatesKernel]
theorem v9_refinement_core_step_simulates_kernel_ok : V9RefinementCoreStepSimulatesKernel :=
  v9_refinement_core_step_simulates_kernel_impl

/-- **Theorem 3 (`L3:KernelProved`)**: Multi-step trace safety — every reachable state from an
invariant-satisfying initial state `w₀` under arbitrary interleavings of `ConcreteCoreStep`
satisfies `ConcreteInv` and `KernelSafe` (`LC-G1 ∧ LC-G2 ∧ LC-G3 ∧ LC-G4`). -/
@[qedup.property id := "v9_refinement_core_trace_safety",
  uses := [
    "prop:system_refinement#v9_refinement_abstraction_sound",
    "prop:system_refinement#v9_refinement_core_step_simulates_kernel"
  ],
  stack := "pure_lean"]
def V9RefinementCoreTraceSafety : Prop :=
  ∀ (w₀ w : ConcreteWorld),
    ConcreteInv w₀ →
    ConcreteCoreStar w₀ w →
    ConcreteInv w ∧ KernelSafe (abstractState w)

@[qedup.proof of := V9RefinementCoreTraceSafety]
theorem v9_refinement_core_trace_safety_ok : V9RefinementCoreTraceSafety :=
  v9_refinement_core_trace_safety_impl

/-- **Theorem 4 (`L3:KernelProved`)**: Well-founded background reclaim convergence over real
extracted `ConcreteWorld` state (`uncleanedVmsCount + uncleanedNetSlotsCount + hostSlotRank`).
Every post-commit `Paused` reclaim step (`CleanupVm`, `CleanupSlot`, `BeginRelease`,
`ConfirmRelease`) preserves `ConcreteInv`, stutters on `LifecycleKernel`
(`abstractState w' = abstractState w`, preserving `LC-G1..G4`), and strictly decreases
`lazyReclaimRank`. -/
@[qedup.property id := "v9_refinement_lazy_reclaim_convergence",
  uses := [
    "prop:system_refinement#v9_refinement_dispatcher_contracts",
    "unit:controller_core::maintenance#slots_begin_release_transitions_to_releasing",
    "unit:controller_core::maintenance#slots_confirm_release_transitions_to_free"
  ],
  stack := "pure_lean"]
def V9RefinementLazyReclaimConvergence : Prop :=
  ∀ (w w' : ConcreteWorld),
    ConcreteInv w →
    IsLazyReclaimStep w w' →
    ConcreteInv w' ∧
    abstractState w' = abstractState w ∧
    lazyReclaimRank w' < lazyReclaimRank w

@[qedup.proof of := V9RefinementLazyReclaimConvergence]
theorem v9_refinement_lazy_reclaim_convergence_ok : V9RefinementLazyReclaimConvergence :=
  v9_refinement_lazy_reclaim_convergence_impl

end Proofs.Properties.SystemRefinement
