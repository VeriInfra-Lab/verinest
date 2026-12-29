import Qedup
import Aeneas
import Proofs.Units.ControllerService.FullCapture.Proof.FullCapture
import Proofs.Units.ControllerService.LifecycleInbox.Proof.LifecycleInbox
import Proofs.Units.ControllerService.CoordinatorFlow.Proof.CoordinatorFlow
import Proofs.Units.ControllerService.StartupInventory.Proof.StartupInventory
import Proofs.Units.HostService.Scheduler.Proof.Scheduler

/-!
# PR-6 Fast-Commit / Lazy-Reclaim Pause Safety & Bounded Convergence

Composes the 5 PR-6 pure decision contracts with existing `FullCapture`, `LifecycleInbox`,
`CoordinatorFlow`, `StartupInventory`, and `HostService/Scheduler` proofs to establish:
1. **`FastCommitUnloadedSafety`**: fast-commit `Unloaded` guarantees `LC-G1` (durable snapshot
   persisted and matched), `LC-G2` (`current_vm = none` / 0.0 MiB active RAM), and `LC-G3`
   (valid lifetime, deadline, capture completion, material bytes, `StopVm` success, and
   capture handoff), and immediately satisfies `unload_execution_committed_locally`.
2. **`FastCommitDisjointnessAndOrdering`**:
   - Pending same-sandbox reclaim classifies into high-priority cleanup and forces
     `decide_scheduler_tick` to return `DrainReleasingSlot`;
   - Same-sandbox `Resume` yields `DeferForCleanup` while a distinct sandbox without pending
     reclaim yields `DispatchResume` (immediate cross-sandbox parallelism on `slots >= 2`);
   - `Destroy` recording is strictly blocked whenever `host_slot_releasing = true` or
     `paused_reclaim_pending = true`, preventing `released_execution` `CorruptStore`;
   - Any fast-committed sandbox with unfinished reclaim satisfies
     `unload_execution_committed_locally = true ∧ unload_completed_locally = false`.
3. **`BackgroundReclaimCrashRecoveryAndWalLag`**: crash-restart resumption of
   `CleanupVm`/`CleanupSlot` via `reconcile_dispatched_post_commit_action = ok ResumePostCommitUnload`,
   and legal cold-start admission of all post-release WAL lag pairs via `audit_host_slot_context_pair`.
   (Real well-founded `Nat` convergence over `ConcreteWorld` lives in
   `Proofs.Properties.SystemRefinement.V9RefinementLazyReclaimConvergence`.)

All theorems are pure `L3:KernelProved`, zero `sorry`/`admit`/`native_decide`, zero custom axioms.
-/

namespace Proofs.Properties.FastCommitLazyReclaim

open Aeneas Aeneas.Std Result
open Proofs.Units.ControllerService.FullCapture
open Proofs.Units.ControllerService.LifecycleInbox
open Proofs.Units.ControllerService.CoordinatorFlow
open Proofs.Units.ControllerService.StartupInventory
open Proofs.Units.HostService.Scheduler

open Extracted.SandproofControllerService
open Extracted.SandproofControllerService.sandbox_controller_core.model
open Extracted.SandproofControllerService.sandbox_controller_core.ids
open Extracted.SandproofControllerService.sandbox_controller_core.capture
open Extracted.SandproofControllerService.sandbox_controller_core.maintenance.slots
open Extracted.SandproofControllerService.host_contract
open Extracted.SandproofControllerService.startup_inventory
open Extracted.SandproofControllerService.application.coordinator.execution
open Extracted.SandproofHostService.driver.scheduler

abbrev CtrlPhase := Extracted.SandproofControllerService.sandbox_controller_core.model.Phase
abbrev CtrlSandboxRecord := Extracted.SandproofControllerService.sandbox_controller_core.model.SandboxRecord
abbrev CtrlOperationId := Extracted.SandproofControllerService.sandbox_controller_core.ids.OperationId
abbrev CtrlOperationPlan := Extracted.SandproofControllerService.sandbox_controller_core.model.OperationPlan
abbrev CtrlRestoreSource := Extracted.SandproofControllerService.sandbox_controller_core.model.RestoreSource
abbrev CtrlCaptureCommit := Extracted.SandproofControllerService.sandbox_controller_core.capture.CaptureCommit
abbrev CtrlCommand := Extracted.SandproofControllerService.sandbox_controller_core.model.Command
abbrev CtrlEffectStatus := Extracted.SandproofControllerService.sandbox_controller_core.model.EffectStatus
abbrev CtrlHostSlotPhase := Extracted.SandproofControllerService.sandbox_controller_core.maintenance.slots.HostSlotPhase
abbrev CtrlHostSlotContext := Extracted.SandproofControllerService.host_contract.HostSlotContext
abbrev CtrlContextPairAdmission := Extracted.SandproofControllerService.startup_inventory.ContextPairAdmission
abbrev CtrlDispatchedRecoveryAction := Extracted.SandproofControllerService.application.coordinator.execution.DispatchedRecoveryAction

noncomputable abbrev hostRowReady :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded
noncomputable abbrev hostFastCommitReady :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.unloaded_fast_commit_ready
abbrev hostUnloadCommitted :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.pending.unload_execution_committed_locally
abbrev hostUnloadCompleted :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.pending.unload_completed_locally
abbrev hostPermitsDestroy :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.recording.permits_destroy_recording
abbrev hostClassifyCleanup :=
  Extracted.SandproofControllerService.application.coordinator.execution.classify_pending_workflow_cleanup
abbrev hostReconcilePostCommit :=
  Extracted.SandproofControllerService.application.coordinator.execution.reconcile_dispatched_post_commit_action
abbrev hostAuditSlotPair :=
  Extracted.SandproofControllerService.startup_inventory.audit_host_slot_context_pair

abbrev svcTickDecision :=
  Extracted.SandproofHostService.driver.scheduler.decide_scheduler_tick
abbrev svcResumeScheduling :=
  Extracted.SandproofHostService.driver.scheduler.decide_resume_candidate_scheduling

/-! ## 1. Fast-Commit Unloaded Safety (`LC-G1`, `LC-G2`, `LC-G3`) -/

/-- **Fast-Commit Unloaded Safety**: whenever `unloaded_fast_commit_ready` succeeds:
- `row_ready_for_unloaded` holds unconditionally;
- **LC-G1**: a durable snapshot exists and matches `plan.target_snapshot`;
- **LC-G2**: `row.terminal = false`, `row.phase = Paused`, and `row.current_vm = none`
  (0.0 MiB active RAM);
- **LC-G3**: `row.current_operation` matches `op`, `plan.capture` permits `may_stop_original`
  (`registered`, `recoverable`, `unload_source = true`), capture completed, material bytes exist,
  `StopVm` succeeded, lifetime matches, and the deadline has not elapsed;
- `unload_execution_committed_locally` holds immediately without waiting for `ConfirmRelease`. -/
@[qedup.property id := "fast_commit_unloaded_safety",
  uses := [
    "unit:controller_service::full_capture#unloaded_fast_commit_ready_iff",
    "unit:controller_service::full_capture#row_ready_for_unloaded_iff",
    "unit:controller_service::lifecycle_inbox#unload_execution_committed_locally_iff"
  ],
  stack := "pure_lean"]
def FastCommitUnloadedSafety : Prop :=
  ∀ (row : CtrlSandboxRecord) (op : CtrlOperationId) (plan : CtrlOperationPlan)
    (capture_completed has_material_bytes stop_vm_succeeded lifetime_matches within_deadline : Bool),
    hostFastCommitReady row op plan capture_completed has_material_bytes
        stop_vm_succeeded lifetime_matches within_deadline = ok true →
      hostRowReady row op plan = ok true ∧
      -- LC-G2: stopped, non-terminal, Paused (no live VM / 0.0 MiB active RAM)
      row.terminal = false ∧
      row.phase = Phase.Paused ∧
      row.current_vm = none ∧
      -- LC-G1: durable snapshot persisted and matches target plan
      (∃ snap : CtrlRestoreSource,
        row.durable_snapshot = some snap ∧ plan.target_snapshot = some snap) ∧
      -- LC-G3: valid operation, capture handoff, completion, material, StopVm, lifetime, deadline
      (∃ cur, row.current_operation = some cur ∧ cur.id = op) ∧
      (∃ cap, plan.capture = some cap ∧
        cap.commit_val = CaptureHandoffCommitTag.registered ∧
        cap.eligibility_val = CaptureHandoffEligibilityTag.recoverable ∧
        cap.unload_source = true) ∧
      capture_completed = true ∧
      has_material_bytes = true ∧
      stop_vm_succeeded = true ∧
      lifetime_matches = true ∧
      within_deadline = true ∧
      -- Local execution commit is established before physical slot reclamation completes
      hostUnloadCommitted row.terminal row.phase row.current_vm.isSome row.durable_snapshot.isSome = ok true

@[qedup.proof of := FastCommitUnloadedSafety]
theorem fast_commit_unloaded_safety_ok : FastCommitUnloadedSafety := by
  intro row op plan capture_completed has_material_bytes stop_vm_succeeded
    lifetime_matches within_deadline hFast
  rcases (unloaded_fast_commit_ready_iff_ok row op plan capture_completed has_material_bytes
    stop_vm_succeeded lifetime_matches within_deadline).mp hFast with
    ⟨hRow, hCapDone, hMat, hStop, hLt, hDl⟩
  rcases (row_ready_for_unloaded_iff_ok row op plan).mp hRow with
    ⟨hTerm, hPhase, hVm, hOp, hSnap, hCap⟩
  have hSnapEq : ∃ snap : CtrlRestoreSource,
      row.durable_snapshot = some snap ∧ plan.target_snapshot = some snap := by
    cases hds : row.durable_snapshot <;> cases hts : plan.target_snapshot <;>
      simp [hds, hts] at hSnap
    exact ⟨_, rfl, by rw [hSnap]⟩
  rcases hSnapEq with ⟨snap, hDs, hTs⟩
  have hCommitted :
      hostUnloadCommitted row.terminal row.phase row.current_vm.isSome
          row.durable_snapshot.isSome = ok true :=
    (unload_execution_committed_locally_iff_ok row.terminal row.phase
      row.current_vm.isSome row.durable_snapshot.isSome).mpr
      ⟨hTerm, hPhase, by simp [hVm], by simp [hDs]⟩
  exact ⟨hRow, hTerm, hPhase, hVm, ⟨snap, hDs, hTs⟩, hOp, hCap, hCapDone, hMat, hStop, hLt, hDl, hCommitted⟩

/-! ## 2. Disjointness, Priority & Ordering Invariants -/

/-- **Fast-Commit Disjointness and Ordering**:
1. A fast-committed `Paused` sandbox with pending reclaim (`is_reclaimed = false ∨ is_pending_release = true`)
   forces `classify_pending_workflow_cleanup = ok true`, and any non-zero cleanup count forces
   `decide_scheduler_tick` to prioritize `DrainReleasingSlot`.
2. Same-sandbox `Resume` (`cleanup_pending_for_sandbox = true`) is strictly deferred
   (`DeferForCleanup`), whereas a distinct sandbox with no pending reclaim
   (`cleanup_pending_for_sandbox = false`) immediately dispatches (`DispatchResume`), enabling
   cross-sandbox parallelism on `slots >= 2`.
3. `Destroy` recording is strictly blocked (`permits_destroy_recording = ok false`) whenever
   `host_slot_releasing = true ∨ paused_reclaim_pending = true`, preventing
   `released_execution` `CorruptStore`.
4. Pending paused reclaim strictly separates execution commit from physical completion:
   `unload_execution_committed_locally = ok true ∧ unload_completed_locally = ok false`. -/
@[qedup.property id := "fast_commit_disjointness_and_ordering",
  uses := [
    "unit:controller_service::coordinator_flow#classify_pending_workflow_cleanup_iff",
    "unit:host_service::scheduler#decide_scheduler_tick_drain_iff",
    "unit:host_service::scheduler#decide_resume_candidate_scheduling_classified",
    "unit:controller_service::lifecycle_inbox#permits_destroy_recording_iff",
    "unit:controller_service::lifecycle_inbox#unload_execution_committed_locally_iff",
    "unit:controller_service::lifecycle_inbox#unload_completed_locally_iff"
  ],
  stack := "pure_lean"]
def FastCommitDisjointnessAndOrdering : Prop :=
  -- (1) Pending paused reclaim forces cleanup classification & DrainReleasingSlot priority
  (∀ (is_reclaimed is_pending_release : Bool)
    (pending_intents transitional_workflows cleanup_workflows : Std.Usize),
    (is_reclaimed = false ∨ is_pending_release = true) →
    0 < cleanup_workflows.val →
    hostClassifyCleanup false Phase.Paused false true is_reclaimed is_pending_release =
        ok true ∧
    svcTickDecision pending_intents transitional_workflows cleanup_workflows =
        ok SchedulerTickDecision.DrainReleasingSlot) ∧
  -- (2) Same-sandbox Resume defers; distinct clean sandbox dispatches in parallel
  (svcResumeScheduling true = ok ResumeSchedulingDecision.DeferForCleanup ∧
   svcResumeScheduling false = ok ResumeSchedulingDecision.DispatchResume) ∧
  -- (3) Destroy recording strictly blocked while host slot releases or paused reclaim is pending
  (∀ (host_slot_releasing paused_reclaim_pending : Bool),
    (host_slot_releasing = true ∨ paused_reclaim_pending = true) →
    hostPermitsDestroy host_slot_releasing paused_reclaim_pending = ok false) ∧
  -- (4) Pending reclaim implies execution committed locally but physical unload incomplete
  (∀ (has_net_slot all_vms_reclaimed all_slots_reclaimed workflow_complete
      has_non_free_host_slot : Bool),
    (all_vms_reclaimed = false ∨ all_slots_reclaimed = false ∨
     workflow_complete = false ∨ has_non_free_host_slot = true) →
    hostUnloadCommitted false Phase.Paused false true = ok true ∧
    hostUnloadCompleted false Phase.Paused false has_net_slot true
      all_vms_reclaimed all_slots_reclaimed workflow_complete has_non_free_host_slot =
      ok false)

@[qedup.proof of := FastCommitDisjointnessAndOrdering]
theorem fast_commit_disjointness_and_ordering_ok : FastCommitDisjointnessAndOrdering := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro is_reclaimed is_pending_release pending_intents transitional_workflows
      cleanup_workflows hPend hPos
    refine ⟨?_, ?_⟩
    · exact (classify_pending_workflow_cleanup_iff_ok false Phase.Paused false true
        is_reclaimed is_pending_release).mpr (Or.inr ⟨rfl, rfl, rfl, hPend⟩)
    · exact (decide_scheduler_tick_drain_iff_ok pending_intents transitional_workflows
        cleanup_workflows).mpr hPos
  · refine ⟨?_, ?_⟩
    · exact (decide_resume_candidate_scheduling_classified_ok true).1.mpr rfl
    · exact (decide_resume_candidate_scheduling_classified_ok false).2.mpr rfl
  · intro host_slot_releasing paused_reclaim_pending hBlocked
    have hNotTrue : ¬(hostPermitsDestroy host_slot_releasing paused_reclaim_pending = ok true) := by
      intro hTrue
      rcases (permits_destroy_recording_iff_ok host_slot_releasing paused_reclaim_pending).mp hTrue
        with ⟨hr, hp⟩
      rcases hBlocked with h | h <;> simp [h] at hr hp
    have hEq :
        hostPermitsDestroy host_slot_releasing paused_reclaim_pending = ok false ∨
        hostPermitsDestroy host_slot_releasing paused_reclaim_pending = ok true := by
      cases host_slot_releasing <;> cases paused_reclaim_pending <;>
        simp [hostPermitsDestroy,
          Extracted.SandproofControllerService.controller.lifecycle_inbox.recording.permits_destroy_recording]
    exact hEq.resolve_right hNotTrue
  · intro has_net_slot all_vms_reclaimed all_slots_reclaimed workflow_complete
      has_non_free_host_slot hUnfinished
    refine ⟨?_, ?_⟩
    · exact (unload_execution_committed_locally_iff_ok false Phase.Paused false true).mpr
        ⟨rfl, rfl, rfl, rfl⟩
    · have hNotTrue :
          ¬(hostUnloadCompleted false Phase.Paused false has_net_slot true
            all_vms_reclaimed all_slots_reclaimed workflow_complete has_non_free_host_slot =
            ok true) := by
        intro hTrue
        rcases (unload_completed_locally_iff_ok false Phase.Paused false has_net_slot true
          all_vms_reclaimed all_slots_reclaimed workflow_complete has_non_free_host_slot).mp hTrue
          with ⟨_, _, _, _, _, hv, hs, hw, hn⟩
        rcases hUnfinished with h | h | h | h <;> simp [h] at hv hs hw hn
      have hEq :
          hostUnloadCompleted false Phase.Paused false has_net_slot true
            all_vms_reclaimed all_slots_reclaimed workflow_complete has_non_free_host_slot =
          ok false ∨
          hostUnloadCompleted false Phase.Paused false has_net_slot true
            all_vms_reclaimed all_slots_reclaimed workflow_complete has_non_free_host_slot =
          ok true := by
        cases has_net_slot <;> cases all_vms_reclaimed <;> cases all_slots_reclaimed <;>
          cases workflow_complete <;> cases has_non_free_host_slot <;>
          simp [hostUnloadCompleted,
            Extracted.SandproofControllerService.controller.lifecycle_inbox.pending.unload_completed_locally]
      exact hEq.resolve_right hNotTrue

/-! ## 3. Crash-Restart Recovery & Post-Release WAL Lag Admission -/

/-- **Background Reclaim Crash Recovery & WAL Lag Admission**:
1. (Extracted Rust) Crash-restart recovery during `CleanupVm` or `CleanupSlot` (uncertain
   `Dispatched` / `OutcomeUnknown`, non-terminal `Paused`, `CaptureCommit.Registered`, committed
   expectation and action identity matched) unconditionally routes to `ResumePostCommitUnload`.
2. (Extracted Rust) Crash-restart recovery during `BeginRelease`, `ConfirmRelease`, and
   `Reclaimed` legally admits all post-release WAL lag pairs via `audit_host_slot_context_pair`:
   `(Releasing, some (durable, Occupied)) → AdmitReleaseLagOccupied`,
   `(Releasing, some (durable, Releasing | Free)) → AdmitReleaseLagRetiring`, and
   `(Free, some (durable, Free)) → AdmitFreeTombstone`.

The real well-founded `Nat`-ranked background reclaim convergence theorem over extracted
`ConcreteWorld` state (`V9RefinementLazyReclaimConvergence`) lives in
`Proofs.Properties.SystemRefinement.Contract`. -/
@[qedup.property id := "background_reclaim_crash_recovery_and_wal_lag",
  uses := [
    "unit:controller_service::coordinator_flow#reconcile_dispatched_post_commit_action_exhaustive",
    "unit:controller_service::startup_inventory#audit_host_slot_context_pair_exhaustive"
  ],
  stack := "pure_lean"]
def BackgroundReclaimCrashRecoveryAndWalLag : Prop :=
  -- (1) Crash-restart recovery resumes post-commit CleanupVm / CleanupSlot
  (∀ (cmd : Command) (status : Option EffectStatus) (terminal_cleanup_matched : Bool),
    ((∃ s g v, cmd = Command.CleanupVm s g v) ∨
     (∃ s g sl, cmd = Command.CleanupSlot s g sl)) →
    (status = some EffectStatus.Dispatched ∨ status = some EffectStatus.OutcomeUnknown) →
    hostReconcilePostCommit cmd status Phase.Paused false
        (some CaptureCommit.Registered) true true terminal_cleanup_matched =
      ok DispatchedRecoveryAction.ResumePostCommitUnload) ∧
  -- (2) Crash-restart recovery legally admits all post-release WAL lag pairs
  (∀ (durable : HostSlotContext) (can_install : Bool),
    hostAuditSlotPair durable HostSlotPhase.Releasing
        (some (durable, HostSlotPhase.Occupied)) can_install =
      ok ContextPairAdmission.AdmitReleaseLagOccupied ∧
    hostAuditSlotPair durable HostSlotPhase.Releasing
        (some (durable, HostSlotPhase.Releasing)) can_install =
      ok ContextPairAdmission.AdmitReleaseLagRetiring ∧
    hostAuditSlotPair durable HostSlotPhase.Releasing
        (some (durable, HostSlotPhase.Free)) can_install =
      ok ContextPairAdmission.AdmitReleaseLagRetiring ∧
    hostAuditSlotPair durable HostSlotPhase.Free
        (some (durable, HostSlotPhase.Free)) can_install =
      ok ContextPairAdmission.AdmitFreeTombstone)

@[qedup.proof of := BackgroundReclaimCrashRecoveryAndWalLag]
theorem background_reclaim_crash_recovery_and_wal_lag_ok :
    BackgroundReclaimCrashRecoveryAndWalLag := by
  refine ⟨?_, ?_⟩
  · intro cmd status terminal_cleanup_matched hCleanup hUncertain
    exact (reconcile_dispatched_post_commit_action_exhaustive_ok cmd status Phase.Paused false
      (some CaptureCommit.Registered) true true terminal_cleanup_matched).1.mpr
      ⟨hUncertain, rfl, rfl, rfl, rfl, Or.inr ⟨hCleanup, rfl⟩⟩
  · intro durable can_install
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (audit_host_slot_context_pair_exhaustive_ok durable HostSlotPhase.Releasing
        (some (durable, HostSlotPhase.Occupied)) can_install).2.2.2.1.mpr ⟨rfl, rfl⟩
    · exact (audit_host_slot_context_pair_exhaustive_ok durable HostSlotPhase.Releasing
        (some (durable, HostSlotPhase.Releasing)) can_install).2.2.2.2.1.mpr
        ⟨HostSlotPhase.Releasing, rfl, Or.inl rfl, rfl⟩
    · exact (audit_host_slot_context_pair_exhaustive_ok durable HostSlotPhase.Releasing
        (some (durable, HostSlotPhase.Free)) can_install).2.2.2.2.1.mpr
        ⟨HostSlotPhase.Free, rfl, Or.inr rfl, rfl⟩
    · exact (audit_host_slot_context_pair_exhaustive_ok durable HostSlotPhase.Free
        (some (durable, HostSlotPhase.Free)) can_install).2.2.2.2.2.1.mpr ⟨rfl, rfl⟩

/-! ## 4. Combined Master Property -/

/-- Master PR-6 property bundling fast-commit unloaded safety (`LC-G1..G3`), disjointness and
ordering invariants, and post-commit crash-recovery / WAL-lag admission. -/
@[qedup.property id := "fast_commit_lazy_reclaim_master",
  uses := [
    "prop:fast_commit_lazy_reclaim::fast_commit_lazy_reclaim#fast_commit_unloaded_safety",
    "prop:fast_commit_lazy_reclaim::fast_commit_lazy_reclaim#fast_commit_disjointness_and_ordering",
    "prop:fast_commit_lazy_reclaim::fast_commit_lazy_reclaim#background_reclaim_crash_recovery_and_wal_lag"
  ],
  stack := "pure_lean"]
def FastCommitLazyReclaimMaster : Prop :=
  FastCommitUnloadedSafety ∧
  FastCommitDisjointnessAndOrdering ∧
  BackgroundReclaimCrashRecoveryAndWalLag

@[qedup.proof of := FastCommitLazyReclaimMaster]
theorem fast_commit_lazy_reclaim_master_ok : FastCommitLazyReclaimMaster :=
  ⟨fast_commit_unloaded_safety_ok,
   fast_commit_disjointness_and_ordering_ok,
   background_reclaim_crash_recovery_and_wal_lag_ok⟩

end Proofs.Properties.FastCommitLazyReclaim
