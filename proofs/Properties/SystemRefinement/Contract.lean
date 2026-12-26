import Qedup
import Aeneas
import Proofs.Models.LifecycleKernel
import Proofs.Units.ControllerCore.CoreSteps.StoreLemmas
import Proofs.Units.ControllerCore.CoreSteps.Proof.CoreSteps
import Proofs.Units.ControllerCore.PauseContinue.Proof.PauseContinue
import Proofs.Units.ControllerCore.PauseCommit.Proof.PauseCommit
import Proofs.Units.ControllerCore.StateMachine.Proof.StateMachine
import Proofs.Units.ControllerCore.Promote.Proof.Promote
import Proofs.Units.ControllerService.DataDrain.Proof.DataDrain
import Proofs.Units.ControllerService.FullCapture.Proof.FullCapture
import Proofs.Units.ControllerService.RestoreClaim.Proof.RestoreClaim
import Proofs.Units.ControllerService.Retirement.Proof.Retirement
import Proofs.Units.CenterCore.Transitions.Proof.Transitions
import Proofs.Units.CenterStore.Authority.Proof.Authority
import Proofs.Units.CenterStore.Ledger.Proof.Ledger
import Proofs.Units.SandboxRuntime.RestoreLineage.Proof.RestoreLineage

/-!
# V9 State-Machine Stuttering Refinement, Crash Recovery & Cross-Layer Promote (`SystemRefinement`)

Connects the real Aeneas-extracted Rust state records and all 7 top-level
`sandbox_controller_core` dispatchers across V1 (`sandproof-center-core`), V2
(`sandproof-center-store`), V4 (`sandbox-controller-core`: `request::handle`,
`scheduler::handle_scheduler`, `effect::handle_effect`, `worker::handle_worker`,
`publication::handle_publication`, `capture::continuation::{prepare_original_continue,
publish_original_continued}`, `recovery_monitor::handle_runtime`, and `promote`), V5
(`sandproof-controller-service`), V6 (`sandbox-runtime`), and V8 (`data_drain`) directly to
`Proofs.Models.LifecycleKernel` (`KernelState`, `KernelStep`, `KernelSafe`) via a genuine
state-machine stuttering refinement proof (pure `L3:KernelProved`, 0 external boundaries):

1. Every controller state-machine step invokes the actual extracted top-level Rust dispatcher
   and derives the updated `SandboxRecord`, `CaptureHandoff`, and `vms` directly from
   `store_put_value_unique` and `StoreLemmas`.
2. `abstractState.activeVms` is projected solely from `w.coreWorld.vms` via `executingVmsFor`
   with zero shadow VM-exit flags.
3. Every `CoreSteps` contract (all 20 theorems) and every retained unit contract is actively
   consumed to preserve `ConcreteInv` and simulate `KernelStep` (or stutter).

For the explicit TCB-parameterized end-to-end refinement envelope, see
`Proofs.Properties.EndToEndTcbEnvelope`.
-/

namespace Proofs.Properties.SystemRefinement

open Aeneas Aeneas.Std Result
open Proofs.Models.LifecycleKernel
open Proofs.Units.ControllerCore.CoreSteps
open Proofs.Units.ControllerCore.PauseContinue
open Proofs.Units.ControllerCore.PauseCommit
open Proofs.Units.ControllerCore.StateMachine
open Proofs.Units.ControllerCore.Promote
open Proofs.Units.ControllerService.DataDrain
open Proofs.Units.ControllerService.FullCapture
open Proofs.Units.ControllerService.RestoreClaim
open Proofs.Units.ControllerService.Retirement
open Proofs.Units.CenterCore.Transitions
open Proofs.Units.CenterStore.Authority
open Proofs.Units.CenterStore.Ledger
open Proofs.Units.SandboxRuntime.RestoreLineage

/-! ## Concrete Extracted Type Aliases & Cross-Crate Record Projection -/

abbrev CoreSandboxRecord := Extracted.SandboxControllerCore.model.SandboxRecord
abbrev CorePhase := Extracted.SandboxControllerCore.model.Phase
abbrev CoreCaptureHandoff := Extracted.SandboxControllerCore.capture.CaptureHandoff
abbrev CoreWorld := Extracted.SandboxControllerCore.model.World
abbrev CoreSandboxId := Extracted.SandboxControllerCore.ids.SandboxId
abbrev CoreOperationId := Extracted.SandboxControllerCore.ids.OperationId
abbrev CoreOperation := Extracted.SandboxControllerCore.model.Operation
abbrev CoreOperationKind := Extracted.SandboxControllerCore.model.OperationKind
abbrev CoreFailureKind := Extracted.SandboxControllerCore.model.FailureKind
abbrev CoreRestoreSource := Extracted.SandboxControllerCore.model.RestoreSource
abbrev CoreManifestRef := Extracted.SandboxControllerCore.model.SnapshotManifestRef
abbrev CoreVmId := Extracted.SandboxControllerCore.ids.VmId
abbrev CoreNetSlotId := Extracted.SandboxControllerCore.ids.NetSlotId
abbrev CoreFsId := Extracted.SandboxControllerCore.ids.FsId
abbrev CoreSnapshotId := Extracted.SandboxControllerCore.ids.SnapshotId
abbrev CoreEffectId := Extracted.SandboxControllerCore.model.EffectId
abbrev CoreNetworkPolicy := Extracted.SandboxControllerCore.model.NetworkPolicy
abbrev CoreFilePolicyRef := Extracted.SandboxControllerCore.model.FilePolicyRef
abbrev CorePauseRequest := Extracted.SandboxControllerCore.request.PauseRequest
abbrev CoreResumeRequest := Extracted.SandboxControllerCore.request.ResumeRequest
abbrev CoreKillRequest := Extracted.SandboxControllerCore.request.KillRequest
abbrev CoreCompensationRequest := Extracted.SandboxControllerCore.request.CompensationRequest
abbrev CoreRequestDecision := Extracted.SandboxControllerCore.request.Decision
abbrev CoreSchedulerInput := Extracted.SandboxControllerCore.scheduler.SchedulerInput
abbrev CoreEffectInput := Extracted.SandboxControllerCore.effect.EffectInput
abbrev CoreEffectDecision := Extracted.SandboxControllerCore.effect.EffectDecision
abbrev CoreWorkerDecision := Extracted.SandboxControllerCore.worker.WorkerDecision
abbrev CorePublicationDecision := Extracted.SandboxControllerCore.publication.PublicationDecision
abbrev CoreRuntimeDecision := Extracted.SandboxControllerCore.recovery_monitor.RuntimeDecision
abbrev CoreOriginalContinueIdentity :=
  Extracted.SandboxControllerCore.capture.continuation.OriginalContinueIdentity
abbrev CoreCaptureWorkEndReceipt :=
  Extracted.SandboxControllerCore.capture.continuation.CaptureWorkEndReceipt
abbrev CoreCaptureDecision := Extracted.SandboxControllerCore.capture.continuation.CaptureDecision
abbrev CoreResourceIndex := Extracted.SandboxControllerCore.model.ResourceIndex
abbrev CorePromoteRecord := Extracted.SandboxControllerCore.promote.PromoteRecord
abbrev CorePromoteState := Extracted.SandboxControllerCore.promote.PromoteState
abbrev CorePromoteRecoveryAction := Extracted.SandboxControllerCore.promote.PromoteRecoveryAction

abbrev SvcSandboxRecord :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.SandboxRecord
abbrev SvcPhase :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.Phase
abbrev SvcRestoreSource :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.RestoreSource
abbrev SvcFailureKind :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.FailureKind
abbrev SvcOperationKind :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.OperationKind
abbrev SvcOperationStatus :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.OperationStatus
abbrev SvcOperation :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.Operation
abbrev SvcOperationPlan :=
  Extracted.SandproofControllerService.sandbox_controller_core.model.OperationPlan
abbrev SvcOperationId :=
  Extracted.SandproofControllerService.sandbox_controller_core.ids.OperationId
abbrev SvcSandboxId :=
  Extracted.SandproofControllerService.sandbox_controller_core.ids.SandboxId
abbrev SvcVmId :=
  Extracted.SandproofControllerService.sandbox_controller_core.ids.VmId
abbrev SvcRestoreClaim :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.RestoreClaim
abbrev SvcWorkAction :=
  Extracted.SandproofControllerService.sandproof_protocol.WorkAction
    Extracted.SandproofControllerService.sandbox_controller_core.model.EffectId
abbrev SvcResumeRequest :=
  Extracted.SandproofControllerService.sandbox_controller_core.request.ResumeRequest
abbrev SvcMaterialReleaseFacts :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.MaterialReleaseFacts
abbrev SvcMaterialRetirementState :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.MaterialRetirementState
abbrev SvcMaterialRetirementPlan :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.MaterialRetirementPlan
abbrev SvcMaterialRetirementSettlement :=
  Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.MaterialRetirementSettlement

abbrev CenterSessionPhase := Extracted.SandproofCenterCore.lifecycle.SessionPhase
abbrev CenterUnloadedFacts := Extracted.SandproofCenterCore.sandproof_protocol.lifecycle.unload.UnloadedFacts

def toSvcPhase : CorePhase → SvcPhase
  | .Starting => .Starting
  | .Running => .Running
  | .Pausing => .Pausing
  | .Paused => .Paused
  | .Revoking => .Revoking
  | .Destroyed => .Destroyed

def toSvcRestoreSource (rs : CoreRestoreSource) : SvcRestoreSource :=
  ⟨rs.snapshot, ⟨rs.manifest.digest⟩⟩

def toSvcFailureKind : CoreFailureKind → SvcFailureKind
  | .Cancelled => .Cancelled
  | .DeadlineExceeded => .DeadlineExceeded
  | .ResourceFailure => .ResourceFailure
  | .PolicyFailure => .PolicyFailure
  | .StorageFailure => .StorageFailure
  | .InternalFailure => .InternalFailure

def toSvcOperationKind : CoreOperationKind → SvcOperationKind
  | .Create => .Create
  | .Pause => .Pause
  | .Resume => .Resume
  | .Kill => .Kill

def toSvcOperationStatus : Extracted.SandboxControllerCore.model.OperationStatus → SvcOperationStatus
  | .Pending => .Pending
  | .OutcomeUnknown => .OutcomeUnknown
  | .Compensating fk => .Compensating (toSvcFailureKind fk)
  | .Succeeded => .Succeeded
  | .Failed fk => .Failed (toSvcFailureKind fk)

def toSvcOperation (op : CoreOperation) : SvcOperation :=
  ⟨op.id, op.epoch, toSvcOperationKind op.kind, toSvcOperationStatus op.status⟩

def toSvcRecord (r : CoreSandboxRecord) : SvcSandboxRecord where
  owner := r.owner
  phase := toSvcPhase r.phase
  terminal := r.terminal
  epoch := r.epoch
  generation := r.generation
  current_vm := r.current_vm
  workspace := r.workspace
  workspace_access := .ManagedReadWrite
  file_policy := ⟨r.file_policy.digest⟩
  durable_snapshot := r.durable_snapshot.map toSvcRestoreSource
  restore_from := r.restore_from.map toSvcRestoreSource
  net_slot := r.net_slot
  policy := .DenyAll
  desired := .Closed
  effective := .Closed
  current_operation := r.current_operation.map toSvcOperation

private theorem toSvcPhase_eq_Destroyed_iff (p : CorePhase) :
    toSvcPhase p = .Destroyed ↔ p = .Destroyed := by
  cases p <;> simp [toSvcPhase]

/-! ## Local Helper Lemmas Over Extracted `sandbox_controller_core` Dispatchers -/

section ExtractedPreservationHelpers

open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

private theorem store_put_sandbox_unique
    (s out : store.Store CoreSandboxId CoreSandboxRecord)
    (k : CoreSandboxId) (v1 v2 : CoreSandboxRecord)
    (h1 : store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId s k v1 = ok out)
    (h2 : store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId s k v2 = ok out) :
    v1 = v2 :=
  store_put_value_unique SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
    s out k v1 v2 h1 h2

private theorem store_get_some_unique {K V : Type} (inst : core.cmp.PartialEq K K)
    (s : store.Store K V) (k : K) (v1 v2 : V)
    (h1 : store.Store.get inst s k = ok (some v1))
    (h2 : store.Store.get inst s k = ok (some v2)) :
    v1 = v2 :=
  Option.some.inj (Result.ok_injective (h1.symm.trans h2))

private theorem store_contains_key_false_iff_get_none {K V : Type}
    (inst : core.cmp.PartialEq K K) (hEq : LawfulPartialEq inst)
    (s : store.Store K V) (k : K)
    (h : store.Store.contains_key inst s k = ok false) :
    store.Store.get inst s k = ok none := by
  unfold store.Store.contains_key at h
  rcases bind_eq_ok h with ⟨o, hGet, hIs⟩
  cases o with
  | none => exact hGet
  | some _ => simp [core.option.Option.is_some] at hIs

private theorem mem_executingVmsFor_of_get_some
    (world : CoreWorld) (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hGet : store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vmId = ok (some vm))
    (hSb : vm.sandbox = sb) (hExec : vm.status = .Executing) :
    vmId.val ∈ executingVmsFor world sb := by
  have hMem := store_get_some_mem VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    world.vms vmId vm hGet
  unfold executingVmsFor
  exact List.mem_map.mpr ⟨(vmId, vm),
    List.mem_filter.mpr ⟨hMem, by simp [isExecutingVmFor, hSb, hExec]⟩, rfl⟩

private theorem executingVmsFor_eq_nil_of_get_non_exec
    (world : CoreWorld) (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hBound : executingVmsFor world sb = [vmId.val] ∨ executingVmsFor world sb = [])
    (hUniq : StoreKeysUnique world.vms)
    (hGet : store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vmId = ok (some vm))
    (hNotExec : vm.status ≠ .Executing) :
    executingVmsFor world sb = [] := by
  rcases hBound with hSing | hNil
  · exfalso
    have hIn : vmId.val ∈ executingVmsFor world sb := by simp [hSing]
    rcases List.mem_map.mp hIn with ⟨⟨k, v⟩, hF, hVal⟩
    rcases List.mem_filter.mp hF with ⟨hMem, hIsExec⟩
    have hKEq : k = vmId := UScalar.eq_of_val_eq hVal
    subst hKEq
    have hGet2 := store_get_some_of_unique_mem VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
      world.vms k v hUniq hMem
    have hVEq : v = vm := store_get_some_unique _ world.vms k v vm hGet2 hGet
    subst hVEq
    simp [isExecutingVmFor, hNotExec] at hIsExec
  · exact hNil

private theorem executingVmsFor_eq_singleton_of_mem_bound
    (world : CoreWorld) (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hBound : (executingVmsFor world sb).length ≤ 1)
    (hGet : store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vmId = ok (some vm))
    (hSb : vm.sandbox = sb) (hExec : vm.status = .Executing) :
    executingVmsFor world sb = [vmId.val] := by
  have hIn := mem_executingVmsFor_of_get_some world sb vmId vm hGet hSb hExec
  cases hList : executingVmsFor world sb with
  | nil => simp [hList] at hIn
  | cons x xs =>
    cases xs with
    | nil =>
      rw [hList] at hIn
      simp only [List.mem_singleton] at hIn
      simp [hIn]
    | cons y ys =>
      rw [hList] at hBound
      simp at hBound

private theorem executingVmsFor_put_non_executing_preserves_le1
    (world : CoreWorld) (nextVms : store.Store CoreVmId CoreVm)
    (sb : CoreSandboxId) (vmId : CoreVmId) (vm : CoreVm)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vmId vm = ok nextVms)
    (hUniq : StoreKeysUnique world.vms)
    (hBound : (executingVmsFor world sb).length ≤ 1)
    (hNotExec : vm.sandbox ≠ sb ∨ vm.status ≠ .Executing) :
    executingVmsFor { world with vms := nextVms } sb = executingVmsFor world sb ∨
    executingVmsFor { world with vms := nextVms } sb = [] := by
  rcases store_get_ok VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq world.vms vmId with ⟨o, ho⟩
  cases o with
  | none =>
    exact Or.inl (executingVmsFor_put_non_executing_new world nextVms sb vmId vm hPut ho hNotExec)
  | some old =>
    by_cases hOldExec : old.sandbox = sb ∧ old.status = .Executing
    · right
      have hSing := executingVmsFor_eq_singleton_of_mem_bound world sb vmId old hBound ho
        hOldExec.1 hOldExec.2
      exact executingVmsFor_put_non_executing_clears_singleton world nextVms sb vmId vm hPut hUniq
        (fun x hx => by rw [hSing] at hx; exact List.mem_singleton.mp hx) hNotExec
    · left
      have hOldNot : old.sandbox ≠ sb ∨ old.status ≠ .Executing := by
        by_cases h1 : old.sandbox = sb
        · exact Or.inr (fun h2 => hOldExec ⟨h1, h2⟩)
        · exact Or.inl h1
      exact executingVmsFor_put_non_executing_replace world nextVms sb vmId old vm hPut ho hOldNot hNotExec

private theorem executingVmsFor_congr (w1 w2 : CoreWorld) (sb : CoreSandboxId)
    (h : w1.vms = w2.vms) :
    executingVmsFor w1 sb = executingVmsFor w2 sb := by
  unfold executingVmsFor
  rw [h]

private def VmIndexesPreserved (w1 w2 : CoreWorld) (sb : CoreSandboxId) : Prop :=
  ∀ idx1 : CoreResourceIndex,
    store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w1.resource_indexes sb =
      ok (some idx1) →
    ∃ idx2 : CoreResourceIndex,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w2.resource_indexes sb =
        ok (some idx2) ∧
      ∀ v ∈ idx1.vms.val, v ∈ idx2.vms.val

private theorem all_indexed_of_ri_eq (w1 w2 : CoreWorld) (sb : CoreSandboxId)
    (hIdx : AllSandboxVmsIndexed w1 sb)
    (hVms : w2.vms = w1.vms) (hRi : w2.resource_indexes = w1.resource_indexes) :
    AllSandboxVmsIndexed w2 sb := by
  intro vmId vm hMem hSb
  rw [hVms] at hMem
  rw [hRi]
  exact hIdx vmId vm hMem hSb

private theorem all_indexed_of_vms_eq_and_subset (w1 w2 : CoreWorld) (sb : CoreSandboxId)
    (hIdx : AllSandboxVmsIndexed w1 sb)
    (hVms : w2.vms = w1.vms) (hSub : VmIndexesPreserved w1 w2 sb) :
    AllSandboxVmsIndexed w2 sb := by
  intro vmId vm hMem hSb
  rw [hVms] at hMem
  rcases hIdx vmId vm hMem hSb with ⟨idx1, hGet1, hIn1⟩
  rcases hSub idx1 hGet1 with ⟨idx2, hGet2, hSub2⟩
  exact ⟨idx2, hGet2, hSub2 vmId hIn1⟩

private theorem vm_indexes_preserved_refl (w : CoreWorld) (sb : CoreSandboxId) :
    VmIndexesPreserved w w sb :=
  fun idx h => ⟨idx, h, fun _ hv => hv⟩

private theorem vm_indexes_preserved_trans {w1 w2 w3 : CoreWorld} {sb : CoreSandboxId}
    (h12 : VmIndexesPreserved w1 w2 sb) (h23 : VmIndexesPreserved w2 w3 sb) :
    VmIndexesPreserved w1 w3 sb := by
  intro idx1 h1
  rcases h12 idx1 h1 with ⟨idx2, h2, hSub12⟩
  rcases h23 idx2 h2 with ⟨idx3, h3, hSub23⟩
  exact ⟨idx3, h3, fun v hv => hSub23 v (hSub12 v hv)⟩

private theorem vm_indexes_preserved_of_ri_eq (w1 w2 : CoreWorld) (sb : CoreSandboxId)
    (h : w2.resource_indexes = w1.resource_indexes) :
    VmIndexesPreserved w1 w2 sb := by
  intro idx h1
  exact ⟨idx, by rw [h]; exact h1, fun _ hv => hv⟩

private theorem register_slot_preserves_vm_indexes
    (w next : CoreWorld) (sb slotSb : CoreSandboxId) (slot : CoreNetSlotId)
    (h : worker.register_slot w slotSb slot = ok next) :
    VmIndexesPreserved w next sb ∧ next.vms = w.vms := by
  unfold worker.register_slot at h
  rcases bind_eq_ok h with ⟨idx, hRes, h⟩
  rcases bind_eq_ok h with ⟨vs', _, h⟩
  rcases bind_eq_ok h with ⟨ri', hPut, hRet⟩
  have hEq := Result.ok_injective hRet
  subst hEq
  refine ⟨?_, rfl⟩
  intro idx1 hGet1
  by_cases hSame : sb = slotSb
  · subst hSame
    have hRes1 := resource_index_of_get_some w sb idx1 hGet1
    have hIdxEq : idx1 = idx := Result.ok_injective (hRes1.symm.trans hRes)
    subst hIdxEq
    exact ⟨{ idx1 with slots := vs' },
      store_get_put_same SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
        w.resource_indexes ri' sb { idx1 with slots := vs' } hPut,
      fun _ hv => hv⟩
  · refine ⟨idx1, ?_, fun _ hv => hv⟩
    rw [store_get_put_other SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
      w.resource_indexes ri' slotSb sb { idx with slots := vs' } hSame hPut]
    exact hGet1

private theorem put_slot_preserves_vm_indexes
    (w next : CoreWorld) (sb : CoreSandboxId) (slotId : CoreNetSlotId) (slot : NetSlot)
    (h : worker.put_slot w slotId slot = ok next) :
    VmIndexesPreserved w next sb ∧ next.vms = w.vms := by
  unfold worker.put_slot at h
  rcases bind_eq_ok h with ⟨w1, hReg, h⟩
  rcases bind_eq_ok h with ⟨_, _, hRet⟩
  have hEq := Result.ok_injective hRet
  subst hEq
  rcases register_slot_preserves_vm_indexes w w1 sb slot.sandbox slotId hReg with ⟨hRi, hV⟩
  exact ⟨hRi, hV⟩

private theorem register_snapshot_preserves_vm_indexes
    (w next : CoreWorld) (sb snapSb : CoreSandboxId) (snap : CoreSnapshotId)
    (h : worker.register_snapshot w snapSb snap = ok next) :
    VmIndexesPreserved w next sb ∧ next.vms = w.vms := by
  unfold worker.register_snapshot at h
  rcases bind_eq_ok h with ⟨idx, hRes, h⟩
  rcases bind_eq_ok h with ⟨ss', _, h⟩
  rcases bind_eq_ok h with ⟨ri', hPut, hRet⟩
  have hEq := Result.ok_injective hRet
  subst hEq
  refine ⟨?_, rfl⟩
  intro idx1 hGet1
  by_cases hSame : sb = snapSb
  · subst hSame
    have hRes1 := resource_index_of_get_some w sb idx1 hGet1
    have hIdxEq : idx1 = idx := Result.ok_injective (hRes1.symm.trans hRes)
    subst hIdxEq
    exact ⟨{ idx1 with snapshots := ss' },
      store_get_put_same SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
        w.resource_indexes ri' sb { idx1 with snapshots := ss' } hPut,
      fun _ hv => hv⟩
  · refine ⟨idx1, ?_, fun _ hv => hv⟩
    rw [store_get_put_other SandboxId.Insts.CoreCmpPartialEqSandboxId sandboxId_lawful_eq
      w.resource_indexes ri' snapSb sb { idx with snapshots := ss' } hSame hPut]
    exact hGet1

private theorem put_snapshot_preserves_vm_indexes
    (w next : CoreWorld) (sb : CoreSandboxId) (snapId : CoreSnapshotId) (snap : Snapshot)
    (h : worker.put_snapshot w snapId snap = ok next) :
    VmIndexesPreserved w next sb ∧ next.vms = w.vms := by
  unfold worker.put_snapshot at h
  rcases bind_eq_ok h with ⟨w1, hReg, h⟩
  rcases bind_eq_ok h with ⟨_, _, hRet⟩
  have hEq := Result.ok_injective hRet
  subst hEq
  rcases register_snapshot_preserves_vm_indexes w w1 sb snap.sandbox snapId hReg with ⟨hRi, hV⟩
  exact ⟨hRi, hV⟩

private theorem ordinary_failure_preserves_orig_cont
    (h h' : CoreCaptureHandoff)
    (hFail : capture.CaptureHandoff.ordinary_failure h = ok h') :
    h'.original_continuation = h.original_continuation := by
  unfold capture.CaptureHandoff.ordinary_failure at hFail
  rcases bind_eq_ok hFail with ⟨b, _, hFail⟩
  cases b <;> simp at hFail <;> (subst hFail; rfl)

private theorem registration_dispatched_preserves_elig_and_orig
    (h h' : CoreCaptureHandoff)
    (hDisp : capture.CaptureHandoff.registration_dispatched h = ok h') :
    h'.eligibility = h.eligibility ∧
    h'.original_continuation = h.original_continuation := by
  unfold capture.CaptureHandoff.registration_dispatched at hDisp
  rcases bind_eq_ok hDisp with ⟨b, _, hDisp⟩
  cases b <;> simp at hDisp <;> (subst hDisp; exact ⟨rfl, rfl⟩)

private theorem may_reactivate_original_implies_revoked
    (h : CoreCaptureHandoff)
    (hMay : capture.CaptureHandoff.may_reactivate_original h = ok true) :
    h.eligibility = .Revoked := by
  unfold capture.CaptureHandoff.may_reactivate_original at hMay
  rcases bind_eq_ok hMay with ⟨b, _, hMay⟩
  cases b
  · simp at hMay
  · simp only [↓reduceIte] at hMay
    rcases bind_eq_ok hMay with ⟨b1, hEl, hMay⟩
    cases b1
    · simp at hMay
    · cases he : h.eligibility <;>
        simp [he, capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
          capture.RestoreEligibility.read_discriminant] at hEl ⊢

private theorem observe_bundle_preserves_orig_and_not_capturing
    (h h' : CoreCaptureHandoff)
    (hObs : capture.CaptureHandoff.observe_bundle h = ok (some h')) :
    h'.original_continuation = h.original_continuation ∧
    h'.eligibility ≠ .Capturing := by
  have hSpec := (capture_handoff_observe_after_revoked_cannot_stop_ok.1 h h').mp hObs
  rcases hSpec with ⟨_, _, _, hNeRec, hEq⟩
  subst hEq
  refine ⟨rfl, ?_⟩
  cases hEl : h.eligibility <;> simp at hNeRec ⊢

private theorem accepted_orig_cont_none (h : CoreCaptureHandoff)
    (hAcc : capture.CaptureHandoff.accepted = ok h) :
    h.original_continuation = none := by
  unfold capture.CaptureHandoff.accepted at hAcc
  have hEq := Result.ok_injective hAcc
  subst hEq
  rfl

private theorem update_operation_result_preserves_ri
    (w next : CoreWorld) (sb : CoreSandboxId) (op : CoreOperation) (res : OperationResult)
    (h : publication.update_operation_result w sb op res = ok next) :
    next.resource_indexes = w.resource_indexes ∧ next.sandboxes = w.sandboxes := by
  unfold publication.update_operation_result at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨o, _, h⟩
  cases o with
  | none =>
    rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
  | some stored =>
    rcases bind_eq_ok h with ⟨led, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩

private theorem revoke_capture_eligibility_loop_preserves_ri
    (sb : CoreSandboxId) :
    ∀ (fuel : Nat) (iter : core.slice.iter.Iter (OperationKey × OperationPlan))
      (next out : CoreWorld),
      iter.slice.val.length - iter.i ≤ fuel →
      transition.revoke_capture_eligibility_loop iter next sb = ok out →
      out.resource_indexes = next.resource_indexes ∧ out.sandboxes = next.sandboxes := by
  intro fuel
  induction fuel with
  | zero =>
    intro iter next out hFuel hLoop
    unfold transition.revoke_capture_eligibility_loop loop at hLoop
    dsimp only at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold transition.revoke_capture_eligibility_loop.body at hr
    rcases bind_eq_ok hr with ⟨⟨o, _⟩, hIt, hr⟩
    cases o with
    | none =>
      have hrEq : r = ControlFlow.done next := (Result.ok_injective hr).symm
      subst hrEq
      rw [← Result.ok_injective hNext]; exact ⟨rfl, rfl⟩
    | some _ =>
      unfold core.slice.iter.IteratorSliceIter.next at hIt
      have hNotLt : ¬ iter.i < iter.slice.len := by
        change ¬ iter.i < iter.slice.val.length; omega
      simp only [hNotLt, ↓reduceDIte] at hIt
      cases Result.ok_injective hIt
  | succ n ih =>
    intro iter next out hFuel hLoop
    unfold transition.revoke_capture_eligibility_loop loop at hLoop
    dsimp only at hLoop
    rcases bind_eq_ok hLoop with ⟨r, hr, hNext⟩
    unfold transition.revoke_capture_eligibility_loop.body at hr
    rcases bind_eq_ok hr with ⟨⟨o, iter1⟩, hIt, hr⟩
    cases o with
    | none =>
      have hrEq : r = ControlFlow.done next := (Result.ok_injective hr).symm
      subst hrEq
      rw [← Result.ok_injective hNext]; exact ⟨rfl, rfl⟩
    | some pair =>
      have hLt : iter.i < iter.slice.len := by
        unfold core.slice.iter.IteratorSliceIter.next at hIt
        by_contra hGe
        simp only [hGe, ↓reduceDIte] at hIt
        cases Result.ok_injective hIt
      have hIter1 : iter1.slice = iter.slice ∧ iter1.i = iter.i + 1 := by
        unfold core.slice.iter.IteratorSliceIter.next at hIt
        simp only [hLt, ↓reduceDIte] at hIt
        have hEq := (Result.ok_injective hIt).symm
        have hI := congrArg Prod.snd hEq
        dsimp only at hI
        rw [hI]; exact ⟨rfl, rfl⟩
      have hFuel' : iter1.slice.val.length - iter1.i ≤ n := by
        rw [hIter1.1, hIter1.2]; change iter.i < iter.slice.val.length at hLt; omega
      rcases bind_eq_ok hr with ⟨b1, _, hr⟩
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        have hrEq : r = ControlFlow.cont (iter1, next) := (Result.ok_injective hr).symm
        subst hrEq
        exact ih iter1 next out hFuel' hNext
      | true =>
        simp only [↓reduceIte] at hr
        cases hCap : pair.2.capture with
        | some _ =>
          simp only [hCap, core.option.Option.is_some] at hr
          rcases bind_eq_ok hr with ⟨_, _, hr⟩
          rcases bind_eq_ok hr with ⟨_, _, hr⟩
          rcases bind_eq_ok hr with ⟨sPl, _, hr⟩
          have hrEq : r = ControlFlow.cont (iter1, { next with operation_plans := sPl }) :=
            (Result.ok_injective hr).symm
          subst hrEq
          exact ih iter1 { next with operation_plans := sPl } out hFuel' hNext
        | none =>
          simp only [hCap, core.option.Option.is_some] at hr
          have hrEq : r = ControlFlow.cont (iter1, next) := (Result.ok_injective hr).symm
          subst hrEq
          exact ih iter1 next out hFuel' hNext

private theorem revoke_capture_eligibility_preserves_ri (world next out : World) (sb : SandboxId)
    (h : transition.revoke_capture_eligibility world next sb = ok out) :
    out.resource_indexes = next.resource_indexes ∧ out.sandboxes = next.sandboxes := by
  unfold transition.revoke_capture_eligibility at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact revoke_capture_eligibility_loop_preserves_ri sb (iter.slice.val.length - iter.i)
    iter next out (Nat.le_refl _) h

private theorem supersede_current_operation_preserves_ri (world out : World)
    (sb : SandboxId) (cur : Option CoreOperation)
    (h : transition.supersede_current_operation world sb cur = ok out) :
    out.resource_indexes = world.resource_indexes ∧ out.sandboxes = world.sandboxes := by
  unfold transition.supersede_current_operation at h
  cases cur with
  | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
  | some op =>
    cases hSt : op.status with
    | Pending | OutcomeUnknown =>
      simp only [hSt] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oLed, _, h⟩
      cases oLed with
      | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
      | some ledger =>
        rcases bind_eq_ok h with ⟨b, _, h⟩
        cases b with
        | true => simp only [↓reduceIte] at h; rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hRes : ledger.result with
          | some _ =>
            simp only [hRes, core.option.Option.is_some] at h
            rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
          | none =>
            simp only [hRes, core.option.Option.is_some] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
    | Compensating fk =>
      simp only [hSt] at h
      rcases bind_eq_ok h with ⟨b, _, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨oLed, _, h⟩
        cases oLed with
        | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
        | some ledger =>
          rcases bind_eq_ok h with ⟨b1, _, h⟩
          cases b1 with
          | true => simp only [↓reduceIte] at h; rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hRes : ledger.result with
            | some _ =>
              simp only [hRes, core.option.Option.is_some] at h
              rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
            | none =>
              simp only [hRes, core.option.Option.is_some] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
    | Succeeded | Failed _ =>
      simp only [hSt] at h; rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩

private theorem store_new_operation_preserves_ri
    (w next : CoreWorld) (sb : CoreSandboxId) (op : CoreOperation) (inp : OperationInput)
    (h : transition.store_new_operation w sb op inp = ok next) :
    next.resource_indexes = w.resource_indexes ∧ next.sandboxes = w.sandboxes := by
  unfold transition.store_new_operation at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩

private theorem handle_publish_running_preserves_ri_and_snap
    (w : CoreWorld) (sb : CoreSandboxId) (dec : CorePublicationDecision)
    (h : publication.handle_publish_running w sb = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sb = ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = oldRec.durable_snapshot ∧
      newRec.current_vm = oldRec.current_vm := by
  unfold publication.handle_publish_running at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGetSb, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      cases hCvm : record.current_vm with
      | none => simp [hCvm] at h
      | some vmId =>
        simp only [hCvm] at h
        rcases bind_eq_ok h with ⟨oVm, _, h⟩
        cases oVm with
        | none => simp at h
        | some vm =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases hGen : vm.generation != record.generation
          · simp [hGen] at h
          · simp only [hGen, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            cases hNs : record.net_slot with
            | none => simp [hNs] at h
            | some slotId =>
              simp only [hNs] at h
              rcases bind_eq_ok h with ⟨oSlot, _, h⟩
              cases oSlot with
              | none => simp at h
              | some slot =>
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                by_cases hSGen : slot.generation != record.generation
                · simp [hSGen] at h
                · simp only [hSGen, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                  cases hOp : record.current_operation with
                  | none => simp [hOp] at h
                  | some op =>
                    simp only [hOp] at h
                    rcases bind_eq_ok h with ⟨_, _, h⟩
                    rcases bind_eq_ok h with ⟨oLed, _, h⟩
                    cases oLed with
                    | none => simp at h
                    | some ledger =>
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨wNext, hPub, hRet⟩
                      have hDecEq := core.result.Result.Ok.inj (Result.ok_injective hRet)
                      rw [← hDecEq]
                      unfold publication.publish_running at hPub
                      rw [world_clone_eq, sandbox_record_clone_eq, net_slot_clone_eq] at hPub
                      simp only [hOp, bind_tc_ok] at hPub
                      rcases bind_eq_ok hPub with ⟨np, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨a, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sSl, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sr, hsr, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
                      rcases update_operation_result_preserves_ri _ wNext sb _ _ hPub with ⟨hRi, hSbs⟩
                      have hsrEq : sr.durable_snapshot = record.durable_snapshot ∧ sr.current_vm = record.current_vm := by
                        rw [sandbox_record_clone_eq] at hsr
                        rw [← Result.ok_injective hsr]; exact ⟨rfl, rfl⟩
                      refine ⟨hRi, fun oldRec newRec hO hN => ?_⟩
                      have hOEq := store_get_some_unique _ w.sandboxes sb oldRec record hO hGetSb
                      subst hOEq
                      rw [hSbs] at hN
                      have hNEq := store_get_some_unique _ sSb sb newRec sr hN
                        (store_get_put_same _ sandboxId_lawful_eq w.sandboxes sSb sb sr hPutSb)
                      rw [hNEq]; exact hsrEq

private theorem handle_publish_paused_preserves_ri
    (w : CoreWorld) (sb : CoreSandboxId) (src : CoreRestoreSource) (dec : CorePublicationDecision)
    (h : publication.handle_publish_paused w sb src = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes := by
  unfold publication.handle_publish_paused at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oSnap, _, h⟩
      cases oSnap with
      | none => simp at h
      | some snap =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases hSG : snap.source_generation != record.generation
        · simp [hSG] at h
        · simp only [hSG, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          cases hCvm : record.current_vm with
          | none => simp [hCvm] at h
          | some _ =>
            simp only [hCvm] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            cases hOp : record.current_operation with
            | none => simp [hOp] at h
            | some op =>
              simp only [hOp] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨oLed, _, h⟩
              cases oLed with
              | none => simp at h
              | some _ =>
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨oPlan, _, h⟩
                cases oPlan with
                | none => simp at h
                | some _ =>
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases if_not_err_eq_ok h with ⟨_, h⟩
                  rcases bind_eq_ok h with ⟨wNext, hPub, hRet⟩
                  have hDecEq := core.result.Result.Ok.inj (Result.ok_injective hRet)
                  rw [← hDecEq]
                  unfold publication.publish_paused at hPub
                  rw [world_clone_eq, sandbox_record_clone_eq] at hPub
                  simp only [hOp, bind_tc_ok] at hPub
                  rcases bind_eq_ok hPub with ⟨_, _, hPub⟩
                  rcases bind_eq_ok hPub with ⟨_, _, hPub⟩
                  rcases bind_eq_ok hPub with ⟨_, _, hPub⟩
                  exact (update_operation_result_preserves_ri _ wNext sb _ _ hPub).1

private theorem enqueue_preserves_ri (world next : CoreWorld) (cmd : Command)
    (h : transition.enqueue world cmd = ok next) :
    next.resource_indexes = world.resource_indexes :=
  (enqueue_preserves world next cmd h).2.2.2.2.2.2.1

private theorem publish_destroyed_preserves_ri_and_snap
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (h : publication.publish_destroyed w sb rec = ok next) :
    next.resource_indexes = w.resource_indexes ∧
    ∀ newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = rec.durable_snapshot := by
  unfold publication.publish_destroyed at h
  simp only [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨s, hPut, h⟩
  have hPost : next.resource_indexes = w.resource_indexes ∧ next.sandboxes = s := by
    cases o with
    | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
    | some op => exact update_operation_result_preserves_ri _ next sb op _ h
  refine ⟨hPost.1, fun newRec hNew => ?_⟩
  rw [hPost.2] at hNew
  have hNewEq := store_get_some_unique _ s sb newRec _ hNew
    (store_get_put_same _ sandboxId_lawful_eq w.sandboxes s sb _ hPut)
  rw [hNewEq]

private theorem publish_failure_preserves_ri_and_snap
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord) (fk : CoreFailureKind)
    (h : publication.publish_failure w sb rec fk = ok next) :
    next.resource_indexes = w.resource_indexes ∧
    ∀ newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = rec.durable_snapshot := by
  unfold publication.publish_failure at h
  simp only [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨s, hPut, h⟩
  have hPost : next.resource_indexes = w.resource_indexes ∧ next.sandboxes = s := by
    cases o with
    | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
    | some op => exact update_operation_result_preserves_ri _ next sb op _ h
  refine ⟨hPost.1, fun newRec hNew => ?_⟩
  rw [hPost.2] at hNew
  have hNewEq := store_get_some_unique _ s sb newRec _ hNew
    (store_get_put_same _ sandboxId_lawful_eq w.sandboxes s sb _ hPut)
  rw [hNewEq]

private theorem handle_publish_destroyed_preserves_ri_and_snap
    (w : CoreWorld) (sb : CoreSandboxId) (dec : CorePublicationDecision)
    (h : publication.handle_publish_destroyed w sb = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sb = ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = oldRec.durable_snapshot := by
  unfold publication.handle_publish_destroyed at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGet, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨bTermClosed, _, h⟩
      have hPub : publication.publish_destroyed w sb record = ok dec.next := by
        cases bTermClosed with
        | true =>
          simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨rG, _, h⟩
          cases rG with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨wN, hP, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]; exact hP
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨rG, _, h⟩
          cases rG with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨wN, hP, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]; exact hP
      rcases publish_destroyed_preserves_ri_and_snap w dec.next sb record hPub with ⟨hRi, hSn⟩
      exact ⟨hRi, fun oldRec newRec hO hN => by
        rw [store_get_some_unique _ w.sandboxes sb oldRec record hO hGet]
        exact hSn newRec hN⟩

private theorem handle_publish_failure_preserves_ri_and_snap
    (w : CoreWorld) (sb : CoreSandboxId) (fk : CoreFailureKind) (dec : CorePublicationDecision)
    (h : publication.handle_publish_failure w sb fk = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sb = ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = oldRec.durable_snapshot := by
  unfold publication.handle_publish_failure at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGet, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      cases hOp : record.current_operation with
      | none => simp [hOp] at h
      | some op =>
        simp only [hOp] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨oPlan, _, h⟩
        cases oPlan with
        | none => simp at h
        | some _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨oLed, _, h⟩
          cases oLed with
          | none => simp at h
          | some _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨wN, hPub, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
            rcases publish_failure_preserves_ri_and_snap w wN sb record fk hPub with ⟨hRi, hSn⟩
            exact ⟨hRi, fun oldRec newRec hO hN => by
              rw [store_get_some_unique _ w.sandboxes sb oldRec record hO hGet]
              exact hSn newRec hN⟩

private theorem transition_begin_pause_preserves_ri_and_op_epoch
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (opId : CoreOperationId) (vm : CoreVmId) (epoch : Std.U64)
    (h : transition.begin_pause w sb rec opId vm epoch = ok next) :
    next.resource_indexes = w.resource_indexes ∧
    ∀ nextRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb = ok (some nextRec) →
      ∀ op, nextRec.current_operation = some op → op.epoch = nextRec.epoch := by
  unfold transition.begin_pause at h
  rw [world_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨upd, hUpd, h⟩
  rw [sandbox_record_clone_eq] at hUpd
  have hUpdEq : upd = rec := (Result.ok_injective hUpd).symm
  subst hUpdEq
  rcases bind_eq_ok h with ⟨s, hPut, h⟩
  rcases bind_eq_ok h with ⟨n1, hStore, h⟩
  rcases bind_eq_ok h with ⟨n2, hEnq1, hEnq2⟩
  rcases store_new_operation_preserves_ri _ n1 sb _ _ hStore with ⟨hStoreRi, hStoreSbs⟩
  dsimp only at hStoreRi hStoreSbs
  have hE1Ri := enqueue_preserves_ri n1 n2 _ hEnq1
  have hE2Ri := enqueue_preserves_ri n2 next _ hEnq2
  have hE1 := enqueue_preserves n1 n2 _ hEnq1
  have hE2 := enqueue_preserves n2 next _ hEnq2
  refine ⟨hE2Ri.trans (hE1Ri.trans hStoreRi), fun nextRec hGet op hOp => ?_⟩
  rw [hE2.1, hE1.1, hStoreSbs] at hGet
  have hRecEq := store_get_some_unique _ s sb nextRec _ hGet
    (store_get_put_same _ sandboxId_lawful_eq w.sandboxes s sb _ hPut)
  subst hRecEq
  have hOpEq := Option.some.inj hOp.symm
  subst hOpEq
  rfl

private theorem handle_request_pause_preserves_ri_and_op_epoch
    (w : CoreWorld) (req : CorePauseRequest) (dec : CoreRequestDecision)
    (h : request.handle w (.Pause req) = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ nextRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes req.sandbox = ok (some nextRec) →
      ∀ op, nextRec.current_operation = some op → op.epoch = nextRec.epoch := by
  unfold request.handle request.handle_pause at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      cases hVm : record.current_vm with
      | none => simp [hVm] at h
      | some vm =>
        simp only [hVm] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases hMax : record.epoch = core.num.U64.MAX
        · simp [hMax] at h
        · simp only [hMax, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨ep, _, h⟩
          rcases bind_eq_ok h with ⟨wNext, hBeg, hRet⟩
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          exact transition_begin_pause_preserves_ri_and_op_epoch w wNext req.sandbox record
            req.operation vm ep hBeg

private theorem handle_request_resume_preserves_ri
    (w : CoreWorld) (req : CoreResumeRequest) (dec : CoreRequestDecision)
    (h : request.handle w (.Resume req) = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes := by
  unfold request.handle request.handle_resume at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      cases hSnap : record.durable_snapshot with
      | none => simp [hSnap] at h
      | some src =>
        simp only [hSnap] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        by_cases hM1 : record.epoch = core.num.U64.MAX
        · simp [hM1] at h
        · simp only [hM1, ↓reduceIte] at h
          by_cases hM2 : record.generation = core.num.U64.MAX
          · simp [hM2] at h
          · simp only [hM2, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨wNext, hBeg, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
            unfold transition.begin_resume at hBeg
            simp only [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at hBeg
            rcases bind_eq_ok hBeg with ⟨_, _, hBeg⟩
            rcases bind_eq_ok hBeg with ⟨n1, hStore, hEnq⟩
            exact (enqueue_preserves_ri n1 wNext _ hEnq).trans
              (store_new_operation_preserves_ri _ n1 _ _ _ hStore).1

private theorem handle_request_kill_preserves_ri_and_vm
    (w : CoreWorld) (req : CoreKillRequest) (dec : CoreRequestDecision)
    (h : request.handle w (.Kill req) = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec nextRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes req.sandbox = ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes req.sandbox = ok (some nextRec) →
      nextRec.current_vm = oldRec.current_vm := by
  unfold request.handle request.handle_kill at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGet, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hM1 : record.epoch = core.num.U64.MAX
      · simp [hM1] at h
      · simp only [hM1, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨ep, _, h⟩
        rcases bind_eq_ok h with ⟨wNext, hBeg, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        unfold transition.begin_kill at hBeg
        rw [world_clone_eq, bind_tc_ok] at hBeg
        rcases bind_eq_ok hBeg with ⟨n1, hRev, hBeg⟩
        rcases bind_eq_ok hBeg with ⟨n2, hSup, hBeg⟩
        rw [sandbox_record_clone_eq, bind_tc_ok] at hBeg
        rcases bind_eq_ok hBeg with ⟨_, _, hBeg⟩
        rcases bind_eq_ok hBeg with ⟨s, hPut, hBeg⟩
        rcases bind_eq_ok hBeg with ⟨n3, hStore, hEnq⟩
        have hRevP := revoke_capture_eligibility_preserves_ri w w n1 req.sandbox hRev
        have hSupP := supersede_current_operation_preserves_ri n1 n2 req.sandbox record.current_operation hSup
        have hStP := store_new_operation_preserves_ri _ n3 req.sandbox _ _ hStore
        have hERi := enqueue_preserves_ri n3 wNext _ hEnq
        have hE := enqueue_preserves n3 wNext _ hEnq
        refine ⟨hERi.trans (hStP.1.trans (hSupP.1.trans hRevP.1)), fun oldRec nextRec hO hN => ?_⟩
        have hOEq := store_get_some_unique _ w.sandboxes _ oldRec record hO hGet
        subst hOEq
        rw [hE.1, hStP.2] at hN
        have hNEq := store_get_some_unique _ s _ nextRec _ hN
          (store_get_put_same _ sandboxId_lawful_eq n2.sandboxes s _ _ hPut)
        subst hNEq; rfl

private theorem begin_compensation_preserves_ri_and_op_and_vm
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (op : CoreOperation) (fk : CoreFailureKind)
    (h : transition.begin_compensation w sb rec op fk = ok next) :
    next.resource_indexes = w.resource_indexes ∧
    ∀ nextRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb = ok (some nextRec) →
      nextRec.current_vm = rec.current_vm ∧
      nextRec.epoch = rec.epoch ∧
      nextRec.current_operation = some { op with status := .Compensating fk } := by
  unfold transition.begin_compensation at h
  rw [world_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨bP, _, h⟩
  cases bP with
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨upd, hUpd, h⟩
    rw [sandbox_record_clone_eq] at hUpd
    have hUpdEq : upd = rec := (Result.ok_injective hUpd).symm
    rw [hUpdEq] at h
    rcases bind_eq_ok h with ⟨s, hPut, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩
    rcases bind_eq_ok h with ⟨s1, _, h⟩
    rcases bind_eq_ok h with ⟨o1, _, h⟩
    have hPost : next.resource_indexes = w.resource_indexes ∧ next.sandboxes = s := by
      cases o1 with
      | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
      | some _ =>
        simp only [operation_plan_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
    refine ⟨hPost.1, fun nextRec hGet => ?_⟩
    rw [hPost.2] at hGet
    have hEq := store_get_some_unique _ s sb nextRec _ hGet
      (store_get_put_same _ sandboxId_lawful_eq w.sandboxes s sb _ hPut)
    rw [hEq]
    exact ⟨rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨n1, hRev, h⟩
    rcases bind_eq_ok h with ⟨upd, hUpd, h⟩
    rw [sandbox_record_clone_eq] at hUpd
    have hUpdEq : upd = rec := (Result.ok_injective hUpd).symm
    rw [hUpdEq] at h
    rcases bind_eq_ok h with ⟨s, hPut, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩
    rcases bind_eq_ok h with ⟨s1, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨s2, _, hEnq⟩
    have hRevP := revoke_capture_eligibility_preserves_ri w w n1 sb hRev
    have hERi := enqueue_preserves_ri _ next _ hEnq
    have hE := enqueue_preserves _ next _ hEnq
    refine ⟨hERi.trans hRevP.1, fun nextRec hGet => ?_⟩
    rw [hE.1] at hGet
    have hEq := store_get_some_unique _ s sb nextRec _ hGet
      (store_get_put_same _ sandboxId_lawful_eq n1.sandboxes s sb _ hPut)
    rw [hEq]
    exact ⟨rfl, rfl, rfl⟩

private theorem handle_request_compensate_preserves_ri_and_op_and_vm
    (w : CoreWorld) (req : CoreCompensationRequest) (dec : CoreRequestDecision)
    (h : request.handle w (.Compensate req) = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec nextRec op,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes req.sandbox = ok (some oldRec) →
      oldRec.current_operation = some op →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes req.sandbox = ok (some nextRec) →
      nextRec.current_vm = oldRec.current_vm ∧
      nextRec.epoch = oldRec.epoch ∧
      nextRec.current_operation = some { op with status := .Compensating req.failure } := by
  unfold request.handle request.handle_compensation at h
  cases hUp : w.controller_up with
  | false => simp [hUp] at h
  | true =>
    simp only [hUp, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨o, hGet, h⟩
    cases o with
    | none => simp at h
    | some record =>
      rcases bind_eq_ok h with ⟨⟨p, b⟩, hp, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      have hpEq : p = record.phase := by
        cases hPh : record.phase <;> simp [hPh] at hp <;> exact hp.1.symm
      cases hOp0 : record.current_operation with
      | none => simp [hOp0] at h
      | some operation =>
        simp only [hOp0] at h
        have hCall : ∃ wNext,
            transition.begin_compensation w req.sandbox record operation req.failure = ok wNext ∧
            dec.next = wNext := by
          rcases bind_eq_ok h with ⟨⟨ok1, ok2, b1⟩, hK, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨⟨os, os1, b2⟩, hS, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          have hK1Eq : ok1 = operation.kind := by
            cases hok : operation.kind <;> simp [hok] at hK <;> exact hK.1.symm
          have hK2Eq : ok2 = operation.kind := by
            cases hok : operation.kind <;> simp [hok] at hK <;> exact hK.2.1.symm
          have hS1Eq : os = operation.status := by
            cases hos : operation.status <;> simp [hos] at hS <;> exact hS.1.symm
          have hS2Eq : os1 = operation.status := by
            cases hos : operation.status <;> simp [hos] at hS <;> exact hS.2.1.symm
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨oLed, _, h⟩
          cases oLed with
          | none => simp at h
          | some _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨bK, _, h⟩
            cases bK with
            | true =>
              simp only [↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨wN, hB, hR⟩
              refine ⟨wN, ?_, (core.result.Result.Ok.inj (Result.ok_injective hR)).symm ▸ rfl⟩
              have hRecEq : ({ record with phase := p, current_operation := some { operation with kind := ok1, status := os } } : CoreSandboxRecord) = record := by
                have hOp1 : ({ operation with kind := ok1, status := os } : CoreOperation) = operation := by
                  cases operation; dsimp only at hK1Eq hS1Eq ⊢; rw [hK1Eq, hS1Eq]
                rw [hOp1]
                cases record; dsimp only at hpEq hOp0 ⊢; rw [hpEq, hOp0]
              have hOpEq : ({ operation with kind := ok2, status := os1 } : CoreOperation) = operation := by
                cases operation; dsimp only at hK2Eq hS2Eq ⊢; rw [hK2Eq, hS2Eq]
              rw [hRecEq, hOpEq] at hB
              exact hB
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨wN, hB, hR⟩
              refine ⟨wN, ?_, (core.result.Result.Ok.inj (Result.ok_injective hR)).symm ▸ rfl⟩
              have hRecEq : ({ record with phase := p, current_operation := some { operation with kind := ok1, status := os } } : CoreSandboxRecord) = record := by
                have hOp1 : ({ operation with kind := ok1, status := os } : CoreOperation) = operation := by
                  cases operation; dsimp only at hK1Eq hS1Eq ⊢; rw [hK1Eq, hS1Eq]
                rw [hOp1]
                cases record; dsimp only at hpEq hOp0 ⊢; rw [hpEq, hOp0]
              have hOpEq : ({ operation with kind := ok2, status := os1 } : CoreOperation) = operation := by
                cases operation; dsimp only at hK2Eq hS2Eq ⊢; rw [hK2Eq, hS2Eq]
              rw [hRecEq, hOpEq] at hB
              exact hB
        rcases hCall with ⟨wN, hBeg, hNextEq⟩
        rw [hNextEq]
        rcases begin_compensation_preserves_ri_and_op_and_vm w wN req.sandbox record operation req.failure hBeg with
          ⟨hRi, hInfo⟩
        refine ⟨hRi, fun oldRec nextRec op hO hOp hN => ?_⟩
        have hOEq := store_get_some_unique _ w.sandboxes _ oldRec record hO hGet
        subst hOEq
        have hOpEq := Option.some.inj (hOp.symm.trans hOp0)
        subst hOpEq
        exact hInfo nextRec hN

private theorem handle_scheduler_preserves_ri
    (w : CoreWorld) (input : CoreSchedulerInput) (dec : CoreRequestDecision)
    (h : scheduler.handle_scheduler w input = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes := by
  cases input with
  | ReserveStartup key =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_reserve_startup at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      rcases if_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oNext, hRes, h⟩; cases oNext with | none => simp at h | some wN =>
      rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
      unfold transition.reserve_startup_resources at hRes
      by_cases hm1 : w.next_vm_id = core.num.U64.MAX; · simp [hm1] at hRes
      simp only [hm1, ↓reduceIte] at hRes
      by_cases hm2 : w.next_slot_id = core.num.U64.MAX; · simp [hm2] at hRes
      simp only [hm2, ↓reduceIte, world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at hRes
      rcases bind_eq_ok hRes with ⟨_, _, hRes⟩; rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
      rcases bind_eq_ok hRes with ⟨_, _, hRes⟩; rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
      rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
      rw [← Option.some.inj (Result.ok_injective hRes)]
  | ReservePauseSnapshot key =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_reserve_pause_snapshot at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      try rcases if_err_eq_ok h with ⟨_, h⟩
      try rcases if_err_eq_ok h with ⟨_, h⟩
      try rcases if_err_eq_ok h with ⟨_, h⟩
      try rcases if_err_eq_ok h with ⟨_, h⟩
      try rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      cases hVm : rec.current_vm with | none => simp [hVm] at h | some _ =>
      simp only [hVm] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oNext, hRes, h⟩; cases oNext with | none => simp at h | some wN =>
      rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
      unfold transition.reserve_pause_snapshot at hRes
      by_cases hm : w.next_snapshot_id = core.num.U64.MAX; · simp [hm] at hRes
      simp only [hm, ↓reduceIte] at hRes
      by_cases hm2 : w.next_manifest_digest = core.num.U64.MAX; · simp [hm2] at hRes
      simp only [hm2, ↓reduceIte, world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at hRes
      rcases bind_eq_ok hRes with ⟨_, _, hRes⟩; rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
      rcases bind_eq_ok hRes with ⟨_, _, hRes⟩
      rw [← Option.some.inj (Result.ok_injective hRes)]
  | DispatchPrepare sb vm slot =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_dispatch_prepare at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact enqueue_preserves_ri w wN _ hEnq
  | SealSnapshot sb snap man =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_schedule_seal_snapshot at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      cases hVm : rec.current_vm with | none => simp [hVm] at h | some _ =>
      simp only [hVm] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oVm, _, h⟩; cases oVm with | none => simp at h | some vmRec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hvg : vmRec.generation != rec.generation; · simp [hvg] at h
      simp only [hvg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact enqueue_preserves_ri w wN _ hEnq
  | CommitSnapshot sb snap =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_schedule_commit_snapshot at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSn, _, h⟩; cases oSn with | none => simp at h | some snapRec =>
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      cases hVm : rec.current_vm with | none => simp [hVm] at h | some _ =>
      simp only [hVm] at h
      by_cases hc1 : snapRec.source_generation != rec.generation; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact enqueue_preserves_ri w wN _ hEnq
  | StopVm sb gen vm =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_schedule_stop_vm at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oVm, _, h⟩; cases oVm with | none => simp at h | some vmRec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases cvm : vmRec.generation != gen; · simp [cvm] at h
      simp only [cvm, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact enqueue_preserves_ri w wN _ hEnq
  | AbortPrepare sb gen vm slot =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_schedule_abort_prepare at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with
      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some rec =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases if_not_err_eq_ok h with ⟨_, h⟩
        cases hOp : rec.current_operation with
        | none => simp [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | some op =>
          simp only [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨⟨_, b1⟩, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with
          | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | some plan =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
            simp only [hc1, ↓reduceIte] at h
            by_cases hc2 : plan.generation != gen; · simp [hc2] at h
            simp only [hc2, ↓reduceIte] at h
            by_cases hc3 : rec.generation != gen; · simp [hc3] at h
            simp only [hc3, ↓reduceIte] at h
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨b10, _, h⟩
            cases b10 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
              rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
              exact enqueue_preserves_ri w wN _ hEnq
            | true =>
              simp only [↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              simp only [world_clone_eq, bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
              rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
              exact enqueue_preserves_ri w wN _ hEnq
  | CleanupVm sb gen vm =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_schedule_cleanup_vm at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oVm, _, h⟩; cases oVm with | none => simp at h | some vmRec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases cvg : vmRec.generation != gen; · simp [cvg] at h
      simp only [cvg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact enqueue_preserves_ri w wN _ hEnq
  | CleanupSlot sb gen slot =>
    simp only [scheduler.handle_scheduler] at h
    unfold scheduler.handle_schedule_cleanup_slot at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oSb, _, h⟩; cases oSb with | none => simp at h | some rec =>
      cases hOp : rec.current_operation with | none => simp [hOp] at h | some _ =>
      simp only [hOp] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨oPl, _, h⟩; cases oPl with | none => simp at h | some plan =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases hc1 : plan.epoch != rec.epoch; · simp [hc1] at h
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : plan.generation != rec.generation; · simp [hc2] at h
      simp only [hc2, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oSl, _, h⟩; cases oSl with | none => simp at h | some slRec =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hcsg : (slRec.generation != gen) with
      | true => simp [hcsg] at h
      | false =>
      simp only [hcsg, Bool.false_eq_true, ↓reduceIte] at h
      cases hre : slRec.reclaimed with
      | true =>
        simp only [hre, ↓reduceIte] at h
        split at h <;> cases Result.ok_injective h
      | false =>
      simp only [hre, Bool.false_eq_true, ↓reduceIte] at h
      cases hac : slRec.active with
      | true => simp only [hac, ↓reduceIte] at h; cases Result.ok_injective h
      | false =>
      simp only [hac, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hEnq, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact enqueue_preserves_ri w wN _ hEnq

private theorem dispatch_effect_preserves_ri
    (w next : CoreWorld) (id : CoreEffectId)
    (h : effect.dispatch_effect w id = ok next) :
    next.resource_indexes = w.resource_indexes := by
  unfold effect.dispatch_effect at h
  simp only [world_clone_eq, effect_id_clone_eq, EffectId.command, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  revert h
  cases id.logical.command <;> intro h
  case CommitSnapshot sb ep gen snap man =>
    rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | none => rw [← Result.ok_injective h]
    | some rec =>
      by_cases h1 : rec.epoch = ep
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : rec.generation = gen
        · simp only [h2, ↓reduceIte] at h
          cases hOp : rec.current_operation with
          | none => simp [hOp] at h; first | rw [← Result.ok_injective h] | rw [← h]
          | some _ =>
            simp only [hOp] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨o1, _, h⟩
            cases o1 with
            | none => first | rw [← Result.ok_injective h] | rw [← h]
            | some _ =>
              rcases bind_eq_ok h with ⟨b, _, h⟩
              cases b with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; first | rw [← Result.ok_injective h] | rw [← h]
              | true =>
                simp only [↓reduceIte] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩
                split at h
                · simp only [operation_plan_clone_eq, bind_tc_ok] at h
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rcases bind_eq_ok h with ⟨_, _, h⟩
                  rw [← Result.ok_injective h]
                · rw [← Result.ok_injective h]

        · simp [h2] at h; first | rw [← Result.ok_injective h] | rw [← h]
      · simp [h1] at h; first | rw [← Result.ok_injective h] | rw [← h]
  all_goals first | rw [← Result.ok_injective h] | rw [← h]

private theorem acknowledge_effect_preserves_ri
    (w next : CoreWorld) (id : CoreEffectId) (out : EffectOutcome)
    (h : effect.acknowledge_effect w id out = ok next) :
    next.resource_indexes = w.resource_indexes := by
  unfold effect.acknowledge_effect at h
  simp only [world_clone_eq, effect_id_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, n1⟩, hn1, h⟩
  have hn1Ri : n1.resource_indexes = w.resource_indexes := by
    cases o with
    | none => rcases Prod.mk.inj (Result.ok_injective hn1) with ⟨_, hnEq⟩; rw [← hnEq]
    | some stored =>
      by_cases hAtt : stored.current_attempt = id.attempt
      · simp only [hAtt, ↓reduceIte] at hn1
        cases out with
        | Succeeded _ =>
          rcases bind_eq_ok hn1 with ⟨w0, hw0, hn1⟩
          rcases bind_eq_ok hw0 with ⟨_, _, hw0⟩
          rcases bind_eq_ok hw0 with ⟨_, _, hw0⟩
          rw [← Result.ok_injective hw0] at hn1
          rcases Prod.mk.inj (Result.ok_injective hn1) with ⟨_, hnEq⟩; rw [← hnEq]
        | Failed _ =>
          simp only [bind_tc_ok] at hn1
          rcases Prod.mk.inj (Result.ok_injective hn1) with ⟨_, hnEq⟩; rw [← hnEq]
      · simp only [hAtt, ↓reduceIte] at hn1
        rcases Prod.mk.inj (Result.ok_injective hn1) with ⟨_, hnEq⟩; rw [← hnEq]
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rw [← Result.ok_injective h]
  exact hn1Ri

private theorem receipt_finish_preserves_ri (w : CoreWorld) (id : CoreEffectId)
    (out : EffectOutcome) (aw : Bool) (dec : CoreEffectDecision)
    (h : effect.receipt_finish w id out aw = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes := by
  unfold effect.receipt_finish at h
  cases aw with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at h
    rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_not_err_eq_ok h with ⟨_, h⟩
    rw [effect_id_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨wN, hAck, hRet⟩
    rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
    exact acknowledge_effect_preserves_ri w wN id out hAck

private theorem handle_effect_preserves_ri
    (w : CoreWorld) (input : CoreEffectInput) (dec : CoreEffectDecision)
    (h : effect.handle_effect w input = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes := by
  cases input with
  | Dispatch id =>
    simp only [effect.handle_effect] at h
    unfold effect.handle_effect_dispatch at h
    have hElig : effect.dispatch_eligible w id = ok (core.result.Result.Ok dec) := by
      rcases bind_eq_ok h with ⟨oStop, hStop, h⟩
      cases oStop with
      | some r =>
        rw [Result.ok_injective h] at hStop
        unfold effect.dispatch_stop at hStop
        cases hCmd : id.logical.command <;> simp [EffectId.command, hCmd, effect_id_clone_eq, bind_tc_ok] at hStop
        rcases bind_eq_ok hStop with ⟨r', hEl, hStopRet⟩
        rw [Option.some.inj (Result.ok_injective hStopRet)] at hEl; exact hEl
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩; exact h
    unfold effect.dispatch_eligible at hElig
    cases hUp : w.controller_up with
    | false => simp [hUp] at hElig
    | true =>
      simp only [hUp, ↓reduceIte] at hElig
      rcases bind_eq_ok hElig with ⟨oEff, _, hElig⟩
      cases oEff with
      | none => simp at hElig
      | some st =>
        cases st with
        | Committed | OutcomeUnknown =>
          simp only at hElig
          rcases bind_eq_ok hElig with ⟨_, _, hElig⟩
          rcases bind_eq_ok hElig with ⟨_, _, hElig⟩; rcases if_err_eq_ok hElig with ⟨_, hElig⟩
          rcases bind_eq_ok hElig with ⟨_, _, hElig⟩; rcases if_not_err_eq_ok hElig with ⟨_, hElig⟩
          rw [effect_id_clone_eq, bind_tc_ok] at hElig
          rcases bind_eq_ok hElig with ⟨wN, hDisp, hRet⟩
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          exact dispatch_effect_preserves_ri w wN id hDisp
        | Dispatched | Acknowledged _ | RetiredByStop _ | RetiredByCaptureEnd _ | RetiredByCaptureDrain _ =>
          simp at hElig
  | Receipt id outcome =>
    simp only [effect.handle_effect] at h
    unfold effect.handle_effect_receipt at h
    have hRF : ∃ aw, effect.receipt_finish w id outcome aw = ok (core.result.Result.Ok dec) := by
      rcases bind_eq_ok h with ⟨oPause, hPause, h⟩
      cases oPause with
      | some r =>
        rw [Result.ok_injective h] at hPause
        unfold effect.receipt_pause at hPause
        cases hCmd : id.logical.command <;> simp [EffectId.command, hCmd, effect_id_clone_eq, bind_tc_ok] at hPause
        all_goals
          rcases bind_eq_ok hPause with ⟨rAw, _, hPause⟩
          cases rAw with
          | Err _ => simp at hPause
          | Ok aw =>
            rcases bind_eq_ok hPause with ⟨r1, hRF, hPRet⟩
            exact ⟨aw, by rw [Option.some.inj (Result.ok_injective hPRet)] at hRF; exact hRF⟩
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨rAw, _, h⟩
        cases rAw with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
        | Ok aw =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          cases aw with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact ⟨false, h⟩
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨b1, _, h⟩
            cases b1 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact ⟨true, h⟩
            | true =>
              simp only [↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨b2, _, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact ⟨true, h⟩
              | true =>
                simp only [↓reduceIte] at h
                rcases bind_eq_ok h with ⟨b3, _, h⟩
                cases b3 with
                | true => simp only [↓reduceIte] at h; exact ⟨true, h⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  rcases bind_eq_ok h with ⟨b4, _, h⟩
                  cases b4 with
                  | true => simp only [↓reduceIte] at h; exact ⟨true, h⟩
                  | false => simp at h
    rcases hRF with ⟨aw, hF⟩
    exact receipt_finish_preserves_ri w id outcome aw dec hF
  | Timeout id =>
    simp only [effect.handle_effect] at h
    unfold effect.handle_effect_timeout at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨o, _, h⟩; cases o with | none => simp at h | some st =>
    cases st <;> simp at h
    · rw [effect_id_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hM, hRet⟩
      unfold effect.mark_effect_outcome_unknown at hM
      rw [world_clone_eq, bind_tc_ok] at hM
      rcases bind_eq_ok hM with ⟨_, _, hM⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet), ← Result.ok_injective hM]
    · rw [world_clone_eq, bind_tc_ok] at h
      rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
  | Retry log fk =>
    simp only [effect.handle_effect] at h
    unfold effect.handle_effect_retry at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLog, _, h⟩; cases oLog with | none => simp at h | some rec =>
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨oEff, _, h⟩
      cases oEff with | none => simp at h | some st =>
      cases st with
      | Acknowledged out =>
        cases out with
        | Succeeded _ => simp at h
        | Failed _ =>
          simp only at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
          by_cases hRem : rec.remaining_retries = 0#u64; · simp [hRem] at h
          simp only [hRem, ↓reduceIte] at h
          by_cases hMaxA : rec.current_attempt = core.num.U64.MAX; · simp [hMaxA] at h
          simp only [hMaxA, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨wN, hSt, hRet⟩
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          unfold effect.start_next_attempt at hSt
          rcases bind_eq_ok hSt with ⟨oL, _, hSt⟩
          cases oL with
          | none => rw [world_clone_eq] at hSt; rw [← Result.ok_injective hSt]
          | some storedL =>
            rcases bind_eq_ok hSt with ⟨_, _, hSt⟩; rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
            rcases bind_eq_ok hSt with ⟨b1, _, hSt⟩
            cases b1 with
            | true => rw [if_pos rfl, world_clone_eq] at hSt; rw [← Result.ok_injective hSt]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hSt
              rcases bind_eq_ok hSt with ⟨bRet, _, hSt⟩
              cases bRet with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq] at hSt; rw [← Result.ok_injective hSt]
              | true =>
                simp only [↓reduceIte] at hSt
                by_cases hRemL : storedL.remaining_retries = 0#u64
                · simp only [hRemL, ↓reduceIte, world_clone_eq] at hSt; rw [← Result.ok_injective hSt]
                simp only [hRemL, ↓reduceIte] at hSt
                by_cases hMaxL : storedL.current_attempt = core.num.U64.MAX
                · simp only [hMaxL, ↓reduceIte, world_clone_eq] at hSt; rw [← Result.ok_injective hSt]
                simp only [hMaxL, ↓reduceIte] at hSt
                rcases bind_eq_ok hSt with ⟨_, _, hSt⟩; rcases bind_eq_ok hSt with ⟨b2, _, hSt⟩
                cases b2 with
                | true => rw [if_pos rfl, world_clone_eq] at hSt; rw [← Result.ok_injective hSt]
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at hSt
                  rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
                  rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
                  rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
                  rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
                  rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
                  rcases bind_eq_ok hSt with ⟨_, _, hSt⟩
                  rw [← Result.ok_injective hSt]
      | Committed | Dispatched | OutcomeUnknown | RetiredByStop _ | RetiredByCaptureEnd _ | RetiredByCaptureDrain _ =>
        simp at h
  | FinalizeFailure log fk =>
    simp only [effect.handle_effect] at h
    unfold effect.handle_effect_finalize_failure at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLog, _, h⟩; cases oLog with | none => simp at h | some rec =>
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨oEff, _, h⟩
      cases oEff with | none => simp at h | some st =>
      cases st with
      | Committed | Dispatched | OutcomeUnknown | RetiredByStop _ | RetiredByCaptureEnd _ | RetiredByCaptureDrain _ =>
        simp at h
      | Acknowledged out =>
        cases out with
        | Succeeded _ => simp at h
        | Failed _ =>
        simp only at h
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨bRet, _, h⟩
        have hFinStep : ∃ wN, effect.finalize_logical_failure w log fk = ok wN ∧ dec.next = wN := by
          cases bRet with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨wN, hF, hR⟩
            exact ⟨wN, hF, (core.result.Result.Ok.inj (Result.ok_injective hR)).symm ▸ rfl⟩
          | true =>
            simp only [↓reduceIte] at h
            by_cases hRem : rec.remaining_retries.val = 0
            · simp [hRem] at h
              rcases bind_eq_ok h with ⟨wN, hF, hR⟩
              exact ⟨wN, hF, (core.result.Result.Ok.inj (Result.ok_injective hR)).symm ▸ rfl⟩
            · simp [hRem] at h
        rcases hFinStep with ⟨wN, hFin, hNextEq⟩
        rw [hNextEq]
        unfold effect.finalize_logical_failure at hFin
        rcases bind_eq_ok hFin with ⟨oL, _, hFin⟩
        cases oL with
        | none => rw [world_clone_eq] at hFin; rw [← Result.ok_injective hFin]
        | some _ =>
          rcases bind_eq_ok hFin with ⟨_, _, hFin⟩; rcases bind_eq_ok hFin with ⟨_, _, hFin⟩
          rcases bind_eq_ok hFin with ⟨b1, _, hFin⟩
          cases b1 with
          | true => rw [if_pos rfl, world_clone_eq] at hFin; rw [← Result.ok_injective hFin]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at hFin
            rcases bind_eq_ok hFin with ⟨_, _, hFin⟩
            rw [← Result.ok_injective hFin]
  | RetireActivation act stop =>
    simp only [effect.handle_effect] at h
    unfold terminal.handle_retire_activation at h
    cases hUp : w.controller_up with
    | false => simp [hUp] at h
    | true =>
      simp only [hUp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oExp, _, h⟩; cases oExp with | none => simp at h | some _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨oSt, _, h⟩; cases oSt with | none => simp at h | some st =>
      cases st with
      | Committed | Dispatched | OutcomeUnknown | RetiredByStop _ | RetiredByCaptureEnd _ | RetiredByCaptureDrain _ =>
        simp at h
      | Acknowledged out =>
        cases out with
        | Failed _ => simp at h
        | Succeeded _ =>
          simp only at h
          rcases bind_eq_ok h with ⟨oStopLog, _, h⟩; cases oStopLog with | none => simp at h | some stopLog =>
          cases hOrig : stopLog.origin with
          | Maintenance _ => simp [hOrig] at h
          | Operation key =>
            simp only [hOrig] at h
            by_cases hAtt : stopLog.current_attempt != stop.attempt
            · simp [hAtt] at h
            · simp only [hAtt, ↓reduceIte] at h
              cases hStopCmd : stop.logical.command <;> simp [EffectId.command, hStopCmd] at h
              rcases bind_eq_ok h with ⟨oActSt, _, h⟩; cases oActSt with | none => simp at h | some actSt =>
              cases actSt with
              | RetiredByStop _ =>
                simp only at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                rw [world_clone_eq, bind_tc_ok] at h
                rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
              | Committed | Acknowledged _ | RetiredByCaptureEnd _ | RetiredByCaptureDrain _ =>
                simp at h
              | Dispatched | OutcomeUnknown =>
                simp only at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨oActLog, _, h⟩
                cases oActLog with
                | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                | some _ =>
                  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                  rcases bind_eq_ok h with ⟨oRow, _, h⟩
                  cases oRow with
                  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                  | some row =>
                    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                    cases hNs : row.net_slot with
                    | none => simp [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
                    | some _ =>
                      simp only [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases if_err_eq_ok h with ⟨_, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rcases if_not_err_eq_ok h with ⟨_, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
                      rw [world_clone_eq, bind_tc_ok] at h
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
                      rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
            -- hAtt=true already closed above

private theorem retire_ended_seal_preserves_ri_and_sbs
    (w next : CoreWorld) (id : CoreOriginalContinueIdentity) (receipt : CoreCaptureWorkEndReceipt)
    (h : capture.continuation.retire_ended_seal w id receipt = ok next) :
    next.resource_indexes = w.resource_indexes ∧ next.sandboxes = w.sandboxes := by
  unfold capture.continuation.retire_ended_seal at h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  cases o with
  | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨b, _, h⟩
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨o2, _, h⟩
      cases o2 with
      | none => rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rw [← Result.ok_injective h]; exact ⟨rfl, rfl⟩

private theorem prepare_revoked_preserves_ri_and_sbs
    (w : CoreWorld) (id : CoreOriginalContinueIdentity) (receipt : CoreCaptureWorkEndReceipt)
    (dec : CoreCaptureDecision)
    (h : capture.continuation.prepare_revoked w id receipt = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧ dec.next.sandboxes = w.sandboxes := by
  unfold capture.continuation.prepare_revoked at h
  rcases bind_eq_ok h with ⟨rPlan, _, h⟩; cases rPlan with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨r1, _, h⟩; cases r1 with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨r2, _, h⟩; cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨oC, _, h⟩
        cases oC with
        | some _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rw [world_clone_eq, bind_tc_ok] at h
          rw [← core.result.Result.Ok.inj (Result.ok_injective h)]; exact ⟨rfl, rfl⟩
        | none =>
          rcases bind_eq_ok h with ⟨r3, _, h⟩; cases r3 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨r4, _, h⟩; cases r4 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
              rcases bind_eq_ok h with ⟨r5, _, h⟩; cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, world_clone_eq, operation_plan_clone_eq] at h
                rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨n1, hRetire, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨n2, hEnq, hRet⟩
                rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
                rcases retire_ended_seal_preserves_ri_and_sbs _ n1 id receipt hRetire with ⟨h1Ri, h1Sb⟩
                have hE := enqueue_preserves n1 n2 _ hEnq
                exact ⟨hE.2.2.2.2.2.2.1.trans h1Ri, hE.1.trans h1Sb⟩

private theorem prepare_original_continue_preserves_ri_and_op_epoch
    (w : CoreWorld) (id : CoreOriginalContinueIdentity) (receipt : CoreCaptureWorkEndReceipt)
    (dec : CoreCaptureDecision)
    (h : capture.continuation.prepare_original_continue w id receipt = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec nextRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes id.key.sandbox = ok (some oldRec) →
      (∀ op, oldRec.current_operation = some op → op.kind = .Pause → op.epoch = oldRec.epoch) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes id.key.sandbox = ok (some nextRec) →
      ∀ op', nextRec.current_operation = some op' → op'.kind = .Pause → op'.epoch = nextRec.epoch := by
  unfold capture.continuation.prepare_original_continue at h
  rcases bind_eq_ok h with ⟨rPlan, _, h⟩
  cases rPlan with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oRow, hGetRow, h⟩
    cases oRow with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
    | some row =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      cases hOp : row.current_operation with
      | none => simp [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some op =>
        simp only [hOp, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
        cases hSt : op.status with
        | Pending | OutcomeUnknown =>
          simp only [hSt, bind_tc_ok, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          cases hCap : plan.capture with
          | none => simp [hCap, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | some _ =>
            simp only [hCap, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨rSr, _, h⟩; cases rSr with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨rEa, _, h⟩; cases rEa with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨rSc, _, h⟩; cases rSc with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨rComp, hComp, h⟩
            cases rComp with
            | Err _ =>
              simp only [core.result.Result.map_err,
                capture.continuation.prepare_original_continue.closure.Insts.CoreOpsFunctionFnOnceTupleRejectCaptureReject.call_once,
                bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
              exact absurd h (by simp)
            | Ok compDec =>
              simp only [core.result.Result.map_err, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch] at h
              rcases prepare_revoked_preserves_ri_and_sbs compDec.next id receipt dec h with ⟨hPrRi, hPrSb⟩
              rcases handle_request_compensate_preserves_ri_and_op_and_vm w _ compDec hComp with ⟨hCRi, hCInfo⟩
              refine ⟨hPrRi.trans hCRi, fun oldRec nextRec hO hEp hN op' hOp' hK' => ?_⟩
              rw [hPrSb] at hN
              rcases hCInfo oldRec nextRec op hO (by
                have hOEq := store_get_some_unique _ w.sandboxes _ oldRec row hO hGetRow
                rw [hOEq, hOp]) hN with ⟨_, hEpEq, hOpNew⟩
              have hOp'Eq : op' = { op with status := .Compensating .Cancelled } := Option.some.inj (hOp'.symm.trans hOpNew)
              subst hOp'Eq
              have hOEq := store_get_some_unique _ w.sandboxes _ oldRec row hO hGetRow
              have hOldOp := hEp op (by rw [hOEq, hOp]) hK'
              exact hOldOp.trans hEpEq.symm
        | Compensating _ | Succeeded | Failed _ =>
          simp only [hSt, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at h
          rcases prepare_revoked_preserves_ri_and_sbs w id receipt dec h with ⟨hRi, hSb⟩
          refine ⟨hRi, fun oldRec nextRec hO hEp hN op' hOp' hK' => ?_⟩
          rw [hSb] at hN
          have hSame := store_get_some_unique _ w.sandboxes _ oldRec nextRec hO hN
          subst hSame
          exact hEp op' hOp' hK'

private theorem publish_original_continued_preserves_ri_and_capture
    (w : CoreWorld) (id : CoreOriginalContinueIdentity) (dec : CoreCaptureDecision)
    (h : capture.continuation.publish_original_continued w id = ok (core.result.Result.Ok dec))
    (hLedMatch : ∀ led,
      store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey w.operations id.key = ok (some led) →
      ∀ oldRec op,
        store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes id.key.sandbox = ok (some oldRec) →
        oldRec.current_operation = some op →
        led.operation.id = op.id ∧ led.operation.epoch = op.epoch ∧ led.operation.kind = op.kind) :
    dec.next.resource_indexes = w.resource_indexes ∧
    ∀ oldRec newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes id.key.sandbox = ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes id.key.sandbox = ok (some newRec) →
      transition.current_capture dec.next id.key.sandbox newRec =
        transition.current_capture w id.key.sandbox oldRec := by
  unfold capture.continuation.publish_original_continued at h
  rcases bind_eq_ok h with ⟨rPlan, _, h⟩
  cases rPlan with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨bPrep, _, h⟩
    cases bPrep with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oRow, hGetRow, h⟩
      cases oRow with
      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some val1 =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨bRun, hbRun, h⟩
        cases bRun with
        | true =>
          simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨⟨_, b2⟩, _, h⟩
          cases b2 with
          | true =>
            simp only [↓reduceIte, world_clone_eq, bind_tc_ok] at h
            rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
            refine ⟨rfl, fun oldRec newRec hO hN => ?_⟩
            rw [store_get_some_unique _ w.sandboxes _ newRec oldRec hN hO]
          | false =>
            exfalso
            simp at h
            rcases bind_eq_ok h with ⟨rComp, hComp, h⟩
            cases rComp with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
            | Ok _ =>
              unfold capture.continuation.compensating at hComp
              rw [hGetRow, bind_tc_ok] at hComp
              simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hComp
              have hRunEq : val1.phase = .Running :=
                (phase_eq_ok_iff val1.phase .Running true hbRun).mp rfl
              simp [hRunEq, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant] at hComp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨rComp, hComp, h⟩; cases rComp with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok fk =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨rSr, _, h⟩; cases rSr with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨o2, _, h⟩; cases o2 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨r5, _, h⟩; cases r5 with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases if_not_err_eq_ok h with ⟨_, h⟩
          rw [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
          cases hNs : val1.net_slot with
          | none => simp [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
          | some _ =>
            simp only [hNs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨oSlot, _, h⟩; cases oSlot with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, net_slot_clone_eq] at h
            rcases bind_eq_ok h with ⟨oLed, hGetLed, h⟩; cases oLed with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some ledger =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, operation_ledger_record_clone_eq] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨sSb, hPutSb, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
            refine ⟨rfl, fun oldRec newRec hO hN => ?_⟩
            have hOEq := store_get_some_unique _ w.sandboxes _ oldRec val1 hO hGetRow
            subst oldRec
            have hNEq := store_get_some_unique _ sSb _ newRec _ hN
              (store_get_put_same _ sandboxId_lawful_eq w.sandboxes sSb _ _ hPutSb)
            subst newRec
            cases hOp0 : val1.current_operation with
            | none =>
              exfalso
              unfold capture.continuation.compensating at hComp
              rw [hGetRow, bind_tc_ok] at hComp
              simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hComp
              rcases bind_eq_ok hComp with ⟨_, _, hComp⟩
              rcases if_err_eq_ok hComp with ⟨_, hComp⟩
              simp [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hComp
            | some op0 =>
              have hML := hLedMatch ledger hGetLed val1 op0 hGetRow hOp0
              unfold transition.current_capture
              simp only [hOp0, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
              simp only [hML.1, hML.2.1, hML.2.2]

private theorem continuation_activation_pending_spec
    (w : CoreWorld) (sb : CoreSandboxId) (ep gen : Std.U64) (vm : CoreVmId) (rec : CoreSandboxRecord)
    (hRec : store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sb = ok (some rec))
    (hOpEpRule : ∀ op, rec.phase = .Pausing → rec.current_operation = some op → op.kind = .Pause → op.epoch = rec.epoch)
    (hPend : capture.continuation.continuation_activation_pending w (.ActivateVm sb ep gen vm) = ok true) :
    rec.current_vm = some vm ∧
    ∃ h, transition.current_capture w sb rec = ok (some h) ∧
         h.original_continuation.isSome = true := by
  unfold capture.continuation.continuation_activation_pending at hPend
  unfold model.World.sandbox_record at hPend
  simp only [EffectId.command] at hPend
  rw [hRec, bind_tc_ok] at hPend
  cases hOp : rec.current_operation with
  | none => simp [hOp] at hPend
  | some op =>
    simp only [hOp] at hPend
    cases hTerm : rec.terminal
    · simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at hPend
      rcases bind_eq_ok hPend with ⟨bPh, hbPh, hPend⟩
      cases bPh
      · simp at hPend
      · have hPausing : rec.phase = .Pausing :=
          (phase_eq_ok_iff rec.phase .Pausing true hbPh).mp rfl
        simp only [↓reduceIte] at hPend
        by_cases hEp : rec.epoch = ep
        · simp only [hEp, ↓reduceIte] at hPend
          by_cases hGen : rec.generation = gen
          · simp only [hGen, ↓reduceIte] at hPend
            rcases bind_eq_ok hPend with ⟨bVm, hbVm, hPend⟩
            cases bVm
            · simp at hPend
            · have hCurVm : rec.current_vm = some vm := by
                cases hcv : rec.current_vm with
                | none => simp [hcv, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hbVm
                | some v0 =>
                  simp only [hcv, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                    ids.VmId.Insts.CoreCmpPartialEqVmId.eq] at hbVm
                  have : v0 = vm := by
                    by_contra hne
                    have : decide (v0 = vm) = false := decide_eq_false hne
                    simp_all
                  subst this; rfl
              simp only [↓reduceIte] at hPend
              rcases bind_eq_ok hPend with ⟨bK, hbK, hPend⟩
              cases bK
              · simp at hPend
              · have hKind : op.kind = .Pause :=
                  (opKind_eq_ok_iff op.kind .Pause true hbK).mp rfl
                simp only [↓reduceIte] at hPend
                rcases bind_eq_ok hPend with ⟨bSt, _, hPend⟩
                cases bSt
                · simp at hPend
                · simp only [↓reduceIte] at hPend
                  unfold model.World.operation_plan at hPend
                  rcases bind_eq_ok hPend with ⟨oPlan, hGetPlan, hPend⟩
                  rcases bind_eq_ok hPend with ⟨bPrep, hbPrep, hPend⟩
                  cases bPrep
                  · simp at hPend
                  · cases oPlan with
                    | none =>
                      simp [core.option.Option.is_some_and] at hbPrep
                    | some plan =>
                      simp only [core.option.Option.is_some_and,
                        capture.continuation.continuation_activation_pending.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool.call_once,
                        capture.continuation.prepared] at hbPrep
                      rcases bind_eq_ok hbPrep with ⟨bKey, hbKey, hbPrep⟩
                      cases bKey
                      · simp at hbPrep
                      · have hKeyEq : plan.key = { sandbox := sb, operation := op.id } := by
                          rcases operationKey_lawful_eq plan.key { sandbox := sb, operation := op.id } with
                            ⟨r0, hr0, hIff⟩
                          exact hIff.mp (by rw [Result.ok_injective (hr0.symm.trans hbKey)])
                        simp only [↓reduceIte] at hbPrep
                        by_cases hPEp : plan.epoch = ep
                        · simp only [hPEp, ↓reduceIte] at hbPrep
                          by_cases hPGen : plan.generation = gen
                          · simp only [hPGen, ↓reduceIte] at hbPrep
                            cases hCap : plan.capture with
                            | none => simp [hCap, core.option.Option.is_some_and] at hbPrep
                            | some h =>
                              simp only [hCap, core.option.Option.is_some_and,
                                capture.continuation.prepared.closure.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffBool.call_once] at hbPrep
                              rcases bind_eq_ok hbPrep with ⟨bMay, hbMay, hbPrep⟩
                              cases bMay
                              · simp at hbPrep
                              · have hOrig : h.original_continuation.isSome = true := by
                                  unfold capture.CaptureHandoff.may_reactivate_original at hbMay
                                  cases hCm : h.commit <;> simp [hCm, capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq, capture.CaptureCommit.read_discriminant] at hbMay
                                  cases hEl : h.eligibility <;> simp [hEl, capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq, capture.RestoreEligibility.read_discriminant] at hbMay
                                  cases hCw : h.capture_work <;> simp [hCw] at hbMay
                                  cases hUs : h.unload_source <;> simp [hUs] at hbMay
                                  cases hOc : h.original_continuation <;> simp [hOc, core.option.Option.is_some] at hbMay ⊢
                                have hOpEp : op.epoch = rec.epoch := hOpEpRule op hPausing hOp hKind
                                exact ⟨hCurVm, h,
                                  by rw [current_capture_of_plan w sb rec op plan hOp hKind hOpEp
                                      hGetPlan hKeyEq (hPEp.trans hEp.symm) (hPGen.trans hGen.symm), hCap],
                                  hOrig⟩
                          · simp [hPGen] at hbPrep
                        · simp [hPEp] at hbPrep
          · simp [hGen] at hPend
        · simp [hEp] at hPend
    · simp [hTerm] at hPend

private theorem worker_register_vm_vms
    (w next : CoreWorld) (sb : CoreSandboxId) (vm : CoreVmId)
    (h : worker.register_vm w sb vm = ok next) :
    next.vms = w.vms := by
  unfold worker.register_vm at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rw [← Result.ok_injective h]

private theorem worker_put_vm_vms_raw
    (w w1 : CoreWorld) (vm : CoreVmId) (val : CoreVm)
    (h : worker.put_vm w vm val = ok w1) :
    ∃ vms',
      store.Store.put VmId.Insts.CoreCmpPartialEqVmId w.vms vm val = ok vms' ∧
      w1.vms = vms' := by
  unfold worker.put_vm at h
  rcases bind_eq_ok h with ⟨w1', hReg, h⟩
  have hVEq := worker_register_vm_vms w w1' val.sandbox vm hReg
  rw [hVEq] at h
  rcases bind_eq_ok h with ⟨vms', hPV, hRet⟩
  rw [← Result.ok_injective hRet]
  exact ⟨vms', hPV, rfl⟩

private theorem store_put_preserves_all_indexed_of_mem
    (w next : CoreWorld) (sb : CoreSandboxId) (vm : CoreVmId) (oldV newV : CoreVm)
    (hIdx : AllSandboxVmsIndexed w sb)
    (hGet : store.Store.get VmId.Insts.CoreCmpPartialEqVmId w.vms vm = ok (some oldV))
    (hSameSb : newV.sandbox = oldV.sandbox)
    (hPut : store.Store.put VmId.Insts.CoreCmpPartialEqVmId w.vms vm newV = ok next.vms)
    (hRi : next.resource_indexes = w.resource_indexes) :
    AllSandboxVmsIndexed next sb := by
  have hMem := store_get_some_mem VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq w.vms vm oldV hGet
  intro vmId' vm' hMem' hSb'
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    w.vms next.vms vm newV hPut with
    ⟨i, hiLt, _, _, hSet⟩ | ⟨hAbs, _⟩
  · rw [hSet] at hMem'
    rcases List.mem_iff_getElem.mp hMem' with ⟨j, hjLt, hjEq⟩
    by_cases hEqIJ : i = j
    · subst hEqIJ
      rw [List.getElem_set_self] at hjEq
      rcases Prod.mk.inj hjEq with ⟨hK, hV⟩
      subst hK
      have hOldSb : oldV.sandbox = sb := by rw [← hSameSb, hV, hSb']
      rw [hRi]
      exact hIdx vm oldV hMem hOldSb
    · rw [List.getElem_set_ne hEqIJ] at hjEq
      have hjLtS : j < w.vms.entries.val.length := by simp at hjLt; exact hjLt
      rw [hRi]
      exact hIdx vmId' vm' (by rw [← hjEq]; exact List.getElem_mem hjLtS) hSb'
  · exfalso
    rcases List.mem_iff_getElem.mp hMem with ⟨j, hjLt, hjEq⟩
    exact hAbs j hjLt (by rw [hjEq])

private theorem handle_worker_unfold_arm
    (w : CoreWorld) (id : CoreEffectId) (dec : CoreWorkerDecision)
    (hPNone : worker.pause_stop.record w id = ok none)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    terminal.record_late_startup w id = ok (core.result.Result.Ok dec) ∨
    worker.late_capture.record w id = ok (some (core.result.Result.Ok dec)) ∨
    ∃ bAb oLC,
      terminal.startup_effect_in_current_abort w id = ok bAb ∧
      bAb = false ∧
      worker.late_capture.record w id = ok oLC ∧
      oLC = none ∧
      (match id.logical.command with
       | .InstallFence sandbox epoch terminal =>
         (do
           let o3 ← store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sandbox
           match o3 with
           | none => ok (core.result.Result.Err worker.WorkerReject.SandboxNotFound)
           | some record =>
             if epoch != record.epoch then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
             else if terminal != record.terminal then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
             else
               let o4 ← store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.worker_fences sandbox
               let b5 ← worker.fence_can_advance o4 epoch terminal
               if b5 then
                 let b6 ← Phase.Insts.CoreCmpPartialEqPhase.eq record.phase Phase.Starting
                 if b6 then
                   if record.terminal then ok (core.result.Result.Err worker.WorkerReject.Terminal)
                   else let next ← worker.apply_start_fence w sandbox record
                        ok (core.result.Result.Ok { event := worker.WorkerEvent.InstallFence sandbox, next })
                 else
                   let b7 ← worker.revocation_phase record.phase
                   if b7 then
                     match record.net_slot with
                     | none => let next ← worker.apply_revocation_fence w sandbox record
                               ok (core.result.Result.Ok { event := worker.WorkerEvent.InstallFence sandbox, next })
                     | some slot_id =>
                       let o5 ← store.Store.get NetSlotId.Insts.CoreCmpPartialEqNetSlotId w.net_slots slot_id
                       match o5 with
                       | none => ok (core.result.Result.Err worker.WorkerReject.ResourceNotFound)
                       | some slot =>
                         let b8 ← core.cmp.PartialEq.ne.trait_default SandboxId.Insts.CoreCmpPartialEqSandboxId slot.sandbox sandbox
                         if b8 then ok (core.result.Result.Err worker.WorkerReject.IdentityMismatch)
                         else let next ← worker.apply_revocation_fence w sandbox record
                              ok (core.result.Result.Ok { event := worker.WorkerEvent.InstallFence sandbox, next })
                   else ok (core.result.Result.Err worker.WorkerReject.WrongPhase)
               else ok (core.result.Result.Err worker.WorkerReject.FenceNotReady)) =
           ok (core.result.Result.Ok dec)
       | _ => True) := by
  unfold worker.handle_worker at h
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, hbAb, h⟩
  cases bAb with
  | true => exact Or.inl (by simpa using h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r => exact Or.inr (Or.inl (by rw [← Result.ok_injective h]; exact hLC))
    | none =>
      refine Or.inr (Or.inr ⟨false, none, hbAb, rfl, hLC, rfl, ?_⟩)
      cases hC : id.logical.command with
      | InstallFence _ _ _ => simp only [hC] at h; exact h
      | _ => trivial

private theorem apply_revocation_fence_vi
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (h : worker.apply_revocation_fence w sb rec = ok next) :
    VmIndexesPreserved w next sb := by
  unfold worker.apply_revocation_fence at h
  simp only [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases hNs : rec.net_slot with
  | none =>
    simp only [hNs] at h
    rw [← Result.ok_injective h]
    exact vm_indexes_preserved_of_ri_eq w w sb rfl
  | some slotId =>
    simp only [hNs] at h
    rcases bind_eq_ok h with ⟨oSl, _, h⟩
    cases oSl with
    | none =>
      rw [← Result.ok_injective h]
      exact vm_indexes_preserved_of_ri_eq w w sb rfl
    | some slot =>
      simp only [net_slot_clone_eq, bind_tc_ok] at h
      exact (put_slot_preserves_vm_indexes _ next sb slotId _ h).1

private theorem handle_worker_install_fence_vi
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep : Std.U64) (term : Bool)
    (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .InstallFence sb ep term)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    VmIndexesPreserved w dec.next sb := by
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rcases handle_worker_unfold_arm w id dec hPNone h with hLate | hLC | ⟨_, _, _, _, _, _, hBody⟩
  · unfold terminal.record_late_startup at hLate
    rcases bind_eq_ok hLate with ⟨b, _, hLate⟩
    cases b with
    | false => simp at hLate
    | true =>
      simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLate
      rcases bind_eq_ok hLate with ⟨oR, _, hLate⟩
      cases oR with
      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hLate
      | some _ =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at hLate
        cases term with
        | true => simp at hLate
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hLate
          rcases bind_eq_ok hLate with ⟨_, _, hLate⟩
          rcases bind_eq_ok hLate with ⟨rep, _, hLate⟩
          cases rep with
          | true =>
            simp only [↓reduceIte] at hLate
            rcases bind_eq_ok hLate with ⟨_, _, hLate⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hLate)]
            exact vm_indexes_preserved_of_ri_eq w w sb rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hLate
            rw [← core.result.Result.Ok.inj (Result.ok_injective hLate)]
            exact vm_indexes_preserved_of_ri_eq w w sb rfl
  · exfalso
    unfold worker.late_capture.record at hLC
    simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
    rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
    cases oR with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC
    | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
  · simp only [hCmd] at hBody
    rcases bind_eq_ok hBody with ⟨o3, _, hBody⟩
    cases o3 with
    | none => simp at hBody
    | some record =>
      by_cases c1 : ep != record.epoch; · simp [c1] at hBody
      simp only [c1, ↓reduceIte] at hBody
      by_cases c2 : term != record.terminal; · simp [c2] at hBody
      simp only [c2, ↓reduceIte] at hBody
      rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
      rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
      rcases if_not_err_eq_ok hBody with ⟨_, hBody⟩
      rcases bind_eq_ok hBody with ⟨b6, _, hBody⟩
      cases b6 with
      | true =>
        simp only [↓reduceIte] at hBody
        rcases if_err_eq_ok hBody with ⟨_, hBody⟩
        rcases bind_eq_ok hBody with ⟨wN, hASF, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        unfold worker.apply_start_fence at hASF
        rw [world_clone_eq, bind_tc_ok] at hASF
        rcases bind_eq_ok hASF with ⟨_, _, hASF⟩
        rw [← Result.ok_injective hASF]
        exact vm_indexes_preserved_of_ri_eq w w sb rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hBody
        rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
        rcases if_not_err_eq_ok hBody with ⟨_, hBody⟩
        cases hNs : record.net_slot with
        | none =>
          simp only [hNs] at hBody
          rcases bind_eq_ok hBody with ⟨wN, hARF, hRet⟩
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          exact apply_revocation_fence_vi w wN sb record hARF
        | some _ =>
          simp only [hNs] at hBody
          rcases bind_eq_ok hBody with ⟨o5, _, hBody⟩
          cases o5 with
          | none => simp at hBody
          | some _ =>
            rcases bind_eq_ok hBody with ⟨_, _, hBody⟩
            rcases if_err_eq_ok hBody with ⟨_, hBody⟩
            rcases bind_eq_ok hBody with ⟨wN, hARF, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
            exact apply_revocation_fence_vi w wN sb record hARF

private theorem prepare_resources_all_indexed
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (vm : CoreVmId) (slot : CoreNetSlotId)
    (hIdx : AllSandboxVmsIndexed w sb)
    (h : worker.prepare_resources w sb rec vm slot = ok next) :
    AllSandboxVmsIndexed next sb := by
  unfold worker.prepare_resources at h
  rw [world_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨w1, hPutVm, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨w2, hPutSlot, h⟩
  have hIdx1 := put_vm_preserves_all_indexed w w1 vm _ sb hIdx hPutVm
  rcases put_slot_preserves_vm_indexes w1 w2 sb slot _ hPutSlot with ⟨hSub, hV2⟩
  have hIdx2 := all_indexed_of_vms_eq_and_subset w1 w2 sb hIdx1 hV2 hSub
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  by_cases ht : rec.terminal
  · simp only [ht, ↓reduceIte] at h
    rw [← Result.ok_injective h]; exact hIdx2
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨w3, hE1, h⟩
    rcases bind_eq_ok h with ⟨w4, hE2, hE3⟩
    have h1 := enqueue_preserves _ w3 _ hE1
    have h2 := enqueue_preserves w3 w4 _ hE2
    have h3 := enqueue_preserves w4 next _ hE3
    exact all_indexed_of_ri_eq w2 next sb hIdx2
      (h3.2.1.trans (h2.2.1.trans h1.2.1))
      (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))

private theorem handle_worker_prepare_vm_aux
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (vm : CoreVmId) (slot : CoreNetSlotId) (src : Option CoreRestoreSource)
    (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .PrepareVm sb ep gen vm slot src)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec))
    (hIdx : AllSandboxVmsIndexed w sb) :
    store.Store.get VmId.Insts.CoreCmpPartialEqVmId w.vms vm = ok none ∧
    AllSandboxVmsIndexed dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨oRec, _, h⟩
      cases oRec with
      | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
      | some record =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨r1, hLP, hRet⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hRet
        | Ok wN =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hRet
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          unfold terminal.late_prepare at hLP
          rcases bind_eq_ok hLP with ⟨⟨_, _⟩, _, hLP⟩
          rcases bind_eq_ok hLP with ⟨⟨_, _⟩, _, hLP⟩
          rcases bind_eq_ok hLP with ⟨oVm, hGetVm, hLP⟩
          cases oVm with
          | some _ => simp [core.option.Option.is_some] at hLP
          | none =>
            refine ⟨hGetVm, ?_⟩
            simp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at hLP
            rcases bind_eq_ok hLP with ⟨_, _, hLP⟩; rcases if_err_eq_ok hLP with ⟨_, hLP⟩
            rcases if_err_eq_ok hLP with ⟨_, hLP⟩; rcases if_err_eq_ok hLP with ⟨_, hLP⟩
            rcases bind_eq_ok hLP with ⟨wPrep, hPrep, hLP⟩
            have hIdxP := prepare_resources_all_indexed w wPrep sb _ vm slot hIdx hPrep
            rcases bind_eq_ok hLP with ⟨rOp, _, hLP⟩
            cases rOp with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hLP | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hLP
            rcases bind_eq_ok hLP with ⟨_, _, hLP⟩
            rcases bind_eq_ok hLP with ⟨rPl, _, hLP⟩
            cases rPl with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hLP | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, operation_plan_clone_eq, bind_tc_ok] at hLP
            rcases bind_eq_ok hLP with ⟨_, _, hLP⟩
            rcases bind_eq_ok hLP with ⟨_, _, hLP⟩
            rcases bind_eq_ok hLP with ⟨_, _, hLP⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hLP)]
            exact all_indexed_of_ri_eq wPrep _ sb hIdxP rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso
      unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with
      | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC
      | some row =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
        cases ht : row.terminal with
        | false => simp [ht] at hLC
        | true =>
          simp only [ht, ↓reduceIte] at hLC
          rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases ce : ep != record.epoch; · simp [ce] at h
      simp only [ce, ↓reduceIte] at h
      by_cases cg : gen != record.generation; · simp [cg] at h
      simp only [cg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨rP, _, h⟩
      cases rP with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok p =>
      rcases p with ⟨key, plan⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases cpe : plan.epoch != record.epoch; · simp [cpe] at h
      simp only [cpe, ↓reduceIte] at h
      by_cases cpg : plan.generation != record.generation; · simp [cpg] at h
      simp only [cpg, ↓reduceIte] at h
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨b11, hb11, h⟩; rcases if_err_eq_ok h with ⟨hb11F, h⟩
      rw [hb11F] at hb11
      have hNone := store_contains_key_false_iff_get_none
        VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq w.vms vm hb11
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      refine ⟨hNone, ?_⟩
      cases src with
      | none =>
        rcases bind_eq_ok h with ⟨wP, hPrep, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        exact prepare_resources_all_indexed w wP sb record vm slot hIdx hPrep
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨wP, hPrep, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        exact prepare_resources_all_indexed w wP sb record vm slot hIdx hPrep

private theorem handle_worker_configure_network_vi
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (vm : CoreVmId) (slot : CoreNetSlotId) (policy : NetworkPolicy)
    (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .ConfigureNetwork sb ep gen vm slot policy)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    VmIndexesPreserved w dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oSl, _, h⟩
    cases oSl with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some sl =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    by_cases cg : sl.generation != gen; · simp [cg] at h
    simp only [cg, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rw [net_slot_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
    exact vm_indexes_preserved_of_ri_eq w w sb rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso; unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases ce : ep != record.epoch; · simp [ce] at h
      simp only [ce, ↓reduceIte] at h
      by_cases cg : gen != record.generation; · simp [cg] at h
      simp only [cg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨o4, _, h⟩
      cases o4 with | none => simp at h | some stored =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases csg : stored.generation != record.generation; · simp [csg] at h
      simp only [csg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      simp only [world_clone_eq, net_slot_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hPS, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact (put_slot_preserves_vm_indexes w wN sb slot _ hPS).1

private theorem handle_worker_apply_file_policy_ri
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (ws : FsId) (policy : FilePolicyRef) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .ApplyFilePolicy sb ep gen ws policy)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    dec.next.resource_indexes = w.resource_indexes := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rw [← core.result.Result.Ok.inj (Result.ok_injective h)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso; unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases ce : ep != record.epoch; · simp [ce] at h
      simp only [ce, ↓reduceIte] at h
      by_cases cg : gen != record.generation; · simp [cg] at h
      simp only [cg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective h)]

private theorem handle_worker_activate_vm_aux
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64) (vm : CoreVmId)
    (dec : CoreWorkerDecision) (rec : CoreSandboxRecord)
    (hCmd : id.logical.command = .ActivateVm sb ep gen vm)
    (hRec : store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sb = ok (some rec))
    (hNotTerm : rec.terminal = false)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec))
    (hIdx : AllSandboxVmsIndexed w sb) :
    AllSandboxVmsIndexed dec.next sb ∧
    (rec.phase = .Starting → rec.current_vm = some vm) := by
  rcases handle_worker_activate_vm_contract_proof w id sb ep gen vm dec hCmd h with
    ⟨oldRec, stored, hOldGet, hVmGet, hStSb, _, _, _, _, hCases⟩
  have hOldEq := store_get_some_unique _ w.sandboxes sb oldRec rec hOldGet hRec
  subst oldRec
  rcases hCases with ⟨_, ⟨w1, hPutVm, hVmsEq⟩, _⟩ | ⟨hTermT, _, _⟩
  · unfold worker.handle_worker at h
    have hPNone : worker.pause_stop.record w id = ok none := by
      simp [worker.pause_stop.record, EffectId.command, hCmd]
    rw [hPNone, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rw [hCmd, command_clone_eq, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
    rcases bind_eq_ok h with ⟨bAb, hbAb, h⟩
    cases bAb with
    | true =>
      simp only [↓reduceIte] at h
      unfold terminal.record_late_startup at h
      rcases bind_eq_ok h with ⟨bCur, _, h⟩
      cases bCur with | false => simp at h | true =>
      simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨oR, hGR, h⟩
      cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨r1, hLA, h⟩
      cases r1 with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨sPut, hPutRaw, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      have hSameSb : val1.sandbox = stored.sandbox := by
        unfold terminal.late_activated_vm model.World.vm_record at hLA
        rw [hVmGet, bind_tc_ok] at hLA
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLA
        rcases bind_eq_ok hLA with ⟨_, _, hLA⟩; rcases if_err_eq_ok hLA with ⟨_, hLA⟩
        rcases bind_eq_ok hLA with ⟨_, _, hLA⟩; rcases if_err_eq_ok hLA with ⟨_, hLA⟩
        by_cases c1 : stored.generation != gen; · simp [c1] at hLA
        simp only [c1, ↓reduceIte] at hLA
        rcases bind_eq_ok hLA with ⟨b2, _, hLA⟩
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hLA
          have hEq := core.result.Result.Ok.inj (Result.ok_injective hLA)
          rw [← hEq]
        | true =>
          simp only [↓reduceIte] at hLA
          rcases bind_eq_ok hLA with ⟨_, _, hLA⟩; rcases if_not_err_eq_ok hLA with ⟨_, hLA⟩
          rcases bind_eq_ok hLA with ⟨_, _, hLA⟩; rcases if_not_err_eq_ok hLA with ⟨_, hLA⟩
          have hEq := core.result.Result.Ok.inj (Result.ok_injective hLA)
          rw [← hEq]
      have hTermEq : rec.terminal = true := by
        unfold terminal.startup_effect_in_current_abort at hbAb
        rcases bind_eq_ok hbAb with ⟨bAct, hbAct, hbAb⟩
        cases bAct with
        | true =>
          unfold capture.continuation.activation_in_current_abort at hbAct
          rcases bind_eq_ok hbAct with ⟨bBnd, hbBnd, hbActTail⟩
          cases bBnd with
          | false => simp at hbActTail
          | true =>
            unfold capture.continuation.activation_bound_in_current_abort at hbBnd
            simp only [EffectId.command, hCmd, model.World.sandbox_record, hRec, bind_tc_ok] at hbBnd
            cases ht : rec.terminal with
            | false =>
              simp only [ht, Bool.false_eq_true, ↓reduceIte] at hbBnd
              cases hOp : rec.current_operation with
              | none => simp [hOp] at hbBnd
              | some _ =>
                simp only [hOp] at hbBnd
                rcases bind_eq_ok hbBnd with ⟨oL, _, hbBnd⟩
                cases oL with | none => simp at hbBnd | some log =>
                cases hor : log.origin with
                | Maintenance _ => simp only [hor] at hbBnd; cases Result.ok_injective hbBnd
                | Operation _ => simp only [hor, Bool.false_eq_true, ↓reduceIte] at hbBnd; cases Result.ok_injective hbBnd
            | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbAb
          unfold terminal.startup_effect_in_current_abort_direct at hbAb
          have hDirectTerm : rec.terminal = true := by
            by_contra hF
            have hTF : rec.terminal = false := Bool.eq_false_iff.mpr hF
            simp only [EffectId.command, hCmd, terminal.startup_command_scope,
              model.World.sandbox_record, bind_tc_ok] at hbAb
            rcases bind_eq_ok hbAb with ⟨o1, hO1, hbAb⟩
            have hO1Eq : o1 = some rec := Result.ok_injective (hO1.symm.trans hRec)
            subst hO1Eq
            cases hOp : rec.current_operation with
            | none => simp only [hOp] at hbAb; cases Result.ok_injective hbAb
            | some _ =>
              simp only [hOp] at hbAb
              rcases bind_eq_ok hbAb with ⟨oL, _, hbAb⟩
              cases oL with | none => simp at hbAb | some log =>
              cases hor : log.origin with
              | Maintenance _ => simp only [hor] at hbAb; cases Result.ok_injective hbAb
              | Operation _ =>
                simp only [hor] at hbAb
                rcases bind_eq_ok hbAb with ⟨o3, _, hbAb⟩
                cases o3 with | none => simp at hbAb | some _ =>
                rcases bind_eq_ok hbAb with ⟨o4, _, hbAb⟩
                cases o4 with | none => simp at hbAb | some pl =>
                rcases bind_eq_ok hbAb with ⟨bRes, _, hbAb⟩
                cases bRes with
                | true =>
                  simp only [↓reduceIte] at hbAb
                  rcases bind_eq_ok hbAb with ⟨bPr, _, hbAb⟩
                  cases bPr with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hbAb
                    rcases bind_eq_ok hbAb with ⟨_, _, hbAb⟩
                    rcases bind_eq_ok hbAb with ⟨_, _, hbAb⟩
                    rcases bind_eq_ok hbAb with ⟨bNf, _, hbAb⟩
                    cases bNf with
                    | true => simp only [hTF, Bool.false_eq_true, ↓reduceIte] at hbAb; cases Result.ok_injective hbAb
                    | false => simp [hTF] at hbAb
                  | true =>
                    simp only [↓reduceIte] at hbAb
                    rcases bind_eq_ok hbAb with ⟨bMp, _, hbAb⟩
                    cases bMp with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbAb; cases Result.ok_injective hbAb
                    | true =>
                      simp only [↓reduceIte] at hbAb
                      rcases bind_eq_ok hbAb with ⟨_, _, hbAb⟩
                      rcases bind_eq_ok hbAb with ⟨_, _, hbAb⟩
                      rcases bind_eq_ok hbAb with ⟨bNf, _, hbAb⟩
                      cases bNf with
                      | true => simp only [hTF, Bool.false_eq_true, ↓reduceIte] at hbAb; cases Result.ok_injective hbAb
                      | false => simp [hTF] at hbAb
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hbAb
                  rcases bind_eq_ok hbAb with ⟨_, _, hbAb⟩
                  rcases bind_eq_ok hbAb with ⟨_, _, hbAb⟩
                  rcases bind_eq_ok hbAb with ⟨bNf, _, hbAb⟩
                  cases bNf with
                  | true => simp only [hTF, Bool.false_eq_true, ↓reduceIte] at hbAb; cases Result.ok_injective hbAb
                  | false => simp [hTF] at hbAb
          exact hDirectTerm
      refine ⟨store_put_preserves_all_indexed_of_mem w { w with vms := sPut } sb vm stored val1
          hIdx hVmGet hSameSb hPutRaw rfl,
        fun _ => absurd hTermEq (by simp [hNotTerm])⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
      cases oLC with
      | some _ =>
        exfalso; unfold worker.late_capture.record at hLC
        simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
        rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
        cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
        cases ht : row.terminal with
        | false => simp [ht] at hLC
        | true =>
          simp only [ht, ↓reduceIte] at hLC
          rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
      | none =>
        rcases bind_eq_ok h with ⟨o3, hG3, h⟩
        cases o3 with | none => simp at h | some record =>
        have hREq := store_get_some_unique _ w.sandboxes sb record rec hG3 hRec
        subst record
        rcases bind_eq_ok h with ⟨cont, _, h⟩
        rcases bind_eq_ok h with ⟨b5, hb5, h⟩
        have hPhIff := phase_ne_ok_iff rec.phase .Starting b5 hb5
        cases b5 with
        | true =>
          have hNotSt : rec.phase ≠ .Starting := hPhIff.mp rfl
          refine ⟨?_, fun hSt => absurd hSt hNotSt⟩
          simp only [↓reduceIte] at h
          cases cont with | false => simp at h | true =>
          simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
          by_cases ct : rec.terminal; · simp [ct] at h
          simp only [ct, ↓reduceIte] at h
          by_cases ce : ep != rec.epoch; · simp [ce] at h
          simp only [ce, ↓reduceIte] at h
          by_cases cg : gen != rec.generation; · simp [cg] at h
          simp only [cg, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨o4, _, h⟩
          cases o4 with | none => simp at h | some stored_vm =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases csg : stored_vm.generation != rec.generation; · simp [csg] at h
          simp only [csg, ↓reduceIte] at h
          have hUnwrapStatus : ∀ (b10 : Bool) (c : Result Bool)
              (tail : Result (core.result.Result worker.WorkerDecision worker.WorkerReject)),
              (if b10 = true then do let b11 ← c; if b11 = true then ok (core.result.Result.Err worker.WorkerReject.WrongPhase) else tail else tail)
                = ok (core.result.Result.Ok dec) →
              tail = ok (core.result.Result.Ok dec) := by
            intro b10 c tail hs; cases b10
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact hs
            · simp only [↓reduceIte] at hs; rcases bind_eq_ok hs with ⟨_, _, hs⟩; rcases if_err_eq_ok hs with ⟨_, hs⟩; exact hs
          rcases bind_eq_ok h with ⟨b10, _, h⟩
          have h := hUnwrapStatus b10 _ _ h
          cases hNs : rec.net_slot with
          | none => simp only [hNs] at h; cases Result.ok_injective h
          | some _ =>
            simp only [hNs] at h
            rcases bind_eq_ok h with ⟨o5, _, h⟩
            cases o5 with | none => simp at h | some _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨b14, _, h⟩
            cases b14 <;> simp only [↓reduceIte, Bool.false_eq_true, world_clone_eq, bind_tc_ok] at h <;>
              (rcases bind_eq_ok h with ⟨wN, hPV, hRet⟩
               rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
               exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases cont with
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            by_cases ct : rec.terminal; · simp [ct] at h
            simp only [ct, ↓reduceIte] at h
            by_cases ce : ep != rec.epoch; · simp [ce] at h
            simp only [ce, ↓reduceIte] at h
            by_cases cg : gen != rec.generation; · simp [cg] at h
            simp only [cg, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨b6, hb6, h⟩; rcases if_err_eq_ok h with ⟨hb6F, h⟩
            have hCurVm : rec.current_vm = some vm := by
              cases hcv : rec.current_vm with
              | none => simp [hcv, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb6; simp [hb6F] at hb6
              | some v0 =>
                simp only [hcv, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                  core.option.Option.Insts.CoreCmpPartialEqOption.eq, ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok] at hb6
                by_cases heq : v0 = vm
                · rw [heq]
                · simp [heq] at hb6; rw [hb6F] at hb6; cases hb6
            rcases bind_eq_ok h with ⟨o4, _, h⟩; cases o4 with | none => simp at h | some stored_vm =>
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            by_cases csg : stored_vm.generation != rec.generation; · simp [csg] at h
            simp only [csg, ↓reduceIte] at h
            have hUnwrapStatus : ∀ (b10 : Bool) (c : Result Bool)
                (tail : Result (core.result.Result worker.WorkerDecision worker.WorkerReject)),
                (if b10 = true then do let b11 ← c; if b11 = true then ok (core.result.Result.Err worker.WorkerReject.WrongPhase) else tail else tail)
                  = ok (core.result.Result.Ok dec) →
                tail = ok (core.result.Result.Ok dec) := by
              intro b10 c tail hs; cases b10
              · simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact hs
              · simp only [↓reduceIte] at hs; rcases bind_eq_ok hs with ⟨_, _, hs⟩; rcases if_err_eq_ok hs with ⟨_, hs⟩; exact hs
            rcases bind_eq_ok h with ⟨b10, _, h⟩
            have h := hUnwrapStatus b10 _ _ h
            cases hNs : rec.net_slot with
            | none => simp only [hNs] at h; cases Result.ok_injective h
            | some _ =>
              simp only [hNs] at h
              rcases bind_eq_ok h with ⟨o5, _, h⟩; cases o5 with | none => simp at h | some _ =>
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases if_not_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
              rcases bind_eq_ok h with ⟨b14, _, h⟩
              cases b14 <;> simp only [↓reduceIte, Bool.false_eq_true, world_clone_eq, bind_tc_ok] at h <;>
                (rcases bind_eq_ok h with ⟨wN, hPV, hRet⟩
                 rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
                 exact ⟨put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV, fun _ => hCurVm⟩)
          | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases ce : ep != rec.epoch; · simp [ce] at h
          simp only [ce, ↓reduceIte] at h
          by_cases cg : gen != rec.generation; · simp [cg] at h
          simp only [cg, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨b6, hb6, h⟩; rcases if_err_eq_ok h with ⟨hb6F, h⟩
          have hCurVm : rec.current_vm = some vm := by
            cases hcv : rec.current_vm with
            | none => simp [hcv, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb6; simp [hb6F] at hb6
            | some v0 =>
              simp only [hcv, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                core.option.Option.Insts.CoreCmpPartialEqOption.eq, ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok] at hb6
              by_cases heq : v0 = vm
              · rw [heq]
              · simp [heq] at hb6; rw [hb6F] at hb6; cases hb6
          rcases bind_eq_ok h with ⟨o4, _, h⟩
          cases o4 with | none => simp at h | some stored_vm =>
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          by_cases csg : stored_vm.generation != rec.generation; · simp [csg] at h
          simp only [csg, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          cases hNs : rec.net_slot with
          | none => simp only [hNs] at h; cases Result.ok_injective h
          | some _ =>
            simp only [hNs] at h
            rcases bind_eq_ok h with ⟨o5, _, h⟩
            cases o5 with | none => simp at h | some _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases if_not_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
            rw [world_clone_eq, bind_tc_ok] at h
            rcases bind_eq_ok h with ⟨wN, hPV, hRet⟩
            rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
            exact ⟨put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV, fun _ => hCurVm⟩
  · rw [hNotTerm] at hTermT; cases hTermT

private theorem handle_worker_freeze_vm_idx
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64) (vm : CoreVmId)
    (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .FreezeVm sb ep gen vm)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec))
    (hIdx : AllSandboxVmsIndexed w sb) :
    AllSandboxVmsIndexed dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    exact absurd h (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩
        cases b with | true => simp at hLC | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hLC
      rcases bind_eq_ok hLC with ⟨rI, hI, hLC⟩
      rw [Option.some.inj (Result.ok_injective hLC)] at hI
      unfold worker.late_capture.record_inner at hI
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨o0, _, hI⟩; cases o0 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some log0 =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      cases hor : log0.origin with | Maintenance _ => simp only [hor] at hI; cases Result.ok_injective hI | Operation _ =>
      simp only [hor] at hI
      rcases bind_eq_ok hI with ⟨o1, _, hI⟩; cases o1 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some pl0 =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      cases hOp0 : row.current_operation with | none => simp [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some _ =>
      simp only [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      by_cases cpg0 : pl0.generation != row.generation; · simp [cpg0] at hI
      simp only [cpg0, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_not_err_eq_ok hI with ⟨_, hI⟩
      unfold worker.late_capture.freeze at hI
      simp only [Command.sandbox, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨oVm, _, hI⟩; cases oVm with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some vmRec =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      cases hc1 : (vmRec.generation != gen) with
      | true => simp only [hc1, ↓reduceIte] at hI; cases Result.ok_injective hI
      | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hI
      cases hc2 : (gen != pl0.generation) with
      | true => simp only [hc2, ↓reduceIte] at hI; cases Result.ok_injective hI
      | false =>
      simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rw [world_clone_eq, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨wN, hPV, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨o4, _, h⟩
      rcases bind_eq_ok h with ⟨b6, _, h⟩
      cases b6 with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      by_cases ce : ep != record.epoch; · simp [ce] at h
      simp only [ce, ↓reduceIte] at h
      by_cases cg : gen != record.generation; · simp [cg] at h
      simp only [cg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨o5, _, h⟩
      cases o5 with | none => simp at h | some stored_vm =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases csg : stored_vm.generation != record.generation; · simp [csg] at h
      simp only [csg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hPV, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV

private theorem handle_worker_seal_snapshot_vi
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (vm : CoreVmId) (ws : FsId) (snap : CoreSnapshotId) (man : SnapshotManifestRef)
    (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .SealSnapshot sb ep gen vm ws snap man)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    VmIndexesPreserved w dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    exact absurd h (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some r =>
      have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
      subst hrEq
      unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩
        cases b with | true => simp at hLC | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hLC
      rcases bind_eq_ok hLC with ⟨rI, hI, hLC⟩
      rw [Option.some.inj (Result.ok_injective hLC)] at hI
      unfold worker.late_capture.record_inner at hI
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨o0, _, hI⟩; cases o0 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some log0 =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      cases hor : log0.origin with | Maintenance _ => simp only [hor] at hI; cases Result.ok_injective hI | Operation _ =>
      simp only [hor] at hI
      rcases bind_eq_ok hI with ⟨o1, _, hI⟩; cases o1 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some pl0 =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      cases hOp0 : row.current_operation with | none => simp [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some _ =>
      simp only [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      by_cases cpg0 : pl0.generation != row.generation; · simp [cpg0] at hI
      simp only [cpg0, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_not_err_eq_ok hI with ⟨_, hI⟩
      unfold worker.late_capture.seal at hI
      simp only [Command.sandbox, bind_tc_ok] at hI
      cases hcg0 : (gen != pl0.generation) with
      | true => simp only [hcg0, ↓reduceIte] at hI; cases Result.ok_injective hI
      | false =>
      simp only [hcg0, Bool.false_eq_true, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩
      rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨oVm, _, hI⟩; cases oVm with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some vmRec =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      cases hvg : (vmRec.generation != gen) with
      | true => simp only [hvg, ↓reduceIte] at hI; cases Result.ok_injective hI
      | false =>
      simp only [hvg, Bool.false_eq_true, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rw [world_clone_eq, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨wN, hPS, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact (put_snapshot_preserves_vm_indexes w wN sb snap _ hPS).1
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some record =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases ce : ep != record.epoch; · simp [ce] at h
      simp only [ce, ↓reduceIte] at h
      by_cases cg : gen != record.generation; · simp [cg] at h
      simp only [cg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨rP, _, h⟩
      cases rP with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok p =>
      rcases p with ⟨key, plan⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases cpe : plan.epoch != record.epoch; · simp [cpe] at h
      simp only [cpe, ↓reduceIte] at h
      by_cases cpg : plan.generation != record.generation; · simp [cpg] at h
      simp only [cpg, ↓reduceIte] at h
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨o4, _, h⟩
      cases o4 with | none => simp at h | some stored_vm =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases csg : stored_vm.generation != record.generation; · simp [csg] at h
      simp only [csg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rw [world_clone_eq, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨wN, hPS, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact (put_snapshot_preserves_vm_indexes w wN sb snap _ hPS).1

private theorem handle_worker_commit_snapshot_vi
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (snap : CoreSnapshotId) (man : SnapshotManifestRef) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .CommitSnapshot sb ep gen snap man)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    VmIndexesPreserved w dec.next sb := by
  unfold worker.handle_worker at h
  -- Unfold pause_stop.record and pause_stop.execute directly
  rcases bind_eq_ok h with ⟨oPR, hRecPR, h⟩
  unfold worker.pause_stop.record at hRecPR
  simp only [EffectId.command, hCmd, bind_tc_ok] at hRecPR
  rcases bind_eq_ok hRecPR with ⟨r, hPR, hRecPR⟩
  rw [← Result.ok_injective hRecPR] at h
  simp only at h
  have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
  subst hrEq
  unfold worker.pause_stop.execute at hPR
  simp only [hCmd, command_clone_eq, bind_tc_ok] at hPR
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨oC, hLC, hPR⟩
  cases oC with
  | some rLC =>
    have hrLCEq : rLC = core.result.Result.Ok dec := Result.ok_injective hPR
    subst hrLCEq
    unfold worker.late_capture.record at hLC
    simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
    rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
    cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
    cases ht : row.terminal with
    | false => simp [ht] at hLC
    | true =>
      simp only [ht, ↓reduceIte] at hLC
      rcases bind_eq_ok hLC with ⟨b, _, hLC⟩
      cases b with | true => simp at hLC | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hLC
      rcases bind_eq_ok hLC with ⟨rI, hI, hLC⟩
      rw [Option.some.inj (Result.ok_injective hLC)] at hI
      unfold worker.late_capture.record_inner at hI
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨o0, _, hI⟩; cases o0 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some log0 =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      cases hor : log0.origin with | Maintenance _ => simp only [hor] at hI; cases Result.ok_injective hI | Operation _ =>
      simp only [hor] at hI
      rcases bind_eq_ok hI with ⟨o1, _, hI⟩; cases o1 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some pl0 =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      cases hOp0 : row.current_operation with | none => simp [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some _ =>
      simp only [hOp0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      by_cases cpg0 : pl0.generation != row.generation; · simp [cpg0] at hI
      simp only [cpg0, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_not_err_eq_ok hI with ⟨_, hI⟩
      unfold worker.late_capture.commit at hI
      simp only [Command.sandbox, bind_tc_ok] at hI
      cases hcg0 : (gen != pl0.generation) with
      | true => simp only [hcg0, ↓reduceIte] at hI; cases Result.ok_injective hI
      | false =>
      simp only [hcg0, Bool.false_eq_true, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨oSn, _, hI⟩; cases oSn with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some snRec =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      cases hsg : (snRec.source_generation != gen) with
      | true => simp only [hsg, ↓reduceIte] at hI; cases Result.ok_injective hI
      | false =>
      simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rcases bind_eq_ok hI with ⟨_, _, hI⟩; rcases if_err_eq_ok hI with ⟨_, hI⟩
      rw [world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩
      rcases bind_eq_ok hI with ⟨r1, _, hI⟩
      cases r1 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hI | some _ =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hI
      rcases bind_eq_ok hI with ⟨_, _, hI⟩
      rcases bind_eq_ok hI with ⟨wN, hPS, hRet⟩
      rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
      exact (put_snapshot_preserves_vm_indexes _ wN sb snap _ hPS).1
  | none =>
      unfold worker.pause_stop.commit_snapshot at hPR
      rcases bind_eq_ok hPR with ⟨oSn, _, hPR⟩; cases oSn with | none => simp at hPR | some snapRec =>
      rcases bind_eq_ok hPR with ⟨oSb, _, hPR⟩; cases oSb with | none => simp at hPR | some record =>
      by_cases ce : ep != record.epoch; · simp [ce] at hPR
      simp only [ce, ↓reduceIte] at hPR
      by_cases cg : gen != record.generation; · simp [cg] at hPR
      simp only [cg, ↓reduceIte] at hPR
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      cases hVm : record.current_vm with | none => simp only [hVm] at hPR; cases Result.ok_injective hPR | some _ =>
      simp only [hVm] at hPR
      cases hcsg : (snapRec.source_generation != record.generation) with
      | true => simp only [hcsg, ↓reduceIte] at hPR; cases Result.ok_injective hPR
      | false =>
      simp only [hcsg, Bool.false_eq_true, ↓reduceIte] at hPR
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      rcases bind_eq_ok hPR with ⟨rP, _, hPR⟩
      cases rP with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hPR | Ok p =>
      rcases p with ⟨key, plan⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hPR
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
      rcases bind_eq_ok hPR with ⟨o3, _, hPR⟩
      cases o3 with | none => simp at hPR | some _ =>
      simp only [world_clone_eq, operation_plan_clone_eq, bind_tc_ok] at hPR
      rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
      rcases bind_eq_ok hPR with ⟨w1, hPS, hPR⟩
      have hVi1 := (put_snapshot_preserves_vm_indexes _ w1 sb snap _ hPS).1
      rcases bind_eq_ok hPR with ⟨b7, _, hPR⟩
      cases b7 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hPR
        rw [← core.result.Result.Ok.inj (Result.ok_injective hPR)]
        exact hVi1
      | true =>
        simp only [↓reduceIte] at hPR
        rcases bind_eq_ok hPR with ⟨w2, hEnq, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        have hE := enqueue_preserves_ri w1 w2 _ hEnq
        intro idx hIdx
        rw [hE]
        exact hVi1 idx hIdx


private theorem handle_worker_stop_vm_idx
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (vm : CoreVmId) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .StopVm sb ep gen vm)
    (hIdx : AllSandboxVmsIndexed w sb)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    AllSandboxVmsIndexed dec.next sb := by
  unfold worker.handle_worker at h
  rcases bind_eq_ok h with ⟨oPR, hRecPR, h⟩
  unfold worker.pause_stop.record at hRecPR
  simp only [EffectId.command, hCmd, bind_tc_ok] at hRecPR
  rcases bind_eq_ok hRecPR with ⟨r, hPR, hRecPR⟩
  rw [← Result.ok_injective hRecPR] at h
  simp only at h
  have hrEq : r = core.result.Result.Ok dec := Result.ok_injective h
  subst hrEq
  unfold worker.pause_stop.execute at hPR
  simp only [hCmd, command_clone_eq, bind_tc_ok] at hPR
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨oC, hLC, hPR⟩
  cases oC with
  | some _ =>
    exfalso; unfold worker.late_capture.record at hLC
    simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
    rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
    cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
    cases ht : row.terminal with
    | false => simp [ht] at hLC
    | true =>
      simp only [ht, ↓reduceIte] at hLC
      rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
  | none =>
  simp only at hPR
  unfold worker.pause_stop.stop_vm at hPR
  rcases bind_eq_ok hPR with ⟨oSb, _, hPR⟩; cases oSb with | none => simp at hPR | some record =>
  rcases bind_eq_ok hPR with ⟨oVm, _, hPR⟩; cases oVm with | none => simp at hPR | some stored_vm =>
  by_cases ce : ep != record.epoch; · simp [ce] at hPR
  simp only [ce, ↓reduceIte] at hPR
  by_cases cg : gen != stored_vm.generation; · simp [cg] at hPR
  simp only [cg, ↓reduceIte] at hPR
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
  rcases bind_eq_ok hPR with ⟨b2, _, hPR⟩
  cases b2 with
  | true =>
    simp only [↓reduceIte] at hPR
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    by_cases ct : record.terminal; · simp [ct] at hPR
    simp only [ct, ↓reduceIte] at hPR
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨rP, _, hPR⟩
    cases rP with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at hPR | Ok p =>
    rcases p with ⟨_, plan⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at hPR
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
    cases hTs : plan.target_snapshot with | none => simp [hTs] at hPR | some _ =>
    simp only [hTs] at hPR
    rcases bind_eq_ok hPR with ⟨oSn, _, hPR⟩; cases oSn with | none => simp at hPR | some snRec =>
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    by_cases csg : snRec.source_generation != record.generation; · simp [csg] at hPR
    simp only [csg, ↓reduceIte] at hPR
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
    simp only [world_clone_eq, bind_tc_ok] at hPR
    rcases bind_eq_ok hPR with ⟨wN, hPV, hRet⟩
    rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
    exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPR
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
    rcases if_not_err_eq_ok hPR with ⟨_, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩
    rcases bind_eq_ok hPR with ⟨_, _, hPR⟩; rcases if_err_eq_ok hPR with ⟨_, hPR⟩
    simp only [world_clone_eq, bind_tc_ok] at hPR
    rcases bind_eq_ok hPR with ⟨wN, hPV, hRet⟩
    rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
    exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV

private theorem handle_worker_abort_prepare_aux
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (ep gen : Std.U64)
    (vm : CoreVmId) (slot : CoreNetSlotId) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .AbortPrepare sb ep gen vm slot)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec))
    (hIdx : AllSandboxVmsIndexed w sb) :
    store.Store.get VmId.Insts.CoreCmpPartialEqVmId w.vms vm = ok none ∧
    AllSandboxVmsIndexed dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    exact absurd h (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso; unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some record =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨r1, _, h⟩
      cases r1 with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok p =>
      rcases p with ⟨key, plan⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨r2, _, h⟩
      cases r2 with | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases if_not_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨b6, _, h⟩
      have hExtract : ∀ (b : Bool) (c : Result Bool)
          (tail : Result (core.result.Result worker.WorkerDecision worker.WorkerReject)),
          (if b = true then do let b7 ← c; if b7 = true then ok (core.result.Result.Err worker.WorkerReject.WrongPhase) else tail else tail)
            = ok (core.result.Result.Ok dec) →
          tail = ok (core.result.Result.Ok dec) := by
        intro b c tail ht; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at ht; exact ht
        · simp only [↓reduceIte] at ht; rcases bind_eq_ok ht with ⟨_, _, ht⟩; rcases if_err_eq_ok ht with ⟨_, ht⟩; exact ht
      have h := hExtract b6 _ _ h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
      by_cases ce : ep != record.epoch; · simp [ce] at h
      simp only [ce, ↓reduceIte] at h
      by_cases cg : gen != record.generation; · simp [cg] at h
      simp only [cg, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      by_cases cpe : plan.epoch != ep; · simp [cpe] at h
      simp only [cpe, ↓reduceIte] at h
      by_cases cpg : plan.generation != gen; · simp [cpg] at h
      simp only [cpg, ↓reduceIte] at h
      cases hSeal : plan.sealed with
      | true =>
        simp only [hSeal, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        rcases bind_eq_ok h with ⟨b15, hb15, h⟩; rcases if_err_eq_ok h with ⟨hb15F, h⟩
        rw [hb15F] at hb15
        have hNone := store_contains_key_false_iff_get_none
          VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq w.vms vm hb15
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        refine ⟨hNone, ?_⟩
        rcases bind_eq_ok h with ⟨b17, _, h⟩
        cases b17
        · simp only [Bool.false_eq_true, ↓reduceIte, world_clone_eq, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨w1, hPV, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨w2, hPS, hRet⟩
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          have hIdx1 := put_vm_preserves_all_indexed w w1 vm _ sb hIdx hPV
          rcases put_slot_preserves_vm_indexes w1 w2 sb slot _ hPS with ⟨hSub, hV2⟩
          exact all_indexed_of_vms_eq_and_subset w1 w2 sb hIdx1 hV2 hSub
        · simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
          simp only [world_clone_eq, bind_tc_ok] at h
          rcases bind_eq_ok h with ⟨w1, hPV, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨w2, hPS, hRet⟩
          rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
          have hIdx1 := put_vm_preserves_all_indexed w w1 vm _ sb hIdx hPV
          rcases put_slot_preserves_vm_indexes w1 w2 sb slot _ hPS with ⟨hSub, hV2⟩
          exact all_indexed_of_vms_eq_and_subset w1 w2 sb hIdx1 hV2 hSub
      | false =>
        simp only [hSeal, Bool.false_eq_true, ↓reduceIte] at h
        cases Result.ok_injective h

private theorem handle_worker_cleanup_vm_stopped
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (gen : Std.U64) (vm : CoreVmId)
    (stored : CoreVm) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .CleanupVm sb gen vm)
    (hGet : store.Store.get VmId.Insts.CoreCmpPartialEqVmId w.vms vm = ok (some stored))
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    stored.status = .Stopped := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    exact absurd h (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso; unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, hG3, h⟩
      cases o3 with | none => simp at h | some st =>
      have hStEq := store_get_some_unique _ w.vms vm st stored hG3 hGet
      subst st
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hcg : (stored.generation != gen) with
      | true => rw [hcg] at h; simp at h
      | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨b6, hb6, h⟩; rcases if_err_eq_ok h with ⟨hb6F, h⟩
      rw [hb6F] at hb6
      cases hS : stored.status <;> simp [hS, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        VmStatus.Insts.CoreCmpPartialEqVmStatus.eq, VmStatus.read_discriminant] at hb6
      rfl

private theorem handle_worker_cleanup_vm_idx
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (gen : Std.U64) (vm : CoreVmId)
    (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .CleanupVm sb gen vm)
    (hIdx : AllSandboxVmsIndexed w sb)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    AllSandboxVmsIndexed dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    exact absurd h (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso; unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some stored =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hcg : (stored.generation != gen) with
      | true => rw [hcg] at h; simp at h
      | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      rcases bind_eq_ok h with ⟨o4, _, h⟩
      cases o4 with
      | none =>
        simp only [world_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨wN, hPV, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        simp only [world_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨wN, hPV, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        exact put_vm_preserves_all_indexed w wN vm _ sb hIdx hPV

private theorem handle_worker_cleanup_slot_vi
    (w : CoreWorld) (id : CoreEffectId) (sb : CoreSandboxId) (gen : Std.U64)
    (slot : CoreNetSlotId) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .CleanupSlot sb gen slot)
    (h : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    VmIndexesPreserved w dec.next sb := by
  unfold worker.handle_worker at h
  have hPNone : worker.pause_stop.record w id = ok none := by
    simp [worker.pause_stop.record, EffectId.command, hCmd]
  rw [hPNone, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rw [hCmd, command_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_not_err_eq_ok h with ⟨_, h⟩
  rcases bind_eq_ok h with ⟨bAb, _, h⟩
  cases bAb with
  | true =>
    simp only [↓reduceIte] at h
    unfold terminal.record_late_startup at h
    rcases bind_eq_ok h with ⟨bCur, _, h⟩
    cases bCur with | false => simp at h | true =>
    simp only [↓reduceIte, EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at h
    rcases bind_eq_ok h with ⟨oR, _, h⟩
    cases oR with | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h | some _ =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, world_clone_eq, bind_tc_ok] at h
    exact absurd h (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨oLC, hLC, h⟩
    cases oLC with
    | some _ =>
      exfalso; unfold worker.late_capture.record at hLC
      simp only [EffectId.command, hCmd, Command.sandbox, bind_tc_ok] at hLC
      rcases bind_eq_ok hLC with ⟨oR, _, hLC⟩
      cases oR with | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at hLC | some row =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok] at hLC
      cases ht : row.terminal with
      | false => simp [ht] at hLC
      | true =>
        simp only [ht, ↓reduceIte] at hLC
        rcases bind_eq_ok hLC with ⟨b, _, hLC⟩; cases b <;> simp at hLC
    | none =>
      rcases bind_eq_ok h with ⟨o3, _, h⟩
      cases o3 with | none => simp at h | some stored =>
      rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
      cases hcg : (stored.generation != gen) with
      | true => simp [hcg] at h
      | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at h
      cases hre : stored.reclaimed with
      | true =>
        simp only [hre, ↓reduceIte] at h
        split at h <;> cases Result.ok_injective h
      | false =>
      simp only [hre, Bool.false_eq_true, ↓reduceIte] at h
      cases hac : stored.active with
      | true => simp only [hac, ↓reduceIte] at h; cases Result.ok_injective h
      | false =>
      simp only [hac, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨o4, _, h⟩
      cases o4 with
      | none =>
        simp only [world_clone_eq, net_slot_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨wN, hPS, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        exact (put_slot_preserves_vm_indexes w wN sb slot _ hPS).1
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩; rcases if_err_eq_ok h with ⟨_, h⟩
        simp only [world_clone_eq, net_slot_clone_eq, bind_tc_ok] at h
        rcases bind_eq_ok h with ⟨wN, hPS, hRet⟩
        rw [← core.result.Result.Ok.inj (Result.ok_injective hRet)]
        exact (put_slot_preserves_vm_indexes w wN sb slot _ hPS).1

end ExtractedPreservationHelpers

/-! ## Concrete System State & Abstraction Function -/

/-- Concrete cross-module system state bundling real Aeneas-extracted Rust state structures
from V4 (`SandboxControllerCore` incl. `promote`), V5/V8 (`SandproofControllerService`),
V1 (`SandproofCenterCore`), V2 (`SandproofCenterStore`), and V6 (`SandboxRuntime`) witness fields. -/
structure ConcreteWorld where
  -- Host controller state (V4 + Promote)
  coreWorld : CoreWorld
  sandboxId : CoreSandboxId
  record : CoreSandboxRecord
  handoff : Option CoreCaptureHandoff
  promote : CorePromoteRecord
  -- Service state (V5 / V8)
  claim : SvcRestoreClaim
  retirement : Option SvcMaterialRetirementState
  materialRelease : SvcMaterialReleaseFacts
  drainPending : Bool
  routesDropped : Bool
  loadPaused : Bool
  openPins : Nat
  materialPhase : MaterialPhase
  successorAdopted : Bool
  -- Center state (V1 / V2)
  sessionPhase : CenterSessionPhase
  centerVersion : Nat
  centerFenced : Bool
  durableVersion : Nat
  crashed : Bool
  expectedEndAtMs : Std.U64
  unloadedEndAtMs : Std.U64
  -- Runtime & user data witness fields (V6)
  dataDigest : Nat
  sealedDigest : Option Nat

/-- Abstraction mapping from concrete `ConcreteWorld` to abstract `KernelPhase`,
using the real executing VM list from `w.coreWorld.vms` and real `original_continuation`. -/
def abstractPhase (w : ConcreteWorld) : KernelPhase :=
  match w.record.phase with
  | .Running => .Running
  | .Pausing =>
    if (executingVmsFor w.coreWorld w.sandboxId).isEmpty then .Frozen
    else if (w.handoff.bind (·.original_continuation)).isSome then .Running
    else .Pausing
  | .Paused => .Paused
  | .Starting =>
    if (executingVmsFor w.coreWorld w.sandboxId).isEmpty then .Resuming
    else .Running
  | .Revoking => .Revoking
  | .Destroyed => .Terminated

/-- Abstraction mapping from concrete Rust `PromoteState` to abstract `PromotePhase`. -/
def abstractPromotePhase : CorePromoteState → PromotePhase
  | .Idle => .Idle
  | .WinnerPinned => .WinnerPinned
  | .Mode1Applying => .Mode1Applying
  | .Mode1Committed => .Mode1Committed
  | .Settled => .Settled

/-- Abstraction mapping from `ConcreteWorld` to `Proofs.Models.LifecycleKernel.KernelState`.
`activeVms` is projected solely from `w.coreWorld.vms` via `executingVmsFor`. -/
def abstractState (w : ConcreteWorld) : KernelState where
  phase := abstractPhase w
  activeVms := executingVmsFor w.coreWorld w.sandboxId
  dataDigest := w.dataDigest
  savedCapture := w.record.durable_snapshot.map (fun rs => rs.snapshot.val)
  savedDigest := w.sealedDigest
  captureBarrier := if w.claim.activation.isSome then .MayHaveExecuted else .NeverActivated
  materialPhase := w.materialPhase
  openPins := w.openPins
  successorAdopted := w.successorAdopted
  centerVersion := w.centerVersion
  durableVersion := w.durableVersion
  crashed := w.crashed
  promotePhase := abstractPromotePhase w.promote.state
  winnerPinnedMode2 := w.promote.winner_pinned_mode2
  mode1PromoteDurable := w.promote.mode1_durable

/-! ## Cross-Module Concrete Safety Invariant -/

/-- Cross-module concrete invariant binding `w.record`, `w.handoff`, `w.crashed`, and
`executingVmsFor w.coreWorld w.sandboxId` directly to `w.coreWorld`, alongside V1/V2/V5/V6/V8
and cross-layer `Promote` coherence. -/
def ConcreteInv (w : ConcreteWorld) : Prop :=
  Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    w.coreWorld.sandboxes w.sandboxId = ok (some w.record) ∧
  StoreKeysUnique w.coreWorld.sandboxes ∧
  StoreKeysUnique w.coreWorld.vms ∧
  AllSandboxVmsIndexed w.coreWorld w.sandboxId ∧
  (∀ vmId vm,
    w.record.current_vm = some vmId →
    Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      w.coreWorld.vms vmId = ok (some vm) →
    vm.sandbox = w.sandboxId) ∧
  Extracted.SandboxControllerCore.transition.current_capture w.coreWorld w.sandboxId w.record =
    ok w.handoff ∧
  w.coreWorld.controller_up = !w.crashed ∧
  (∀ h, w.handoff = some h → h.eligibility = .Capturing → h.original_continuation = none) ∧
  (w.record.phase = .Running →
    (∃ vm, w.record.current_vm = some vm ∧ executingVmsFor w.coreWorld w.sandboxId = [vm.val]) ∧
    w.record.terminal = false ∧
    w.sessionPhase = .Running) ∧
  (w.record.phase = .Pausing →
    (∃ vm, w.record.current_vm = some vm ∧
      (executingVmsFor w.coreWorld w.sandboxId = [vm.val] ∨
       executingVmsFor w.coreWorld w.sandboxId = [])) ∧
    w.record.terminal = false ∧
    w.sessionPhase = .Unloading ∧
    (∀ op, w.record.current_operation = some op → op.kind = .Pause → op.epoch = w.record.epoch)) ∧
  (w.record.phase = .Paused →
    w.record.durable_snapshot.isSome = true ∧
    w.sealedDigest = some w.dataDigest ∧
    w.record.current_vm = none ∧
    executingVmsFor w.coreWorld w.sandboxId = [] ∧
    w.record.terminal = false ∧
    w.materialPhase ≠ .Settled ∧
    (w.crashed = false → w.routesDropped = true) ∧
    (∃ h, w.handoff = some h ∧ h.commit = .Registered) ∧
    w.unloadedEndAtMs = w.expectedEndAtMs ∧
    w.sessionPhase = .Unloaded ∧
    w.claim.activation = none) ∧
  (w.record.phase = .Starting →
    w.record.durable_snapshot.isSome = true ∧
    w.sealedDigest = some w.dataDigest ∧
    w.record.terminal = false ∧
    w.materialPhase ≠ .Settled ∧
    w.loadPaused = true ∧
    w.sessionPhase = .Resuming ∧
    w.claim.material_use = true ∧
    ((executingVmsFor w.coreWorld w.sandboxId = [] ∧ w.claim.activation = none) ∨
     (∃ vm, w.record.current_vm = some vm ∧
       executingVmsFor w.coreWorld w.sandboxId = [vm.val] ∧
       w.claim.activation.isSome = true))) ∧
  (w.record.phase = .Revoking →
    (executingVmsFor w.coreWorld w.sandboxId).length ≤ 1 ∧
    w.record.terminal = true ∧
    w.sessionPhase = .Terminating) ∧
  (w.record.phase = .Destroyed →
    executingVmsFor w.coreWorld w.sandboxId = [] ∧
    w.record.terminal = true ∧
    w.sessionPhase = .Cleaned) ∧
  (∀ (act : SvcWorkAction),
    w.claim.activation = some act →
    w.claim.material_use = true →
    ∀ (other : SvcWorkAction) (s' : SvcSandboxId) (e' g' : Std.U64) (v' : SvcVmId),
      other.command.logical.command = .ActivateVm s' e' g' v' →
      act ≠ other →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.decide_activation_claim
        w.claim other = ok .Reject) ∧
  (w.materialPhase = .Settled →
    w.openPins = 0 ∧
    w.record.phase ≠ .Paused ∧
    w.record.phase ≠ .Starting ∧
    (w.successorAdopted = true ∨ w.record.phase = .Destroyed)) ∧
  (w.crashed = false → w.centerFenced = false ∧ w.centerVersion = w.durableVersion) ∧
  (Extracted.SandboxControllerCore.promote.promote_winner_recoverable w.promote = ok true) ∧
  ((w.promote.state = .WinnerPinned ∨ w.promote.state = .Mode1Applying) →
    w.promote.mode1_durable = false)

/-! ## Pure Core Transition System (`ConcreteCoreStep` / `ConcreteCoreStar`) -/

/-- Concrete core transition relation calling all 7 top-level `sandbox_controller_core`
dispatchers plus `promote`, `data_drain`, `full_capture`, `restore_claim`, `retirement`,
`center_core`, `center_store`, and `sandbox_runtime` guards. -/
inductive ConcreteCoreStep : ConcreteWorld → ConcreteWorld → Prop where
  | writeData (w : ConcreteWorld) (vm : CoreVmId) (newDigest : Nat) :
      w.crashed = false →
      w.record.phase = .Running →
      executingVmsFor w.coreWorld w.sandboxId = [vm.val] →
      ConcreteCoreStep w { w with dataDigest := newDigest }

  | requestPause (w : ConcreteWorld) (req : CorePauseRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) :
      w.crashed = false →
      req.sandbox = w.sandboxId →
      Extracted.SandboxControllerCore.request.handle w.coreWorld (.Pause req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture dec.next w.sandboxId nextRec =
        ok nextHandoff →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          drainPending := true
          routesDropped := false
          sessionPhase := .Unloading }

  | requestCompensatePause (w : ConcreteWorld) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) :
      w.crashed = false →
      req.sandbox = w.sandboxId →
      w.record.current_operation = some op →
      op.kind = .Pause →
      Extracted.SandboxControllerCore.request.handle w.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture dec.next w.sandboxId nextRec =
        ok nextHandoff →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff }

  | requestCompensateNonPause (w : ConcreteWorld) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision) (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      req.sandbox = w.sandboxId →
      w.record.current_operation = some op →
      op.kind ≠ .Pause →
      Extracted.SandboxControllerCore.request.handle w.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := none
          drainPending := false
          sessionPhase := .Terminating }

  | requestResume (w : ConcreteWorld) (req : CoreResumeRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (capSrc : CoreRestoreSource)
      (resumeReq : SvcResumeRequest) (targetSnap : Option SvcRestoreSource)
      (terminating hasUnloaded nodeReachable : Bool)
      (sampled endAt maxEnd nowMs : Std.U64) (opCount opsLimit : Std.Usize)
      (resumeVm clockRt netEmpty : Bool) :
      w.crashed = false →
      req.sandbox = w.sandboxId →
      w.record.durable_snapshot = some capSrc →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.permits_resume_claim
        w.claim resumeReq (toSvcRecord w.record) targetSnap = ok true →
      Extracted.SandproofCenterCore.lifecycle.resume.permits_resume_admission
        w.sessionPhase terminating hasUnloaded sampled endAt maxEnd nowMs
        nodeReachable opCount opsLimit = ok (core.result.Result.Ok ()) →
      Extracted.SandboxRuntime.linux.snapshot_restore.load_request_paused_only
        resumeVm clockRt netEmpty = ok true →
      Extracted.SandboxControllerCore.request.handle w.coreWorld (.Resume req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := none
          loadPaused := !resumeVm
          sessionPhase := if terminating then .Terminating else .Resuming }

  | requestKill (w : ConcreteWorld) (req : CoreKillRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      req.sandbox = w.sandboxId →
      Extracted.SandboxControllerCore.request.handle w.coreWorld (.Kill req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := none
          drainPending := false
          sessionPhase := .Terminating }

  | schedulerStep (w : ConcreteWorld) (input : CoreSchedulerInput) (dec : CoreRequestDecision) :
      w.crashed = false →
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w.coreWorld input =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | effectStep (w : ConcreteWorld) (input : CoreEffectInput) (dec : CoreEffectDecision)
      (nextHandoff : Option CoreCaptureHandoff) :
      w.crashed = false →
      Extracted.SandboxControllerCore.effect.handle_effect w.coreWorld input =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture dec.next w.sandboxId w.record =
        ok nextHandoff →
      ConcreteCoreStep w { w with coreWorld := dec.next, handoff := nextHandoff }

  | workerInstallFence (w : ConcreteWorld) (id : CoreEffectId) (ep : Std.U64) (term : Bool)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      id.logical.command = .InstallFence w.sandboxId ep term →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w { w with coreWorld := dec.next, record := nextRec }

  | workerPrepareVm (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (src : Option CoreRestoreSource)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      id.logical.command = .PrepareVm w.sandboxId ep gen vm slot src →
      (w.record.phase = .Starting → w.claim.activation = none) →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w { w with coreWorld := dec.next, record := nextRec }

  | workerConfigureNetwork (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (policy : CoreNetworkPolicy)
      (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .ConfigureNetwork w.sandboxId ep gen vm slot policy →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | workerApplyFilePolicy (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (ws : CoreFsId) (policy : CoreFilePolicyRef) (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .ApplyFilePolicy w.sandboxId ep gen ws policy →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | workerFreezeVm (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .FreezeVm w.sandboxId ep gen vm →
      (w.record.phase = .Pausing → w.handoff.bind (·.original_continuation) = none) →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | workerSealSnapshot (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (ws : CoreFsId) (snap : CoreSnapshotId) (man : CoreManifestRef)
      (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .SealSnapshot w.sandboxId ep gen vm ws snap man →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | workerCommitSnapshot (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (snap : CoreSnapshotId) (man : CoreManifestRef) (dec : CoreWorkerDecision)
      (nextHandoff : Option CoreCaptureHandoff) :
      w.crashed = false →
      id.logical.command = .CommitSnapshot w.sandboxId ep gen snap man →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture dec.next w.sandboxId w.record =
        ok nextHandoff →
      ConcreteCoreStep w { w with coreWorld := dec.next, handoff := nextHandoff }

  | workerActivateResumeVm (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (newVm : CoreVmId) (dec : CoreWorkerDecision)
      (capSrc : CoreRestoreSource) (restoredDigest : Nat)
      (action : SvcWorkAction) (s : SvcSandboxId) (e g : Std.U64) :
      w.crashed = false →
      w.record.phase = .Starting →
      w.record.durable_snapshot = some capSrc →
      w.sealedDigest = some restoredDigest →
      id.logical.command = .ActivateVm w.sandboxId ep gen newVm →
      action.command.logical.command = .ActivateVm s e g newVm →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.decide_activation_claim
        w.claim action = ok .RecordNew →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          claim := { w.claim with activation := some action }
          dataDigest := restoredDigest }

  | workerActivateContinueVm (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) :
      w.crashed = false →
      w.record.phase = .Pausing →
      id.logical.command = .ActivateVm w.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | workerStopVm (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .StopVm w.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | workerCleanup (w : ConcreteWorld) (id : CoreEffectId) (dec : CoreWorkerDecision) :
      w.crashed = false →
      ((∃ ep gen vm slot, id.logical.command = .AbortPrepare w.sandboxId ep gen vm slot) ∨
       (∃ gen vm, id.logical.command = .CleanupVm w.sandboxId gen vm) ∨
       (∃ gen slot, id.logical.command = .CleanupSlot w.sandboxId gen slot)) →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | prepareOriginalContinue (w : ConcreteWorld) (id : CoreOriginalContinueIdentity)
      (receipt : CoreCaptureWorkEndReceipt) (dec : CoreCaptureDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) :
      w.crashed = false →
      id.key.sandbox = w.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.prepare_original_continue
        w.coreWorld id receipt = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture dec.next w.sandboxId nextRec =
        ok nextHandoff →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff }

  | publishOriginalContinued (w : ConcreteWorld) (id : CoreOriginalContinueIdentity)
      (dec : CoreCaptureDecision) (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      id.key.sandbox = w.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.publish_original_continued
        w.coreWorld id = ok (core.result.Result.Ok dec) →
      (∀ led,
        Extracted.SandboxControllerCore.store.Store.get
          Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
          w.coreWorld.operations id.key = ok (some led) →
        ∀ oldRec op,
          Extracted.SandboxControllerCore.store.Store.get
            Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
            w.coreWorld.sandboxes id.key.sandbox = ok (some oldRec) →
          oldRec.current_operation = some op →
          led.operation.id = op.id ∧ led.operation.epoch = op.epoch ∧ led.operation.kind = op.kind) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          drainPending := false
          routesDropped := false
          sessionPhase := .Running }

  | publishPaused (w : ConcreteWorld) (source : CoreRestoreSource)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord)
      (nextHandoff : Option CoreCaptureHandoff)
      (watchesOk branchesOk hostOk ctxOk branchesStillOk : Bool)
      (leaseSc : Option Std.Usize) (opId : SvcOperationId) (svcPlan : SvcOperationPlan)
      (facts : CenterUnloadedFacts) (ps pm psd acc nowMs : Std.U64) :
      w.crashed = false →
      Extracted.SandproofCenterStore.store.permits_commit_start w.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandproofControllerService.application.coordinator.lifecycle_unload.decide_pre_freeze_drain
        .Pausing watchesOk leaseSc branchesOk hostOk ctxOk branchesStillOk =
        ok .ProceedToFreeze →
      Extracted.SandboxControllerCore.publication.handle_publication
        w.coreWorld (.Paused w.sandboxId source) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture dec.next w.sandboxId nextRec =
        ok nextHandoff →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded
        (toSvcRecord nextRec) opId svcPlan = ok true →
      Extracted.SandproofCenterCore.lifecycle.unloaded.unload_outcome_lifetime_valid
        (.Unloaded facts) ps w.expectedEndAtMs pm psd acc nowMs = ok true →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { w.claim with activation := none, material_use := true }
          drainPending := false
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := w.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := w.centerVersion + 1
          durableVersion := w.durableVersion + 1
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some w.dataDigest }

  | publishRunning (w : ConcreteWorld) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        w.coreWorld (.Running w.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          sessionPhase := .Running }

  | publishDestroyed (w : ConcreteWorld) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        w.coreWorld (.Destroyed w.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          sessionPhase := .Cleaned }

  | publishFailure (w : ConcreteWorld) (fk : CoreFailureKind)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        w.coreWorld (.Failed w.sandboxId fk) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          sessionPhase := .Cleaned }

  | adoptSuccessor (w : ConcreteWorld) :
      w.crashed = false →
      w.record.phase = .Running →
      ConcreteCoreStep w { w with successorAdopted := true }

  | releasePin (w : ConcreteWorld) (n : Nat) :
      w.crashed = false →
      w.openPins = n + 1 →
      ConcreteCoreStep w { w with openPins := n }

  | retireSettleMaterial (w : ConcreteWorld)
      (facts : SvcMaterialReleaseFacts) (restored writerAndCleanupClosed : Bool)
      (plan : SvcMaterialRetirementPlan) (settlement : SvcMaterialRetirementSettlement) :
      w.crashed = false →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.closure.permits_terminal_retirement
        facts restored (toSvcRecord w.record) writerAndCleanupClosed (decide (w.openPins = 0)) =
        ok true →
      ConcreteCoreStep w
        { w with
          materialPhase := .Settled
          retirement := some (.Settled plan settlement)
          materialRelease := facts }

  | crash (w : ConcreteWorld) (dec : CoreRuntimeDecision) :
      w.crashed = false →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime w.coreWorld .Crash =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          crashed := true
          centerFenced := true
          centerVersion := 0
          drainPending := false
          routesDropped := false }

  | recover (w : ConcreteWorld) (dec : CoreRuntimeDecision)
      (reconnected readOk reaffirmed : Bool) (recAction : CorePromoteRecoveryAction) :
      w.crashed = true →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime w.coreWorld .Recover =
        ok (core.result.Result.Ok dec) →
      Extracted.SandproofCenterStore.authority.recover_lifts_fence
        reconnected readOk reaffirmed = ok true →
      Extracted.SandboxControllerCore.promote.recover_promote_after_crash w.promote = ok recAction →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          crashed := false
          centerFenced := !reaffirmed
          centerVersion := w.durableVersion
          drainPending := false
          routesDropped := match w.record.phase with | .Paused => true | _ => false }

  | promotePinWinner (w : ConcreteWorld) (branchId snapId : Std.U64)
      (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase ≠ .Revoking →
      w.record.phase ≠ .Destroyed →
      w.promote.state = .Idle →
      Extracted.SandboxControllerCore.promote.begin_promote_pin_winner
        w.promote branchId snapId = ok (core.result.Result.Ok nextProm) →
      ConcreteCoreStep w { w with promote := nextProm }

  | promoteApplyMode1 (w : ConcreteWorld) (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase ≠ .Revoking →
      w.record.phase ≠ .Destroyed →
      w.promote.state = .WinnerPinned →
      Extracted.SandboxControllerCore.promote.begin_promote_mode1_apply
        w.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteCoreStep w { w with promote := nextProm }

  | promoteCommitMode1 (w : ConcreteWorld) (mode1Ver : Std.U64)
      (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase ≠ .Revoking →
      w.record.phase ≠ .Destroyed →
      w.promote.state = .Mode1Applying →
      Extracted.SandproofCenterStore.store.permits_commit_start w.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandboxControllerCore.promote.commit_promote_mode1
        w.promote mode1Ver = ok (core.result.Result.Ok nextProm) →
      ConcreteCoreStep w
        { w with
          promote := nextProm
          centerVersion := w.centerVersion + 1
          durableVersion := w.durableVersion + 1 }

  | promoteSettle (w : ConcreteWorld) (nextProm : CorePromoteRecord) :
      w.crashed = false →
      Extracted.SandboxControllerCore.promote.decide_promote_delete_mode2_winner
        w.promote.state w.promote.mode1_durable w.promote.winner_pinned_mode2 = ok true →
      Extracted.SandboxControllerCore.promote.settle_promote_delete_winner
        w.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteCoreStep w { w with promote := nextProm }

  | promoteAbortUncommitted (w : ConcreteWorld) (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase = .Destroyed →
      (w.promote.state = .WinnerPinned ∨ w.promote.state = .Mode1Applying) →
      w.promote.mode1_durable = false →
      Extracted.SandboxControllerCore.promote.promote_record_idle = ok nextProm →
      ConcreteCoreStep w { w with promote := nextProm }

/-- Reflexive-transitive multi-step execution closure of `ConcreteCoreStep`. -/
inductive ConcreteCoreStar : ConcreteWorld → ConcreteWorld → Prop where
  | refl (w : ConcreteWorld) : ConcreteCoreStar w w
  | step {w w₁ w₂ : ConcreteWorld} :
      ConcreteCoreStep w w₁ → ConcreteCoreStar w₁ w₂ → ConcreteCoreStar w w₂

/-! ## Helper Lemmas Connecting Concrete States to Abstract Kernel -/

private theorem promote_recoverable_implies_flags (rec : CorePromoteRecord)
    (hRec : Extracted.SandboxControllerCore.promote.promote_winner_recoverable rec = ok true) :
    (rec.state ≠ .Idle → rec.winner_pinned_mode2 = true ∨ rec.mode1_durable = true) ∧
    ((rec.state = .Mode1Committed ∨ rec.state = .Settled) → rec.mode1_durable = true) ∧
    ((rec.state = .WinnerPinned ∨ rec.state = .Mode1Applying) → rec.winner_pinned_mode2 = true) ∧
    (rec.state = .Mode1Committed → rec.winner_pinned_mode2 = true) := by
  have hWin := winner_recoverable_before_or_after_crash_ok
  have hEx := recover_promote_after_crash_exhaustive_ok rec
  refine ⟨fun hNe => hWin.2.2.2.2.2.1 rec hRec hNe, ?_, ?_, ?_⟩
  · intro hSt
    rcases hSt with hC | hS
    · exact hWin.2.2.2.2.2.2.2 rec hRec (Or.inl (hEx.2.2.2.1 hC))
    · exact hWin.2.2.2.2.2.2.2 rec hRec (Or.inr (hEx.2.2.2.2 hS))
  · intro hSt
    rcases hSt with hW | hA
    · exact hWin.2.2.2.2.2.2.1 rec hRec (hEx.2.1 hW)
    · exact hWin.2.2.2.2.2.2.1 rec hRec (hEx.2.2.1 hA)
  · intro hCom
    unfold Extracted.SandboxControllerCore.promote.promote_winner_recoverable at hRec
    simp only [hCom] at hRec
    cases hd : rec.mode1_durable <;> cases hp : rec.winner_pinned_mode2 <;>
      simp [hd, hp] at hRec ⊢

private theorem abstractPhase_eq_Terminated (w : ConcreteWorld)
    (h : abstractPhase w = .Terminated) :
    w.record.phase = .Destroyed := by
  unfold abstractPhase at h
  cases hp : w.record.phase with
  | Starting =>
    simp only [hp] at h; split at h <;> cases h
  | Running => simp [hp] at h
  | Pausing =>
    simp only [hp] at h
    split at h
    · cases h
    · split at h <;> cases h
  | Paused => simp [hp] at h
  | Revoking => simp [hp] at h
  | Destroyed => rfl

/-! ## Three Pure L3 Refinement & Multi-Step Trace Safety Theorems -/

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
theorem v9_refinement_abstraction_sound_ok : V9RefinementAbstractionSound := by
  intro w hInv
  rcases hInv with
    ⟨_, _, _, _, _, _, _, _, hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed,
     _, hSettled, hCoh, hProm, hPromUncom⟩
  rcases promote_recoverable_implies_flags w.promote hProm with
    ⟨hPromNe, hPromDur, hPromPin, hPromComPin⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Running ∨ Pausing → activeVms.length = 1
    intro hPhase
    cases hp : w.record.phase with
    | Running => rcases (hRun hp).1 with ⟨vm, _, hVms⟩; simp [abstractState, hVms]
    | Pausing =>
      simp only [abstractState, abstractPhase, hp] at hPhase ⊢
      rcases (hPausing hp).1 with ⟨vm, _, hVms | hNil⟩
      · simp [hVms]
      · simp [hNil] at hPhase
    | Starting =>
      simp only [abstractState, abstractPhase, hp] at hPhase ⊢
      rcases (hStarting hp).2.2.2.2.2.2.2 with ⟨hNil, _⟩ | ⟨vm, _, hVms, _⟩
      · simp [hNil] at hPhase
      · simp [hVms]
    | Paused => simp [abstractState, abstractPhase, hp] at hPhase
    | Revoking => simp [abstractState, abstractPhase, hp] at hPhase
    | Destroyed => simp [abstractState, abstractPhase, hp] at hPhase
  · -- Frozen → activeVms = []
    intro hPhase
    cases hp : w.record.phase with
    | Pausing =>
      simp only [abstractState, abstractPhase, hp] at hPhase ⊢
      split at hPhase
      · rename_i hEmp; exact List.isEmpty_iff.mp hEmp
      · split at hPhase <;> cases hPhase
    | Starting =>
      simp only [abstractState, abstractPhase, hp] at hPhase ⊢
      split at hPhase <;> cases hPhase
    | Running => simp [abstractState, abstractPhase, hp] at hPhase
    | Paused => simp [abstractState, abstractPhase, hp] at hPhase
    | Revoking => simp [abstractState, abstractPhase, hp] at hPhase
    | Destroyed => simp [abstractState, abstractPhase, hp] at hPhase
  · -- Paused
    intro hPhase
    cases hp : w.record.phase with
    | Paused =>
      rcases hPaused hp with ⟨hSnap, hDig, _, hVms, _, hNotSet, _, _, _, _, _⟩
      exact ⟨by cases hds : w.record.durable_snapshot <;> simp [abstractState, hds] at hSnap ⊢,
             by simp [abstractState, hDig],
             by simp [abstractState, hVms], by simp [abstractState, hNotSet]⟩
    | Pausing =>
      simp only [abstractState, abstractPhase, hp] at hPhase
      split at hPhase
      · cases hPhase
      · split at hPhase <;> cases hPhase
    | Starting =>
      simp only [abstractState, abstractPhase, hp] at hPhase
      split at hPhase <;> cases hPhase
    | Running => simp [abstractState, abstractPhase, hp] at hPhase
    | Revoking => simp [abstractState, abstractPhase, hp] at hPhase
    | Destroyed => simp [abstractState, abstractPhase, hp] at hPhase
  · -- Resuming
    intro hPhase
    cases hp : w.record.phase with
    | Starting =>
      simp only [abstractState, abstractPhase, hp] at hPhase ⊢
      split at hPhase
      · rename_i hEmp
        rcases hStarting hp with ⟨hSnap, hDig, _, hNotSet, _, _, _, _⟩
        exact ⟨by cases hds : w.record.durable_snapshot <;> simp [hds] at hSnap ⊢,
               hDig, List.isEmpty_iff.mp hEmp, hNotSet⟩
      · cases hPhase
    | Pausing =>
      simp only [abstractState, abstractPhase, hp] at hPhase
      split at hPhase
      · cases hPhase
      · split at hPhase <;> cases hPhase
    | Running => simp [abstractState, abstractPhase, hp] at hPhase
    | Paused => simp [abstractState, abstractPhase, hp] at hPhase
    | Revoking => simp [abstractState, abstractPhase, hp] at hPhase
    | Destroyed => simp [abstractState, abstractPhase, hp] at hPhase
  · -- promote ≠ Idle → winnerPinnedMode2 ∨ mode1PromoteDurable
    intro hNe
    have hCoreNe : w.promote.state ≠ .Idle := by
      intro hEq; apply hNe; simp [abstractState, abstractPromotePhase, hEq]
    exact hPromNe hCoreNe
  · -- activeVms.length ≤ 1
    dsimp [abstractState]
    cases hp : w.record.phase with
    | Running => rcases (hRun hp).1 with ⟨vm, _, hVms⟩; simp [hVms]
    | Pausing =>
      rcases (hPausing hp).1 with ⟨vm, _, hVms | hNil⟩
      · simp [hVms]
      · simp [hNil]
    | Paused => simp [(hPaused hp).2.2.2.1]
    | Starting =>
      rcases (hStarting hp).2.2.2.2.2.2.2 with ⟨hNil, _⟩ | ⟨vm, _, hVms, _⟩
      · simp [hNil]
      · simp [hVms]
    | Revoking => exact (hRevoking hp).1
    | Destroyed => simp [(hDestroyed hp).1]
  · -- Paused → NeverActivated
    intro hPhase
    cases hp : w.record.phase with
    | Paused => simp [abstractState, (hPaused hp).2.2.2.2.2.2.2.2.2.2]
    | Pausing =>
      simp only [abstractState, abstractPhase, hp] at hPhase
      split at hPhase
      · cases hPhase
      · split at hPhase <;> cases hPhase
    | Starting =>
      simp only [abstractState, abstractPhase, hp] at hPhase
      split at hPhase <;> cases hPhase
    | Running => simp [abstractState, abstractPhase, hp] at hPhase
    | Revoking => simp [abstractState, abstractPhase, hp] at hPhase
    | Destroyed => simp [abstractState, abstractPhase, hp] at hPhase
  · -- Resuming → NeverActivated
    intro hPhase
    cases hp : w.record.phase with
    | Starting =>
      simp only [abstractState, abstractPhase, hp] at hPhase ⊢
      split at hPhase
      · rename_i hEmp
        rcases (hStarting hp).2.2.2.2.2.2.2 with ⟨_, hNone⟩ | ⟨vm, _, hVms, _⟩
        · simp [hNone]
        · simp [hVms] at hEmp
      · cases hPhase
    | Pausing =>
      simp only [abstractState, abstractPhase, hp] at hPhase
      split at hPhase
      · cases hPhase
      · split at hPhase <;> cases hPhase
    | Running => simp [abstractState, abstractPhase, hp] at hPhase
    | Paused => simp [abstractState, abstractPhase, hp] at hPhase
    | Revoking => simp [abstractState, abstractPhase, hp] at hPhase
    | Destroyed => simp [abstractState, abstractPhase, hp] at hPhase
  · -- Terminated → activeVms = []
    intro hPhase
    have hDes := abstractPhase_eq_Terminated w hPhase
    simp [abstractState, (hDestroyed hDes).1]
  · -- SafeMaterialRetentionInv
    intro hMat
    rcases hSettled hMat with ⟨hPins, hNP, hNS, hAdopt | hDes⟩
    · refine ⟨hPins, ?_, ?_, Or.inl hAdopt⟩
      · intro hP
        cases hp : w.record.phase with
        | Paused => exact hNP hp
        | Pausing =>
          simp only [abstractState, abstractPhase, hp] at hP
          split at hP
          · cases hP
          · split at hP <;> cases hP
        | Starting =>
          simp only [abstractState, abstractPhase, hp] at hP
          split at hP <;> cases hP
        | Running => simp [abstractState, abstractPhase, hp] at hP
        | Revoking => simp [abstractState, abstractPhase, hp] at hP
        | Destroyed => simp [abstractState, abstractPhase, hp] at hP
      · intro hR
        cases hp : w.record.phase with
        | Starting => exact hNS hp
        | Pausing =>
          simp only [abstractState, abstractPhase, hp] at hR
          split at hR
          · cases hR
          · split at hR <;> cases hR
        | Running => simp [abstractState, abstractPhase, hp] at hR
        | Paused => simp [abstractState, abstractPhase, hp] at hR
        | Revoking => simp [abstractState, abstractPhase, hp] at hR
        | Destroyed => simp [abstractState, abstractPhase, hp] at hR
    · refine ⟨hPins, ?_, ?_, Or.inr (by simp [abstractState, abstractPhase, hDes])⟩
      · intro hP; simp [abstractState, abstractPhase, hDes] at hP
      · intro hR; simp [abstractState, abstractPhase, hDes] at hR
  · intro hNotCrash; exact (hCoh hNotCrash).2
  · intro hSt
    apply hPromDur
    cases hS : w.promote.state <;> simp [abstractState, abstractPromotePhase, hS] at hSt ⊢
  · intro hSt
    apply hPromPin
    cases hS : w.promote.state <;> simp [abstractState, abstractPromotePhase, hS] at hSt ⊢
  · intro hSt
    apply hPromUncom
    cases hS : w.promote.state <;> simp [abstractState, abstractPromotePhase, hS] at hSt ⊢
  · intro hSt
    apply hPromComPin
    cases hS : w.promote.state <;> simp [abstractState, abstractPromotePhase, hS] at hSt ⊢

/-- Helper grouping the 20 top-level `sandbox_controller_core` dispatcher contracts used by
`v9_refinement_core_step_simulates_kernel_ok`. -/
@[qedup.property id := "v9_refinement_dispatcher_contracts",
  uses := [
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
  ⟨handle_request_pause_contract_proof, handle_request_resume_contract_proof,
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
theorem v9_refinement_core_step_simulates_kernel_ok : V9RefinementCoreStepSimulatesKernel := by
  intro w w' hInv hStep
  rcases hInv with
    ⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
     hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed,
     hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩
  cases hStep with
  | writeData vm newDigest hNotCrash hPhase hVms =>
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing,
      (fun hP => by rw [hPhase] at hP; cases hP),
      (fun hS => by rw [hPhase] at hS; cases hS),
      hRevoking, hDestroyed, hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    exact KernelStep.writeData (abstractState w) vm.val newDigest hNotCrash
      (by simp [abstractState, abstractPhase, hPhase])
      (by simp [abstractState, hVms])

  | requestPause req dec nextRec nextHandoff hNotCrash hReqSb hHandle hNextGet hNextCap =>
    rcases handle_request_pause_contract_proof.2 w.coreWorld req dec hHandle with
      ⟨oldRec, updated, hAcc, _, hOldGet, hOldPh, _, hVmsEq, hUp, hPut,
       hUpdPh, hUpdTerm, hUpdVm, hUpdSnap, _, _, hAccOk, hCapOk, _⟩
    rw [hReqSb] at hOldGet hPut hCapOk
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    have hHandEq : nextHandoff = some hAcc := Result.ok_injective (hNextCap.symm.trans (hNextEq ▸ hCapOk))
    subst hHandEq
    have hOrigNone := accepted_orig_cont_none hAcc hAccOk
    rcases handle_request_pause_preserves_ri_and_op_epoch w.coreWorld req dec hHandle with
      ⟨hRiEq, hOpEp⟩
    rw [hReqSb] at hOpEp
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    rcases (hRun hOldPh).1 with ⟨vm, hVmEq, hExecEq⟩
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v (by dsimp at hvi; rw [hNextEq, hUpdVm] at hvi; exact hvi) (hVmsEq ▸ hv)),
      hNextCap, by simp [hUp, hNotCrash],
      (fun h hEq _ => by cases hEq; exact hOrigNone),
      (fun hR => by rw [hNextEq, hUpdPh] at hR; cases hR),
      (fun _ => ⟨⟨vm, (hNextEq ▸ hUpdVm).trans hVmEq, Or.inl (by rwa [executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq])⟩, hNextEq ▸ hUpdTerm, rfl, fun op' hOp' _ => hOpEp nextRec hNextGet op' hOp'⟩),
      (fun hP => by rw [hNextEq, hUpdPh] at hP; cases hP),
      (fun hS => by rw [hNextEq, hUpdPh] at hS; cases hS),
      (fun hRv => by rw [hNextEq, hUpdPh] at hRv; cases hRv),
      (fun hD => by rw [hNextEq, hUpdPh] at hD; cases hD),
      hWriteOnce,
      (fun hMat => by
        rcases hSettled hMat with ⟨hPins, _, _, hAdopt | hDes⟩
        · exact ⟨hPins, by simp [hNextEq, hUpdPh], by simp [hNextEq, hUpdPh], Or.inl hAdopt⟩
        · rw [hOldPh] at hDes; cases hDes),
      hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    have hSim := KernelStep.beginPause (abstractState w) vm.val hNotCrash
      (by simp [abstractState, abstractPhase, hOldPh])
      (by simp [abstractState, hExecEq])
    simpa [abstractState, abstractPhase, hNextEq, hUpdPh, hOrigNone, hUpdSnap,
      executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq, hExecEq] using hSim

  | requestCompensatePause req op dec nextRec nextHandoff hNotCrash hReqSb hOp hKind hHandle hNextGet hNextCap =>
    rcases handle_request_compensate_contract_proof.2 w.coreWorld req dec hHandle with
      ⟨oldRec, op', updated, _, hOldGet, hOldTerm, hOldOp, hVmsEq, hUp, hPut,
       hUpdSnap, _, _, hDisj, _⟩
    rw [hReqSb] at hOldGet hPut
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    have hOpEq : op' = op := Option.some.inj (hOldOp.symm.trans hOp)
    have hNextEq : nextRec = updated := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    rcases hDisj with ⟨_, hUpdPh, hUpdTerm, hUpdVm, _, h, h', hCapOld, hFail, hCapNew, hUnreg, hReg⟩ | ⟨hNe, _⟩
    · rw [hReqSb] at hCapOld hCapNew
      have hHandOld : w.handoff = some h := Result.ok_injective (hCurCap.symm.trans hCapOld)
      have hHandNew : nextHandoff = some h' := Result.ok_injective (hNextCap.symm.trans (hNextEq ▸ hCapNew))
      subst hHandNew
      have hOrigEq : h'.original_continuation = h.original_continuation :=
        ordinary_failure_preserves_orig_cont h h' hFail
      have hCapNoOrig' : ∀ h0, some h' = some h0 → h0.eligibility = .Capturing → h0.original_continuation = none := by
        intro h0 hEq hEl
        have : h0 = h' := Option.some.inj hEq.symm
        subst this
        by_cases hC : h.commit = .Registered
        · rw [hReg hC] at hEl ⊢
          exact hCapNoOrig h hHandOld hEl
        · rcases hUnreg hC with ⟨hElRev, _⟩
          rw [hElRev] at hEl; cases hEl
      rcases handle_request_compensate_preserves_ri_and_op_and_vm w.coreWorld req dec hHandle with
        ⟨hRiEq, hInfo⟩
      rw [hReqSb] at hInfo
      have hNextGetU : Extracted.SandboxControllerCore.store.Store.get
          Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
          dec.next.sandboxes w.sandboxId = ok (some updated) :=
        hNextEq ▸ hNextGet
      rcases hInfo w.record updated op hGetRec hOp hNextGetU with ⟨_, hEpEq, hOpNew⟩
      subst nextRec
      have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
      have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
        w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
      have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
      refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
        (fun vi v hvi hv => hCurVmSb vi v (by dsimp at hvi; rw [hUpdVm] at hvi; exact hvi) (hVmsEq ▸ hv)),
        hNextCap, by simp [hUp, hNotCrash], hCapNoOrig',
        (fun hR => by rw [hUpdPh] at hR; rcases (hRun hR).1 with ⟨vm, hv, he⟩; exact ⟨⟨vm, hUpdVm.trans hv, hExecEq.trans he⟩, hUpdTerm, (hRun hR).2.2⟩),
        (fun hP => by rw [hUpdPh] at hP; rcases hPausing hP with ⟨⟨vm, hv, he⟩, _, hsp, hop⟩
                      refine ⟨⟨vm, hUpdVm.trans hv, hExecEq.symm ▸ he⟩, hUpdTerm, hsp, fun op0 hOp0 _ => ?_⟩
                      have h0Eq : op0 = { op with status := .Compensating req.failure } := Option.some.inj (hOp0.symm.trans hOpNew)
                      subst h0Eq
                      simpa [hEpEq] using hop op hOp hKind),
        (fun hPa => by
          rw [hUpdPh] at hPa
          rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, ⟨h0, hh0, hc0⟩, hu, hsp, hac⟩
          have : h0 = h := Option.some.inj (hh0.symm.trans hHandOld)
          subst this
          exact ⟨hUpdSnap.symm ▸ hs, hd, hUpdVm.trans hv, hExecEq.trans he, hUpdTerm, hn, hr, ⟨h', rfl, by rw [hReg hc0]; exact hc0⟩, hu, hsp, hac⟩),
        (fun hS => by rw [hUpdPh] at hS; rcases hStarting hS with ⟨hs, hd, _, hn, hl, hsp, hm, ⟨he1, he2⟩ | ⟨vm, hv, he1, he2⟩⟩
                      · exact ⟨hUpdSnap.symm ▸ hs, hd, hUpdTerm, hn, hl, hsp, hm, Or.inl ⟨hExecEq.trans he1, he2⟩⟩
                      · exact ⟨hUpdSnap.symm ▸ hs, hd, hUpdTerm, hn, hl, hsp, hm, Or.inr ⟨vm, hUpdVm.trans hv, hExecEq.trans he1, he2⟩⟩),
        (fun hRv => by rw [hUpdPh] at hRv; rw [(hRevoking hRv).2.1] at hOldTerm; cases hOldTerm),
        (fun hD => by rw [hUpdPh] at hD; rw [(hDestroyed hD).2.1] at hOldTerm; cases hOldTerm),
        hWriteOnce,
        (fun hMat => by rcases hSettled hMat with ⟨h1, h2, h3, h4⟩; exact ⟨h1, by rwa [hUpdPh], by rwa [hUpdPh], h4.imp_right (fun hd => by rwa [hUpdPh])⟩),
        hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hUpdPh, hUpdSnap, hExecEq, hHandOld, hOrigEq]
    · exact absurd (hOpEq ▸ hKind) hNe

  | requestCompensateNonPause req op dec nextRec hNotCrash hReqSb hOp hNe hHandle hNextGet =>
    rcases handle_request_compensate_contract_proof.2 w.coreWorld req dec hHandle with
      ⟨oldRec, op', updated, _, hOldGet, hOldTerm, hOldOp, hVmsEq, hUp, hPut,
       hUpdSnap, _, _, hDisj, _⟩
    rw [hReqSb] at hOldGet hPut
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hOpEq := Option.some.inj (hOldOp.symm.trans hOp)
    subst op'
    have hNextEq : nextRec = updated := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    rcases hDisj with ⟨hK, _⟩ | ⟨_, hUpdPh, hUpdTerm, _, hCapNone⟩
    · exact absurd hK hNe
    · rw [hReqSb] at hCapNone
      rcases handle_request_compensate_preserves_ri_and_op_and_vm w.coreWorld req dec hHandle with
        ⟨hRiEq, hInfo⟩
      rw [hReqSb] at hInfo
      have hVmEq := (hInfo w.record updated op hGetRec hOp hNextGet).1
      have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
      have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
        w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
      have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
      have hLenLe1 : (executingVmsFor w.coreWorld w.sandboxId).length ≤ 1 := by
        cases hp : w.record.phase with
        | Running => rcases (hRun hp).1 with ⟨_, _, he⟩; simp [he]
        | Pausing => rcases (hPausing hp).1 with ⟨_, _, he | he⟩ <;> simp [he]
        | Paused => simp [(hPaused hp).2.2.2.1]
        | Starting => rcases (hStarting hp).2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨_, _, he, _⟩ <;> simp [he]
        | Revoking => exact (hRevoking hp).1
        | Destroyed => simp [(hDestroyed hp).1]
      refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
        (fun vi v hvi hv => hCurVmSb vi v (hVmEq ▸ hvi) (hVmsEq ▸ hv)),
        hCapNone, by simp [hUp, hNotCrash], (fun _ h => by cases h),
        (fun hR => by rw [hUpdPh] at hR; cases hR),
        (fun hP => by rw [hUpdPh] at hP; cases hP),
        (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
        (fun hS => by rw [hUpdPh] at hS; cases hS),
        (fun _ => ⟨by rw [hExecEq]; exact hLenLe1, hUpdTerm, rfl⟩),
        (fun hD => by rw [hUpdPh] at hD; cases hD),
        hWriteOnce,
        (fun hMat => by rcases hSettled hMat with ⟨hp, _, _, hAd | hDes⟩
                        · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inl hAd⟩
                        · rw [(hDestroyed hDes).2.1] at hOldTerm; cases hOldTerm),
        hCoh, hProm, hPromUncom⟩, ?_⟩
      cases hp : w.record.phase with
      | Revoking =>
        right; simp [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq]
      | Destroyed =>
        rw [(hDestroyed hp).2.1] at hOldTerm; cases hOldTerm
      | Running =>
        left
        have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash
          (Or.inl (by simp [abstractState, abstractPhase, hp]))
        simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim
      | Pausing =>
        left
        have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash (by
          dsimp [abstractState, abstractPhase]; rw [hp]
          cases h1 : (executingVmsFor w.coreWorld w.sandboxId).isEmpty with
          | true => simp only [↓reduceIte]; exact Or.inr (Or.inr (Or.inl trivial))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h2 : (w.handoff.bind (·.original_continuation)).isSome with
            | true => simp only [↓reduceIte]; exact Or.inl trivial
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl trivial))
        simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim
      | Paused =>
        left
        have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash
          (Or.inr (Or.inr (Or.inr (Or.inl (by simp [abstractState, abstractPhase, hp])))))
        simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim
      | Starting =>
        left
        have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash (by
          dsimp [abstractState, abstractPhase]; rw [hp]
          cases h1 : (executingVmsFor w.coreWorld w.sandboxId).isEmpty with
          | true => simp only [↓reduceIte]; exact Or.inr (Or.inr (Or.inr (Or.inr trivial)))
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial)
        simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim

  | requestResume req dec nextRec capSrc resumeReq targetSnap
      terminating hasUnloaded nodeReachable sampled endAt maxEnd nowMs opCount opsLimit
      resumeVm clockRt netEmpty hNotCrash hReqSb hSnap hClaim hAdm hLoad hHandle hNextGet =>
    have hClaimFacts := (permits_resume_claim_iff_ok w.claim resumeReq (toSvcRecord w.record) targetSnap).mp hClaim
    have hMatUse : w.claim.material_use = true := hClaimFacts.2.2.2.2.2.2.2.1
    have hActNone : w.claim.activation = none := hClaimFacts.2.2.2.2.2.2.2.2.1
    have hNotTerm : terminating = false := by
      cases ht : terminating
      · rfl
      · have hErr := (permits_resume_admission_guards_ok w.sessionPhase true hasUnloaded
          nodeReachable sampled endAt maxEnd nowMs opCount opsLimit).1 (Or.inr (Or.inl rfl))
        rw [ht] at hAdm; rw [hAdm] at hErr; cases Result.ok_injective hErr
    have hResumeVmFalse : resumeVm = false :=
      ((load_request_paused_only_iff_ok resumeVm clockRt netEmpty).mp hLoad).1
    rcases handle_request_resume_contract_proof.2 w.coreWorld req dec hHandle with
      ⟨oldRec, src', updated, _, hOldGet, hOldPh, _, hOldSnap, hVmsEq, hUp, hPut,
       hUpdPh, hUpdTerm, hUpdVm, _, hUpdSnap, _, _, _, _, hCapNone, _⟩
    rw [hReqSb] at hOldGet hPut hCapNone
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hSrcEq := Option.some.inj (hOldSnap.symm.trans hSnap)
    subst src'
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    have hRiEq := handle_request_resume_preserves_ri w.coreWorld req dec hHandle
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    rcases hPaused hOldPh with ⟨_, hDig, _, hExecNil, _, hNotSet, _, _, _, _, _⟩
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi _ hvi _ => by rw [hUpdVm] at hvi; cases hvi),
      hCapNone, by simp [hUp, hNotCrash], (fun _ h => by cases h),
      (fun hR => by rw [hUpdPh] at hR; cases hR),
      (fun hP => by rw [hUpdPh] at hP; cases hP),
      (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
      (fun _ => ⟨by simp [hUpdSnap], hDig, hUpdTerm, hNotSet, by simp [hResumeVmFalse],
        by simp [hNotTerm], hMatUse, Or.inl ⟨hExecEq.trans hExecNil, hActNone⟩⟩),
      (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
      (fun hD => by rw [hUpdPh] at hD; cases hD),
      hWriteOnce, (fun hMat => absurd hMat hNotSet), hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    have hSim := KernelStep.beginResume (abstractState w) capSrc.snapshot.val w.dataDigest hNotCrash
      (by simp [abstractState, abstractPhase, hOldPh])
      (by simp [abstractState, hSnap])
      (by simp [abstractState, hDig])
      (by simp [abstractState, hNotSet])
      (by simp [abstractState, hActNone])
    simpa [abstractState, abstractPhase, hOldPh, hUpdPh, hUpdSnap, hSnap, hExecEq, hExecNil, hActNone] using hSim

  | requestKill req dec nextRec hNotCrash hReqSb hHandle hNextGet =>
    rcases handle_request_kill_contract_proof.2.2 w.coreWorld req dec hHandle with
      ⟨oldRec, updated, _, hOldGet, hNotDes, hOldTerm, hVmsEq, hUp, hPut,
       hUpdPh, hUpdTerm, hUpdSnap, _, hCapNone, _⟩
    rw [hReqSb] at hOldGet hPut hCapNone
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    rcases handle_request_kill_preserves_ri_and_vm w.coreWorld req dec hHandle with
      ⟨hRiEq, hVmPres⟩
    rw [hReqSb] at hVmPres
    have hVmEq := hVmPres w.record updated hGetRec hNextGet
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hLenLe1 : (executingVmsFor w.coreWorld w.sandboxId).length ≤ 1 := by
      cases hp : w.record.phase with
      | Running => rcases (hRun hp).1 with ⟨_, _, he⟩; simp [he]
      | Pausing => rcases (hPausing hp).1 with ⟨_, _, he | he⟩ <;> simp [he]
      | Paused => simp [(hPaused hp).2.2.2.1]
      | Starting => rcases (hStarting hp).2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨_, _, he, _⟩ <;> simp [he]
      | Revoking => exact (hRevoking hp).1
      | Destroyed => simp [(hDestroyed hp).1]
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v (hVmEq ▸ hvi) (hVmsEq ▸ hv)),
      hCapNone, by simp [hUp, hNotCrash], (fun _ h => by cases h),
      (fun hR => by rw [hUpdPh] at hR; cases hR),
      (fun hP => by rw [hUpdPh] at hP; cases hP),
      (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
      (fun hS => by rw [hUpdPh] at hS; cases hS),
      (fun _ => ⟨by rw [hExecEq]; exact hLenLe1, hUpdTerm, rfl⟩),
      (fun hD => by rw [hUpdPh] at hD; cases hD),
      hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨hp, _, _, hAd | hDes⟩
                      · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inl hAd⟩
                      · exact absurd hDes hNotDes),
      hCoh, hProm, hPromUncom⟩, ?_⟩
    cases hp : w.record.phase with
    | Destroyed => exact absurd hp hNotDes
    | Revoking => rw [(hRevoking hp).2.1] at hOldTerm; cases hOldTerm
    | Running =>
      left
      have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash
        (Or.inl (by simp [abstractState, abstractPhase, hp]))
      simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim
    | Pausing =>
      left
      have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash (by
        dsimp [abstractState, abstractPhase]; rw [hp]
        cases h1 : (executingVmsFor w.coreWorld w.sandboxId).isEmpty with
        | true => simp only [↓reduceIte]; exact Or.inr (Or.inr (Or.inl trivial))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h2 : (w.handoff.bind (·.original_continuation)).isSome with
          | true => simp only [↓reduceIte]; exact Or.inl trivial
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl trivial))
      simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim
    | Paused =>
      left
      have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash
        (Or.inr (Or.inr (Or.inr (Or.inl (by simp [abstractState, abstractPhase, hp])))))
      simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim
    | Starting =>
      left
      have hSim := KernelStep.beginRevoke (abstractState w) hNotCrash (by
        dsimp [abstractState, abstractPhase]; rw [hp]
        cases h1 : (executingVmsFor w.coreWorld w.sandboxId).isEmpty with
        | true => simp only [↓reduceIte]; exact Or.inr (Or.inr (Or.inr (Or.inr trivial)))
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial)
      simpa [abstractState, abstractPhase, hp, hUpdPh, hUpdSnap, hExecEq] using hSim

  | schedulerStep input dec hNotCrash hSched =>
    rcases handle_scheduler_preserves_sandbox_and_vms_proof.2 w.coreWorld input dec hSched with
      ⟨_, hSbsEq, hVmsEq, hUp, hCapPres⟩
    have hRiEq := handle_scheduler_preserves_ri w.coreWorld input dec hSched
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
      (hCapPres w.sandboxId w.record hGetRec).trans hCurCap,
      by simp [hUp, hNotCrash], hCapNoOrig,
      (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
      (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
      (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                     exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
      (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                    exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
      (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
      (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq]

  | effectStep input dec nextHandoff hNotCrash hEff hNextCap =>
    rcases handle_effect_preserves_sandbox_and_vms_proof w.coreWorld input dec hEff with
      ⟨hSbsEq, hVmsEq, hUpEq, hCapPres⟩
    have hRiEq := handle_effect_preserves_ri w.coreWorld input dec hEff
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hHandRel :
        nextHandoff = w.handoff ∨
        ∃ h h', w.handoff = some h ∧ nextHandoff = some h' ∧
          Extracted.SandboxControllerCore.capture.CaptureHandoff.registration_dispatched h = ok h' := by
      have hSpec := hCapPres w.sandboxId w.record
      cases input with
      | Dispatch id =>
        cases hCmd : id.logical.command with
        | CommitSnapshot cmdSb cmdEp cmdGen cmdSnap cmdMan =>
          simp only [hCmd] at hSpec
          split at hSpec
          · rcases hSpec with ⟨_, _, h, h', _, _, _, hCO, hRD, hCN⟩ | hEq
            · right
              exact ⟨h, h', Result.ok_injective (hCurCap.symm.trans hCO),
                Result.ok_injective (hNextCap.symm.trans hCN), hRD⟩
            · left; exact Result.ok_injective (hNextCap.symm.trans (hEq.trans hCurCap))
          · left; exact Result.ok_injective (hNextCap.symm.trans (hSpec.trans hCurCap))
        | _ =>
          simp only [hCmd] at hSpec
          left; exact Result.ok_injective (hNextCap.symm.trans (hSpec.trans hCurCap))
      | _ =>
        simp only at hSpec
        left; exact Result.ok_injective (hNextCap.symm.trans (hSpec.trans hCurCap))
    have hOrigPres : nextHandoff.bind (·.original_continuation) = w.handoff.bind (·.original_continuation) := by
      rcases hHandRel with hEq | ⟨h, h', hh, hh', hRD⟩
      · rw [hEq]
      · rw [hh, hh']; simp [(registration_dispatched_preserves_elig_and_orig h h' hRD).2]
    have hCapNoOrig' : ∀ h0, nextHandoff = some h0 → h0.eligibility = .Capturing → h0.original_continuation = none := by
      rcases hHandRel with hEq | ⟨h, h', hh, hh', hRD⟩
      · rw [hEq]; exact hCapNoOrig
      · intro h0 hEq0 hEl0
        rw [hh'] at hEq0
        have h0Eq : h0 = h' := Option.some.inj hEq0.symm; subst h0
        rcases registration_dispatched_preserves_elig_and_orig h h' hRD with ⟨hElEq, hOrEq⟩
        rw [hOrEq]; exact hCapNoOrig h hh (hElEq ▸ hEl0)
    have hRegPres : (∃ h, w.handoff = some h ∧ h.commit = .Registered) →
        ∃ h, nextHandoff = some h ∧ h.commit = .Registered := by
      rcases hHandRel with hEq | ⟨h, h', hh, hh', hRD⟩
      · rw [hEq]; exact id
      · intro ⟨h0, hh0, hc0⟩
        have h0Eq : h0 = h := Option.some.inj (hh0.symm.trans hh); subst h0
        unfold Extracted.SandboxControllerCore.capture.CaptureHandoff.registration_dispatched at hRD
        rcases bind_eq_ok hRD with ⟨bAcc, hbAcc, hRD⟩
        have hAccF : bAcc = false := by
          unfold Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration at hbAcc
          rcases bind_eq_ok hbAcc with ⟨bEl, _, hbAcc⟩
          cases bEl with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbAcc; exact (Result.ok_injective hbAcc).symm
          | true =>
            simp only [↓reduceIte] at hbAcc
            cases hCw : h.capture_work with
            | false => simp only [hCw, Bool.false_eq_true, ↓reduceIte] at hbAcc; exact (Result.ok_injective hbAcc).symm
            | true =>
              simp only [hCw, ↓reduceIte] at hbAcc
              cases hUs : h.unload_source with
              | true => simp only [hUs, ↓reduceIte] at hbAcc; exact (Result.ok_injective hbAcc).symm
              | false =>
                simp only [hUs, Bool.false_eq_true, ↓reduceIte] at hbAcc
                simp [hc0, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                  Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
                  Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant] at hbAcc
                exact hbAcc
        simp only [hAccF, Bool.false_eq_true, ↓reduceIte] at hRD
        exact ⟨h', hh', by rw [← Result.ok_injective hRD]; exact hc0⟩
    refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
      hNextCap, hUpEq.trans hCtrlUp, hCapNoOrig',
      (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
      (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
      (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                     exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hRegPres hreg, hu, hsp, hac⟩),
      (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                    exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
      (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
      (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq, hOrigPres]

  | workerInstallFence id ep term dec nextRec hNotCrash hCmd hWork hNextGet =>
    rcases handle_worker_install_fence_contract_proof w.coreWorld id w.sandboxId ep term dec hCmd hWork with
      ⟨hVmsEq, hUpEq, hSbsCases, hCapPres, _⟩
    have hSub := handle_worker_install_fence_vi w.coreWorld id w.sandboxId ep term dec hCmd hWork
    have hAllIdx' := all_indexed_of_vms_eq_and_subset w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hSub
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hRecRel :
        (dec.next.sandboxes = w.coreWorld.sandboxes ∧ nextRec = w.record) ∨
        (StoreKeysUnique dec.next.sandboxes ∧ nextRec = { w.record with effective := .Closed }) := by
      rcases hSbsCases with hSame | ⟨oldRec, hOldGet, hPut⟩
      · left
        rw [hSame] at hNextGet
        exact ⟨hSame, store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId nextRec w.record hNextGet hGetRec⟩
      · right
        have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
        subst hOldEq
        refine ⟨store_put_preserves_keys_unique _ sandboxId_lawful_eq
          w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId _ hSbUniq hPut, ?_⟩
        exact store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec _ hNextGet
          (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId _ hPut)
    rcases hRecRel with ⟨hSbs, hRecEq⟩ | ⟨hUniq', hRecEq⟩
    · subst hRecEq
      refine ⟨⟨by rwa [hSbs], by rwa [hSbs], by rwa [hVmsEq], hAllIdx',
        (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
        (hCapPres w.sandboxId w.record).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
        (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
        (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                       exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
        (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                      exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
        (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
        (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hExecEq]
    · subst hRecEq
      refine ⟨⟨hNextGet, hUniq', by rwa [hVmsEq], hAllIdx',
        (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
        (hCapPres w.sandboxId { w.record with effective := .Closed }).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
        (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
        (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                       exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
        (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                      exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
        (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
        (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hExecEq]

  | workerPrepareVm id ep gen vm slot src dec nextRec hNotCrash hCmd hActIfSt hWork hNextGet =>
    rcases handle_worker_prepare_vm_contract_proof w.coreWorld id w.sandboxId ep gen vm slot src dec hCmd hWork with
      ⟨oldRec, w1, updated, hOldGet, hUpEq, hPutVm, hVmsEq, hUpdDef, hPutSb, hPhCases, hCapPres, _⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPutSb)
    subst hNextEq
    subst hUpdDef
    rcases handle_worker_prepare_vm_aux w.coreWorld id w.sandboxId ep gen vm slot src dec hCmd hWork hAllIdx with
      ⟨hFresh, hAllIdx'⟩
    have hPutVmRaw := worker_put_vm_vms_raw w.coreWorld w1 vm _ hPutVm
    rcases hPutVmRaw with ⟨vms', hPutRaw, hW1Vms⟩
    have hExecEq : executingVmsFor dec.next w.sandboxId = executingVmsFor w.coreWorld w.sandboxId := by
      rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
      exact executingVmsFor_put_non_executing_new w.coreWorld vms' w.sandboxId vm _ hPutRaw hFresh (Or.inr (by simp))
    have hVmUniq' : StoreKeysUnique dec.next.vms := by
      rw [hVmsEq]
      exact put_vm_preserves_vms_keys_unique w.coreWorld w1 vm _ hVmUniq hPutVm
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId _ hSbUniq hPutSb
    have hCurVmSb' : ∀ vi v, some vm = some vi →
        Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
        v.sandbox = w.sandboxId := by
      intro vi v hvi hGetV
      have := Option.some.inj hvi.symm; subst this
      rw [hVmsEq, hW1Vms] at hGetV
      have hEqV := store_get_some_unique _ vms' vi v _ hGetV
        (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPutRaw)
      rw [hEqV]
    refine ⟨⟨hNextGet, hSbUniq', hVmUniq', hAllIdx', hCurVmSb',
      (hCapPres w.sandboxId _).trans hCurCap,
      hUpEq.trans hCtrlUp, hCapNoOrig,
      (fun hR => by rcases hPhCases with ⟨hS, _, _⟩ | ⟨hRv, _⟩
                    · dsimp at hR; rw [hS] at hR; cases hR
                    · dsimp at hR; rw [hRv] at hR; cases hR),
      (fun hP => by rcases hPhCases with ⟨hS, _, _⟩ | ⟨hRv, _⟩
                    · dsimp at hP; rw [hS] at hP; cases hP
                    · dsimp at hP; rw [hRv] at hP; cases hP),
      (fun hPa => by rcases hPhCases with ⟨hS, _, _⟩ | ⟨hRv, _⟩
                     · dsimp at hPa; rw [hS] at hPa; cases hPa
                     · dsimp at hPa; rw [hRv] at hPa; cases hPa),
      (fun hS => by
        rcases hPhCases with ⟨hSt, _, _⟩ | ⟨hRv, _⟩
        · rcases hStarting hSt with ⟨hs, hd, ht, hn, hl, hsp, hm, hAl | ⟨_, _, _, hIs⟩⟩
          · exact ⟨hs, hd, ht, hn, hl, hsp, hm, Or.inl ⟨hExecEq.trans hAl.1, hActIfSt hSt⟩⟩
          · rw [hActIfSt hSt] at hIs; cases hIs
        · dsimp at hS; rw [hRv] at hS; cases hS),
      (fun hRv => by rcases hPhCases with ⟨hS, _, _⟩ | ⟨hRv', _⟩
                     · dsimp at hRv; rw [hS] at hRv; cases hRv
                     · exact ⟨by rw [hExecEq]; exact (hRevoking hRv').1, (hRevoking hRv').2.1, (hRevoking hRv').2.2⟩),
      (fun hD => by rcases hPhCases with ⟨hS, _, _⟩ | ⟨hRv, _⟩
                    · dsimp at hD; rw [hS] at hD; cases hD
                    · dsimp at hD; rw [hRv] at hD; cases hD),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq]

  | workerConfigureNetwork id ep gen vm slot policy dec hNotCrash hCmd hWork =>
    rcases handle_worker_configure_network_contract_proof w.coreWorld id w.sandboxId ep gen vm slot policy dec hCmd hWork with
      ⟨hSbsEq, hVmsEq, hPlsEq, hUpEq, _⟩
    have hSub := handle_worker_configure_network_vi w.coreWorld id w.sandboxId ep gen vm slot policy dec hCmd hWork
    have hAllIdx' := all_indexed_of_vms_eq_and_subset w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hSub
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
      (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
      hUpEq.trans hCtrlUp, hCapNoOrig,
      (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
      (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
      (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                     exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
      (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                    exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
      (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
      (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq]

  | workerApplyFilePolicy id ep gen ws policy dec hNotCrash hCmd hWork =>
    rcases handle_worker_apply_file_policy_contract_proof w.coreWorld id w.sandboxId ep gen ws policy dec hCmd hWork with
      ⟨hSbsEq, hVmsEq, hPlsEq, hUpEq, _⟩
    have hRiEq := handle_worker_apply_file_policy_ri w.coreWorld id w.sandboxId ep gen ws policy dec hCmd hWork
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
      (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
      hUpEq.trans hCtrlUp, hCapNoOrig,
      (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
      (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
      (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                     exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
      (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                    exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
      (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
      (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq]

  | workerFreezeVm id ep gen vm dec hNotCrash hCmd hNoOrigIfPausing hWork =>
    rcases handle_worker_freeze_vm_contract_proof w.coreWorld id w.sandboxId ep gen vm dec hCmd hWork with
      ⟨oldRec, stored, w1, hOldGet, hVmGet, hStSb, hStExec, hPhDisj, hPutVm, hVmsEq, hSbsEq, hPlsEq, hUpEq, _⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    have hAllIdx' := handle_worker_freeze_vm_idx w.coreWorld id w.sandboxId ep gen vm dec hCmd hWork hAllIdx
    have hPutRaw := worker_put_vm_vms_raw w.coreWorld w1 vm _ hPutVm
    rcases hPutRaw with ⟨vms', hPV, hW1Vms⟩
    have hVmUniq' : StoreKeysUnique dec.next.vms := by
      rw [hVmsEq]
      exact put_vm_preserves_vms_keys_unique w.coreWorld w1 vm _ hVmUniq hPutVm
    have hCurVmSb' : ∀ vi v, w.record.current_vm = some vi →
        Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
        v.sandbox = w.sandboxId := by
      intro vi v hvi hGetV
      rw [hVmsEq, hW1Vms] at hGetV
      by_cases hSame : vi = vm
      · subst hSame
        have hEqV := store_get_some_unique _ vms' vi v _ hGetV
          (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPV)
        rw [hEqV]; exact hStSb
      · rw [store_get_put_other _ vmId_lawful_eq w.coreWorld.vms vms' vm vi _ hSame hPV] at hGetV
        exact hCurVmSb vi v hvi hGetV
    rcases hPhDisj with hP | ⟨hRv, _⟩
    · rcases (hPausing hP).1 with ⟨vm0, hVm0, hExecBound⟩
      have hLen : (executingVmsFor w.coreWorld w.sandboxId).length ≤ 1 := by
        rcases hExecBound with hS | hN
        · simp [hS]
        · simp [hN]
      have hBefore := executingVmsFor_eq_singleton_of_mem_bound w.coreWorld w.sandboxId vm stored
        hLen hVmGet hStSb hStExec
      have hAfter : executingVmsFor dec.next w.sandboxId = [] := by
        rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
        exact executingVmsFor_put_non_executing_clears_singleton w.coreWorld vms' w.sandboxId vm _ hPV hVmUniq
          (fun x hx => by rw [hBefore] at hx; exact List.mem_singleton.mp hx) (Or.inr (by simp))
      refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
        (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rw [hP] at hR; cases hR),
        (fun _ => ⟨⟨vm0, hVm0, Or.inr hAfter⟩, (hPausing hP).2.1, (hPausing hP).2.2.1, (hPausing hP).2.2.2⟩),
        (fun hPa => by rw [hP] at hPa; cases hPa),
        (fun hS => by rw [hP] at hS; cases hS),
        (fun hRv => by rw [hP] at hRv; cases hRv),
        (fun hD => by rw [hP] at hD; cases hD),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
      have hSim := KernelStep.freezeVm (abstractState w) vm.val hNotCrash
        (by simp [abstractState, abstractPhase, hP, hBefore, hNoOrigIfPausing hP])
        (by simp [abstractState, hBefore])
      simpa [abstractState, abstractPhase, hP, hAfter] using hSim
    · have hBefore := executingVmsFor_eq_singleton_of_mem_bound w.coreWorld w.sandboxId vm stored
        (hRevoking hRv).1 hVmGet hStSb hStExec
      have hAfter : executingVmsFor dec.next w.sandboxId = [] := by
        rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
        exact executingVmsFor_put_non_executing_clears_singleton w.coreWorld vms' w.sandboxId vm _ hPV hVmUniq
          (fun x hx => by rw [hBefore] at hx; exact List.mem_singleton.mp hx) (Or.inr (by simp))
      refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
        (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rw [hRv] at hR; cases hR),
        (fun hP => by rw [hRv] at hP; cases hP),
        (fun hPa => by rw [hRv] at hPa; cases hPa),
        (fun hS => by rw [hRv] at hS; cases hS),
        (fun _ => ⟨by simp [hAfter], (hRevoking hRv).2.1, (hRevoking hRv).2.2⟩),
        (fun hD => by rw [hRv] at hD; cases hD),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
      have hSim := KernelStep.revokeStopVm (abstractState w) vm.val hNotCrash
        (by simp [abstractState, abstractPhase, hRv])
        (by simp [abstractState, hBefore])
      simpa [abstractState, abstractPhase, hRv, hAfter] using hSim

  | workerSealSnapshot id ep gen vm ws snap man dec hNotCrash hCmd hWork =>
    rcases handle_worker_seal_snapshot_contract_proof w.coreWorld id w.sandboxId ep gen vm ws snap man dec hCmd hWork with
      ⟨hSbsEq, hVmsEq, hPlsEq, hUpEq, _⟩
    have hSub := handle_worker_seal_snapshot_vi w.coreWorld id w.sandboxId ep gen vm ws snap man dec hCmd hWork
    have hAllIdx' := all_indexed_of_vms_eq_and_subset w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hSub
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
      (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
      hUpEq.trans hCtrlUp, hCapNoOrig,
      (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
      (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
      (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                     exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
      (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                    exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
      (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
      (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq]

  | workerCommitSnapshot id ep gen snap man dec nextHandoff hNotCrash hCmd hWork hNextCap =>
    rcases handle_worker_commit_snapshot_contract_proof w.coreWorld id w.sandboxId ep gen snap man dec hCmd hWork with
      ⟨oldRec, _, h, h', hOldGet, _, _, hSbsEq, hVmsEq, hUpEq, _, hObs, hReg', hPhCases, _⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    have hSub := handle_worker_commit_snapshot_vi w.coreWorld id w.sandboxId ep gen snap man dec hCmd hWork
    have hAllIdx' := all_indexed_of_vms_eq_and_subset w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hSub
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hHandInfo :
        (nextHandoff = some h' ∧ w.handoff = some h ∧ h.eligibility ≠ .Capturing → True) ∧
        nextHandoff.bind (·.original_continuation) = w.handoff.bind (·.original_continuation) ∧
        (∀ h0, nextHandoff = some h0 → h0.eligibility = .Capturing → h0.original_continuation = none) ∧
        ((∃ h0, w.handoff = some h0 ∧ h0.commit = .Registered) →
          ∃ h0, nextHandoff = some h0 ∧ h0.commit = .Registered) := by
      rcases hPhCases with ⟨_, hCapOld, hCapNew⟩ | ⟨hRv, _, hCapEq⟩
      · have hOldH := Result.ok_injective (hCurCap.symm.trans hCapOld)
        have hNewH := Result.ok_injective (hNextCap.symm.trans hCapNew)
        rcases observe_bundle_preserves_orig_and_not_capturing h h' hObs with ⟨hOrigEq, hNotCap⟩
        refine ⟨fun _ => trivial, by rw [hOldH, hNewH]; simp [hOrigEq],
          (fun h0 hEq0 hEl0 => by rw [hNewH] at hEq0; exact absurd hEl0 (Option.some.inj hEq0 ▸ hNotCap)),
          (fun _ => ⟨h', hNewH, hReg'⟩)⟩
      · have hSame : nextHandoff = w.handoff := Result.ok_injective (hNextCap.symm.trans (hCapEq.trans hCurCap))
        refine ⟨fun _ => trivial, by rw [hSame], (by rw [hSame]; exact hCapNoOrig), (by rw [hSame]; exact _root_.id)⟩
    refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
      hNextCap, hUpEq.trans hCtrlUp, hHandInfo.2.2.1,
      (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
      (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
      (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                     exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hHandInfo.2.2.2 hreg, hu, hsp, hac⟩),
      (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                    exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
      (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
      (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
      hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hExecEq, hHandInfo.2.1]

  | workerActivateResumeVm id ep gen newVm dec capSrc restoredDigest action s e g
      hNotCrash hPhase hSnap hDig hCmd hActCmd hActDec hWork =>
    rcases handle_worker_activate_vm_contract_proof w.coreWorld id w.sandboxId ep gen newVm dec hCmd hWork with
      ⟨oldRec, stored, hOldGet, hVmGet, hStSb, hSbsEq, hPlsEq, hUpEq, _, hCases⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    rcases hStarting hPhase with ⟨_, hDigEq, hTermFalse, hNotSet, hLp, hSp, hMatUse, hStCases⟩
    rcases handle_worker_activate_vm_aux w.coreWorld id w.sandboxId ep gen newVm dec w.record
      hCmd hGetRec hTermFalse hWork hAllIdx with ⟨hAllIdx', hCurVmIfSt⟩
    have hCurVmEq : w.record.current_vm = some newVm := hCurVmIfSt hPhase
    have hDigVal : restoredDigest = w.dataDigest := Option.some.inj (hDig.symm.trans hDigEq)
    subst hDigVal
    rcases hCases with ⟨_, ⟨w1, hPutVm, hVmsEq⟩, hInner⟩ | ⟨hTermT, _, _⟩
    · rcases hInner with ⟨_, hPrep, hNoExec⟩ | ⟨hCont, _⟩
      · have hEmpty : executingVmsFor w.coreWorld w.sandboxId = [] :=
          indexed_no_executing_vm_implies_empty w.coreWorld w.sandboxId hAllIdx hVmUniq hNoExec
        have hActNone : w.claim.activation = none := by
          rcases hStCases with ⟨_, hAn⟩ | ⟨_, _, hVms, _⟩
          · exact hAn
          · rw [hEmpty] at hVms; cases hVms
        have hPutRaw := worker_put_vm_vms_raw w.coreWorld w1 newVm _ hPutVm
        rcases hPutRaw with ⟨vms', hPV, hW1Vms⟩
        have hAfter : executingVmsFor dec.next w.sandboxId = [newVm.val] := by
          rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
          exact executingVmsFor_put_executing_from_empty w.coreWorld vms' w.sandboxId newVm _ hPV hEmpty hStSb rfl
        have hVmUniq' : StoreKeysUnique dec.next.vms := by
          rw [hVmsEq]
          exact put_vm_preserves_vms_keys_unique w.coreWorld w1 newVm _ hVmUniq hPutVm
        have hCurVmSb' : ∀ vi v, w.record.current_vm = some vi →
            Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
            v.sandbox = w.sandboxId := by
          intro vi v hvi hGetV
          have : vi = newVm := Option.some.inj (hvi.symm.trans hCurVmEq); subst this
          rw [hVmsEq, hW1Vms] at hGetV
          have hEqV := store_get_some_unique _ vms' vi v _ hGetV
            (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPV)
          rw [hEqV]; exact hStSb
        refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
          (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
          hUpEq.trans hCtrlUp, hCapNoOrig,
          (fun hR => by rw [hPhase] at hR; cases hR),
          (fun hP => by rw [hPhase] at hP; cases hP),
          (fun hPa => by rw [hPhase] at hPa; cases hPa),
          (fun _ => ⟨by simp [hSnap], hDig, hTermFalse, hNotSet, hLp, hSp, hMatUse,
            Or.inr ⟨newVm, hCurVmEq, hAfter, rfl⟩⟩),
          (fun hRv => by rw [hPhase] at hRv; cases hRv),
          (fun hD => by rw [hPhase] at hD; cases hD),
          (fun act' hAct' hMat' other s' e' g' v' hOtherCmd hNe => by
            have hEqAct : act' = action := Option.some.inj hAct'.symm; subst hEqAct
            exact decide_activation_claim_write_once_barrier_ok
              { w.claim with activation := some act' } act' other s' e' g' v'
              hMat' hOtherCmd rfl hNe),
          (fun hMat => absurd hMat hNotSet), hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
        have hSim := KernelStep.resumeActivated (abstractState w) capSrc.snapshot.val w.dataDigest newVm.val
          hNotCrash (Or.inr (by simp [abstractState, abstractPhase, hPhase, hEmpty]))
          (by simp [abstractState, hSnap])
          (by simp [abstractState, hDig])
          (by simp [abstractState, hNotSet])
          (by simp [abstractState, hActNone])
        simpa [abstractState, abstractPhase, hPhase, hAfter] using hSim
      · -- continuation_activation_pending cannot hold when phase = Starting
        exfalso
        unfold Extracted.SandboxControllerCore.capture.continuation.continuation_activation_pending at hCont
        simp only [hCmd, Extracted.SandboxControllerCore.model.World.sandbox_record, hGetRec, bind_tc_ok] at hCont
        cases hOp : w.record.current_operation with
        | none => simp [hOp] at hCont
        | some op =>
          simp [hOp, hTermFalse, hPhase,
            Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
            Extracted.SandboxControllerCore.model.Phase.read_discriminant] at hCont
    · rw [hTermFalse] at hTermT; cases hTermT

  | workerActivateContinueVm id ep gen vm dec hNotCrash hPhase hCmd hWork =>
    rcases handle_worker_activate_vm_contract_proof w.coreWorld id w.sandboxId ep gen vm dec hCmd hWork with
      ⟨oldRec, stored, hOldGet, hVmGet, hStSb, hSbsEq, hPlsEq, hUpEq, _, hCases⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    rcases (hPausing hPhase).1 with ⟨vm0, hVm0, hExecBound⟩
    have hTermFalse := (hPausing hPhase).2.1
    rcases handle_worker_activate_vm_aux w.coreWorld id w.sandboxId ep gen vm dec w.record
      hCmd hGetRec hTermFalse hWork hAllIdx with ⟨hAllIdx', _⟩
    rcases hCases with ⟨_, ⟨w1, hPutVm, hVmsEq⟩, hInner⟩ | ⟨_, hRv, _⟩
    · rcases hInner with ⟨hSt, _, _⟩ | ⟨hCont, hStDisj⟩
      · rw [hPhase] at hSt; cases hSt
      · rcases continuation_activation_pending_spec w.coreWorld w.sandboxId ep gen vm w.record hGetRec
          (fun op hP' hOp' hK' => (hPausing hP').2.2.2 op hOp' hK')
          (by rwa [hCmd] at hCont) with ⟨hCurVm, h, hCapH, hOrigSome⟩
        have hHandH : w.handoff = some h := Result.ok_injective (hCurCap.symm.trans hCapH)
        have hPutRaw := worker_put_vm_vms_raw w.coreWorld w1 vm _ hPutVm
        rcases hPutRaw with ⟨vms', hPV, hW1Vms⟩
        have hVmUniq' : StoreKeysUnique dec.next.vms := by
          rw [hVmsEq]
          exact put_vm_preserves_vms_keys_unique w.coreWorld w1 vm _ hVmUniq hPutVm
        have hCurVmSb' : ∀ vi v, w.record.current_vm = some vi →
            Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
            v.sandbox = w.sandboxId := by
          intro vi v hvi hGetV
          have : vi = vm := Option.some.inj (hvi.symm.trans hCurVm); subst this
          rw [hVmsEq, hW1Vms] at hGetV
          have hEqV := store_get_some_unique _ vms' vi v _ hGetV
            (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPV)
          rw [hEqV]; exact hStSb
        rcases hStDisj with hFrz | hExec
        · have hEmpty : executingVmsFor w.coreWorld w.sandboxId = [] := by
            have hVm0Eq : vm0 = vm := Option.some.inj (hVm0.symm.trans hCurVm)
            subst hVm0Eq
            exact executingVmsFor_eq_nil_of_get_non_exec w.coreWorld w.sandboxId vm0 stored
              hExecBound hVmUniq hVmGet (by rw [hFrz]; simp)
          have hAfter : executingVmsFor dec.next w.sandboxId = [vm.val] := by
            rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
            exact executingVmsFor_put_executing_from_empty w.coreWorld vms' w.sandboxId vm _ hPV hEmpty hStSb rfl
          refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
            (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
            hUpEq.trans hCtrlUp, hCapNoOrig,
            (fun hR => by rw [hPhase] at hR; cases hR),
            (fun _ => ⟨⟨vm, hCurVm, Or.inl hAfter⟩, hTermFalse, (hPausing hPhase).2.2.1, (hPausing hPhase).2.2.2⟩),
            (fun hPa => by rw [hPhase] at hPa; cases hPa),
            (fun hS => by rw [hPhase] at hS; cases hS),
            (fun hRv => by rw [hPhase] at hRv; cases hRv),
            (fun hD => by rw [hPhase] at hD; cases hD),
            hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
          have hSim := KernelStep.unfreezeContinue (abstractState w) vm.val hNotCrash
            (by simp [abstractState, abstractPhase, hPhase, hEmpty])
            (by simp [abstractState, hEmpty])
          simpa [abstractState, abstractPhase, hPhase, hAfter, hHandH, hOrigSome] using hSim
        · have hSameExec : executingVmsFor dec.next w.sandboxId = executingVmsFor w.coreWorld w.sandboxId := by
            rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
            exact executingVmsFor_put_executing_same w.coreWorld vms' w.sandboxId vm stored _ hPV hVmGet hStSb hExec hStSb rfl
          have hLen : (executingVmsFor w.coreWorld w.sandboxId).length ≤ 1 := by
            rcases hExecBound with hS | hN
            · simp [hS]
            · simp [hN]
          have hBefore := executingVmsFor_eq_singleton_of_mem_bound w.coreWorld w.sandboxId vm stored hLen hVmGet hStSb hExec
          refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
            (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
            hUpEq.trans hCtrlUp, hCapNoOrig,
            (fun hR => by rw [hPhase] at hR; cases hR),
            (fun _ => ⟨⟨vm, hCurVm, Or.inl (hSameExec.trans hBefore)⟩, hTermFalse, (hPausing hPhase).2.2.1, (hPausing hPhase).2.2.2⟩),
            (fun hPa => by rw [hPhase] at hPa; cases hPa),
            (fun hS => by rw [hPhase] at hS; cases hS),
            (fun hRv => by rw [hPhase] at hRv; cases hRv),
            (fun hD => by rw [hPhase] at hD; cases hD),
            hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
          simp [abstractState, abstractPhase, hPhase, hSameExec]
    · rw [hPhase] at hRv; cases hRv

  | workerStopVm id ep gen vm dec hNotCrash hCmd hWork =>
    rcases handle_worker_stop_vm_contract_proof w.coreWorld id w.sandboxId ep gen vm dec hCmd hWork with
      ⟨oldRec, stored, w1, hOldGet, hVmGet, hStSb, hPhCases, hPutVm, hVmsEq, hSbsEq, hPlsEq, hUpEq, _⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst hOldEq
    have hPutRaw := worker_put_vm_vms_raw w.coreWorld w1 vm _ hPutVm
    rcases hPutRaw with ⟨vms', hPV, hW1Vms⟩
    have hAllIdx' : AllSandboxVmsIndexed dec.next w.sandboxId :=
      handle_worker_stop_vm_idx w.coreWorld id w.sandboxId ep gen vm dec hCmd hAllIdx hWork
    have hVmUniq' : StoreKeysUnique dec.next.vms := by
      rw [hVmsEq]
      exact put_vm_preserves_vms_keys_unique w.coreWorld w1 vm _ hVmUniq hPutVm
    have hCurVmSb' : ∀ vi v, w.record.current_vm = some vi →
        Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
        v.sandbox = w.sandboxId := by
      intro vi v hvi hGetV
      rw [hVmsEq, hW1Vms] at hGetV
      by_cases hSame : vi = vm
      · subst hSame
        have hEqV := store_get_some_unique _ vms' vi v _ hGetV
          (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPV)
        rw [hEqV]; exact hStSb
      · rw [store_get_put_other _ vmId_lawful_eq w.coreWorld.vms vms' vm vi _ hSame hPV] at hGetV
        exact hCurVmSb vi v hvi hGetV
    rcases hPhCases with ⟨hP, _, hFrz, _⟩ | ⟨hRv, _⟩
    · have hSameExec : executingVmsFor dec.next w.sandboxId = executingVmsFor w.coreWorld w.sandboxId := by
        rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
        exact executingVmsFor_put_non_executing_replace w.coreWorld vms' w.sandboxId vm stored _
          hPV hVmGet (Or.inr (by rw [hFrz]; simp)) (Or.inr (by simp))
      refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
        (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rw [hP] at hR; cases hR),
        (fun _ => by rcases hPausing hP with ⟨⟨vm0, hv0, he0⟩, ht, hs, hop⟩; exact ⟨⟨vm0, hv0, hSameExec.symm ▸ he0⟩, ht, hs, hop⟩),
        (fun hPa => by rw [hP] at hPa; cases hPa),
        (fun hS => by rw [hP] at hS; cases hS),
        (fun hRv => by rw [hP] at hRv; cases hRv),
        (fun hD => by rw [hP] at hD; cases hD),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hSameExec]
    · rcases executingVmsFor_put_non_executing_preserves_le1 w.coreWorld vms' w.sandboxId vm _
        hPV hVmUniq (hRevoking hRv).1 (Or.inr (by simp)) with hSame | hNil
      · have hSameExec : executingVmsFor dec.next w.sandboxId = executingVmsFor w.coreWorld w.sandboxId := by
          rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
          exact hSame
        refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
          (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
          hUpEq.trans hCtrlUp, hCapNoOrig,
          (fun hR => by rw [hRv] at hR; cases hR),
          (fun hP => by rw [hRv] at hP; cases hP),
          (fun hPa => by rw [hRv] at hPa; cases hPa),
          (fun hS => by rw [hRv] at hS; cases hS),
          (fun _ => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hSameExec], ht, hs⟩),
          (fun hD => by rw [hRv] at hD; cases hD),
          hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
        simp [abstractState, abstractPhase, hSameExec]
      · have hAfter : executingVmsFor dec.next w.sandboxId = [] := by
          rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
          exact hNil
        cases hBefore : executingVmsFor w.coreWorld w.sandboxId with
        | nil =>
          refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
            (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
            hUpEq.trans hCtrlUp, hCapNoOrig,
            (fun hR => by rw [hRv] at hR; cases hR),
            (fun hP => by rw [hRv] at hP; cases hP),
            (fun hPa => by rw [hRv] at hPa; cases hPa),
            (fun hS => by rw [hRv] at hS; cases hS),
            (fun _ => ⟨by simp [hAfter], (hRevoking hRv).2.1, (hRevoking hRv).2.2⟩),
            (fun hD => by rw [hRv] at hD; cases hD),
            hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
          simp [abstractState, abstractPhase, hRv, hBefore, hAfter]
        | cons x xs =>
          have hXsNil : xs = [] := by
            have := (hRevoking hRv).1; rw [hBefore] at this; cases xs <;> simp at this ⊢
          subst hXsNil
          refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
            (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
            hUpEq.trans hCtrlUp, hCapNoOrig,
            (fun hR => by rw [hRv] at hR; cases hR),
            (fun hP => by rw [hRv] at hP; cases hP),
            (fun hPa => by rw [hRv] at hPa; cases hPa),
            (fun hS => by rw [hRv] at hS; cases hS),
            (fun _ => ⟨by simp [hAfter], (hRevoking hRv).2.1, (hRevoking hRv).2.2⟩),
            (fun hD => by rw [hRv] at hD; cases hD),
            hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
          have hSim := KernelStep.revokeStopVm (abstractState w) x hNotCrash
            (by simp [abstractState, abstractPhase, hRv])
            (by simp [abstractState, hBefore])
          simpa [abstractState, abstractPhase, hRv, hAfter] using hSim

  | workerCleanup id dec hNotCrash hCmdDisj hWork =>
    rcases hCmdDisj with ⟨ep, gen, vm, slot, hCmd⟩ | ⟨gen, vm, hCmd⟩ | ⟨gen, slot, hCmd⟩
    · -- AbortPrepare
      rcases handle_worker_cleanup_contract_proof.1 w.coreWorld id w.sandboxId ep gen vm slot dec hCmd hWork with
        ⟨oldRec, w1, hOldGet, hPutVm, hVmsEq, hSbsEq, hPlsEq, hUpEq, _⟩
      have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
      subst hOldEq
      rcases handle_worker_abort_prepare_aux w.coreWorld id w.sandboxId ep gen vm slot dec hCmd hWork hAllIdx with
        ⟨hFresh, hAllIdx'⟩
      have hPutRaw := worker_put_vm_vms_raw w.coreWorld w1 vm _ hPutVm
      rcases hPutRaw with ⟨vms', hPV, hW1Vms⟩
      have hExecEq : executingVmsFor dec.next w.sandboxId = executingVmsFor w.coreWorld w.sandboxId := by
        rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
        exact executingVmsFor_put_non_executing_new w.coreWorld vms' w.sandboxId vm _ hPV hFresh (Or.inr (by simp))
      have hVmUniq' : StoreKeysUnique dec.next.vms := by
        rw [hVmsEq]
        exact put_vm_preserves_vms_keys_unique w.coreWorld w1 vm _ hVmUniq hPutVm
      have hCurVmSb' : ∀ vi v, w.record.current_vm = some vi →
          Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
          v.sandbox = w.sandboxId := by
        intro vi v hvi hGetV
        rw [hVmsEq, hW1Vms] at hGetV
        by_cases hSame : vi = vm
        · subst hSame
          have hEqV := store_get_some_unique _ vms' vi v _ hGetV
            (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPV)
          rw [hEqV]
        · rw [store_get_put_other _ vmId_lawful_eq w.coreWorld.vms vms' vm vi _ hSame hPV] at hGetV
          exact hCurVmSb vi v hvi hGetV
      refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
        (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
        (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
        (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                       exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
        (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                      exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
        (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
        (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hExecEq]
    · -- CleanupVm
      rcases handle_worker_cleanup_contract_proof.2.1 w.coreWorld id w.sandboxId gen vm dec hCmd hWork with
        ⟨stored, w1, hVmGet, hStSb, hPutVm, hVmsEq, hSbsEq, hPlsEq, hUpEq, _⟩
      have hStopped := handle_worker_cleanup_vm_stopped w.coreWorld id w.sandboxId gen vm stored dec hCmd hVmGet hWork
      have hAllIdx' := handle_worker_cleanup_vm_idx w.coreWorld id w.sandboxId gen vm dec hCmd hAllIdx hWork
      have hPutRaw := worker_put_vm_vms_raw w.coreWorld w1 vm _ hPutVm
      rcases hPutRaw with ⟨vms', hPV, hW1Vms⟩
      have hExecEq : executingVmsFor dec.next w.sandboxId = executingVmsFor w.coreWorld w.sandboxId := by
        rw [executingVmsFor_congr dec.next { w.coreWorld with vms := vms' } w.sandboxId (hVmsEq.trans hW1Vms)]
        exact executingVmsFor_put_non_executing_replace w.coreWorld vms' w.sandboxId vm stored _
          hPV hVmGet (Or.inr (by rw [hStopped]; simp)) (Or.inr (by simp))
      have hVmUniq' : StoreKeysUnique dec.next.vms := by
        rw [hVmsEq]
        exact put_vm_preserves_vms_keys_unique w.coreWorld w1 vm _ hVmUniq hPutVm
      have hCurVmSb' : ∀ vi v, w.record.current_vm = some vi →
          Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId dec.next.vms vi = ok (some v) →
          v.sandbox = w.sandboxId := by
        intro vi v hvi hGetV
        rw [hVmsEq, hW1Vms] at hGetV
        by_cases hSame : vi = vm
        · subst hSame
          have hEqV := store_get_some_unique _ vms' vi v _ hGetV
            (store_get_put_same _ vmId_lawful_eq w.coreWorld.vms vms' vi _ hPV)
          rw [hEqV]; exact hStSb
        · rw [store_get_put_other _ vmId_lawful_eq w.coreWorld.vms vms' vm vi _ hSame hPV] at hGetV
          exact hCurVmSb vi v hvi hGetV
      refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], hVmUniq', hAllIdx', hCurVmSb',
        (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
        (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
        (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                       exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
        (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                      exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
        (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
        (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hExecEq]
    · -- CleanupSlot
      rcases handle_worker_cleanup_contract_proof.2.2 w.coreWorld id w.sandboxId gen slot dec hCmd hWork with
        ⟨hSbsEq, hVmsEq, hPlsEq, hUpEq, _⟩
      have hSub := handle_worker_cleanup_slot_vi w.coreWorld id w.sandboxId gen slot dec hCmd hWork
      have hAllIdx' := all_indexed_of_vms_eq_and_subset w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hSub
      have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
      refine ⟨⟨by rwa [hSbsEq], by rwa [hSbsEq], by rwa [hVmsEq], hAllIdx',
        (fun vi v hvi hv => hCurVmSb vi v hvi (by rwa [hVmsEq] at hv)),
        (current_capture_congr dec.next w.coreWorld w.sandboxId w.record hPlsEq).trans hCurCap,
        hUpEq.trans hCtrlUp, hCapNoOrig,
        (fun hR => by rcases hRun hR with ⟨⟨vm, hv, he⟩, ht, hs⟩; exact ⟨⟨vm, hv, hExecEq.trans he⟩, ht, hs⟩),
        (fun hP => by rcases hPausing hP with ⟨⟨vm, hv, he⟩, ht, hs, hop⟩; exact ⟨⟨vm, hv, hExecEq.symm ▸ he⟩, ht, hs, hop⟩),
        (fun hPa => by rcases hPaused hPa with ⟨hs, hd, hv, he, ht, hn, hr, hreg, hu, hsp, hac⟩
                       exact ⟨hs, hd, hv, hExecEq.trans he, ht, hn, hr, hreg, hu, hsp, hac⟩),
        (fun hS => by rcases hStarting hS with ⟨hs, hd, ht, hn, hl, hsp, hm, he⟩
                      exact ⟨hs, hd, ht, hn, hl, hsp, hm, by rwa [hExecEq]⟩),
        (fun hRv => by rcases hRevoking hRv with ⟨hl, ht, hs⟩; exact ⟨by rwa [hExecEq], ht, hs⟩),
        (fun hD => by rcases hDestroyed hD with ⟨he, ht, hs⟩; exact ⟨hExecEq.trans he, ht, hs⟩),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
      simp [abstractState, abstractPhase, hExecEq]

  | prepareOriginalContinue id receipt dec nextRec nextHandoff hNotCrash hIdSb hPrep hNextGet hNextCap =>
    rcases prepare_original_continue_contract_proof w.coreWorld id receipt dec hPrep with
      ⟨oldRec, updated, h, h', _, hOldGet, hOldPh, _, hOldVm, hVmsEq, hUp, hPut,
       hUpdPh, hUpdTerm, hUpdVm, hUpdSnap, hCapOld, hCapNew, hOrigSome, hDisj, _⟩
    rw [hIdSb] at hOldGet hPut hCapOld hCapNew
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    have hHandOld : w.handoff = some h := Result.ok_injective (hCurCap.symm.trans hCapOld)
    have hHandNew : nextHandoff = some h' := Result.ok_injective (hNextCap.symm.trans hCapNew)
    subst hHandNew
    have hRevoked : h'.eligibility = .Revoked := by
      rcases hDisj with hMay | ⟨_, hhEq, _, hEl, _⟩ | ⟨_, hElCap, _, _, hOrigPre, _⟩
      · exact may_reactivate_original_implies_revoked h' hMay
      · rw [hhEq]; exact hEl
      · exfalso
        have hNone := hCapNoOrig h hHandOld hElCap
        rw [hNone] at hOrigPre; cases hOrigPre
    rcases prepare_original_continue_preserves_ri_and_op_epoch w.coreWorld id receipt dec hPrep with
      ⟨hRiEq, hOpEpPres⟩
    rw [hIdSb] at hOpEpPres
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v (by rw [hUpdVm] at hvi; rw [← hvi, hOldVm]) (by rwa [hVmsEq] at hv)),
      hNextCap, by simp [hUp, hNotCrash],
      (fun h0 hEq0 hEl0 => by have := Option.some.inj hEq0.symm; subst this; rw [hRevoked] at hEl0; cases hEl0),
      (fun hR => by rw [hUpdPh] at hR; cases hR),
      (fun _ => ⟨⟨id.vm, hUpdVm, by rw [hExecEq]; have := (hPausing hOldPh).1; rcases this with ⟨vm0, hv0, he0⟩; have : vm0 = id.vm := Option.some.inj (hv0.symm.trans hOldVm); subst this; exact he0⟩, hUpdTerm, (hPausing hOldPh).2.2.1,
        hOpEpPres w.record updated hGetRec (hPausing hOldPh).2.2.2 hNextGet⟩),
      (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
      (fun hS => by rw [hUpdPh] at hS; cases hS),
      (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
      (fun hD => by rw [hUpdPh] at hD; cases hD),
      hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨h1, _, _, h4⟩; exact ⟨h1, (by rw [hUpdPh]; intro hh; cases hh), (by rw [hUpdPh]; intro hh; cases hh), Or.inl (h4.elim _root_.id (fun hd => absurd (hOldPh.symm.trans hd) (by intro hh; cases hh)))⟩),
      hCoh, hProm, hPromUncom⟩, ?_⟩
    rcases (hPausing hOldPh).1 with ⟨vm0, hv0, hSing | hNil⟩
    · have : vm0 = id.vm := Option.some.inj (hv0.symm.trans hOldVm); subst this
      cases hOldOrig : w.handoff.bind (·.original_continuation) with
      | some oc =>
        right
        simp [abstractState, abstractPhase, hOldPh, hUpdPh, hUpdSnap, hExecEq, hSing, hOldOrig, hOrigSome]
      | none =>
        left
        have hSim := KernelStep.pauseFailedContinue (abstractState w) (↑id.vm) hNotCrash
          (by simp [abstractState, abstractPhase, hOldPh, hSing, hOldOrig])
          (by simp [abstractState, hSing])
        simpa [abstractState, abstractPhase, hOldPh, hUpdPh, hUpdSnap, hExecEq, hSing, hOrigSome] using hSim
    · right
      simp [abstractState, abstractPhase, hOldPh, hUpdPh, hUpdSnap, hExecEq, hNil]

  | publishOriginalContinued id dec nextRec hNotCrash hIdSb hPub hLedMatch hNextGet =>
    rcases publish_original_continued_contract_proof w.coreWorld id dec hPub with
      ⟨oldRec, updated, _, _, hOldGet, _, hOldVm, hVmsEq, hUp, hPut,
       hUpdPh, hUpdTerm, hUpdVm, hUpdSnap, _, hCases, _⟩
    rw [hIdSb] at hOldGet hPut
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    rcases publish_original_continued_preserves_ri_and_capture w.coreWorld id dec hPub hLedMatch with ⟨hRiEq, hCapPres⟩
    rw [hIdSb] at hCapPres
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hCapNext := (hCapPres w.record updated hGetRec hNextGet).trans hCurCap
    rcases hCases with ⟨hOldRun, hWorldEq⟩ | ⟨hOldPausing, vm, hVmGet, hVmExec⟩
    · rw [hWorldEq] at hNextGet
      have hSameRec : updated = w.record := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId updated w.record hNextGet hGetRec
      subst hSameRec
      rw [hWorldEq]
      refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
        (fun hR => ⟨(hRun hR).1, (hRun hR).2.1, rfl⟩),
        (fun hP => by rw [hOldRun] at hP; cases hP),
        (fun hPa => by rw [hOldRun] at hPa; cases hPa),
        (fun hS => by rw [hOldRun] at hS; cases hS),
        (fun hRv => by rw [hOldRun] at hRv; cases hRv),
        (fun hD => by rw [hOldRun] at hD; cases hD),
        hWriteOnce, hSettled, hCoh, hProm, hPromUncom⟩, Or.inr rfl⟩
    · have hVmSb := hCurVmSb id.vm vm hOldVm hVmGet
      have hLen : (executingVmsFor w.coreWorld w.sandboxId).length ≤ 1 := by
        rcases (hPausing hOldPausing).1 with ⟨_, _, hS | hN⟩
        · simp [hS]
        · simp [hN]
      have hSing := executingVmsFor_eq_singleton_of_mem_bound w.coreWorld w.sandboxId id.vm vm hLen hVmGet hVmSb hVmExec
      refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
        (fun vi v hvi hv => hCurVmSb vi v (by rw [hUpdVm] at hvi; rw [← hvi, hOldVm]) (by rwa [hVmsEq] at hv)),
        hCapNext, by simp [hUp, hNotCrash], hCapNoOrig,
        (fun _ => ⟨⟨id.vm, hUpdVm, hExecEq.trans hSing⟩, hUpdTerm, rfl⟩),
        (fun hP => by rw [hUpdPh] at hP; cases hP),
        (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
        (fun hS => by rw [hUpdPh] at hS; cases hS),
        (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
        (fun hD => by rw [hUpdPh] at hD; cases hD),
        hWriteOnce,
        (fun hMat => by rcases hSettled hMat with ⟨hp, _, _, hA | hD⟩
                        · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inl hA⟩
                        · rw [hOldPausing] at hD; cases hD),
        hCoh, hProm, hPromUncom⟩, ?_⟩
      cases hOrig : w.handoff.bind (·.original_continuation) with
      | some oc =>
        right; simp [abstractState, abstractPhase, hOldPausing, hUpdPh, hUpdSnap, hExecEq, hSing, hOrig]
      | none =>
        left
        have hSim := KernelStep.pauseFailedContinue (abstractState w) id.vm.val hNotCrash
          (by simp [abstractState, abstractPhase, hOldPausing, hSing, hOrig])
          (by simp [abstractState, hSing])
        simpa [abstractState, abstractPhase, hUpdPh, hUpdSnap, hExecEq, hSing] using hSim

  | publishPaused source dec nextRec nextHandoff watchesOk branchesOk hostOk ctxOk branchesStillOk
      leaseSc opId svcPlan facts ps pm psd acc nowMs hNotCrash hCommitStart hDrain hPub hNextGet hNextCap hRow hLife =>
    have hUnfenced : w.centerFenced = false := by
      cases hf : w.centerFenced
      · rfl
      · rw [hf] at hCommitStart
        have hErr := permits_commit_start_blocks_fenced_ok.1
        rw [hCommitStart] at hErr; cases Result.ok_injective hErr
    have hWatches : watchesOk = true :=
      ((decide_pre_freeze_drain_iff_ok watchesOk leaseSc branchesOk hostOk ctxOk branchesStillOk).mp hDrain).1
    have hPubEq := (handle_publication_contract_proof.2.1 w.coreWorld w.sandboxId source).symm.trans hPub
    rcases handle_publication_contract_proof.2.2.2.2 w.coreWorld (.Paused w.sandboxId source) dec hPub with
      ⟨_, hVmsEq, _, hUp, hCapPres⟩
    rcases handle_publish_paused_contract_ok.1.2 w.coreWorld w.sandboxId source dec hPubEq with
      ⟨oldRec, _, _, _, _, _, handoff, updated,
       _, hOldGet, hOldPh, _, _, _, _, _, _, _, _, _, _, _, hClosed, _, _, _, _, _, _, _, _, _,
       hCapOld, hMayStop, hUpdPh, hUpdTerm, hUpdVm, _, hUpdSnap, _, _, _, _, _, hPut⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    have hCommitReg : handoff.commit = .Registered :=
      ((capture_handoff_may_stop_iff_ok handoff).mp hMayStop).1
    have hHandEq : nextHandoff = some handoff := by
      have h := (hCapPres w.sandboxId w.record updated hGetRec hNextGet).trans hCapOld
      exact Result.ok_injective (hNextCap.symm.trans h)
    have hOldHand : w.handoff = some handoff := Result.ok_injective (hCurCap.symm.trans hCapOld)
    have hEmptyBefore : executingVmsFor w.coreWorld w.sandboxId = [] :=
      indexed_vms_closed_implies_empty w.coreWorld w.sandboxId hAllIdx hVmUniq hClosed
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hEmptyAfter : executingVmsFor dec.next w.sandboxId = [] := hExecEq.trans hEmptyBefore
    have hRiEq := handle_publish_paused_preserves_ri w.coreWorld w.sandboxId source dec hPubEq
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hTermFalse := ((row_ready_for_unloaded_iff_ok (toSvcRecord updated) opId svcPlan).mp hRow).1
    have hEndEq := ((unload_outcome_lifetime_valid_unloaded_iff_ok facts ps w.expectedEndAtMs pm psd acc nowMs).mp hLife).2.1
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi _ hvi _ => by rw [hUpdVm] at hvi; cases hvi),
      hNextCap, by simp [hUp, hNotCrash],
      (fun h0 hEq0 hEl0 => hCapNoOrig h0 (by rw [hOldHand, ← hHandEq]; exact hEq0) hEl0),
      (fun hR => by rw [hUpdPh] at hR; cases hR),
      (fun hP => by rw [hUpdPh] at hP; cases hP),
      (fun _ => ⟨by simp [hUpdSnap], rfl, hUpdVm, hEmptyAfter, hTermFalse, by simp,
        (fun _ => hWatches), ⟨handoff, hHandEq, hCommitReg⟩, hEndEq, rfl, rfl⟩),
      (fun hS => by rw [hUpdPh] at hS; cases hS),
      (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
      (fun hD => by rw [hUpdPh] at hD; cases hD),
      (fun _ hAct => by cases hAct),
      (fun hMat => by cases hMat),
      (fun _ => ⟨hUnfenced, by rw [(hCoh hNotCrash).2]⟩),
      hProm, hPromUncom⟩, Or.inl ?_⟩
    have hSim := KernelStep.pauseCommittedFromFrozen (abstractState w) source.snapshot.val hNotCrash
      (by simp [abstractState, abstractPhase, hOldPh, hEmptyBefore])
      (by simp [abstractState, hEmptyBefore])
    simpa [abstractState, abstractPhase, hUpdPh, hEmptyAfter, hUpdSnap] using hSim

  | publishRunning dec nextRec hNotCrash hPub hNextGet =>
    have hPubEq := (handle_publication_contract_proof.1 w.coreWorld w.sandboxId).symm.trans hPub
    rcases handle_publication_contract_proof.2.2.2.2 w.coreWorld (.Running w.sandboxId) dec hPub with
      ⟨_, hVmsEq, _, hUp, hCapPres⟩
    rcases handle_publish_running_contract_ok.1.2 w.coreWorld w.sandboxId dec hPubEq with
      ⟨oldRec, vmId, vm, _, _, _, _, updated, _,
       _, hOldGet, hOldPh, _, hOldVm, hVmGet, hVmExec,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       hUpdPh, hUpdTerm, _, _, _, _, _, hPut, _⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    rcases handle_publish_running_preserves_ri_and_snap w.coreWorld w.sandboxId dec hPubEq with ⟨hRiEq, hSnapVmPres⟩
    rcases hSnapVmPres w.record updated hGetRec hNextGet with ⟨hUpdSnap, hUpdVm0⟩
    have hUpdVm : updated.current_vm = some vmId := hUpdVm0.trans hOldVm
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hCapNext := (hCapPres w.sandboxId w.record updated hGetRec hNextGet).trans hCurCap
    have hVmSb := hCurVmSb vmId vm hOldVm hVmGet
    have hExecBefore : executingVmsFor w.coreWorld w.sandboxId = [vmId.val] := by
      rcases (hStarting hOldPh).2.2.2.2.2.2.2 with ⟨hNil, _⟩ | ⟨vm0, _, hSing, _⟩
      · exfalso
        have hIn := mem_executingVmsFor_of_get_some w.coreWorld w.sandboxId vmId vm hVmGet hVmSb hVmExec
        rw [hNil] at hIn; cases hIn
      · have hIn := mem_executingVmsFor_of_get_some w.coreWorld w.sandboxId vmId vm hVmGet hVmSb hVmExec
        rw [hSing] at hIn
        have := List.mem_singleton.mp hIn
        rw [hSing, this]
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hExecAfter : executingVmsFor dec.next w.sandboxId = [vmId.val] := hExecEq.trans hExecBefore
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi v hvi hv => hCurVmSb vi v (by rw [hUpdVm] at hvi; rw [← hvi, hOldVm]) (by rwa [hVmsEq] at hv)),
      hCapNext, by simp [hUp, hNotCrash], hCapNoOrig,
      (fun _ => ⟨⟨vmId, hUpdVm, hExecAfter⟩, hUpdTerm, rfl⟩),
      (fun hP => by rw [hUpdPh] at hP; cases hP),
      (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
      (fun hS => by rw [hUpdPh] at hS; cases hS),
      (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
      (fun hD => by rw [hUpdPh] at hD; cases hD),
      hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨_, _, hNS, _⟩; exact absurd hOldPh hNS),
      hCoh, hProm, hPromUncom⟩, Or.inr ?_⟩
    simp [abstractState, abstractPhase, hOldPh, hUpdPh, hExecBefore, hExecAfter, hUpdSnap]

  | publishDestroyed dec nextRec hNotCrash hPub hNextGet =>
    have hPubEq := (handle_publication_contract_proof.2.2.1 w.coreWorld w.sandboxId).symm.trans hPub
    rcases handle_publication_contract_proof.2.2.2.2 w.coreWorld (.Destroyed w.sandboxId) dec hPub with
      ⟨_, hVmsEq, _, hUp, hCapPres⟩
    rcases handle_publish_destroyed_contract_ok.1.2 w.coreWorld w.sandboxId dec hPubEq with
      ⟨oldRec, _, _, updated,
       _, hOldGet, hOldPh, _, _, hClosed, _, _, _, _, _, _, _, _, _, _,
       hUpdPh, hUpdTerm, hUpdVm, _, _, _, _, _, hPut⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    rcases handle_publish_destroyed_preserves_ri_and_snap w.coreWorld w.sandboxId dec hPubEq with ⟨hRiEq, hSnapPres⟩
    have hUpdSnap := hSnapPres w.record updated hGetRec hNextGet
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hCapNext := (hCapPres w.sandboxId w.record updated hGetRec hNextGet).trans hCurCap
    have hEmptyBefore := indexed_vms_closed_implies_empty w.coreWorld w.sandboxId hAllIdx hVmUniq hClosed
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hEmptyAfter : executingVmsFor dec.next w.sandboxId = [] := hExecEq.trans hEmptyBefore
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi _ hvi _ => by rw [hUpdVm] at hvi; cases hvi),
      hCapNext, by simp [hUp, hNotCrash], hCapNoOrig,
      (fun hR => by rw [hUpdPh] at hR; cases hR),
      (fun hP => by rw [hUpdPh] at hP; cases hP),
      (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
      (fun hS => by rw [hUpdPh] at hS; cases hS),
      (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
      (fun _ => ⟨hEmptyAfter, hUpdTerm, rfl⟩),
      hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨hp, _, _, hAd | hDes⟩
                      · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inl hAd⟩
                      · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inr hUpdPh⟩),
      hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    have hSim := KernelStep.completeDestroy (abstractState w) hNotCrash
      (by simp [abstractState, abstractPhase, hOldPh])
      (by simp [abstractState, hEmptyBefore])
    simpa [abstractState, abstractPhase, hUpdPh, hEmptyAfter, hUpdSnap] using hSim

  | publishFailure fk dec nextRec hNotCrash hPub hNextGet =>
    have hPubEq := (handle_publication_contract_proof.2.2.2.1 w.coreWorld w.sandboxId fk).symm.trans hPub
    rcases handle_publication_contract_proof.2.2.2.2 w.coreWorld (.Failed w.sandboxId fk) dec hPub with
      ⟨_, hVmsEq, _, hUp, hCapPres⟩
    rcases handle_publish_failure_contract_ok.1.2 w.coreWorld w.sandboxId fk dec hPubEq with
      ⟨oldRec, _, _, _, updated,
       _, hOldGet, hOldPh, _, _, _, hClosed, _, _, _, _, _, _, _, _, _, _, _,
       hUpdPh, hUpdTerm, hUpdVm, _, _, _, _, _, hPut⟩
    have hOldEq := store_get_some_unique _ w.coreWorld.sandboxes w.sandboxId oldRec w.record hOldGet hGetRec
    subst oldRec
    have hNextEq := store_get_some_unique _ dec.next.sandboxes w.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hPut)
    subst nextRec
    rcases handle_publish_failure_preserves_ri_and_snap w.coreWorld w.sandboxId fk dec hPubEq with ⟨hRiEq, hSnapPres⟩
    have hUpdSnap := hSnapPres w.record updated hGetRec hNextGet
    have hAllIdx' := all_indexed_of_ri_eq w.coreWorld dec.next w.sandboxId hAllIdx hVmsEq hRiEq
    have hSbUniq' := store_put_preserves_keys_unique _ sandboxId_lawful_eq
      w.coreWorld.sandboxes dec.next.sandboxes w.sandboxId updated hSbUniq hPut
    have hCapNext := (hCapPres w.sandboxId w.record updated hGetRec hNextGet).trans hCurCap
    have hEmptyBefore := indexed_vms_closed_implies_empty w.coreWorld w.sandboxId hAllIdx hVmUniq hClosed
    have hExecEq := executingVmsFor_congr dec.next w.coreWorld w.sandboxId hVmsEq
    have hEmptyAfter : executingVmsFor dec.next w.sandboxId = [] := hExecEq.trans hEmptyBefore
    refine ⟨⟨hNextGet, hSbUniq', by rwa [hVmsEq], hAllIdx',
      (fun vi _ hvi _ => by rw [hUpdVm] at hvi; cases hvi),
      hCapNext, by simp [hUp, hNotCrash], hCapNoOrig,
      (fun hR => by rw [hUpdPh] at hR; cases hR),
      (fun hP => by rw [hUpdPh] at hP; cases hP),
      (fun hPa => by rw [hUpdPh] at hPa; cases hPa),
      (fun hS => by rw [hUpdPh] at hS; cases hS),
      (fun hRv => by rw [hUpdPh] at hRv; cases hRv),
      (fun _ => ⟨hEmptyAfter, hUpdTerm, rfl⟩),
      hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨hp, _, _, hAd | hDes⟩
                      · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inl hAd⟩
                      · exact ⟨hp, by simp [hUpdPh], by simp [hUpdPh], Or.inr hUpdPh⟩),
      hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    have hSim := KernelStep.completeDestroy (abstractState w) hNotCrash
      (by simp [abstractState, abstractPhase, hOldPh])
      (by simp [abstractState, hEmptyBefore])
    simpa [abstractState, abstractPhase, hUpdPh, hEmptyAfter, hUpdSnap] using hSim

  | adoptSuccessor hNotCrash hPhase =>
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨hp, hnp, hns, _⟩; exact ⟨hp, hnp, hns, Or.inl rfl⟩),
      hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    exact KernelStep.adoptSuccessor (abstractState w) hNotCrash
      (by simp [abstractState, abstractPhase, hPhase])

  | releasePin n hNotCrash hPinsEq =>
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce,
      (fun hMat => by rcases hSettled hMat with ⟨hp, _, _, _⟩; rw [hPinsEq] at hp; exact Nat.noConfusion hp),
      hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    exact KernelStep.releasePin (abstractState w) n hNotCrash hPinsEq

  | retireSettleMaterial facts restored writerAndCleanupClosed plan settlement hNotCrash hRet =>
    have hRetFacts :=
      (permits_terminal_retirement_iff_ok
        facts restored (toSvcRecord w.record) writerAndCleanupClosed (decide (w.openPins = 0))).mp hRet
    have hPinsZero : w.openPins = 0 := of_decide_eq_true hRetFacts.2.2.2.2.2
    have hDes : w.record.phase = .Destroyed :=
      (toSvcPhase_eq_Destroyed_iff w.record.phase).mp hRetFacts.2.2.2.1
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing,
      (fun hP => by rw [hDes] at hP; cases hP),
      (fun hS => by rw [hDes] at hS; cases hS),
      hRevoking, hDestroyed, hWriteOnce,
      (fun _ => ⟨hPinsZero, by simp [hDes], by simp [hDes], Or.inr hDes⟩),
      hCoh, hProm, hPromUncom⟩, Or.inl ?_⟩
    exact KernelStep.settleMaterial (abstractState w) hNotCrash hPinsZero
      (by simp [abstractState, abstractPhase, hDes])
      (by simp [abstractState, abstractPhase, hDes])
      (Or.inr (by simp [abstractState, abstractPhase, hDes]))

  | crash dec hNotCrash hRt =>
    rcases (handle_runtime_contract_proof.1 w.coreWorld dec).mp hRt with ⟨_, _, hNextEq⟩
    rw [hNextEq]
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, rfl, hCapNoOrig,
      hRun, hPausing,
      (fun hP => by rcases hPaused hP with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
                    exact ⟨h1, h2, h3, h4, h5, h6, (fun h => by cases h), h8, h9, h10, h11⟩),
      hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled,
      (fun hC => by cases hC), hProm, hPromUncom⟩, Or.inl ?_⟩
    exact KernelStep.crash (abstractState w) hNotCrash

  | recover dec reconnected readOk reaffirmed recAction hCrash hRt hRec hPromRec =>
    rcases (handle_runtime_contract_proof.2.1 w.coreWorld dec).mp hRt with ⟨_, _, hNextEq⟩
    rw [hNextEq]
    have hReaff : reaffirmed = true :=
      ((recover_lifts_fence_requires_reaffirm_ok reconnected readOk reaffirmed).mp hRec).2.2
    have hActEx := recover_promote_after_crash_exhaustive_ok w.promote
    have hPromOk : Extracted.SandboxControllerCore.promote.recover_promote_after_crash w.promote = ok recAction →
        w.promote.state = .Idle ∨ w.promote.state = .WinnerPinned ∨
        w.promote.state = .Mode1Applying ∨ w.promote.state = .Mode1Committed ∨
        w.promote.state = .Settled := by
      intro _; cases w.promote.state <;> simp
    have hPromFlags := promote_recoverable_implies_flags w.promote hProm
    have hCoh' : (false = false → (!reaffirmed) = false ∧ w.durableVersion = w.durableVersion) :=
      fun _ => ⟨by simp [hReaff], rfl⟩
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, rfl, hCapNoOrig,
      hRun, hPausing,
      (fun hP => by rcases hPaused hP with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
                    exact ⟨h1, h2, h3, h4, h5, h6, (fun _ => by rw [hP]), h8, h9, h10, h11⟩),
      hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled, hCoh',
      hProm, hPromUncom⟩, Or.inl ?_⟩
    exact KernelStep.recover (abstractState w) hCrash

  | promotePinWinner branchId snapId nextProm hNotCrash hNoRev hNoDes hIdle hPin =>
    have hNextRec := winner_recoverable_before_or_after_crash_ok.2.1 w.promote nextProm branchId snapId hProm hPin
    have hPinSpec := begin_promote_pin_winner_spec_ok
    have hBranchNz : branchId ≠ 0#u64 := by
      intro h0; have hErr := hPinSpec.1 w.promote branchId snapId (Or.inl h0)
      rw [hPin] at hErr; cases Result.ok_injective hErr
    have hSnapNz : snapId ≠ 0#u64 := by
      intro h0; have hErr := hPinSpec.1 w.promote branchId snapId (Or.inr h0)
      rw [hPin] at hErr; cases Result.ok_injective hErr
    have hNextEq := hPinSpec.2.1 w.promote branchId snapId hBranchNz hSnapNz hIdle
    rw [hPin] at hNextEq
    have hPromEq : nextProm = {
        state := .WinnerPinned
        winner_branch_id := branchId
        winner_snapshot_id := snapId
        mode1_commit_version := 0#u64
        winner_pinned_mode2 := true
        mode1_durable := false } := by
      injection (Result.ok_injective hNextEq)
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled, hCoh,
      hNextRec, (fun _ => by rw [hPromEq])⟩, Or.inl ?_⟩
    have hSim := KernelStep.promotePinWinner (abstractState w) hNotCrash
      (fun hT => hNoDes (abstractPhase_eq_Terminated w hT))
      (by simp [abstractState, abstractPromotePhase, hIdle])
    simpa [abstractState, abstractPhase, abstractPromotePhase, hPromEq] using hSim

  | promoteApplyMode1 nextProm hNotCrash hNoRev hNoDes hWp hApp =>
    have hNextRec := winner_recoverable_before_or_after_crash_ok.2.2.1 w.promote nextProm hProm hApp
    have hAppSpec := begin_promote_mode1_apply_spec_ok
    have hPinTrue : w.promote.winner_pinned_mode2 = true := by
      cases hp : w.promote.winner_pinned_mode2
      · have hErr := hAppSpec.2 w.promote (Or.inr (Or.inr (Or.inr (Or.inl hp))))
        rw [hApp] at hErr; cases Result.ok_injective hErr
      · rfl
    have hBrPos : 0 < w.promote.winner_branch_id.val := by
      by_contra hLe; have h0 : w.promote.winner_branch_id = 0#u64 := by scalar_tac
      have hErr := hAppSpec.2 w.promote (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0)))))
      rw [hApp] at hErr; cases Result.ok_injective hErr
    have hSnPos : 0 < w.promote.winner_snapshot_id.val := by
      by_contra hLe; have h0 : w.promote.winner_snapshot_id = 0#u64 := by scalar_tac
      have hErr := hAppSpec.2 w.promote (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0)))))
      rw [hApp] at hErr; cases Result.ok_injective hErr
    have hNextEq := hAppSpec.1 w.promote (Or.inl hWp) hPinTrue hBrPos hSnPos
    rw [hApp] at hNextEq
    have hPromEq : nextProm = {
        state := .Mode1Applying
        winner_branch_id := w.promote.winner_branch_id
        winner_snapshot_id := w.promote.winner_snapshot_id
        mode1_commit_version := w.promote.mode1_commit_version
        winner_pinned_mode2 := true
        mode1_durable := w.promote.mode1_durable } := by
      injection (Result.ok_injective hNextEq)
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled, hCoh,
      hNextRec, (fun _ => by rw [hPromEq]; exact hPromUncom (Or.inl hWp))⟩, Or.inl ?_⟩
    have hSim := KernelStep.promoteApplyMode1 (abstractState w) hNotCrash
      (fun hT => hNoDes (abstractPhase_eq_Terminated w hT))
      (by simp [abstractState, abstractPromotePhase, hWp]) hPinTrue
    simpa [abstractState, abstractPhase, abstractPromotePhase, hPromEq, hPinTrue] using hSim

  | promoteCommitMode1 mode1Ver nextProm hNotCrash hNoRev hNoDes hApplying hCommitStart hCom =>
    have hUnfenced : w.centerFenced = false := by
      cases hf : w.centerFenced
      · rfl
      · rw [hf] at hCommitStart
        have hErr := permits_commit_start_blocks_fenced_ok.1
        rw [hCommitStart] at hErr; cases Result.ok_injective hErr
    have hNextRec := winner_recoverable_before_or_after_crash_ok.2.2.2.1 w.promote nextProm mode1Ver hProm hCom
    have hComSpec := commit_promote_mode1_spec_ok
    have hVerNz : mode1Ver ≠ 0#u64 := by
      intro h0; have hErr := hComSpec.1 w.promote mode1Ver h0
      rw [hCom] at hErr; cases Result.ok_injective hErr
    have hPinTrue := (promote_recoverable_implies_flags w.promote hProm).2.2.1 (Or.inr hApplying)
    have hBrPos : 0 < w.promote.winner_branch_id.val := by
      unfold Extracted.SandboxControllerCore.promote.promote_winner_recoverable at hProm
      simp only [hApplying] at hProm
      by_contra hLe; have h0 : ¬ (w.promote.winner_branch_id > 0#u64) := by scalar_tac
      simp [hPinTrue, h0] at hProm
    have hSnPos : 0 < w.promote.winner_snapshot_id.val := by
      unfold Extracted.SandboxControllerCore.promote.promote_winner_recoverable at hProm
      simp only [hApplying] at hProm
      by_contra hLe; have h0 : ¬ (w.promote.winner_snapshot_id > 0#u64) := by scalar_tac
      simp [hPinTrue, h0] at hProm
    have hNextEq := hComSpec.2.1 w.promote mode1Ver hVerNz hApplying hPinTrue hBrPos hSnPos
    rw [hCom] at hNextEq
    have hPromEq : nextProm = {
        state := .Mode1Committed
        winner_branch_id := w.promote.winner_branch_id
        winner_snapshot_id := w.promote.winner_snapshot_id
        mode1_commit_version := mode1Ver
        winner_pinned_mode2 := true
        mode1_durable := true } := by
      injection (Result.ok_injective hNextEq)
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled,
      (fun _ => ⟨hUnfenced, by rw [(hCoh hNotCrash).2]⟩),
      hNextRec, (fun h => by rw [hPromEq] at h; rcases h with h | h <;> cases h)⟩, Or.inl ?_⟩
    have hSim := KernelStep.promoteCommitMode1 (abstractState w) hNotCrash
      (fun hT => hNoDes (abstractPhase_eq_Terminated w hT))
      (by simp [abstractState, abstractPromotePhase, hApplying]) hPinTrue
    simpa [abstractState, abstractPhase, abstractPromotePhase, hPromEq, hPinTrue] using hSim

  | promoteSettle nextProm hNotCrash hDec hSet =>
    have hNextRec := winner_recoverable_before_or_after_crash_ok.2.2.2.2.1 w.promote nextProm hProm hSet
    rcases (decide_promote_delete_mode2_winner_iff_ok
      w.promote.state w.promote.mode1_durable w.promote.winner_pinned_mode2).mp hDec with
      ⟨hComSt, hDur, hPin⟩
    have hVerPos : 0 < w.promote.mode1_commit_version.val := by
      unfold Extracted.SandboxControllerCore.promote.promote_winner_recoverable at hProm
      simp only [hComSt] at hProm
      by_contra hLe; have h0 : ¬ (w.promote.mode1_commit_version > 0#u64) := by scalar_tac
      simp [hDur, hPin, h0] at hProm
    have hNextEq := settle_promote_delete_winner_spec_ok.2.1 w.promote hComSt hDur hPin hVerPos
    rw [hSet] at hNextEq
    have hPromEq : nextProm = {
        state := .Settled
        winner_branch_id := w.promote.winner_branch_id
        winner_snapshot_id := w.promote.winner_snapshot_id
        mode1_commit_version := w.promote.mode1_commit_version
        winner_pinned_mode2 := false
        mode1_durable := true } := by
      injection (Result.ok_injective hNextEq)
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled, hCoh,
      hNextRec, (fun h => by rw [hPromEq] at h; rcases h with h | h <;> cases h)⟩, Or.inl ?_⟩
    have hSim := KernelStep.promoteSettle (abstractState w) hNotCrash
      (by simp [abstractState, abstractPromotePhase, hComSt]) hDur hPin
    simpa [abstractState, abstractPhase, abstractPromotePhase, hPromEq, hDur] using hSim

  | promoteAbortUncommitted nextProm hNotCrash hDes hStDisj hDurFalse hIdleOk =>
    have hIdleRec : Extracted.SandboxControllerCore.promote.promote_winner_recoverable nextProm = ok true := by
      have hW := winner_recoverable_before_or_after_crash_ok.1
      unfold Extracted.SandboxControllerCore.promote.promote_record_idle at hIdleOk
      have hEq := Result.ok_injective hIdleOk
      subst hEq
      simpa [Extracted.SandboxControllerCore.promote.promote_record_idle, bind_tc_ok] using hW
    have hIdleSt : nextProm = {
        state := .Idle
        winner_branch_id := 0#u64
        winner_snapshot_id := 0#u64
        mode1_commit_version := 0#u64
        winner_pinned_mode2 := false
        mode1_durable := false } := by
      unfold Extracted.SandboxControllerCore.promote.promote_record_idle at hIdleOk
      exact (Result.ok_injective hIdleOk).symm
    refine ⟨⟨hGetRec, hSbUniq, hVmUniq, hAllIdx, hCurVmSb, hCurCap, hCtrlUp, hCapNoOrig,
      hRun, hPausing, hPaused, hStarting, hRevoking, hDestroyed, hWriteOnce, hSettled, hCoh,
      hIdleRec, (fun h => by rw [hIdleSt] at h; rcases h with h | h <;> cases h)⟩, Or.inl ?_⟩
    have hSim := KernelStep.promoteAbortUncommitted (abstractState w) hNotCrash
      (by simp [abstractState, abstractPhase, hDes])
      (by rcases hStDisj with hW | hA
          · exact Or.inl (by simp [abstractState, abstractPromotePhase, hW])
          · exact Or.inr (by simp [abstractState, abstractPromotePhase, hA]))
      hDurFalse
    simpa [abstractState, abstractPhase, abstractPromotePhase, hIdleSt, hDurFalse] using hSim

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
theorem v9_refinement_core_trace_safety_ok : V9RefinementCoreTraceSafety := by
  intro w₀ w hInv₀ hStar
  induction hStar with
  | refl w0 =>
    exact ⟨hInv₀, v9_refinement_abstraction_sound_ok w0 hInv₀⟩
  | @step wa wb wc hStep _ ih =>
    exact ih (v9_refinement_core_step_simulates_kernel_ok wa wb hInv₀ hStep).1

end Proofs.Properties.SystemRefinement
