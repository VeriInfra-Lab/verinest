import Qedup
import Aeneas
import Proofs.Models.LifecycleKernel
import Proofs.Properties.CrossServiceLiveness.CrossServiceLiveness
import Proofs.Properties.SystemCompositionV9
import Proofs.Properties.SystemRefinement.Contract
import Proofs.Properties.Mode2Operational
import Proofs.Contracts.HostExecution.ScContracts
import Proofs.Contracts.HostExecution.Mode2Contracts
import Proofs.Contracts.CenterStore.RedisBoundary
import Proofs.Contracts.ControllerService.SqliteBoundary
import Proofs.Units.CenterCore.Transitions.Proof.Transitions
import Proofs.Units.CenterStore.Ledger.Proof.Ledger
import Proofs.Units.CenterStore.Authority.Proof.Authority
import Proofs.Units.ControllerCore.CoreSteps.StoreLemmas
import Proofs.Units.ControllerCore.CoreSteps.Proof.CoreSteps
import Proofs.Units.ControllerCore.PauseCommit.Proof.PauseCommit
import Proofs.Units.ControllerCore.Promote.Proof.Promote
import Proofs.Units.ControllerCore.StateMachine.Proof.StateMachine
import Proofs.Units.ControllerService.DataDrain.Proof.DataDrain
import Proofs.Units.ControllerService.FullCapture.Proof.FullCapture
import Proofs.Units.ControllerService.RestoreClaim.Proof.RestoreClaim
import Proofs.Units.ControllerService.Retirement.Proof.Retirement
import Proofs.Units.SandboxRuntime.RestoreLineage.Proof.RestoreLineage
import Proofs.Units.GuestService.BranchdAuth.Proof.BranchdAuth
import Proofs.Units.GuestRuntime.BranchPath.Proof.BranchPath
import Proofs.Units.Protocol.Lifecycle.Proof.Lifecycle

/-!
# V9 End-to-End TCB Refinement Envelope (`EndToEndTcbEnvelope`)

Links the pure `L3:KernelProved` control-plane, runtime-decision, DeltaBox-guard, cross-layer
`Promote`, Mode 2 isolation (`Proofs.Properties.Mode2Operational`), PR-6 fast-commit / lazy
background reclaim, PR-7 stuttering batch coalescing, and stuttering refinement kernel
(`SystemCompositionV9` + `SystemRefinement`) to ONLY the **12 pure external OS/VMM/DB/crypto
primitive contracts** (10 Mode 1 + 2 Mode 2, 0 Rust placeholders).

`DurableControllerSnapshot` captures all 17 durable controller fields persisted in SQLite WAL.
`ConcreteTcbWorld (S W : Type)` separates volatile in-batch execution (`simCore`,
`pendingBatchCount`) from durably committed state (`durableSqlWorld`, decoded via
`decodeSql : W → DurableControllerSnapshot`):
- `tcbAbstractState decodeSql loadedExecuting tw` projects strictly from
  `durableConcreteWorld decodeSql tw` (plus `physicalExecutingVmsFor` and
  `tw.unreapedPhysicalVms`).
- `accumulateStutterStep` runs real PR-7-batchable `ConcreteCoreStep` commands on `simCore`
  without modifying `durableSqlWorld` (exact `rfl` stutter on `tcbAbstractState`).
- `flushAndCommitBarrier` commits the accumulated `ConcreteCoreStar` batch via `sqliteCommit`
  and simulates `Relation.ReflTransGen KernelStep`.
- `crash` works both flushed and mid-batch, wiping volatile `simCore` back to
  `(decodeSql tw.durableSqlWorld).toConcreteWorld` with `controller_up := false`.
- `recover` reloads strictly from `decodeSql tw.durableSqlWorld`, consumes `recAction` from
  `recover_promote_after_crash`, restores `centerVersion` via `readRedis`/`redisDurable`, and
  commits via `sqliteCommit`.

The closed full-lifecycle reachability witness lives in `Proofs.Properties.ReachabilityWitness`.
-/

namespace Proofs.Properties.EndToEndTcbEnvelope

open Aeneas Aeneas.Std Result
open Proofs.Models.LifecycleKernel
open Proofs.Properties.CrossServiceLiveness
open Proofs.Properties.SystemCompositionV9
open Proofs.Properties.SystemRefinement
open Proofs.Properties.Mode2Operational
open Proofs.Contracts.HostExecution
open Proofs.Contracts.CenterStore
open Proofs.Contracts.ControllerService
open Proofs.Units.CenterCore.Transitions
open Proofs.Units.CenterStore.Ledger
open Proofs.Units.CenterStore.Authority
open Proofs.Units.ControllerCore.CoreSteps hiding
  CoreWorld CoreSandboxId CoreVmId CoreOperationKey CoreVm CoreVmStatus CoreResourceIndex
open Proofs.Units.ControllerCore.PauseCommit
open Proofs.Units.ControllerCore.Promote
open Proofs.Units.ControllerCore.StateMachine
open Proofs.Units.ControllerService.DataDrain
open Proofs.Units.ControllerService.FullCapture
open Proofs.Units.ControllerService.RestoreClaim
open Proofs.Units.ControllerService.Retirement
open Proofs.Units.SandboxRuntime.RestoreLineage
open Proofs.Units.GuestService.BranchdAuth
open Proofs.Units.GuestRuntime.BranchPath
open Proofs.Units.Protocol.Lifecycle

/-! ## Durable Controller Snapshot & Volatile/Durable Concrete World -/

/-- All 17 durable controller fields persisted atomically inside SQLite WAL (`W`). -/
structure DurableControllerSnapshot where
  coreWorld : CoreWorld
  sandboxId : CoreSandboxId
  record : CoreSandboxRecord
  handoff : Option CoreCaptureHandoff
  hostSlot : Option CoreHostSlotRecord
  claim : SvcRestoreClaim
  promote : CorePromoteRecord
  loadPaused : Bool
  durableVersion : Nat
  sealedDigest : Option Nat
  materialPhase : MaterialPhase
  openPins : Nat
  successorAdopted : Bool
  sessionPhase : CenterSessionPhase
  expectedEndAtMs : Std.U64
  unloadedEndAtMs : Std.U64
  dataDigest : Nat

/-- Extract the durable snapshot fields from a `ConcreteWorld`. -/
def DurableControllerSnapshot.ofConcreteWorld (w : ConcreteWorld) : DurableControllerSnapshot where
  coreWorld := w.coreWorld
  sandboxId := w.sandboxId
  record := w.record
  handoff := w.handoff
  hostSlot := w.hostSlot
  claim := w.claim
  promote := w.promote
  loadPaused := w.loadPaused
  durableVersion := w.durableVersion
  sealedDigest := w.sealedDigest
  materialPhase := w.materialPhase
  openPins := w.openPins
  successorAdopted := w.successorAdopted
  sessionPhase := w.sessionPhase
  expectedEndAtMs := w.expectedEndAtMs
  unloadedEndAtMs := w.unloadedEndAtMs
  dataDigest := w.dataDigest

/-- Reconstruct a `ConcreteWorld` from a `DurableControllerSnapshot` and volatile flags. -/
def DurableControllerSnapshot.toConcreteWorld (s : DurableControllerSnapshot)
    (crashed centerFenced : Bool) (centerVersion : Nat)
    (routesDropped : Bool) : ConcreteWorld where
  coreWorld := s.coreWorld
  sandboxId := s.sandboxId
  record := s.record
  handoff := s.handoff
  hostSlot := s.hostSlot
  promote := s.promote
  claim := s.claim
  routesDropped := routesDropped
  loadPaused := s.loadPaused
  openPins := s.openPins
  materialPhase := s.materialPhase
  successorAdopted := s.successorAdopted
  sessionPhase := s.sessionPhase
  centerVersion := centerVersion
  centerFenced := centerFenced
  durableVersion := s.durableVersion
  crashed := crashed
  expectedEndAtMs := s.expectedEndAtMs
  unloadedEndAtMs := s.unloadedEndAtMs
  dataDigest := s.dataDigest
  sealedDigest := s.sealedDigest

/-- Exact round-trip: reconstructing from `ofConcreteWorld w` with `w`'s volatile flags recovers `w`. -/
@[simp]
theorem DurableControllerSnapshot.toConcreteWorld_ofConcreteWorld (w : ConcreteWorld) :
    (DurableControllerSnapshot.ofConcreteWorld w).toConcreteWorld
      w.crashed w.centerFenced w.centerVersion w.routesDropped = w := by
  cases w
  rfl

/-- Helper mapping `CoreCaptureCommit` to the extracted `SandproofControllerService` mirror. -/
def toSvcCaptureCommit :
    Extracted.SandboxControllerCore.capture.CaptureCommit →
    Extracted.SandproofControllerService.sandbox_controller_core.capture.CaptureCommit
  | .NotRegistered => .NotRegistered
  | .Unknown => .Unknown
  | .Registered => .Registered

/-- Helper mapping a PR-7-batchable `CoreWorld` command to its `SandproofControllerService` mirror. -/
abbrev SvcCmd := Extracted.SandproofControllerService.sandbox_controller_core.model.Command
abbrev SvcBarrierClass :=
  Extracted.SandproofControllerService.application.coordinator.stuttering.CommandBarrierClass
abbrev SvcFlushDecision :=
  Extracted.SandproofControllerService.application.coordinator.stuttering.StutterBatchFlushDecision

/-- Concrete world separating volatile in-batch state (`simCore`, `pendingBatchCount`) from
durably persisted external state (`unreapedPhysicalVms`, `redisState`, `durableSqlWorld`,
`authorizedWriter`). -/
structure ConcreteTcbWorld (S W : Type) where
  simCore : ConcreteWorld
  unreapedPhysicalVms : List Nat
  redisState : S
  durableSqlWorld : W
  authorizedWriter : Nat
  pendingBatchCount : Nat

/-- The durably persisted `ConcreteWorld` reconstructed strictly from `decodeSql tw.durableSqlWorld`
and volatile runtime flags (setting `controller_up := false` when `tw.simCore.crashed = true`). -/
def durableConcreteWorld {S W : Type} (decodeSql : W → DurableControllerSnapshot)
    (tw : ConcreteTcbWorld S W) : ConcreteWorld :=
  let snap := decodeSql tw.durableSqlWorld
  let cw := if tw.simCore.crashed then { snap.coreWorld with controller_up := false } else snap.coreWorld
  { snap.toConcreteWorld tw.simCore.crashed tw.simCore.centerFenced
      tw.simCore.centerVersion tw.simCore.routesDropped with
    coreWorld := cw }

/-- Reflexive-transitive multi-step closure of `ConcreteCoreStep`. -/
abbrev ConcreteCoreStar : ConcreteWorld → ConcreteWorld → Prop :=
  Relation.ReflTransGen ConcreteCoreStep

/-- Every `ConcreteCoreStar` execution preserves `ConcreteInv` and simulates a multi-step
`Relation.ReflTransGen KernelStep` sequence (stutters collapse). -/
theorem concreteCoreStar_preserves_and_simulates {w w' : ConcreteWorld}
    (hInv : ConcreteInv w) (hStar : ConcreteCoreStar w w') :
    ConcreteInv w' ∧ Relation.ReflTransGen KernelStep (abstractState w) (abstractState w') := by
  induction hStar with
  | refl => exact ⟨hInv, Relation.ReflTransGen.refl⟩
  | tail _ hStep ih =>
    rcases ih with ⟨hInv1, hSim1⟩
    rcases v9_refinement_core_step_simulates_kernel_ok _ _ hInv1 hStep with ⟨hInv2, hSim2⟩
    refine ⟨hInv2, ?_⟩
    rcases hSim2 with hKs | hEq
    · exact Relation.ReflTransGen.tail hSim1 hKs
    · rw [hEq]; exact hSim1

/-- Predicate matching VMs physically executing for sandbox `sb`, counting both
`VmStatus.Executing` and any `VmStatus.Prepared` VM whose hypervisor load erroneously executes
(`loadedExecuting vmId.val = true`). -/
def isPhysicalExecutingVmFor (loadedExecuting : Nat → Bool) (sb : CoreSandboxId)
    (entry : CoreVmId × Extracted.SandboxControllerCore.model.Vm) : Bool :=
  decide (entry.2.sandbox = sb) &&
    match entry.2.status with
    | .Executing => true
    | .Prepared => loadedExecuting entry.1.val
    | _ => false

/-- All VM IDs (as `Nat`) physically executing for sandbox `sb`. -/
def physicalExecutingVmsFor (loadedExecuting : Nat → Bool) (world : CoreWorld)
    (sb : CoreSandboxId) : List Nat :=
  (world.vms.entries.val.filter (isPhysicalExecutingVmFor loadedExecuting sb)).map
    (fun entry => entry.1.val)

/-- Under `Sc3LoadPausedInactiveContract`, a paused-loaded (`Prepared`) VM never executes, so
`physicalExecutingVmsFor` coincides identically with `executingVmsFor`. -/
theorem physicalExecutingVmsFor_eq_executingVmsFor
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    (world : CoreWorld) (sb : CoreSandboxId) :
    physicalExecutingVmsFor loadedExecuting world sb = executingVmsFor world sb := by
  unfold physicalExecutingVmsFor executingVmsFor
  congr 1
  apply List.filter_congr
  intro entry _
  unfold isPhysicalExecutingVmFor isExecutingVmFor
  cases entry.2.status <;>
    simp [Sc3LoadPausedInactiveContract.not_executing_before_activate (loadedExecuting := loadedExecuting)]

/-- Abstract projection of `ConcreteTcbWorld`, projected strictly from `durableConcreteWorld`
(plus physically executing and unreaped physical VMs). Uncommitted in-batch steps in `simCore`
are invisible until `flushAndCommitBarrier`. -/
def tcbAbstractState {S W : Type} (decodeSql : W → DurableControllerSnapshot)
    (loadedExecuting : Nat → Bool) (tw : ConcreteTcbWorld S W) : KernelState :=
  let dw := durableConcreteWorld decodeSql tw
  { abstractState dw with
    activeVms := physicalExecutingVmsFor loadedExecuting dw.coreWorld dw.sandboxId ++
      tw.unreapedPhysicalVms }

/-- When `Sc3LoadPausedInactiveContract` holds and no physical VM is unreaped,
`tcbAbstractState` agrees identically with `abstractState (durableConcreteWorld decodeSql tw)`. -/
theorem tcbAbstractState_eq_abstractState {S W : Type}
    (decodeSql : W → DurableControllerSnapshot)
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    (tw : ConcreteTcbWorld S W) (hClean : tw.unreapedPhysicalVms = []) :
    tcbAbstractState decodeSql loadedExecuting tw =
      abstractState (durableConcreteWorld decodeSql tw) := by
  let dw := durableConcreteWorld decodeSql tw
  have hPhys := physicalExecutingVmsFor_eq_executingVmsFor
    (loadedExecuting := loadedExecuting) dw.coreWorld dw.sandboxId
  dsimp only [tcbAbstractState, abstractState]
  rw [hPhys, hClean, List.append_nil]

/-- Helper: if `tw.simCore.crashed = false` and `decodeSql tw.durableSqlWorld = ofConcreteWorld tw.simCore`,
then `durableConcreteWorld decodeSql tw = tw.simCore`. -/
theorem durableConcreteWorld_eq_simCore_of_live {S W : Type}
    (decodeSql : W → DurableControllerSnapshot) (tw : ConcreteTcbWorld S W)
    (hLive : tw.simCore.crashed = false)
    (hEq : decodeSql tw.durableSqlWorld = DurableControllerSnapshot.ofConcreteWorld tw.simCore) :
    durableConcreteWorld decodeSql tw = tw.simCore := by
  unfold durableConcreteWorld
  rw [hEq, hLive]
  simp only [Bool.false_eq_true, ↓reduceIte,
    DurableControllerSnapshot.toConcreteWorld, DurableControllerSnapshot.ofConcreteWorld]
  conv_lhs =>
    change (DurableControllerSnapshot.ofConcreteWorld tw.simCore).toConcreteWorld
      false tw.simCore.centerFenced tw.simCore.centerVersion tw.simCore.routesDropped
  rw [← hLive]
  exact DurableControllerSnapshot.toConcreteWorld_ofConcreteWorld tw.simCore

/-- TCB-strengthened concrete safety invariant binding both `durableConcreteWorld` and volatile
`simCore` via `ConcreteCoreStar`, together with SQLite WAL persistence, Redis CAS & durability,
flock lease ownership, `S-C1`, `S-C2`, and clean physical VM state. -/
def ConcreteTcbInv {S W : Type}
    (decodeSql : W → DurableControllerSnapshot)
    (readRedis : S → Nat)
    (sealedDigestRel : Nat → Nat → Prop)
    (redisDurable : Nat → Prop)
    (holdsLease : Nat → Prop)
    (sqlitePersisted : W → Prop)
    (tw : ConcreteTcbWorld S W) : Prop :=
  let dw := durableConcreteWorld decodeSql tw
  ConcreteInv dw ∧
  ConcreteInv tw.simCore ∧
  ConcreteCoreStar dw tw.simCore ∧
  -- Flushed state agrees identically with SQLite WAL
  (tw.simCore.crashed = false → tw.pendingBatchCount = 0 →
    decodeSql tw.durableSqlWorld = DurableControllerSnapshot.ofConcreteWorld tw.simCore) ∧
  (tw.simCore.crashed = true → tw.pendingBatchCount = 0 → dw = tw.simCore) ∧
  -- Batched stuttering steps never introduce executing VMs absent from durable state
  (∀ v, v ∈ executingVmsFor tw.simCore.coreWorld tw.simCore.sandboxId →
    v ∈ executingVmsFor dw.coreWorld dw.sandboxId) ∧
  -- Batched stuttering steps leave snapshot/phase/digest/version durable fields invariant
  tw.simCore.sandboxId = dw.sandboxId ∧
  tw.simCore.record.durable_snapshot = dw.record.durable_snapshot ∧
  tw.simCore.record.phase = dw.record.phase ∧
  tw.simCore.sealedDigest = dw.sealedDigest ∧
  tw.simCore.dataDigest = dw.dataDigest ∧
  tw.simCore.durableVersion = dw.durableVersion ∧
  -- S-C4 & S-C6: no unreaped or duplicate physical VMs remain outside `coreWorld.vms`
  tw.unreapedPhysicalVms = [] ∧
  -- S-C1: every durable snapshot carries a positive capture identifier
  (∀ rs, dw.record.durable_snapshot = some rs → rs.snapshot.val > 0) ∧
  -- S-C2: sealed bundle digest witnessed on disk matches user dataDigest in `Paused` / `Starting`
  (∀ rs, (dw.record.phase = .Paused ∨ dw.record.phase = .Starting) →
    dw.record.durable_snapshot = some rs →
    dw.sealedDigest = some dw.dataDigest →
    sealedDigestRel rs.snapshot.val dw.dataDigest) ∧
  -- Redis CAS state tracks the durable version across crashes
  readRedis tw.redisState = dw.durableVersion ∧
  -- Redis durability: every positive durable version survives crash-restart
  (dw.durableVersion > 0 → redisDurable dw.durableVersion) ∧
  -- WriterLease flock: single authorized writer holds the lock
  holdsLease tw.authorizedWriter ∧
  -- SQLite WAL ACID: local controller snapshot is durably persisted
  sqlitePersisted tw.durableSqlWorld

/-! ## PR-7 Batchable Concrete Step Relation -/

/-- Exact subset of 6 real `ConcreteCoreStep` commands admitted into a PR-7 stuttering batch
without touching `durableSqlWorld`, `record.durable_snapshot`, `record.phase`, `sealedDigest`,
`dataDigest`, or `durableVersion`. -/
inductive ConcreteStutterBatchStep : ConcreteWorld → ConcreteWorld → SvcCmd → Prop where
  | installFence (w : ConcreteWorld) (id : CoreEffectId) (ep : Std.U64)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) :
      w.crashed = false →
      id.logical.command = .InstallFence w.sandboxId ep false →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes w.sandboxId = ok (some nextRec) →
      ConcreteStutterBatchStep w { w with coreWorld := dec.next, record := nextRec }
        (.InstallFence w.sandboxId ep false)

  | configureNetworkDenyAll (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .ConfigureNetwork w.sandboxId ep gen vm slot .DenyAll →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteStutterBatchStep w { w with coreWorld := dec.next }
        (.ConfigureNetwork w.sandboxId ep gen vm slot .DenyAll)

  | applyFilePolicy (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (ws : CoreFsId) (policy : CoreFilePolicyRef) (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .ApplyFilePolicy w.sandboxId ep gen ws policy →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteStutterBatchStep w { w with coreWorld := dec.next }
        (.ApplyFilePolicy w.sandboxId ep gen ws ⟨policy.digest⟩)

  | freezeVm (w : ConcreteWorld) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) :
      w.crashed = false →
      id.logical.command = .FreezeVm w.sandboxId ep gen vm →
      (w.record.phase = .Pausing → w.handoff.bind (·.original_continuation) = none) →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteStutterBatchStep w { w with coreWorld := dec.next }
        (.FreezeVm w.sandboxId ep gen vm)

  | reclaimPausedCleanupVm (w : ConcreteWorld) (id : CoreEffectId) (gen : Std.U64)
      (vm : CoreVmId) (stored : Extracted.SandboxControllerCore.model.Vm)
      (dec : CoreWorkerDecision) :
      w.crashed = false →
      w.record.phase = .Paused →
      id.logical.command = .CleanupVm w.sandboxId gen vm →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
        w.coreWorld.vms vm = ok (some stored) →
      stored.sandbox = w.sandboxId →
      stored.status ≠ .Reclaimed →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteStutterBatchStep w { w with coreWorld := dec.next }
        (.CleanupVm w.sandboxId gen vm)

  | reclaimPausedCleanupSlot (w : ConcreteWorld) (id : CoreEffectId) (gen : Std.U64)
      (slot : CoreNetSlotId) (stored : Extracted.SandboxControllerCore.model.NetSlot)
      (dec : CoreWorkerDecision) :
      w.crashed = false →
      w.record.phase = .Paused →
      id.logical.command = .CleanupSlot w.sandboxId gen slot →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        w.coreWorld.net_slots slot = ok (some stored) →
      stored.sandbox = w.sandboxId →
      stored.reclaimed = false →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteStutterBatchStep w { w with coreWorld := dec.next }
        (.CleanupSlot w.sandboxId gen slot)

/-- Convert a `ConcreteStutterBatchStep` to its underlying `ConcreteCoreStep`. -/
def ConcreteStutterBatchStep.toCoreStep {w w' : ConcreteWorld} {cmd : SvcCmd}
    (h : ConcreteStutterBatchStep w w' cmd) : ConcreteCoreStep w w' := by
  cases h with
  | installFence id ep dec nextRec hNC hCmd hW hGet =>
    exact ConcreteCoreStep.workerInstallFence w id ep false dec nextRec hNC hCmd hW hGet
  | configureNetworkDenyAll id ep gen vm slot dec hNC hCmd hW =>
    exact ConcreteCoreStep.workerConfigureNetwork w id ep gen vm slot .DenyAll dec hNC hCmd hW
  | applyFilePolicy id ep gen ws policy dec hNC hCmd hW =>
    exact ConcreteCoreStep.workerApplyFilePolicy w id ep gen ws policy dec hNC hCmd hW
  | freezeVm id ep gen vm dec hNC hCmd hNoOrig hW =>
    exact ConcreteCoreStep.workerFreezeVm w id ep gen vm dec hNC hCmd hNoOrig hW
  | reclaimPausedCleanupVm id gen vm stored dec hNC hP hCmd hGet hSb hNR hW =>
    exact ConcreteCoreStep.reclaimPausedCleanupVm w id gen vm stored dec hNC hP hCmd hGet hSb hNR hW
  | reclaimPausedCleanupSlot id gen slot stored dec hNC hP hCmd hGet hSb hNR hW =>
    exact ConcreteCoreStep.reclaimPausedCleanupSlot w id gen slot stored dec hNC hP hCmd hGet hSb hNR hW

/-! ## Local Helpers for `durable_snapshot` & `executingVmsFor` Preservation -/

section Helpers

open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

private theorem env_get_some_unique {K V : Type} (inst : core.cmp.PartialEq K K)
    (s : store.Store K V) (k : K) (v1 v2 : V)
    (h1 : store.Store.get inst s k = ok (some v1))
    (h2 : store.Store.get inst s k = ok (some v2)) :
    v1 = v2 :=
  Option.some.inj (Result.ok_injective (h1.symm.trans h2))

private theorem env_update_operation_result_sandboxes
    (w next : CoreWorld) (sb : CoreSandboxId) (op : CoreOperation) (res : OperationResult)
    (h : publication.update_operation_result w sb op res = ok next) :
    next.sandboxes = w.sandboxes := by
  unfold publication.update_operation_result at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨o, _, h⟩
  cases o with
  | none => rw [← Result.ok_injective h]
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rw [← Result.ok_injective h]

private theorem env_handle_publish_running_preserves_snap
    (w : CoreWorld) (sb : CoreSandboxId) (dec : CorePublicationDecision)
    (h : publication.handle_publish_running w sb = ok (core.result.Result.Ok dec)) :
    ∀ oldRec newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sb = ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = oldRec.durable_snapshot := by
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
          · simp only [hGen] at h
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
                · simp only [hSGen] at h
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
                      rcases bind_eq_ok hPub with ⟨_, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨_, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨_, _, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sr, hsr, hPub⟩
                      rcases bind_eq_ok hPub with ⟨sSb, hPutSb, hPub⟩
                      have hSbs := env_update_operation_result_sandboxes _ wNext sb _ _ hPub
                      have hsrEq : sr.durable_snapshot = record.durable_snapshot := by
                        rw [sandbox_record_clone_eq] at hsr
                        rw [← Result.ok_injective hsr]
                      intro oldRec newRec hO hN
                      have hOEq := env_get_some_unique _ w.sandboxes sb oldRec record hO hGetSb
                      subst hOEq
                      rw [hSbs] at hN
                      have hNEq := env_get_some_unique _ sSb sb newRec sr hN
                        (store_get_put_same _ sandboxId_lawful_eq w.sandboxes sSb sb sr hPutSb)
                      rw [hNEq]; exact hsrEq

private theorem env_publish_destroyed_preserves_snap
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (h : publication.publish_destroyed w sb rec = ok next) :
    ∀ newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = rec.durable_snapshot := by
  unfold publication.publish_destroyed at h
  simp only [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨s, hPut, h⟩
  have hSbs : next.sandboxes = s := by
    cases o with
    | none => rw [← Result.ok_injective h]
    | some op => exact env_update_operation_result_sandboxes _ next sb op _ h
  intro newRec hNew
  rw [hSbs] at hNew
  have hNewEq := env_get_some_unique _ s sb newRec _ hNew
    (store_get_put_same _ sandboxId_lawful_eq w.sandboxes s sb _ hPut)
  rw [hNewEq]

private theorem env_publish_failure_preserves_snap
    (w next : CoreWorld) (sb : CoreSandboxId) (rec : CoreSandboxRecord) (fk : CoreFailureKind)
    (h : publication.publish_failure w sb rec fk = ok next) :
    ∀ newRec,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId next.sandboxes sb = ok (some newRec) →
      newRec.durable_snapshot = rec.durable_snapshot := by
  unfold publication.publish_failure at h
  simp only [world_clone_eq, sandbox_record_clone_eq, bind_tc_ok] at h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨s, hPut, h⟩
  have hSbs : next.sandboxes = s := by
    cases o with
    | none => rw [← Result.ok_injective h]
    | some op => exact env_update_operation_result_sandboxes _ next sb op _ h
  intro newRec hNew
  rw [hSbs] at hNew
  have hNewEq := env_get_some_unique _ s sb newRec _ hNew
    (store_get_put_same _ sandboxId_lawful_eq w.sandboxes s sb _ hPut)
  rw [hNewEq]

private theorem env_handle_publish_destroyed_preserves_snap
    (w : CoreWorld) (sb : CoreSandboxId) (dec : CorePublicationDecision)
    (h : publication.handle_publish_destroyed w sb = ok (core.result.Result.Ok dec)) :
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
      have hSn := env_publish_destroyed_preserves_snap w dec.next sb record hPub
      intro oldRec newRec hO hN
      rw [env_get_some_unique _ w.sandboxes sb oldRec record hO hGet]
      exact hSn newRec hN

private theorem env_handle_publish_failure_preserves_snap
    (w : CoreWorld) (sb : CoreSandboxId) (fk : CoreFailureKind) (dec : CorePublicationDecision)
    (h : publication.handle_publish_failure w sb fk = ok (core.result.Result.Ok dec)) :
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
            have hSn := env_publish_failure_preserves_snap w wN sb record fk hPub
            intro oldRec newRec hO hN
            rw [env_get_some_unique _ w.sandboxes sb oldRec record hO hGet]
            exact hSn newRec hN

private theorem env_exec_vms_congr (w1 w2 : CoreWorld) (sb : CoreSandboxId) (hVms : w1.vms = w2.vms) :
    executingVmsFor w1 sb = executingVmsFor w2 sb := by
  unfold executingVmsFor; rw [hVms]

private theorem env_freeze_vm_shrinks_exec_vms (w : CoreWorld) (id : CoreEffectId)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vm : CoreVmId) (dec : CoreWorkerDecision)
    (hCmd : id.logical.command = .FreezeVm sb ep gen vm)
    (hWork : worker.handle_worker w id = ok (core.result.Result.Ok dec)) :
    ∀ v, v ∈ executingVmsFor dec.next sb → v ∈ executingVmsFor w sb := by
  rcases handle_worker_freeze_vm_contract_proof w id sb ep gen vm dec hCmd hWork with
    ⟨_, stored, w1, _, hVmGet, _, _, _, hPutVm, hVmsEq, _, _, _, _⟩
  intro v hv
  have hv1 : v ∈ executingVmsFor w1 sb := by
    simpa only [env_exec_vms_congr dec.next w1 sb hVmsEq] using hv
  unfold worker.put_vm at hPutVm
  rcases bind_eq_ok hPutVm with ⟨wReg, hReg, hRest⟩
  rcases bind_eq_ok hRest with ⟨vms', hPV, hRet⟩
  have hW1Vms : w1.vms = vms' := by rw [← Result.ok_injective hRet]
  unfold worker.register_vm at hReg
  rcases bind_eq_ok hReg with ⟨idx, _, hReg1⟩
  rcases bind_eq_ok hReg1 with ⟨vs', _, hReg2⟩
  rcases bind_eq_ok hReg2 with ⟨ri', _, hWReg⟩
  have hWRegVms : wReg.vms = w.vms := by rw [← Result.ok_injective hWReg]
  rw [hWRegVms] at hPV
  have hv' : v ∈ executingVmsFor { w with vms := vms' } sb := by
    simpa only [env_exec_vms_congr w1 { w with vms := vms' } sb hW1Vms] using hv1
  rcases store_put_entries VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq
    w.vms vms' vm { stored with status := .Frozen } hPV with
    ⟨i, hiLt, _, _, hSet⟩ | ⟨hAbs, _⟩
  · unfold executingVmsFor at hv'
    rw [hSet] at hv'
    rcases List.mem_map.mp hv' with ⟨entry, hFilt, hMap⟩
    rcases List.mem_filter.mp hFilt with ⟨hEntryMem, hIsExec⟩
    rcases List.mem_or_eq_of_mem_set hEntryMem with hOrig | hNew
    · unfold executingVmsFor
      exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨hOrig, hIsExec⟩, hMap⟩
    · subst hNew
      simp [isExecutingVmFor] at hIsExec
  · exfalso
    rcases store_get_spec VmId.Insts.CoreCmpPartialEqVmId vmId_lawful_eq w.vms vm (some stored) hVmGet with
      ⟨j, hjLt, hjEq, _⟩
    exact hAbs j hjLt (by rw [hjEq])

private theorem env_batch_step_preserves_durable_fields {w w' : ConcreteWorld} {cmd : SvcCmd}
    (hInv : ConcreteInv w) (hBatch : ConcreteStutterBatchStep w w' cmd) :
    w'.sandboxId = w.sandboxId ∧
    w'.record.durable_snapshot = w.record.durable_snapshot ∧
    w'.record.phase = w.record.phase ∧
    w'.sealedDigest = w.sealedDigest ∧
    w'.dataDigest = w.dataDigest ∧
    w'.durableVersion = w.durableVersion ∧
    (∀ v, v ∈ executingVmsFor w'.coreWorld w'.sandboxId →
      v ∈ executingVmsFor w.coreWorld w.sandboxId) := by
  have hGetRec := hInv.1
  cases hBatch with
  | installFence id ep dec nextRec _ hCmd hWork hNextGet =>
    rcases handle_worker_install_fence_contract_proof w.coreWorld id w.sandboxId ep false dec hCmd hWork with
      ⟨hVmsEq, _, hSbs, _, _⟩
    have hSnapPhase : nextRec.durable_snapshot = w.record.durable_snapshot ∧
        nextRec.phase = w.record.phase := by
      rcases hSbs with hEq | ⟨oldRec, hOldGet, hPut⟩
      · rw [hEq] at hNextGet
        have hRecEq := env_get_some_unique _ _ w.sandboxId nextRec w.record hNextGet hGetRec
        simp [hRecEq]
      · have hOldEq := env_get_some_unique _ _ w.sandboxId oldRec w.record hOldGet hGetRec
        have hNextEq := env_get_some_unique _ _ w.sandboxId nextRec _ hNextGet
          (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
        simp [hNextEq, hOldEq]
    refine ⟨rfl, hSnapPhase.1, hSnapPhase.2, rfl, rfl, rfl, ?_⟩
    intro v hv
    rw [env_exec_vms_congr dec.next w.coreWorld w.sandboxId hVmsEq] at hv
    exact hv
  | configureNetworkDenyAll id ep gen vm slot dec _ hCmd hWork =>
    rcases handle_worker_configure_network_contract_proof w.coreWorld id w.sandboxId ep gen vm slot .DenyAll dec hCmd hWork with
      ⟨_, hVmsEq, _, _, _⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro v hv
    rw [env_exec_vms_congr dec.next w.coreWorld w.sandboxId hVmsEq] at hv
    exact hv
  | applyFilePolicy id ep gen ws policy dec _ hCmd hWork =>
    rcases handle_worker_apply_file_policy_contract_proof w.coreWorld id w.sandboxId ep gen ws policy dec hCmd hWork with
      ⟨_, hVmsEq, _, _, _⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro v hv
    rw [env_exec_vms_congr dec.next w.coreWorld w.sandboxId hVmsEq] at hv
    exact hv
  | freezeVm id ep gen vm dec _ hCmd _ hWork =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      env_freeze_vm_shrinks_exec_vms w.coreWorld id w.sandboxId ep gen vm dec hCmd hWork⟩
  | reclaimPausedCleanupVm id gen vm stored dec hNC hP hCmd hGet hSb hNR hWork =>
    have hInv' := (v9_refinement_core_step_simulates_kernel_ok w _ hInv
      (ConcreteCoreStep.reclaimPausedCleanupVm w id gen vm stored dec hNC hP hCmd hGet hSb hNR hWork)).1
    have hEmpty : executingVmsFor dec.next w.sandboxId = [] :=
      (hInv'.2.2.2.2.2.2.2.2.2.2.2.1 hP).2.2.2.1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun v hv => by rw [hEmpty] at hv; cases hv⟩
  | reclaimPausedCleanupSlot id gen slot stored dec _ hP hCmd hGet hSb hNR hWork =>
    rcases handle_worker_cleanup_contract_proof.2.2 w.coreWorld id w.sandboxId gen slot dec hCmd hWork with
      ⟨_, hVmsEq, _, _, _⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro v hv
    rw [env_exec_vms_congr dec.next w.coreWorld w.sandboxId hVmsEq] at hv
    exact hv

end Helpers


/-! ## Zero-Teleport TCB Transition Relation (with PR-6 Fast-Commit/Reclaim & PR-7 Batching) -/

/-- End-to-end concrete transition relation mirroring `ConcreteCoreStep` (including PR-6
fast-commit + 4 background reclaim steps and PR-7 batched stuttering + flush barriers), gating
external OS/VMM/DB/crypto effects solely through the 10 Mode 1 `@[qedup.boundary]` contracts. -/
inductive ConcreteTcbStep
    {S W : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {readRedis : S → Nat}
    {captureSnapshot : Nat → Nat → Nat → Prop} [Sc1FreezeCaptureContract captureSnapshot]
    {sealedDigestRel : Nat → Nat → Prop} [Sc2ImmutableBundleContract sealedDigestRel]
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    {stopReceipt : Nat → Bool → Prop} [Sc4ExactStopContract stopReceipt]
    {deleteMaterial : Nat → Bool → Prop} [Sc5SafeDeletionContract deleteMaterial]
    {activated : Nat → Nat → Prop} [Sc6SingleActivationContract activated]
    {cas : S → Nat → Nat → S → Bool} [RedisCasAtomicContract S cas]
    {redisCommitted redisDurable : Nat → Prop} [RedisDurabilityContract redisCommitted redisDurable]
    {holdsLease : Nat → Prop} [WriterLeaseFlockContract holdsLease]
    {sqliteCommit : W → W → Bool} {sqlitePersisted : W → Prop}
      [SqliteWorldTransactionContract W sqliteCommit sqlitePersisted] :
    ConcreteTcbWorld S W → ConcreteTcbWorld S W → Prop where

  /-- PR-7 in-batch stuttering step: advances volatile `simCore` via a real
  `ConcreteStutterBatchStep` gated by `classify_command_barrier = ok CoalesceStutteringStep`
  and `decide_stutter_batch_flush = ok AccumulateInBatch`, leaving `durableSqlWorld` untouched. -/
  | accumulateStutterStep (tw : ConcreteTcbWorld S W) (nextSim : ConcreteWorld)
      (cmd : SvcCmd) (sandboxTerminal : Bool)
      (captureCommit : Option Extracted.SandproofControllerService.sandbox_controller_core.capture.CaptureCommit)
      (isPubOrEnd hasBranchFreeze : Bool) (pending nextCost maxTx : Std.U64) :
      tw.simCore.crashed = false →
      pending.val = tw.pendingBatchCount →
      sandboxTerminal = tw.simCore.record.terminal →
      captureCommit = tw.simCore.handoff.map (fun h => toSvcCaptureCommit h.commit) →
      ConcreteStutterBatchStep tw.simCore nextSim cmd →
      Extracted.SandproofControllerService.application.coordinator.stuttering.classify_command_barrier
        cmd (toSvcPhase tw.simCore.record.phase) sandboxTerminal captureCommit =
        ok .CoalesceStutteringStep →
      Extracted.SandproofControllerService.application.coordinator.stuttering.decide_stutter_batch_flush
        .CoalesceStutteringStep isPubOrEnd hasBranchFreeze pending nextCost maxTx =
        ok .AccumulateInBatch →
      ConcreteTcbStep tw
        { tw with
          simCore := nextSim
          pendingBatchCount := tw.pendingBatchCount + 1 }

  /-- PR-7 batch flush barrier: gated by `decide_stutter_batch_flush = ok FlushAndCommitBarrier`
  and atomic `sqliteCommit`, commits the accumulated `ConcreteCoreStar` batch to SQLite WAL. -/
  | flushAndCommitBarrier (tw : ConcreteTcbWorld S W)
      (barrier : SvcBarrierClass) (isPubOrEnd hasBranchFreeze : Bool)
      (pending nextCost maxTx : Std.U64) (sqlAfter : W) :
      tw.simCore.crashed = false →
      pending.val = tw.pendingBatchCount →
      Extracted.SandproofControllerService.application.coordinator.stuttering.decide_stutter_batch_flush
        barrier isPubOrEnd hasBranchFreeze pending nextCost maxTx =
        ok .FlushAndCommitBarrier →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld tw.simCore →
      ConcreteTcbStep tw
        { tw with
          durableSqlWorld := sqlAfter
          pendingBatchCount := 0 }

  | writeData (tw : ConcreteTcbWorld S W) (vm : CoreVmId) (newDigest : Nat) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Running →
      executingVmsFor tw.simCore.coreWorld tw.simCore.sandboxId = [vm.val] →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with dataDigest := newDigest } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with dataDigest := newDigest }
          durableSqlWorld := sqlAfter }

  | requestPause (tw : ConcreteTcbWorld S W) (req : CorePauseRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      req.sandbox = tw.simCore.sandboxId →
      Extracted.SandboxControllerCore.request.handle tw.simCore.coreWorld (.Pause req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId nextRec = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          routesDropped := false
          sessionPhase := .Unloading } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              routesDropped := false
              sessionPhase := .Unloading }
          durableSqlWorld := sqlAfter }

  | requestCompensatePause (tw : ConcreteTcbWorld S W) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      req.sandbox = tw.simCore.sandboxId →
      tw.simCore.record.current_operation = some op →
      op.kind = .Pause →
      Extracted.SandboxControllerCore.request.handle tw.simCore.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId nextRec = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | requestCompensateNonPause (tw : ConcreteTcbWorld S W) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      req.sandbox = tw.simCore.sandboxId →
      tw.simCore.record.current_operation = some op →
      op.kind ≠ .Pause →
      Extracted.SandboxControllerCore.request.handle tw.simCore.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := none
          sessionPhase := .Terminating } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              sessionPhase := .Terminating }
          durableSqlWorld := sqlAfter }

  | requestResume (tw : ConcreteTcbWorld S W) (req : CoreResumeRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (capSrc : CoreRestoreSource)
      (resumeReq : SvcResumeRequest) (targetSnap : Option SvcRestoreSource)
      (terminating hasUnloaded nodeReachable : Bool)
      (sampled endAt maxEnd nowMs : Std.U64) (opCount opsLimit : Std.Usize)
      (resumeVm clockRt netEmpty : Bool) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      req.sandbox = tw.simCore.sandboxId →
      tw.simCore.record.durable_snapshot = some capSrc →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.permits_resume_claim
        tw.simCore.claim resumeReq (toSvcRecord tw.simCore.record) targetSnap = ok true →
      Extracted.SandproofCenterCore.lifecycle.resume.permits_resume_admission
        tw.simCore.sessionPhase terminating hasUnloaded sampled endAt maxEnd nowMs
        nodeReachable opCount opsLimit = ok (core.result.Result.Ok ()) →
      Extracted.SandboxRuntime.linux.snapshot_restore.load_request_paused_only
        resumeVm clockRt netEmpty = ok true →
      Extracted.SandboxControllerCore.request.handle tw.simCore.coreWorld (.Resume req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := none
          loadPaused := !resumeVm
          sessionPhase := if terminating then .Terminating else .Resuming } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              loadPaused := !resumeVm
              sessionPhase := if terminating then .Terminating else .Resuming }
          durableSqlWorld := sqlAfter }

  | requestKill (tw : ConcreteTcbWorld S W) (req : CoreKillRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      req.sandbox = tw.simCore.sandboxId →
      Extracted.SandboxControllerCore.request.handle tw.simCore.coreWorld (.Kill req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := none
          sessionPhase := .Terminating } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              sessionPhase := .Terminating }
          durableSqlWorld := sqlAfter }

  | schedulerStep (tw : ConcreteTcbWorld S W) (input : CoreSchedulerInput)
      (dec : CoreRequestDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.scheduler.handle_scheduler tw.simCore.coreWorld input =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | effectStep (tw : ConcreteTcbWorld S W) (input : CoreEffectInput) (dec : CoreEffectDecision)
      (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.effect.handle_effect tw.simCore.coreWorld input =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId tw.simCore.record = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next, handoff := nextHandoff } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next, handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | workerInstallFence (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep : Std.U64) (term : Bool)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .InstallFence tw.simCore.sandboxId ep term →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next, record := nextRec } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next, record := nextRec }
          durableSqlWorld := sqlAfter }

  | workerPrepareVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (src : Option CoreRestoreSource)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .PrepareVm tw.simCore.sandboxId ep gen vm slot src →
      (tw.simCore.record.phase = .Starting → tw.simCore.claim.activation = none) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next, record := nextRec } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next, record := nextRec }
          durableSqlWorld := sqlAfter }

  | workerConfigureNetwork (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (policy : CoreNetworkPolicy)
      (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .ConfigureNetwork tw.simCore.sandboxId ep gen vm slot policy →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerApplyFilePolicy (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (ws : CoreFsId) (policy : CoreFilePolicyRef) (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .ApplyFilePolicy tw.simCore.sandboxId ep gen ws policy →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerFreezeVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .FreezeVm tw.simCore.sandboxId ep gen vm →
      (tw.simCore.record.phase = .Pausing → tw.simCore.handoff.bind (·.original_continuation) = none) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerSealSnapshot (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (ws : CoreFsId) (snap : CoreSnapshotId) (man : CoreManifestRef)
      (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .SealSnapshot tw.simCore.sandboxId ep gen vm ws snap man →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerCommitSnapshot (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (snap : CoreSnapshotId) (man : CoreManifestRef) (dec : CoreWorkerDecision)
      (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .CommitSnapshot tw.simCore.sandboxId ep gen snap man →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId tw.simCore.record = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next, handoff := nextHandoff } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next, handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | workerActivateResumeVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (newVm : CoreVmId) (dec : CoreWorkerDecision)
      (capSrc : CoreRestoreSource) (restoredDigest : Nat) (vmOther : Nat)
      (action : SvcWorkAction) (s : SvcSandboxId) (e g : Std.U64) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Starting →
      tw.simCore.record.durable_snapshot = some capSrc →
      id.logical.command = .ActivateVm tw.simCore.sandboxId ep gen newVm →
      action.command.logical.command = .ActivateVm s e g newVm →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.decide_activation_claim
        tw.simCore.claim action = ok .RecordNew →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sealedDigestRel capSrc.snapshot.val restoredDigest →
      activated capSrc.snapshot.val newVm.val →
      activated capSrc.snapshot.val vmOther →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          claim := { tw.simCore.claim with activation := some action }
          dataDigest := restoredDigest } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              claim := { tw.simCore.claim with activation := some action }
              dataDigest := restoredDigest }
          unreapedPhysicalVms :=
            if vmOther = newVm.val then tw.unreapedPhysicalVms
            else vmOther :: tw.unreapedPhysicalVms
          durableSqlWorld := sqlAfter }

  | workerActivateContinueVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Pausing →
      id.logical.command = .ActivateVm tw.simCore.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerStopVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (exited : Bool) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.logical.command = .StopVm tw.simCore.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      stopReceipt vm.val exited →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          unreapedPhysicalVms :=
            if exited then tw.unreapedPhysicalVms else vm.val :: tw.unreapedPhysicalVms
          durableSqlWorld := sqlAfter }

  | workerCleanup (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (dec : CoreWorkerDecision)
      (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      ((∃ ep gen vm slot, id.logical.command = .AbortPrepare tw.simCore.sandboxId ep gen vm slot) ∨
       (∃ gen vm, id.logical.command = .CleanupVm tw.simCore.sandboxId gen vm) ∨
       (∃ gen slot, id.logical.command = .CleanupSlot tw.simCore.sandboxId gen slot)) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | prepareOriginalContinue (tw : ConcreteTcbWorld S W) (id : CoreOriginalContinueIdentity)
      (receipt : CoreCaptureWorkEndReceipt) (dec : CoreCaptureDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.key.sandbox = tw.simCore.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.prepare_original_continue
        tw.simCore.coreWorld id receipt = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId nextRec = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | publishOriginalContinued (tw : ConcreteTcbWorld S W) (id : CoreOriginalContinueIdentity)
      (dec : CoreCaptureDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      id.key.sandbox = tw.simCore.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.publish_original_continued
        tw.simCore.coreWorld id = ok (core.result.Result.Ok dec) →
      (∀ led,
        Extracted.SandboxControllerCore.store.Store.get
          Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
          tw.simCore.coreWorld.operations id.key = ok (some led) →
        ∀ oldRec op,
          Extracted.SandboxControllerCore.store.Store.get
            Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
            tw.simCore.coreWorld.sandboxes id.key.sandbox = ok (some oldRec) →
          oldRec.current_operation = some op →
          led.operation.id = op.id ∧ led.operation.epoch = op.epoch ∧ led.operation.kind = op.kind) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          routesDropped := false
          sessionPhase := .Running } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              routesDropped := false
              sessionPhase := .Running }
          durableSqlWorld := sqlAfter }

  | publishPaused (tw : ConcreteTcbWorld S W) (vm : CoreVmId) (source : CoreRestoreSource)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord)
      (nextHandoff : Option CoreCaptureHandoff)
      (watchesOk branchesOk hostOk ctxOk branchesStillOk : Bool)
      (leaseSc : Option Std.Usize) (opId : SvcOperationId) (svcPlan : SvcOperationPlan)
      (facts : CenterUnloadedFacts) (ps pm psd acc nowMs : Std.U64)
      (redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.current_vm = some vm →
      Extracted.SandproofCenterStore.store.permits_commit_start tw.simCore.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandproofControllerService.application.coordinator.lifecycle_unload.decide_pre_freeze_drain
        .Pausing watchesOk leaseSc branchesOk hostOk ctxOk branchesStillOk =
        ok .ProceedToFreeze →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.simCore.coreWorld (.Paused tw.simCore.sandboxId source) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId nextRec = ok nextHandoff →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded
        (toSvcRecord nextRec) opId svcPlan = ok true →
      Extracted.SandproofCenterCore.lifecycle.unloaded.unload_outcome_lifetime_valid
        (.Unloaded facts) ps tw.simCore.expectedEndAtMs pm psd acc nowMs = ok true →
      captureSnapshot vm.val source.snapshot.val tw.simCore.dataDigest →
      sealedDigestRel source.snapshot.val tw.simCore.dataDigest →
      cas tw.redisState tw.simCore.centerVersion nextVer redisAfter = true →
      readRedis redisAfter = nextVer →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.simCore.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.simCore.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.simCore.dataDigest } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              claim := { tw.simCore.claim with activation := none, material_use := true }
              routesDropped := watchesOk
              materialPhase := .Held
              openPins := tw.simCore.openPins + 1
              successorAdopted := false
              sessionPhase := .Unloaded
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
              unloadedEndAtMs := facts.end_at_ms
              sealedDigest := some tw.simCore.dataDigest }
          redisState := redisAfter
          durableSqlWorld := sqlAfter }

  /-- PR-6 fast-commit unload publication: commits `Phase.Paused` while allowing uncleaned
  VM/slot entries and `hostSlot = Occupied | Releasing` to be reclaimed asynchronously. -/
  | publishPausedFastCommit (tw : ConcreteTcbWorld S W) (vm : CoreVmId) (source : CoreRestoreSource)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord)
      (nextHandoff : Option CoreCaptureHandoff)
      (watchesOk branchesOk hostOk ctxOk branchesStillOk : Bool)
      (leaseSc : Option Std.Usize) (opId : SvcOperationId) (svcPlan : SvcOperationPlan)
      (captureCompleted hasMaterialBytes stopVmSucceeded lifetimeMatches withinDeadline : Bool)
      (facts : CenterUnloadedFacts) (ps pm psd acc nowMs : Std.U64)
      (redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.current_vm = some vm →
      Extracted.SandproofCenterStore.store.permits_commit_start tw.simCore.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandproofControllerService.application.coordinator.lifecycle_unload.decide_pre_freeze_drain
        .Pausing watchesOk leaseSc branchesOk hostOk ctxOk branchesStillOk =
        ok .ProceedToFreeze →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.simCore.coreWorld (.Paused tw.simCore.sandboxId source) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.simCore.sandboxId nextRec = ok nextHandoff →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.unloaded_fast_commit_ready
        (toSvcRecord nextRec) opId svcPlan
        captureCompleted hasMaterialBytes stopVmSucceeded lifetimeMatches withinDeadline = ok true →
      Extracted.SandproofCenterCore.lifecycle.unloaded.unload_outcome_lifetime_valid
        (.Unloaded facts) ps tw.simCore.expectedEndAtMs pm psd acc nowMs = ok true →
      captureSnapshot vm.val source.snapshot.val tw.simCore.dataDigest →
      sealedDigestRel source.snapshot.val tw.simCore.dataDigest →
      cas tw.redisState tw.simCore.centerVersion nextVer redisAfter = true →
      readRedis redisAfter = nextVer →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.simCore.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.simCore.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.simCore.dataDigest } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              claim := { tw.simCore.claim with activation := none, material_use := true }
              routesDropped := watchesOk
              materialPhase := .Held
              openPins := tw.simCore.openPins + 1
              successorAdopted := false
              sessionPhase := .Unloaded
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
              unloadedEndAtMs := facts.end_at_ms
              sealedDigest := some tw.simCore.dataDigest }
          redisState := redisAfter
          durableSqlWorld := sqlAfter }

  | reclaimPausedCleanupVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (gen : Std.U64)
      (vm : CoreVmId) (stored : Extracted.SandboxControllerCore.model.Vm)
      (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Paused →
      id.logical.command = .CleanupVm tw.simCore.sandboxId gen vm →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
        tw.simCore.coreWorld.vms vm = ok (some stored) →
      stored.sandbox = tw.simCore.sandboxId →
      stored.status ≠ .Reclaimed →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | reclaimPausedCleanupSlot (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (gen : Std.U64)
      (slot : CoreNetSlotId) (stored : Extracted.SandboxControllerCore.model.NetSlot)
      (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Paused →
      id.logical.command = .CleanupSlot tw.simCore.sandboxId gen slot →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        tw.simCore.coreWorld.net_slots slot = ok (some stored) →
      stored.sandbox = tw.simCore.sandboxId →
      stored.reclaimed = false →
      Extracted.SandboxControllerCore.worker.handle_worker tw.simCore.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with coreWorld := dec.next } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | reclaimPausedBeginHostSlotRelease (tw : ConcreteTcbWorld S W) (pos : CoreHostSlotId)
      (prior nextSlot : CoreHostSlotRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Paused →
      tw.simCore.hostSlot = some prior →
      prior.phase = .Occupied →
      Extracted.SandboxControllerCore.maintenance.slots.reduce_slot
        (some prior) (.BeginRelease pos prior.binding) = ok (core.result.Result.Ok nextSlot) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with hostSlot := some nextSlot } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with hostSlot := some nextSlot }
          durableSqlWorld := sqlAfter }

  | reclaimPausedConfirmHostSlotRelease (tw : ConcreteTcbWorld S W) (pos : CoreHostSlotId)
      (prior nextSlot : CoreHostSlotRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Paused →
      tw.simCore.hostSlot = some prior →
      prior.phase = .Releasing →
      Extracted.SandboxControllerCore.maintenance.slots.reduce_slot
        (some prior) (.ConfirmRelease pos prior.binding) = ok (core.result.Result.Ok nextSlot) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with hostSlot := some nextSlot } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with hostSlot := some nextSlot }
          durableSqlWorld := sqlAfter }

  | publishRunning (tw : ConcreteTcbWorld S W) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.simCore.coreWorld (.Running tw.simCore.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          sessionPhase := .Running } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Running }
          durableSqlWorld := sqlAfter }

  | publishDestroyed (tw : ConcreteTcbWorld S W) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.simCore.coreWorld (.Destroyed tw.simCore.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          sessionPhase := .Cleaned } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Cleaned }
          durableSqlWorld := sqlAfter }

  | publishFailure (tw : ConcreteTcbWorld S W) (fk : CoreFailureKind)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.simCore.coreWorld (.Failed tw.simCore.sandboxId fk) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.simCore.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          sessionPhase := .Cleaned } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Cleaned }
          durableSqlWorld := sqlAfter }

  | adoptSuccessor (tw : ConcreteTcbWorld S W) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Running →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with successorAdopted := true } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with successorAdopted := true }
          durableSqlWorld := sqlAfter }

  | releasePin (tw : ConcreteTcbWorld S W) (n : Nat) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.openPins = n + 1 →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with openPins := n } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with openPins := n }
          durableSqlWorld := sqlAfter }

  | retireSettleMaterial (tw : ConcreteTcbWorld S W)
      (facts : SvcMaterialReleaseFacts) (restored writerAndCleanupClosed : Bool)
      (pinsClosed : Bool) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      (pinsClosed = true →
        Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.closure.permits_terminal_retirement
          facts restored (toSvcRecord tw.simCore.record) writerAndCleanupClosed
          (decide (tw.simCore.openPins = 0)) = ok true) →
      deleteMaterial
        (match tw.simCore.record.durable_snapshot with | some rs => rs.snapshot.val | none => 0)
        pinsClosed →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with materialPhase := .Settled } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with materialPhase := .Settled }
          durableSqlWorld := sqlAfter }

  /-- Crash works both flushed and mid-batch (`pendingBatchCount > 0`): wipes volatile `simCore`
  back to `(decodeSql tw.durableSqlWorld).toConcreteWorld` with `coreWorld := dec.next`,
  `crashed := true`, `centerFenced := true`, `centerVersion := 0`, `routesDropped := false`,
  and `pendingBatchCount := 0`. -/
  | crash (tw : ConcreteTcbWorld S W) (dec : CoreRuntimeDecision) :
      tw.simCore.crashed = false →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
        (decodeSql tw.durableSqlWorld).coreWorld .Crash = ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { (decodeSql tw.durableSqlWorld).toConcreteWorld
                true true 0 false with
              coreWorld := dec.next }
          pendingBatchCount := 0 }

  /-- Recover reloads strictly from `decodeSql tw.durableSqlWorld`, consumes `recAction` from
  `recover_promote_after_crash`, restores `centerVersion` via `readRedis`/`redisDurable`, and
  commits the recovered snapshot via `sqliteCommit`. -/
  | recover (tw : ConcreteTcbWorld S W) (dec : CoreRuntimeDecision)
      (restoredVer : Nat) (reconnected readOk reaffirmed : Bool)
      (recAction : CorePromoteRecoveryAction) (sqlAfter : W) :
      tw.simCore.crashed = true →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
        { (decodeSql tw.durableSqlWorld).coreWorld with controller_up := false } .Recover =
        ok (core.result.Result.Ok dec) →
      Extracted.SandproofCenterStore.authority.recover_lifts_fence
        reconnected readOk reaffirmed = ok true →
      Extracted.SandboxControllerCore.promote.recover_promote_after_crash
        (decodeSql tw.durableSqlWorld).promote = ok recAction →
      (redisDurable (decodeSql tw.durableSqlWorld).durableVersion →
        restoredVer = readRedis tw.redisState) →
      ((decodeSql tw.durableSqlWorld).durableVersion = 0 → restoredVer = 0) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { (decodeSql tw.durableSqlWorld).toConcreteWorld
            false (!reaffirmed) restoredVer
            (match (decodeSql tw.durableSqlWorld).record.phase with | .Paused => true | _ => false) with
          coreWorld := dec.next
          promote :=
            match recAction with
            | .NothingToRecover => { (decodeSql tw.durableSqlWorld).promote with state := .Idle }
            | .ResumeMode1Apply => (decodeSql tw.durableSqlWorld).promote
            | .ResumeDeleteMode2Winner =>
              { (decodeSql tw.durableSqlWorld).promote with state := .Mode1Committed, mode1_durable := true }
            | .AlreadySettled => { (decodeSql tw.durableSqlWorld).promote with state := .Settled } } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { (decodeSql tw.durableSqlWorld).toConcreteWorld
                false (!reaffirmed) restoredVer
                (match (decodeSql tw.durableSqlWorld).record.phase with | .Paused => true | _ => false) with
              coreWorld := dec.next
              promote :=
                match recAction with
                | .NothingToRecover => { (decodeSql tw.durableSqlWorld).promote with state := .Idle }
                | .ResumeMode1Apply => (decodeSql tw.durableSqlWorld).promote
                | .ResumeDeleteMode2Winner =>
                  { (decodeSql tw.durableSqlWorld).promote with state := .Mode1Committed, mode1_durable := true }
                | .AlreadySettled => { (decodeSql tw.durableSqlWorld).promote with state := .Settled } }
          durableSqlWorld := sqlAfter
          pendingBatchCount := 0 }

  | promotePinWinner (tw : ConcreteTcbWorld S W) (branchId snapId : Std.U64)
      (nextProm : CorePromoteRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase ≠ .Pausing →
      tw.simCore.record.phase ≠ .Revoking →
      tw.simCore.record.phase ≠ .Destroyed →
      tw.simCore.promote.state = .Idle →
      Extracted.SandboxControllerCore.promote.begin_promote_pin_winner
        tw.simCore.promote branchId snapId = ok (core.result.Result.Ok nextProm) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with promote := nextProm } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with promote := nextProm }
          durableSqlWorld := sqlAfter }

  | promoteApplyMode1 (tw : ConcreteTcbWorld S W) (nextProm : CorePromoteRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase ≠ .Pausing →
      tw.simCore.record.phase ≠ .Revoking →
      tw.simCore.record.phase ≠ .Destroyed →
      tw.simCore.promote.state = .WinnerPinned →
      Extracted.SandboxControllerCore.promote.begin_promote_mode1_apply
        tw.simCore.promote = ok (core.result.Result.Ok nextProm) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with promote := nextProm } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with promote := nextProm }
          durableSqlWorld := sqlAfter }

  | promoteCommitMode1 (tw : ConcreteTcbWorld S W) (mode1Ver : Std.U64)
      (nextProm : CorePromoteRecord)
      (redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase ≠ .Pausing →
      tw.simCore.record.phase ≠ .Revoking →
      tw.simCore.record.phase ≠ .Destroyed →
      tw.simCore.promote.state = .Mode1Applying →
      Extracted.SandproofCenterStore.store.permits_commit_start tw.simCore.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandboxControllerCore.promote.commit_promote_mode1
        tw.simCore.promote mode1Ver = ok (core.result.Result.Ok nextProm) →
      cas tw.redisState tw.simCore.centerVersion nextVer redisAfter = true →
      readRedis redisAfter = nextVer →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with
          promote := nextProm
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0 } →
      ConcreteTcbStep tw
        { tw with
          simCore :=
            { tw.simCore with
              promote := nextProm
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0 }
          redisState := redisAfter
          durableSqlWorld := sqlAfter }

  | promoteSettle (tw : ConcreteTcbWorld S W) (nextProm : CorePromoteRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      Extracted.SandboxControllerCore.promote.decide_promote_delete_mode2_winner
        tw.simCore.promote.state tw.simCore.promote.mode1_durable tw.simCore.promote.winner_pinned_mode2 =
        ok true →
      Extracted.SandboxControllerCore.promote.settle_promote_delete_winner
        tw.simCore.promote = ok (core.result.Result.Ok nextProm) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with promote := nextProm } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with promote := nextProm }
          durableSqlWorld := sqlAfter }

  | promoteAbortUncommitted (tw : ConcreteTcbWorld S W) (nextProm : CorePromoteRecord) (sqlAfter : W) :
      tw.simCore.crashed = false →
      tw.pendingBatchCount = 0 →
      tw.simCore.record.phase = .Destroyed →
      (tw.simCore.promote.state = .WinnerPinned ∨ tw.simCore.promote.state = .Mode1Applying) →
      tw.simCore.promote.mode1_durable = false →
      Extracted.SandboxControllerCore.promote.promote_record_idle = ok nextProm →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld
        { tw.simCore with promote := nextProm } →
      ConcreteTcbStep tw
        { tw with
          simCore := { tw.simCore with promote := nextProm }
          durableSqlWorld := sqlAfter }

/-- Reflexive-transitive multi-step execution closure of `ConcreteTcbStep`. -/
inductive ConcreteTcbStar
    {S W : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {readRedis : S → Nat}
    {captureSnapshot : Nat → Nat → Nat → Prop} [Sc1FreezeCaptureContract captureSnapshot]
    {sealedDigestRel : Nat → Nat → Prop} [Sc2ImmutableBundleContract sealedDigestRel]
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    {stopReceipt : Nat → Bool → Prop} [Sc4ExactStopContract stopReceipt]
    {deleteMaterial : Nat → Bool → Prop} [Sc5SafeDeletionContract deleteMaterial]
    {activated : Nat → Nat → Prop} [Sc6SingleActivationContract activated]
    {cas : S → Nat → Nat → S → Bool} [RedisCasAtomicContract S cas]
    {redisCommitted redisDurable : Nat → Prop} [RedisDurabilityContract redisCommitted redisDurable]
    {holdsLease : Nat → Prop} [WriterLeaseFlockContract holdsLease]
    {sqliteCommit : W → W → Bool} {sqlitePersisted : W → Prop}
      [SqliteWorldTransactionContract W sqliteCommit sqlitePersisted] :
    ConcreteTcbWorld S W → ConcreteTcbWorld S W → Prop where
  | refl (tw : ConcreteTcbWorld S W) : ConcreteTcbStar tw tw
  | step {tw tw₁ tw₂ : ConcreteTcbWorld S W} :
      ConcreteTcbStep
        (S := S) (W := W)
        (decodeSql := decodeSql) (readRedis := readRedis)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw tw₁ →
      ConcreteTcbStar
        (S := S) (W := W)
        (decodeSql := decodeSql) (readRedis := readRedis)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw₁ tw₂ →
      ConcreteTcbStar tw tw₂

/-- Transitivity of `ConcreteTcbStar`. -/
theorem concreteTcbStar_trans
    {S W : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {readRedis : S → Nat}
    {captureSnapshot : Nat → Nat → Nat → Prop} [Sc1FreezeCaptureContract captureSnapshot]
    {sealedDigestRel : Nat → Nat → Prop} [Sc2ImmutableBundleContract sealedDigestRel]
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    {stopReceipt : Nat → Bool → Prop} [Sc4ExactStopContract stopReceipt]
    {deleteMaterial : Nat → Bool → Prop} [Sc5SafeDeletionContract deleteMaterial]
    {activated : Nat → Nat → Prop} [Sc6SingleActivationContract activated]
    {cas : S → Nat → Nat → S → Bool} [RedisCasAtomicContract S cas]
    {redisCommitted redisDurable : Nat → Prop} [RedisDurabilityContract redisCommitted redisDurable]
    {holdsLease : Nat → Prop} [WriterLeaseFlockContract holdsLease]
    {sqliteCommit : W → W → Bool} {sqlitePersisted : W → Prop}
      [SqliteWorldTransactionContract W sqliteCommit sqlitePersisted]
    {tw₀ tw₁ tw₂ : ConcreteTcbWorld S W}
    (h1 : ConcreteTcbStar
      (S := S) (W := W)
      (decodeSql := decodeSql) (readRedis := readRedis)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₀ tw₁)
    (h2 : ConcreteTcbStar
      (S := S) (W := W)
      (decodeSql := decodeSql) (readRedis := readRedis)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₁ tw₂) :
    ConcreteTcbStar
      (S := S) (W := W)
      (decodeSql := decodeSql) (readRedis := readRedis)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₀ tw₂ := by
  induction h1 with
  | refl _ => exact h2
  | step hStep _ ih => exact ConcreteTcbStar.step hStep (ih h2)

/-! ## Single-Step Simulation Helper & Proof -/

private theorem env_flushed_inv_of_step
    {S W : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {readRedis : S → Nat}
    {sealedDigestRel : Nat → Nat → Prop}
    {redisDurable : Nat → Prop}
    {holdsLease : Nat → Prop}
    {sqlitePersisted : W → Prop}
    {nextSim : ConcreteWorld} {redisAfter : S} {sqlAfter : W} {authW : Nat}
    {unreaped : List Nat} {pbc : Nat}
    (hP0 : pbc = 0)
    (hLive : nextSim.crashed = false)
    (hCore' : ConcreteInv nextSim)
    (hDec : decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld nextSim)
    (hUnreaped' : unreaped = [])
    (hSc1' : ∀ rs, nextSim.record.durable_snapshot = some rs → rs.snapshot.val > 0)
    (hSc2' : ∀ rs, (nextSim.record.phase = .Paused ∨ nextSim.record.phase = .Starting) →
      nextSim.record.durable_snapshot = some rs →
      nextSim.sealedDigest = some nextSim.dataDigest →
      sealedDigestRel rs.snapshot.val nextSim.dataDigest)
    (hRedRead' : readRedis redisAfter = nextSim.durableVersion)
    (hRedDur' : nextSim.durableVersion > 0 → redisDurable nextSim.durableVersion)
    (hLease' : holdsLease authW)
    (hSql' : sqlitePersisted sqlAfter) :
    ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted
      { simCore := nextSim
        unreapedPhysicalVms := unreaped
        redisState := redisAfter
        durableSqlWorld := sqlAfter
        authorizedWriter := authW
        pendingBatchCount := pbc } := by
  subst hP0
  have hDwEq : durableConcreteWorld decodeSql
      { simCore := nextSim, unreapedPhysicalVms := unreaped, redisState := redisAfter,
        durableSqlWorld := sqlAfter, authorizedWriter := authW, pendingBatchCount := 0 } =
      nextSim :=
    durableConcreteWorld_eq_simCore_of_live decodeSql _ hLive hDec
  dsimp only [ConcreteTcbInv]
  rw [hDwEq]
  exact ⟨hCore', hCore', Relation.ReflTransGen.refl,
    (fun _ _ => hDec), (fun h => by rw [hLive] at h; cases h),
    (fun _ hv => hv),
    rfl, rfl, rfl, rfl, rfl, rfl,
    hUnreaped', hSc1', hSc2', hRedRead', hRedDur', hLease', hSql'⟩

private theorem env_sim_lift
    {S W : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    {tw tw' : ConcreteTcbWorld S W}
    (hClean : tw.unreapedPhysicalVms = [])
    (hClean' : tw'.unreapedPhysicalVms = [])
    (hDw : durableConcreteWorld decodeSql tw = tw.simCore)
    (hDw' : durableConcreteWorld decodeSql tw' = tw'.simCore)
    (hSim : KernelStep (abstractState tw.simCore) (abstractState tw'.simCore) ∨
      abstractState tw'.simCore = abstractState tw.simCore) :
    Relation.ReflTransGen KernelStep
      (tcbAbstractState decodeSql loadedExecuting tw)
      (tcbAbstractState decodeSql loadedExecuting tw') := by
  rw [tcbAbstractState_eq_abstractState decodeSql tw hClean,
      tcbAbstractState_eq_abstractState decodeSql tw' hClean',
      hDw, hDw']
  rcases hSim with hKs | hEq
  · exact Relation.ReflTransGen.single hKs
  · rw [hEq]

private theorem concreteTcbStep_preserves_and_simulates
    {S W : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {readRedis : S → Nat}
    {captureSnapshot : Nat → Nat → Nat → Prop} [Sc1FreezeCaptureContract captureSnapshot]
    {sealedDigestRel : Nat → Nat → Prop} [Sc2ImmutableBundleContract sealedDigestRel]
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    {stopReceipt : Nat → Bool → Prop} [Sc4ExactStopContract stopReceipt]
    {deleteMaterial : Nat → Bool → Prop} [Sc5SafeDeletionContract deleteMaterial]
    {activated : Nat → Nat → Prop} [Sc6SingleActivationContract activated]
    {cas : S → Nat → Nat → S → Bool} [RedisCasAtomicContract S cas]
    {redisCommitted redisDurable : Nat → Prop} [RedisDurabilityContract redisCommitted redisDurable]
    {holdsLease : Nat → Prop} [WriterLeaseFlockContract holdsLease]
    {sqliteCommit : W → W → Bool} {sqlitePersisted : W → Prop}
      [SqliteWorldTransactionContract W sqliteCommit sqlitePersisted]
    {tw tw' : ConcreteTcbWorld S W}
    (hInv : ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw)
    (hStep : ConcreteTcbStep
      (S := S) (W := W)
      (decodeSql := decodeSql) (readRedis := readRedis)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw tw') :
    ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw' ∧
    Relation.ReflTransGen KernelStep
      (tcbAbstractState decodeSql loadedExecuting tw)
      (tcbAbstractState decodeSql loadedExecuting tw') := by
  rcases hInv with
    ⟨hDwInv, hSimInv, hStar, hFlushLive, hFlushCrash, hExecSub,
     hSbEq, hSnapEqB, hPhaseEqB, hSealEqB, hDataEqB, hDurEqB,
     hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers⟩
  have hGetRec := hSimInv.1
  cases hStep with
  | accumulateStutterStep nextSim cmd sandboxTerminal captureCommit isPubOrEnd hasBranchFreeze
      pending nextCost maxTx hNC _ _ _ hBatch _ _ =>
    have hCoreStep := hBatch.toCoreStep
    have hNextSimInv := (v9_refinement_core_step_simulates_kernel_ok tw.simCore nextSim hSimInv hCoreStep).1
    have hCrashEq : nextSim.crashed = false := by cases hBatch <;> exact hNC
    have hVolEq :
        nextSim.centerFenced = tw.simCore.centerFenced ∧
        nextSim.centerVersion = tw.simCore.centerVersion ∧
        nextSim.routesDropped = tw.simCore.routesDropped := by
      cases hBatch <;> exact ⟨rfl, rfl, rfl⟩
    have hDwUnch : durableConcreteWorld decodeSql
        { tw with simCore := nextSim, pendingBatchCount := tw.pendingBatchCount + 1 } =
        durableConcreteWorld decodeSql tw := by
      unfold durableConcreteWorld
      dsimp only
      rw [hCrashEq, hNC, hVolEq.1, hVolEq.2.1, hVolEq.2.2]
    rcases env_batch_step_preserves_durable_fields hSimInv hBatch with
      ⟨hBSb, hBSn, hBPh, hBSl, hBDt, hBDu, hBExec⟩
    refine ⟨?_, ?_⟩
    · dsimp only [ConcreteTcbInv]
      rw [hDwUnch]
      exact ⟨hDwInv, hNextSimInv, Relation.ReflTransGen.tail hStar hCoreStep,
        (fun _ h0 => by cases h0), (fun _ h0 => by cases h0),
        (fun v hv => hExecSub v (hBExec v hv)),
        hBSb.trans hSbEq, hBSn.trans hSnapEqB, hBPh.trans hPhaseEqB,
        hBSl.trans hSealEqB, hBDt.trans hDataEqB, hBDu.trans hDurEqB,
        hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers⟩
    · have hAbsEq : tcbAbstractState decodeSql loadedExecuting
          { tw with simCore := nextSim, pendingBatchCount := tw.pendingBatchCount + 1 } =
          tcbAbstractState decodeSql loadedExecuting tw := by
        unfold tcbAbstractState
        dsimp only
        rw [hDwUnch]
      rw [hAbsEq]

  | flushAndCommitBarrier barrier isPubOrEnd hasBranchFreeze pending nextCost maxTx sqlAfter
      hNC _ _ hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter :=
      SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq' : durableConcreteWorld decodeSql { tw with durableSqlWorld := sqlAfter, pendingBatchCount := 0 } =
        tw.simCore :=
      durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec
    rcases concreteCoreStar_preserves_and_simulates hDwInv hStar with ⟨_, hSimStar⟩
    refine ⟨?_, ?_⟩
    · exact env_flushed_inv_of_step rfl hNC hSimInv hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hRs))
        (fun rs hPh hRs hDig => by
          rw [hDataEqB]
          exact hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
            (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (by rw [hDurEqB]; exact hRedRead)
        (fun hPos => by rw [hDurEqB] at hPos ⊢; exact hRedDur hPos)
        hLeaseAuth hSqlAfter
    · rw [tcbAbstractState_eq_abstractState decodeSql tw hUnreaped,
          tcbAbstractState_eq_abstractState decodeSql
            { tw with durableSqlWorld := sqlAfter, pendingBatchCount := 0 } hUnreaped,
          hDwEq']
      exact hSimStar

  | writeData vm newDigest sqlAfter hNC hP0 hPhase hVms hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter :=
      SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.writeData tw.simCore vm newDigest hNC hPhase hVms) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hRs))
        (fun rs hPh _ _ => by rw [hPhase] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | requestPause req dec nextRec nextHandoff sqlAfter hNC hP0 hSb hReq hNextGet hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.requestPause tw.simCore req dec nextRec nextHandoff hNC hSb hReq hNextGet hNextCap) with
      ⟨hCore', hSim⟩
    rcases handle_request_pause_contract_proof.2 tw.simCore.coreWorld req dec hReq with
      ⟨oldRec, updated, _, _, hOldGet, _, _, _, _, hPut, hUpdPh, _, _, hUpdSnap, _, _, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ req.sandbox oldRec tw.simCore.record hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ _ req.sandbox nextRec updated (by rwa [hSb])
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdSnap, hOldEq]
    have hPhPausing : nextRec.phase = .Pausing := by rw [hNextEq, hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhPausing] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | requestCompensatePause req op dec nextRec nextHandoff sqlAfter hNC hP0 hSb hCurOp hKind hReq hNextGet hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.requestCompensatePause tw.simCore req op dec nextRec nextHandoff hNC hSb hCurOp hKind hReq hNextGet hNextCap) with
      ⟨hCore', hSim⟩
    rcases handle_request_compensate_contract_proof.2 tw.simCore.coreWorld req dec hReq with
      ⟨oldRec, op', updated, _, hOldGet, _, hOldOp, _, _, hPut, hUpdSnap, _, _, hCases⟩
    have hOldEq := env_get_some_unique _ _ req.sandbox oldRec tw.simCore.record hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ _ req.sandbox nextRec updated (by rwa [hSb])
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdSnap, hOldEq]
    have hOpEq : op' = op := Option.some.inj (hOldOp.symm.trans (hOldEq ▸ hCurOp))
    have hPhEq : nextRec.phase = tw.simCore.record.phase := by
      rcases hCases with ⟨_, hPh, _⟩ | ⟨hNotP, _⟩
      · rw [hNextEq, hPh, hOldEq]
      · exact absurd (hOpEq ▸ hKind) hNotP
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPhEq ▸ hPh) (hSnapEqB ▸ hSnapEq ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | requestCompensateNonPause req op dec nextRec sqlAfter hNC hP0 hSb hCurOp hNotPause hReq hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.requestCompensateNonPause tw.simCore req op dec nextRec hNC hSb hCurOp hNotPause hReq hNextGet) with
      ⟨hCore', hSim⟩
    rcases handle_request_compensate_contract_proof.2 tw.simCore.coreWorld req dec hReq with
      ⟨oldRec, op', updated, _, hOldGet, _, hOldOp, _, _, hPut, hUpdSnap, _, _, hCases⟩
    have hOldEq := env_get_some_unique _ _ req.sandbox oldRec tw.simCore.record hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ _ req.sandbox nextRec updated (by rwa [hSb])
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdSnap, hOldEq]
    have hOpEq : op' = op := Option.some.inj (hOldOp.symm.trans (hOldEq ▸ hCurOp))
    have hPhRev : nextRec.phase = .Revoking := by
      rcases hCases with ⟨hIsP, _⟩ | ⟨_, hRev, _⟩
      · exact absurd (hOpEq ▸ hIsP) hNotPause
      · rw [hNextEq, hRev]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhRev] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | requestResume req dec nextRec capSrc resumeReq targetSnap terminating hasUnloaded nodeReachable
      sampled endAt maxEnd nowMs opCount opsLimit resumeVm clockRt netEmpty sqlAfter
      hNC hP0 hSb hSnap hClaim hAdm hLoad hReq hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.requestResume tw.simCore req dec nextRec capSrc resumeReq targetSnap
        terminating hasUnloaded nodeReachable sampled endAt maxEnd nowMs opCount opsLimit
        resumeVm clockRt netEmpty hNC hSb hSnap hClaim hAdm hLoad hReq hNextGet) with ⟨hCore', hSim⟩
    rcases handle_request_resume_contract_proof.2 tw.simCore.coreWorld req dec hReq with
      ⟨oldRec, _, updated, _, hOldGet, hOldPh, _, hOldSnap, _, _, hPut, _, _, _, _, hUpdSnap, _, _, _, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ req.sandbox oldRec tw.simCore.record hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ _ req.sandbox nextRec updated (by rwa [hSb])
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, ← hOldSnap, hOldEq]
    have hWasPaused : tw.simCore.record.phase = .Paused := by rw [← hOldEq, hOldPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs _ hRs hDig => hDataEqB ▸ hSc2 rs (Or.inl (hPhaseEqB ▸ hWasPaused))
          (hSnapEqB ▸ hSnapEq ▸ hRs) (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | requestKill req dec nextRec sqlAfter hNC hP0 hSb hReq hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.requestKill tw.simCore req dec nextRec hNC hSb hReq hNextGet) with ⟨hCore', hSim⟩
    rcases handle_request_kill_contract_proof.2.2 tw.simCore.coreWorld req dec hReq with
      ⟨oldRec, updated, _, hOldGet, _, _, _, _, hPut, hUpdPh, _, hUpdSnap, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ req.sandbox oldRec tw.simCore.record hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ _ req.sandbox nextRec updated (by rwa [hSb])
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdSnap, hOldEq]
    have hPhRev : nextRec.phase = .Revoking := by rw [hNextEq, hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhRev] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | schedulerStep input dec sqlAfter hNC hP0 hSch hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.schedulerStep tw.simCore input dec hNC hSch) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | effectStep input dec nextHandoff sqlAfter hNC hP0 hEff hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.effectStep tw.simCore input dec nextHandoff hNC hEff hNextCap) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerInstallFence id ep term dec nextRec sqlAfter hNC hP0 hCmd hWork hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerInstallFence tw.simCore id ep term dec nextRec hNC hCmd hWork hNextGet) with
      ⟨hCore', hSim⟩
    rcases handle_worker_install_fence_contract_proof tw.simCore.coreWorld id tw.simCore.sandboxId ep term dec hCmd hWork with
      ⟨_, _, hSbs, _, _⟩
    have hSnapPhase : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot ∧
        nextRec.phase = tw.simCore.record.phase := by
      rcases hSbs with hEq | ⟨oldRec, hOldGet, hPut⟩
      · rw [hEq] at hNextGet
        have hRecEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec tw.simCore.record hNextGet hGetRec
        simp [hRecEq]
      · have hOldEq := env_get_some_unique _ _ tw.simCore.sandboxId oldRec tw.simCore.record hOldGet hGetRec
        have hNextEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec _ hNextGet
          (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
        simp [hNextEq, hOldEq]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (by dsimp only at hRs; rw [hSnapPhase.1] at hRs; exact hSnapEqB ▸ hRs))
        (fun rs hPh hRs hDig => by
          rw [hDataEqB]
          exact hSc2 rs
            (by dsimp only at hPh; rw [hSnapPhase.2] at hPh; exact hPhaseEqB ▸ hPh)
            (by dsimp only at hRs; rw [hSnapPhase.1] at hRs; exact hSnapEqB ▸ hRs)
            (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerPrepareVm id ep gen vm slot src dec nextRec sqlAfter hNC hP0 hCmd hActIfSt hWork hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerPrepareVm tw.simCore id ep gen vm slot src dec nextRec hNC hCmd hActIfSt hWork hNextGet) with
      ⟨hCore', hSim⟩
    rcases handle_worker_prepare_vm_contract_proof tw.simCore.coreWorld id tw.simCore.sandboxId ep gen vm slot src dec hCmd hWork with
      ⟨oldRec, _, updated, hOldGet, _, _, _, hUpdDef, hPut, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ tw.simCore.sandboxId oldRec tw.simCore.record hOldGet hGetRec
    have hNextEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdDef, hOldEq]
    have hPhEq : nextRec.phase = tw.simCore.record.phase := by rw [hNextEq, hUpdDef, hOldEq]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPhEq ▸ hPh) (hSnapEqB ▸ hSnapEq ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerConfigureNetwork id ep gen vm slot policy dec sqlAfter hNC hP0 hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerConfigureNetwork tw.simCore id ep gen vm slot policy dec hNC hCmd hWork) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerApplyFilePolicy id ep gen ws policy dec sqlAfter hNC hP0 hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerApplyFilePolicy tw.simCore id ep gen ws policy dec hNC hCmd hWork) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerFreezeVm id ep gen vm dec sqlAfter hNC hP0 hCmd hNoOrig hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerFreezeVm tw.simCore id ep gen vm dec hNC hCmd hNoOrig hWork) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerSealSnapshot id ep gen vm ws snap man dec sqlAfter hNC hP0 hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerSealSnapshot tw.simCore id ep gen vm ws snap man dec hNC hCmd hWork) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerCommitSnapshot id ep gen snap man dec nextHandoff sqlAfter hNC hP0 hCmd hWork hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerCommitSnapshot tw.simCore id ep gen snap man dec nextHandoff hNC hCmd hWork hNextCap) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerActivateResumeVm id ep gen newVm dec capSrc restoredDigest vmOther action s e g sqlAfter
      hNC hP0 hPhase hSnap hCmd hActCmd hActDec hWork hReadSeal hActiv hOther hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    have hDigEq : tw.simCore.sealedDigest = some tw.simCore.dataDigest :=
      (hSimInv.2.2.2.2.2.2.2.2.2.2.2.2.1 hPhase).2.1
    have hInvSeal : sealedDigestRel capSrc.snapshot.val tw.simCore.dataDigest := by
      have := hSc2 capSrc (Or.inr (hPhaseEqB ▸ hPhase)) (hSnapEqB ▸ hSnap)
        (by rw [← hSealEqB, ← hDataEqB]; exact hDigEq)
      rwa [← hDataEqB] at this
    have hRestoredEq : restoredDigest = tw.simCore.dataDigest :=
      Sc2ImmutableBundleContract.digest_deterministic
        capSrc.snapshot.val restoredDigest tw.simCore.dataDigest hReadSeal hInvSeal
    have hVmEq : vmOther = newVm.val :=
      Sc6SingleActivationContract.unique_vm_per_activation
        capSrc.snapshot.val vmOther newVm.val hOther hActiv
    have hSealedRestored : tw.simCore.sealedDigest = some restoredDigest := by
      rw [hRestoredEq]; exact hDigEq
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerActivateResumeVm tw.simCore id ep gen newVm dec capSrc
        restoredDigest action s e g hNC hPhase hSnap hSealedRestored hCmd hActCmd hActDec hWork) with
      ⟨hCore', hSim⟩
    have hUnreaped' : (if vmOther = newVm.val then tw.unreapedPhysicalVms else vmOther :: tw.unreapedPhysicalVms) = [] := by
      simp [hVmEq, hUnreaped]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped'
        (hSnapEqB ▸ hSc1)
        (fun rs _ hRs _ => by dsimp only at hRs; rw [hSnap] at hRs; cases hRs; exact hReadSeal)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped' hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerActivateContinueVm id ep gen vm dec sqlAfter hNC hP0 hPhase hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerActivateContinueVm tw.simCore id ep gen vm dec hNC hPhase hCmd hWork) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerStopVm id ep gen vm dec exited sqlAfter hNC hP0 hCmd hWork hStopRec hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    have hExited : exited = true := Sc4ExactStopContract.stopped_implies_exited vm.val exited hStopRec
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerStopVm tw.simCore id ep gen vm dec hNC hCmd hWork) with ⟨hCore', hSim⟩
    have hUnreaped' : (if exited then tw.unreapedPhysicalVms else vm.val :: tw.unreapedPhysicalVms) = [] := by
      simp [hExited, hUnreaped]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped'
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped' hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | workerCleanup id dec sqlAfter hNC hP0 hCmdDisj hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.workerCleanup tw.simCore id dec hNC hCmdDisj hWork) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | prepareOriginalContinue id receipt dec nextRec nextHandoff sqlAfter hNC hP0 hSb hPrep hNextGet hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.prepareOriginalContinue tw.simCore id receipt dec nextRec nextHandoff hNC hSb hPrep hNextGet hNextCap) with
      ⟨hCore', hSim⟩
    rcases prepare_original_continue_contract_proof tw.simCore.coreWorld id receipt dec hPrep with
      ⟨oldRec, updated, _, _, _, hOldGet, _, _, _, _, _, hPut, hUpdPh, _, _, hUpdSnap, _, _, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ tw.simCore.sandboxId oldRec tw.simCore.record (by rwa [hSb] at hOldGet) hGetRec
    have hNextEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ (by rwa [hSb] at hPut))
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdSnap, hOldEq]
    have hPhPausing : nextRec.phase = .Pausing := by rw [hNextEq, hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhPausing] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | publishOriginalContinued id dec nextRec sqlAfter hNC hP0 hSb hPub hLed hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.publishOriginalContinued tw.simCore id dec nextRec hNC hSb hPub hLed hNextGet) with
      ⟨hCore', hSim⟩
    rcases publish_original_continued_contract_proof tw.simCore.coreWorld id dec hPub with
      ⟨oldRec, updated, _, _, hOldGet, _, _, _, _, hPut, hUpdPh, _, _, hUpdSnap, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ tw.simCore.sandboxId oldRec tw.simCore.record (by rwa [hSb] at hOldGet) hGetRec
    have hNextEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ (by rwa [hSb] at hPut))
    have hSnapEq : nextRec.durable_snapshot = tw.simCore.record.durable_snapshot := by rw [hNextEq, hUpdSnap, hOldEq]
    have hPhRun : nextRec.phase = .Running := by rw [hNextEq, hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhRun] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | publishPaused vm source dec nextRec nextHandoff watchesOk branchesOk hostOk ctxOk branchesStillOk
      leaseSc opId svcPlan facts ps pm psd acc nowMs redisAfter nextVer writerId sqlAfter
      hNC hP0 hCurVm hCommitStart hDrain hPub hNextGet hNextCap hRow hLife
      hCap hSeal hCas hReadAfter hRedis hLease hSql hDec =>
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    have hNextVer : nextVer = tw.simCore.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard tw.redisState tw.simCore.centerVersion nextVer redisAfter hCas
    have hDurNext : redisDurable nextVer :=
      @RedisDurabilityContract.committed_survives_restart redisCommitted redisDurable _ nextVer hRedis
    have hWrEq : writerId = tw.authorizedWriter :=
      WriterLeaseFlockContract.single_writer writerId tw.authorizedWriter hLease hLeaseAuth
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hVerEq : tw.simCore.centerVersion = tw.simCore.durableVersion :=
      (hSimInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNC).2
    have hPubEq := (handle_publication_contract_proof.2.1 tw.simCore.coreWorld tw.simCore.sandboxId source).symm.trans hPub
    rcases handle_publish_paused_contract_ok.1.2 tw.simCore.coreWorld tw.simCore.sandboxId source dec hPubEq with
      ⟨oldRec, _, vmId, _, _, _, _, updated, _, hOldGet, _, _, _, _, _, _, hOldCurVm,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdSnap, _, _, _, _, _, hPut⟩
    have hOldEq := env_get_some_unique _ _ tw.simCore.sandboxId oldRec tw.simCore.record hOldGet hGetRec
    have hVmEq : vmId = vm := Option.some.inj (hOldCurVm.symm.trans (hOldEq ▸ hCurVm))
    subst hVmEq
    have hCapPos : source.snapshot.val > 0 :=
      Sc1FreezeCaptureContract.single_quiesced_cut vmId.val source.snapshot.val tw.simCore.dataDigest hCap
    have hNextEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hNextSnap : nextRec.durable_snapshot = some source := by rw [hNextEq, hUpdSnap]
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.publishPaused tw.simCore source dec nextRec nextHandoff
        watchesOk branchesOk hostOk ctxOk branchesStillOk leaseSc opId svcPlan facts ps pm psd acc nowMs
        hNC hCommitStart hDrain hPub hNextGet hNextCap hRow hLife) with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.simCore.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.simCore.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.simCore.dataDigest } =
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.simCore.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.simCore.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := tw.simCore.centerVersion + 1
          durableVersion := tw.simCore.durableVersion + 1
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.simCore.dataDigest } := by
      simp [hWrEq, hNextVer, hVerEq]
    refine ⟨env_flushed_inv_of_step hP0 hNC (by rw [hCoreEq]; exact hCore') hDec hUnreaped
        (fun rs hRs => by dsimp only at hRs; rw [hNextSnap] at hRs; cases hRs; exact hCapPos)
        (fun rs _ hRs _ => by dsimp only at hRs; rw [hNextSnap] at hRs; cases hRs; exact hSeal)
        (by dsimp only; simp only [hWrEq, ↓reduceIte]; exact hReadAfter)
        (fun _ => by dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext)
        hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec)
        (by rwa [hCoreEq])⟩

  | publishPausedFastCommit vm source dec nextRec nextHandoff watchesOk branchesOk hostOk ctxOk branchesStillOk
      leaseSc opId svcPlan captureCompleted hasMaterialBytes stopVmSucceeded lifetimeMatches withinDeadline
      facts ps pm psd acc nowMs redisAfter nextVer writerId sqlAfter
      hNC hP0 hCurVm hCommitStart hDrain hPub hNextGet hNextCap hFast hLife
      hCap hSeal hCas hReadAfter hRedis hLease hSql hDec =>
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    have hNextVer : nextVer = tw.simCore.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard tw.redisState tw.simCore.centerVersion nextVer redisAfter hCas
    have hDurNext : redisDurable nextVer :=
      @RedisDurabilityContract.committed_survives_restart redisCommitted redisDurable _ nextVer hRedis
    have hWrEq : writerId = tw.authorizedWriter :=
      WriterLeaseFlockContract.single_writer writerId tw.authorizedWriter hLease hLeaseAuth
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hVerEq : tw.simCore.centerVersion = tw.simCore.durableVersion :=
      (hSimInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNC).2
    have hPubEq := (handle_publication_contract_proof.2.1 tw.simCore.coreWorld tw.simCore.sandboxId source).symm.trans hPub
    rcases handle_publish_paused_contract_ok.1.2 tw.simCore.coreWorld tw.simCore.sandboxId source dec hPubEq with
      ⟨oldRec, _, vmId, _, _, _, _, updated, _, hOldGet, _, _, _, _, _, _, hOldCurVm,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdSnap, _, _, _, _, _, hPut⟩
    have hOldEq := env_get_some_unique _ _ tw.simCore.sandboxId oldRec tw.simCore.record hOldGet hGetRec
    have hVmEq : vmId = vm := Option.some.inj (hOldCurVm.symm.trans (hOldEq ▸ hCurVm))
    subst hVmEq
    have hCapPos : source.snapshot.val > 0 :=
      Sc1FreezeCaptureContract.single_quiesced_cut vmId.val source.snapshot.val tw.simCore.dataDigest hCap
    have hNextEq := env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hNextSnap : nextRec.durable_snapshot = some source := by rw [hNextEq, hUpdSnap]
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.publishPausedFastCommit tw.simCore source dec nextRec nextHandoff
        watchesOk branchesOk hostOk ctxOk branchesStillOk leaseSc opId svcPlan
        captureCompleted hasMaterialBytes stopVmSucceeded lifetimeMatches withinDeadline
        facts ps pm psd acc nowMs
        hNC hCommitStart hDrain hPub hNextGet hNextCap hFast hLife) with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.simCore.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.simCore.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.simCore.dataDigest } =
        { tw.simCore with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.simCore.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.simCore.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := tw.simCore.centerVersion + 1
          durableVersion := tw.simCore.durableVersion + 1
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.simCore.dataDigest } := by
      simp [hWrEq, hNextVer, hVerEq]
    refine ⟨env_flushed_inv_of_step hP0 hNC (by rw [hCoreEq]; exact hCore') hDec hUnreaped
        (fun rs hRs => by dsimp only at hRs; rw [hNextSnap] at hRs; cases hRs; exact hCapPos)
        (fun rs _ hRs _ => by dsimp only at hRs; rw [hNextSnap] at hRs; cases hRs; exact hSeal)
        (by dsimp only; simp only [hWrEq, ↓reduceIte]; exact hReadAfter)
        (fun _ => by dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext)
        hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec)
        (by rwa [hCoreEq])⟩

  | reclaimPausedCleanupVm id gen vm stored dec sqlAfter hNC hP0 hP hCmd hGet hSb hNR hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.reclaimPausedCleanupVm tw.simCore id gen vm stored dec hNC hP hCmd hGet hSb hNR hWork) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | reclaimPausedCleanupSlot id gen slot stored dec sqlAfter hNC hP0 hP hCmd hGet hSb hNR hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.reclaimPausedCleanupSlot tw.simCore id gen slot stored dec hNC hP hCmd hGet hSb hNR hWork) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | reclaimPausedBeginHostSlotRelease pos prior nextSlot sqlAfter hNC hP0 hP hSlot hPh hRed hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.reclaimPausedBeginHostSlotRelease tw.simCore pos prior nextSlot hNC hP hSlot hPh hRed) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh' hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh') (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | reclaimPausedConfirmHostSlotRelease pos prior nextSlot sqlAfter hNC hP0 hP hSlot hPh hRed hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.reclaimPausedConfirmHostSlotRelease tw.simCore pos prior nextSlot hNC hP hSlot hPh hRed) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh' hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh') (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | publishRunning dec nextRec sqlAfter hNC hP0 hPub hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.publishRunning tw.simCore dec nextRec hNC hPub hNextGet) with ⟨hCore', hSim⟩
    have hPubEq := (handle_publication_contract_proof.1 tw.simCore.coreWorld tw.simCore.sandboxId).symm.trans hPub
    have hSnapEq := env_handle_publish_running_preserves_snap tw.simCore.coreWorld tw.simCore.sandboxId dec hPubEq
      tw.simCore.record nextRec hGetRec hNextGet
    have hPhRun : nextRec.phase = .Running := by
      rcases handle_publish_running_contract_ok.1.2 tw.simCore.coreWorld tw.simCore.sandboxId dec hPubEq with
        ⟨_, _, _, _, _, _, _, updated, _,
         _, _, _, _, _, _, _,
         _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
         hUpdPh, _, _, _, _, _, _, hPut, _⟩
      rw [env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
        (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut), hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhRun] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | publishDestroyed dec nextRec sqlAfter hNC hP0 hPub hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.publishDestroyed tw.simCore dec nextRec hNC hPub hNextGet) with ⟨hCore', hSim⟩
    have hPubEq := (handle_publication_contract_proof.2.2.1 tw.simCore.coreWorld tw.simCore.sandboxId).symm.trans hPub
    have hSnapEq := env_handle_publish_destroyed_preserves_snap tw.simCore.coreWorld tw.simCore.sandboxId dec hPubEq
      tw.simCore.record nextRec hGetRec hNextGet
    have hPhDes : nextRec.phase = .Destroyed := by
      rcases handle_publish_destroyed_contract_ok.1.2 tw.simCore.coreWorld tw.simCore.sandboxId dec hPubEq with
        ⟨_, _, _, updated, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdPh, _, _, _, _, _, _, _, hPut⟩
      rw [env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
        (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut), hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhDes] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | publishFailure fk dec nextRec sqlAfter hNC hP0 hPub hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.publishFailure tw.simCore fk dec nextRec hNC hPub hNextGet) with ⟨hCore', hSim⟩
    have hPubEq := (handle_publication_contract_proof.2.2.2.1 tw.simCore.coreWorld tw.simCore.sandboxId fk).symm.trans hPub
    have hSnapEq := env_handle_publish_failure_preserves_snap tw.simCore.coreWorld tw.simCore.sandboxId fk dec hPubEq
      tw.simCore.record nextRec hGetRec hNextGet
    have hPhDes : nextRec.phase = .Destroyed := by
      rcases handle_publish_failure_contract_ok.1.2 tw.simCore.coreWorld tw.simCore.sandboxId fk dec hPubEq with
        ⟨_, _, _, _, updated, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdPh, _, _, _, _, _, _, _, hPut⟩
      rw [env_get_some_unique _ _ tw.simCore.sandboxId nextRec updated hNextGet
        (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut), hUpdPh]
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (fun rs hRs => hSc1 rs (hSnapEqB ▸ hSnapEq ▸ hRs))
        (fun rs hPh _ _ => by dsimp only at hPh; rw [hPhDes] at hPh; rcases hPh with h1 | h1 <;> cases h1)
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | adoptSuccessor sqlAfter hNC hP0 hPhase hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.adoptSuccessor tw.simCore hNC hPhase) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | releasePin n sqlAfter hNC hP0 hPins hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.releasePin tw.simCore n hNC hPins) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | retireSettleMaterial facts restored writerAndCleanupClosed pinsClosed sqlAfter
      hNC hP0 hRetCond hDel hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    have hPinsClosed : pinsClosed = true :=
      Sc5SafeDeletionContract.no_live_readers_on_delete
        (match tw.simCore.record.durable_snapshot with | some rs => rs.snapshot.val | none => 0)
        pinsClosed hDel
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.retireSettleMaterial tw.simCore facts restored writerAndCleanupClosed
        hNC (hRetCond hPinsClosed)) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | crash dec hNC hRt =>
    have hDwLive : durableConcreteWorld decodeSql tw =
        (decodeSql tw.durableSqlWorld).toConcreteWorld
          false tw.simCore.centerFenced tw.simCore.centerVersion
          tw.simCore.routesDropped := by
      unfold durableConcreteWorld
      simp only [hNC, Bool.false_eq_true, ↓reduceIte,
        DurableControllerSnapshot.toConcreteWorld]
    have hRtDw : Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
        (durableConcreteWorld decodeSql tw).coreWorld .Crash = ok (core.result.Result.Ok dec) := by
      rw [hDwLive]; exact hRt
    rcases (handle_runtime_contract_proof.1 (decodeSql tw.durableSqlWorld).coreWorld dec).mp hRt with
      ⟨_, _, hNextEq⟩
    have hCoreStep := ConcreteCoreStep.crash (durableConcreteWorld decodeSql tw) dec
      (by rw [hDwLive]; rfl) hRtDw
    rcases v9_refinement_core_step_simulates_kernel_ok (durableConcreteWorld decodeSql tw) _ hDwInv hCoreStep with
      ⟨hCore', hSim⟩
    have hAfterEq :
        { (decodeSql tw.durableSqlWorld).toConcreteWorld true true 0 false with
          coreWorld := dec.next } =
        { durableConcreteWorld decodeSql tw with
          coreWorld := dec.next
          crashed := true
          centerFenced := true
          centerVersion := 0
          routesDropped := false } := by
      rw [hDwLive]; rfl
    have hDwAfter : durableConcreteWorld decodeSql
        { tw with
          simCore :=
            { (decodeSql tw.durableSqlWorld).toConcreteWorld true true 0 false with
              coreWorld := dec.next }
          pendingBatchCount := 0 } =
        { (decodeSql tw.durableSqlWorld).toConcreteWorld true true 0 false with
          coreWorld := dec.next } := by
      unfold durableConcreteWorld
      dsimp only
      simp only [hNextEq]
      rfl
    refine ⟨?_, ?_⟩
    · dsimp only [ConcreteTcbInv]
      rw [hDwAfter, hAfterEq]
      exact ⟨hCore', hCore', Relation.ReflTransGen.refl,
        (fun h => by cases h), (fun _ _ => rfl),
        (fun _ hv => hv),
        rfl, rfl, rfl, rfl, rfl, rfl,
        hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers⟩
    · rw [tcbAbstractState_eq_abstractState decodeSql tw hUnreaped,
          tcbAbstractState_eq_abstractState decodeSql
            { tw with
              simCore :=
                { (decodeSql tw.durableSqlWorld).toConcreteWorld true true 0 false with
                  coreWorld := dec.next }
              pendingBatchCount := 0 } hUnreaped,
          hDwAfter, hAfterEq]
      rcases hSim with hKs | hEq
      · exact Relation.ReflTransGen.single hKs
      · rw [hEq]

  | recover dec restoredVer reconnected readOk reaffirmed recAction sqlAfter
      hCrash hP0 hRt hRec hPromRec hDurRestore hZero hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEqC : durableConcreteWorld decodeSql tw =
        { (decodeSql tw.durableSqlWorld).toConcreteWorld
            true tw.simCore.centerFenced tw.simCore.centerVersion
            tw.simCore.routesDropped with
          coreWorld := { (decodeSql tw.durableSqlWorld).coreWorld with controller_up := false } } := by
      unfold durableConcreteWorld
      simp [hCrash]
    have hRtDw : Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
        (durableConcreteWorld decodeSql tw).coreWorld .Recover = ok (core.result.Result.Ok dec) := by
      rw [hDwEqC]; exact hRt
    have hPromRecDw : Extracted.SandboxControllerCore.promote.recover_promote_after_crash
        (durableConcreteWorld decodeSql tw).promote = ok recAction := by
      rw [hDwEqC]; exact hPromRec
    have hVerRestore : restoredVer = (durableConcreteWorld decodeSql tw).durableVersion := by
      by_cases hPos : (durableConcreteWorld decodeSql tw).durableVersion > 0
      · exact (hDurRestore (hRedDur hPos)).trans hRedRead
      · have hZ : (durableConcreteWorld decodeSql tw).durableVersion = 0 := Nat.eq_zero_of_not_pos hPos
        rw [hZero hZ, hZ]
    have hCoreStep := ConcreteCoreStep.recover (durableConcreteWorld decodeSql tw) dec
      reconnected readOk reaffirmed recAction (by rw [hDwEqC]; rfl) hRtDw hRec hPromRecDw
    rcases v9_refinement_core_step_simulates_kernel_ok (durableConcreteWorld decodeSql tw) _ hDwInv hCoreStep with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step rfl rfl
        (by
          refine Eq.mp ?_ hCore'
          congr 1
          cases recAction <;>
            (simp only [hDwEqC, hVerRestore, DurableControllerSnapshot.toConcreteWorld]; rfl)) hDec hUnreaped
        (by rw [hDwEqC] at hSc1; exact hSc1)
        (by rw [hDwEqC] at hSc2; exact hSc2)
        (by rw [hDwEqC] at hRedRead; exact hRedRead)
        (by rw [hDwEqC] at hRedDur; exact hRedDur)
        hLeaseAuth hSqlAfter, ?_⟩
    have hRhs : ∀ (x : ConcreteWorld),
        decodeSql sqlAfter = DurableControllerSnapshot.ofConcreteWorld x →
        x.crashed = false →
        tcbAbstractState decodeSql loadedExecuting
          { tw with simCore := x, durableSqlWorld := sqlAfter, pendingBatchCount := 0 } =
        abstractState x := fun x hd hl => by
      rw [tcbAbstractState_eq_abstractState decodeSql
            { tw with simCore := x, durableSqlWorld := sqlAfter, pendingBatchCount := 0 }
            (by exact hUnreaped),
          durableConcreteWorld_eq_simCore_of_live decodeSql
            { tw with simCore := x, durableSqlWorld := sqlAfter, pendingBatchCount := 0 }
            hl hd]
    rw [tcbAbstractState_eq_abstractState decodeSql tw hUnreaped]
    rw [hRhs _ hDec rfl]
    have hTargetEq : ∀ (ra : CorePromoteRecoveryAction),
        { (decodeSql tw.durableSqlWorld).toConcreteWorld
            false (!reaffirmed) restoredVer
            (match (decodeSql tw.durableSqlWorld).record.phase with | .Paused => true | _ => false) with
          coreWorld := dec.next
          promote :=
            match ra with
            | .NothingToRecover => { (decodeSql tw.durableSqlWorld).promote with state := .Idle }
            | .ResumeMode1Apply => (decodeSql tw.durableSqlWorld).promote
            | .ResumeDeleteMode2Winner =>
              { (decodeSql tw.durableSqlWorld).promote with state := .Mode1Committed, mode1_durable := true }
            | .AlreadySettled => { (decodeSql tw.durableSqlWorld).promote with state := .Settled } } =
        { durableConcreteWorld decodeSql tw with
          coreWorld := dec.next
          promote :=
            match ra with
            | .NothingToRecover => { (durableConcreteWorld decodeSql tw).promote with state := .Idle }
            | .ResumeMode1Apply => (durableConcreteWorld decodeSql tw).promote
            | .ResumeDeleteMode2Winner =>
              { (durableConcreteWorld decodeSql tw).promote with state := .Mode1Committed, mode1_durable := true }
            | .AlreadySettled => { (durableConcreteWorld decodeSql tw).promote with state := .Settled }
          crashed := false
          centerFenced := !reaffirmed
          centerVersion := (durableConcreteWorld decodeSql tw).durableVersion
          routesDropped := match (durableConcreteWorld decodeSql tw).record.phase with | .Paused => true | _ => false } := by
      intro ra; cases ra <;> simp only [hDwEqC, hVerRestore, DurableControllerSnapshot.toConcreteWorld]
    rw [hTargetEq recAction]
    rcases hSim with hKs | hEq
    · exact Relation.ReflTransGen.single hKs
    · convert Relation.ReflTransGen.refl using 1; exact hEq

  | promotePinWinner branchId snapId nextProm sqlAfter hNC hP0 hNoPausing hNoRev hNoDes hIdle hPin hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.promotePinWinner tw.simCore branchId snapId nextProm hNC hNoPausing hNoRev hNoDes hIdle hPin) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | promoteApplyMode1 nextProm sqlAfter hNC hP0 hNoPausing hNoRev hNoDes hWp hApp hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.promoteApplyMode1 tw.simCore nextProm hNC hNoPausing hNoRev hNoDes hWp hApp) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | promoteCommitMode1 mode1Ver nextProm redisAfter nextVer writerId sqlAfter
      hNC hP0 hNoPausing hNoRev hNoDes hApplying hCommitStart hCom
      hCas hReadAfter hRedis hLease hSql hDec =>
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    have hNextVer : nextVer = tw.simCore.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard tw.redisState tw.simCore.centerVersion nextVer redisAfter hCas
    have hDurNext : redisDurable nextVer :=
      @RedisDurabilityContract.committed_survives_restart redisCommitted redisDurable _ nextVer hRedis
    have hWrEq : writerId = tw.authorizedWriter :=
      WriterLeaseFlockContract.single_writer writerId tw.authorizedWriter hLease hLeaseAuth
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hVerEq : tw.simCore.centerVersion = tw.simCore.durableVersion :=
      (hSimInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNC).2
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.promoteCommitMode1 tw.simCore mode1Ver nextProm
        hNC hNoPausing hNoRev hNoDes hApplying hCommitStart hCom) with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.simCore with
          promote := nextProm
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0 } =
        { tw.simCore with
          promote := nextProm
          centerVersion := tw.simCore.centerVersion + 1
          durableVersion := tw.simCore.durableVersion + 1 } := by
      simp [hWrEq, hNextVer, hVerEq]
    refine ⟨env_flushed_inv_of_step hP0 hNC (by rw [hCoreEq]; exact hCore') hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (by dsimp only; simp only [hWrEq, ↓reduceIte]; exact hReadAfter)
        (fun _ => by dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext)
        hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec)
        (by rwa [hCoreEq])⟩

  | promoteSettle nextProm sqlAfter hNC hP0 hDecP hSet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.promoteSettle tw.simCore nextProm hNC hDecP hSet) with ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

  | promoteAbortUncommitted nextProm sqlAfter hNC hP0 hDes hUncom hDurF hIdle hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hDwEq := durableConcreteWorld_eq_simCore_of_live decodeSql tw hNC (hFlushLive hNC hP0)
    rcases v9_refinement_core_step_simulates_kernel_ok tw.simCore _ hSimInv
      (ConcreteCoreStep.promoteAbortUncommitted tw.simCore nextProm hNC hDes hUncom hDurF hIdle) with
      ⟨hCore', hSim⟩
    refine ⟨env_flushed_inv_of_step hP0 hNC hCore' hDec hUnreaped
        (hSnapEqB ▸ hSc1)
        (fun rs hPh hRs hDig => hDataEqB ▸ hSc2 rs (hPhaseEqB ▸ hPh) (hSnapEqB ▸ hRs)
          (by rw [← hSealEqB, ← hDataEqB]; exact hDig))
        (hDurEqB ▸ hRedRead) (hDurEqB ▸ hRedDur) hLeaseAuth hSqlAfter,
      env_sim_lift hUnreaped hUnreaped hDwEq
        (durableConcreteWorld_eq_simCore_of_live decodeSql _ hNC hDec) hSim⟩

/-! ## End-to-End Theorem Parameterized Over All 12 Load-Bearing TCB Boundaries -/

/-- End-to-end Mode 1 + Mode 2 TCB refinement theorem parameterized explicitly over ONLY the 12
pure external OS/VMM/DB/crypto primitive contracts (10 Mode 1 + 2 Mode 2, 0 Rust placeholders,
zero write-only ghost fields). Single-step concludes `Relation.ReflTransGen KernelStep` (so PR-7
`flushAndCommitBarrier` expands cleanly to its multi-step kernel trace); multi-step
`ConcreteTcbStar` preserves `ConcreteTcbInv` and `KernelSafe`. -/
@[qedup.property id := "v9_end_to_end_with_tcb_boundaries",
  uses := [
    "prop:system_composition_v9#v9_system_composition_master",
    "prop:cross_service_liveness::cross_service_liveness#cross_service_liveness_master",
    "prop:system_refinement#v9_refinement_abstraction_sound",
    "prop:system_refinement#v9_refinement_core_step_simulates_kernel",
    "prop:system_refinement#v9_refinement_lazy_reclaim_convergence",
    "unit:controller_core::state_machine#handle_publish_paused_contract",
    "unit:guest_service::branchd_auth#decide_http_auth_inactive_always_401",
    "unit:guest_service::branchd_auth#permits_branch_signal_iff",
    "unit:guest_runtime::branch_path#step_containment_depth_rejects_root_escape",
    "unit:guest_runtime::branch_path#step_symlink_redirect_guards",
    "unit:protocol::lifecycle#promote_diff_entry_exhaustive",
    "unit:protocol::lifecycle#promote_diff_forbids_symlink_escape",
    "unit:protocol::lifecycle#promote_diff_quota_monotone"
  ],
  stack := "pure_lean"]
def V9EndToEndWithTcbBoundaries : Prop :=
  ∀ {S W B : Type}
    {decodeSql : W → DurableControllerSnapshot}
    {readRedis : S → Nat}
    {captureSnapshot : Nat → Nat → Nat → Prop} [Sc1FreezeCaptureContract captureSnapshot]
    {sealedDigestRel : Nat → Nat → Prop} [Sc2ImmutableBundleContract sealedDigestRel]
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    {stopReceipt : Nat → Bool → Prop} [Sc4ExactStopContract stopReceipt]
    {deleteMaterial : Nat → Bool → Prop} [Sc5SafeDeletionContract deleteMaterial]
    {activated : Nat → Nat → Prop} [Sc6SingleActivationContract activated]
    {cas : S → Nat → Nat → S → Bool} [RedisCasAtomicContract S cas]
    {redisCommitted redisDurable : Nat → Prop} [RedisDurabilityContract redisCommitted redisDurable]
    {holdsLease : Nat → Prop} [WriterLeaseFlockContract holdsLease]
    {sqliteCommit : W → W → Bool} {sqlitePersisted : W → Prop}
      [SqliteWorldTransactionContract W sqliteCommit sqlitePersisted]
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch],
    (V9SystemCompositionMaster ∧ CrossServiceLivenessMaster) ∧
    (∀ (tw tw' : ConcreteTcbWorld S W),
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw →
      ConcreteTcbStep
        (S := S) (W := W)
        (decodeSql := decodeSql) (readRedis := readRedis)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw tw' →
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw' ∧
      Relation.ReflTransGen KernelStep
        (tcbAbstractState decodeSql loadedExecuting tw)
        (tcbAbstractState decodeSql loadedExecuting tw')) ∧
    (∀ (tw₀ tw : ConcreteTcbWorld S W),
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw₀ →
      ConcreteTcbStar
        (S := S) (W := W)
        (decodeSql := decodeSql) (readRedis := readRedis)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw₀ tw →
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw ∧
      KernelSafe (tcbAbstractState decodeSql loadedExecuting tw)) ∧
    (∀ (s s' : Mode2State B),
      s.unauthorizedAccessLog = [] →
      s.symlinkEscapeLog = [] →
      Mode2Star
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s s' →
      s'.unauthorizedAccessLog = [] ∧ s'.symlinkEscapeLog = []) ∧
    (∀ (victim : Nat) (s s' : Mode2State B),
      s.unauthorizedAccessLog = [] →
      s.symlinkEscapeLog = [] →
      Mode2StarPreserving victim
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s s' →
      s'.unauthorizedAccessLog = [] ∧
      s'.symlinkEscapeLog = [] ∧
      readBranch s'.fsState victim = readBranch s.fsState victim) ∧
    (∀ (isAbs hasParent isSym isHard isSpec : Bool)
       (entryBytes cumBytes maxBytes entryCount maxEntries : Std.U64),
      Extracted.SandproofProtocol.lifecycle.promote_diff.decide_promote_diff_entry
        isAbs hasParent isSym isHard isSpec
        entryBytes cumBytes maxBytes entryCount maxEntries =
        ok Extracted.SandproofProtocol.lifecycle.promote_diff.PromoteDiffEntryDecision.ApplyRegularOrDir →
      (isAbs = false ∧ hasParent = false ∧ isSym = false ∧ isHard = false ∧ isSpec = false) ∧
      (cumBytes.val + entryBytes.val ≤ Std.U64.max ∧
       cumBytes.val + entryBytes.val ≤ maxBytes.val ∧
       entryCount.val + 1 ≤ Std.U64.max ∧
       entryCount.val + 1 ≤ maxEntries.val ∧
       cumBytes.val ≤ cumBytes.val + entryBytes.val ∧
       entryCount.val < entryCount.val + 1))

@[qedup.proof of := V9EndToEndWithTcbBoundaries]
theorem v9_end_to_end_with_tcb_boundaries_ok : V9EndToEndWithTcbBoundaries := by
  intro S W B decodeSql readRedis captureSnapshot _ sealedDigestRel _ loadedExecuting _ stopReceipt _
    deleteMaterial _ activated _ cas _ redisCommitted redisDurable _
    holdsLease _ sqliteCommit sqlitePersisted _ canAccessFs canSignalPid _
    writeBranch readBranch _
  refine ⟨⟨v9_system_composition_master_ok, cross_service_liveness_master_ok⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro tw tw' hInv hStep
    exact concreteTcbStep_preserves_and_simulates hInv hStep
  · intro tw₀ tw hInv₀ hStar
    induction hStar with
    | refl tw0 =>
      refine ⟨hInv₀, ?_⟩
      rw [tcbAbstractState_eq_abstractState decodeSql tw0 hInv₀.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact v9_refinement_abstraction_sound_ok (durableConcreteWorld decodeSql tw0) hInv₀.1
    | step hStep _ ih =>
      exact ih (concreteTcbStep_preserves_and_simulates hInv₀ hStep).1
  · intro s s' hU hE hStar
    exact mode2Star_preserves_logs ⟨hU, hE⟩ hStar
  · intro victim s s' hU hE hStar
    exact mode2Star_preserves_isolation ⟨hU, hE⟩ hStar
  · intro isAbs hasParent isSym isHard isSpec entryBytes cumBytes maxBytes entryCount maxEntries hAdmit
    exact promote_diff_admit_bounds isAbs hasParent isSym isHard isSpec
      entryBytes cumBytes maxBytes entryCount maxEntries hAdmit

end Proofs.Properties.EndToEndTcbEnvelope
