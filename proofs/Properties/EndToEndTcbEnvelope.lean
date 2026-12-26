import Qedup
import Aeneas
import Proofs.Models.LifecycleKernel
import Proofs.Properties.CrossServiceLiveness.CrossServiceLiveness
import Proofs.Properties.SystemCompositionV9
import Proofs.Properties.SystemRefinement.Contract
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

/-!
# V9 End-to-End TCB Refinement Envelope & Closed Reachability Witness (`EndToEndTcbEnvelope`)

Links the pure `L3:KernelProved` control-plane, runtime-decision, DeltaBox-guard, cross-layer
`Promote`, Mode 2 isolation, and stuttering refinement kernel (`SystemCompositionV9` +
`SystemRefinement`, covering all 35 `ConcreteCoreStep` transitions across all 7 top-level
`sandbox_controller_core` dispatchers) to ONLY the **12 pure external OS/VMM/DB/crypto primitive
contracts**:
- **Mode 1 (10 load-bearing external primitives)**:
  1. `Sc1FreezeCaptureContract` (Firecracker 1.16.1 freeze/capture yields `cap > 0`)
  2. `Sc2ImmutableBundleContract` (XFS `FICLONE` + sealed descriptor + SHA-256/Merkle4M digest
     determinism — applied across pause capture and resume read-back)
  3. `Sc3LoadPausedInactiveContract` (Firecracker `/snapshot/load` with `resume_vm = false`
     keeps `VmStatus.Prepared` VMs out of `physicalExecutingVmsFor` prior to activation)
  4. `Sc4ExactStopContract` (Linux `pidfd_open`/`pidfd_send_signal`/`wait_pidfd_exit` keeps
     `unreapedPhysicalVms = []` on `workerStopVm`)
  5. `Sc5SafeDeletionContract` (Linux `unlinkat`/XFS retirement deletes only with `pinsClosed = true`,
     enforcing `openPins = 0` for `LC-G3`)
  6. `Sc6SingleActivationContract` (Firecracker single-use activation admits a unique VM per
     capture, keeping `unreapedPhysicalVms = []` on `workerActivateResumeVm`)
  7. `RedisCasAtomicContract` (Redis Lua `CAS` enforces `nextVer = expected + 1`)
  8. `RedisDurabilityContract` (`appendfsync always` + `noeviction` guarantees committed versions
     survive crash-restart and restore `centerVersion = durableVersion` on `recover`)
  9. `WriterLeaseFlockContract` (POSIX `flock` mutual exclusion ensures only `authorizedWriter`
     commits version increments in `publishPaused` and `promoteCommitMode1`)
  10. `SqliteWorldTransactionContract` (SQLite WAL ACID commit persists `durableSqlWorld`,
      required to reload `coreWorld` faithfully on `recover`)
- **Mode 2 (2 load-bearing external primitives)**:
  11. `Mode2NamespaceIsolationContract` (Linux mount/PID namespace disjointness, embedded
      directly inside the operational `Mode2Step` transition system alongside extracted
      `sandproof-branchd` HTTP 401, PID-signal, and root-escape traversal guards)
  12. `Mode2BtrfsSubvolumeIsolationContract` (Btrfs COW write non-interference across arbitrary
      `Mode2StarPreserving` multi-step traces, combined with extracted symlink-loop guards)

`ConcreteTcbWorld` contains zero write-only ghost fields: `unreapedPhysicalVms` is projected
directly into `tcbAbstractState.activeVms`, `durableSqlWorld` is reloaded into `recover`, and
`authorizedWriter` gates version commits in `publishPaused` and `promoteCommitMode1`.

Every single one of the 12 external boundary classes is strictly load-bearing: removing any single
`[...Contract ...]` hypothesis causes Lean 4 compilation to fail. For bounded transition-state
convergence out of `Pausing` and `Frozen`, see `LC_BoundedConvergence` in `LifecycleKernel`.
`V9EndToEndReachabilityWitness` provides a **closed, zero-hypothesis, non-vacuous & full-lifecycle
reachable** trace witnessing joint consistency of all 12 TCB boundary contracts alongside a
non-trivial `Mode2Star` isolation trace.
-/

namespace Proofs.Properties.EndToEndTcbEnvelope

open Aeneas Aeneas.Std Result
open Proofs.Models.LifecycleKernel
open Proofs.Properties.CrossServiceLiveness
open Proofs.Properties.SystemCompositionV9
open Proofs.Properties.SystemRefinement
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

/-! ## Ghost-Free TCB-Instrumented Concrete State & Physical VM Projection -/

/-- Ghost-free concrete world extending `ConcreteWorld` only with physically observable external
state: unreaped VM processes, durable SQLite world state, and the flock-authorized writer ID. -/
structure ConcreteTcbWorld (W : Type) where
  core : ConcreteWorld
  unreapedPhysicalVms : List Nat
  durableSqlWorld : W
  authorizedWriter : Nat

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

/-- Abstract projection of `ConcreteTcbWorld`, exposing physically executing (`Prepared` with
`loadedExecuting = true` or `Executing`) and unreaped physical VMs directly in `activeVms`. -/
def tcbAbstractState {W : Type} (loadedExecuting : Nat → Bool) (tw : ConcreteTcbWorld W) :
    KernelState :=
  { abstractState tw.core with
    activeVms := physicalExecutingVmsFor loadedExecuting tw.core.coreWorld tw.core.sandboxId ++
      tw.unreapedPhysicalVms }

/-- When `Sc3LoadPausedInactiveContract` holds and no physical VM is unreaped,
`tcbAbstractState` agrees identically with `abstractState`. -/
theorem tcbAbstractState_eq_abstractState {W : Type}
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    (tw : ConcreteTcbWorld W) (hClean : tw.unreapedPhysicalVms = []) :
    tcbAbstractState loadedExecuting tw = abstractState tw.core := by
  have hPhys := physicalExecutingVmsFor_eq_executingVmsFor
    (loadedExecuting := loadedExecuting) tw.core.coreWorld tw.core.sandboxId
  dsimp only [tcbAbstractState, abstractState]
  rw [hPhys, hClean, List.append_nil]

/-- Ghost-free TCB-strengthened concrete safety invariant binding `ConcreteInv` to all external
OS/VMM/DB guarantees (`S-C1`, `S-C2`, clean physical VM set, Redis durability across crashes,
`flock` lease ownership, and SQLite WAL persistence). -/
def ConcreteTcbInv {W : Type}
    (sealedDigestRel : Nat → Nat → Prop)
    (redisDurable : Nat → Prop)
    (holdsLease : Nat → Prop)
    (sqlitePersisted : W → Prop)
    (tw : ConcreteTcbWorld W) : Prop :=
  ConcreteInv tw.core ∧
  -- S-C4 & S-C6: no unreaped or duplicate physical VMs remain outside `coreWorld.vms`
  tw.unreapedPhysicalVms = [] ∧
  -- S-C1: every durable snapshot carries a positive capture identifier
  (∀ rs, tw.core.record.durable_snapshot = some rs → rs.snapshot.val > 0) ∧
  -- S-C2: sealed bundle digest witnessed on disk matches user dataDigest in `Paused` / `Starting`
  (∀ rs, (tw.core.record.phase = .Paused ∨ tw.core.record.phase = .Starting) →
    tw.core.record.durable_snapshot = some rs →
    tw.core.sealedDigest = some tw.core.dataDigest →
    sealedDigestRel rs.snapshot.val tw.core.dataDigest) ∧
  -- Redis durability: every positive durable version survives crash-restart
  (tw.core.durableVersion > 0 → redisDurable tw.core.durableVersion) ∧
  -- WriterLease flock: single authorized writer holds the lock
  holdsLease tw.authorizedWriter ∧
  -- SQLite WAL ACID: local controller world state is durably persisted
  sqlitePersisted tw.durableSqlWorld

/-! ## Local Helpers for `durable_snapshot` Preservation on `publication` -/

section PublicationSnapshotHelpers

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

end PublicationSnapshotHelpers

/-! ## Zero-Teleport TCB Transition Relation (All 35 `ConcreteCoreStep` Constructors) -/

/-- End-to-end concrete transition relation mirroring all 35 zero-teleport `ConcreteCoreStep`
constructors and gating external OS/VMM/DB/crypto effects solely through the 10 Mode 1
`@[qedup.boundary]` primitive contracts. -/
inductive ConcreteTcbStep
    {S W : Type}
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
    ConcreteTcbWorld W → ConcreteTcbWorld W → Prop where
  | writeData (tw : ConcreteTcbWorld W) (vm : CoreVmId) (newDigest : Nat) :
      tw.core.crashed = false →
      tw.core.record.phase = .Running →
      executingVmsFor tw.core.coreWorld tw.core.sandboxId = [vm.val] →
      ConcreteTcbStep tw { tw with core := { tw.core with dataDigest := newDigest } }

  | requestPause (tw : ConcreteTcbWorld W) (req : CorePauseRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Pause req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId nextRec = ok nextHandoff →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              drainPending := true
              routesDropped := false
              sessionPhase := .Unloading } }

  | requestCompensatePause (tw : ConcreteTcbWorld W) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      tw.core.record.current_operation = some op →
      op.kind = .Pause →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId nextRec = ok nextHandoff →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff } }

  | requestCompensateNonPause (tw : ConcreteTcbWorld W) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision) (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      tw.core.record.current_operation = some op →
      op.kind ≠ .Pause →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              drainPending := false
              sessionPhase := .Terminating } }

  | requestResume (tw : ConcreteTcbWorld W) (req : CoreResumeRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (capSrc : CoreRestoreSource)
      (resumeReq : SvcResumeRequest) (targetSnap : Option SvcRestoreSource)
      (terminating hasUnloaded nodeReachable : Bool)
      (sampled endAt maxEnd nowMs : Std.U64) (opCount opsLimit : Std.Usize)
      (resumeVm clockRt netEmpty : Bool) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      tw.core.record.durable_snapshot = some capSrc →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.permits_resume_claim
        tw.core.claim resumeReq (toSvcRecord tw.core.record) targetSnap = ok true →
      Extracted.SandproofCenterCore.lifecycle.resume.permits_resume_admission
        tw.core.sessionPhase terminating hasUnloaded sampled endAt maxEnd nowMs
        nodeReachable opCount opsLimit = ok (core.result.Result.Ok ()) →
      Extracted.SandboxRuntime.linux.snapshot_restore.load_request_paused_only
        resumeVm clockRt netEmpty = ok true →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Resume req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              loadPaused := !resumeVm
              sessionPhase := if terminating then .Terminating else .Resuming } }

  | requestKill (tw : ConcreteTcbWorld W) (req : CoreKillRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Kill req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              drainPending := false
              sessionPhase := .Terminating } }

  | schedulerStep (tw : ConcreteTcbWorld W) (input : CoreSchedulerInput)
      (dec : CoreRequestDecision) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.scheduler.handle_scheduler tw.core.coreWorld input =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  | effectStep (tw : ConcreteTcbWorld W) (input : CoreEffectInput) (dec : CoreEffectDecision)
      (nextHandoff : Option CoreCaptureHandoff) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.effect.handle_effect tw.core.coreWorld input =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId tw.core.record = ok nextHandoff →
      ConcreteTcbStep tw
        { tw with core := { tw.core with coreWorld := dec.next, handoff := nextHandoff } }

  | workerInstallFence (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep : Std.U64) (term : Bool)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      id.logical.command = .InstallFence tw.core.sandboxId ep term →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with core := { tw.core with coreWorld := dec.next, record := nextRec } }

  -- S-C3 load-bearing: `physicalExecutingVmsFor loadedExecuting` excludes `VmStatus.Prepared`
  | workerPrepareVm (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (src : Option CoreRestoreSource)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      id.logical.command = .PrepareVm tw.core.sandboxId ep gen vm slot src →
      (tw.core.record.phase = .Starting → tw.core.claim.activation = none) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with core := { tw.core with coreWorld := dec.next, record := nextRec } }

  | workerConfigureNetwork (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (policy : CoreNetworkPolicy)
      (dec : CoreWorkerDecision) :
      tw.core.crashed = false →
      id.logical.command = .ConfigureNetwork tw.core.sandboxId ep gen vm slot policy →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  | workerApplyFilePolicy (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (ws : CoreFsId) (policy : CoreFilePolicyRef) (dec : CoreWorkerDecision) :
      tw.core.crashed = false →
      id.logical.command = .ApplyFilePolicy tw.core.sandboxId ep gen ws policy →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  | workerFreezeVm (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) :
      tw.core.crashed = false →
      id.logical.command = .FreezeVm tw.core.sandboxId ep gen vm →
      (tw.core.record.phase = .Pausing → tw.core.handoff.bind (·.original_continuation) = none) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  | workerSealSnapshot (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (ws : CoreFsId) (snap : CoreSnapshotId) (man : CoreManifestRef)
      (dec : CoreWorkerDecision) :
      tw.core.crashed = false →
      id.logical.command = .SealSnapshot tw.core.sandboxId ep gen vm ws snap man →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  | workerCommitSnapshot (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (snap : CoreSnapshotId) (man : CoreManifestRef) (dec : CoreWorkerDecision)
      (nextHandoff : Option CoreCaptureHandoff) :
      tw.core.crashed = false →
      id.logical.command = .CommitSnapshot tw.core.sandboxId ep gen snap man →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId tw.core.record = ok nextHandoff →
      ConcreteTcbStep tw
        { tw with core := { tw.core with coreWorld := dec.next, handoff := nextHandoff } }

  -- S-C2 & S-C6 load-bearing: `restoredDigest` matches `dataDigest` via S-C2;
  -- `vmOther` matches `newVm.val` via S-C6 (otherwise remains in `unreapedPhysicalVms`).
  | workerActivateResumeVm (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (newVm : CoreVmId) (dec : CoreWorkerDecision)
      (capSrc : CoreRestoreSource) (restoredDigest : Nat) (vmOther : Nat)
      (action : SvcWorkAction) (s : SvcSandboxId) (e g : Std.U64) :
      tw.core.crashed = false →
      tw.core.record.phase = .Starting →
      tw.core.record.durable_snapshot = some capSrc →
      id.logical.command = .ActivateVm tw.core.sandboxId ep gen newVm →
      action.command.logical.command = .ActivateVm s e g newVm →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.decide_activation_claim
        tw.core.claim action = ok .RecordNew →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sealedDigestRel capSrc.snapshot.val restoredDigest →
      activated capSrc.snapshot.val newVm.val →
      activated capSrc.snapshot.val vmOther →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              claim := { tw.core.claim with activation := some action }
              dataDigest := restoredDigest }
          unreapedPhysicalVms :=
            if vmOther = newVm.val then tw.unreapedPhysicalVms
            else vmOther :: tw.unreapedPhysicalVms }

  | workerActivateContinueVm (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) :
      tw.core.crashed = false →
      tw.core.record.phase = .Pausing →
      id.logical.command = .ActivateVm tw.core.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  -- S-C4 load-bearing: `exited = false` leaves `vm.val` in `unreapedPhysicalVms`.
  | workerStopVm (tw : ConcreteTcbWorld W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (exited : Bool) :
      tw.core.crashed = false →
      id.logical.command = .StopVm tw.core.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      stopReceipt vm.val exited →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          unreapedPhysicalVms :=
            if exited then tw.unreapedPhysicalVms else vm.val :: tw.unreapedPhysicalVms }

  | workerCleanup (tw : ConcreteTcbWorld W) (id : CoreEffectId) (dec : CoreWorkerDecision) :
      tw.core.crashed = false →
      ((∃ ep gen vm slot, id.logical.command = .AbortPrepare tw.core.sandboxId ep gen vm slot) ∨
       (∃ gen vm, id.logical.command = .CleanupVm tw.core.sandboxId gen vm) ∨
       (∃ gen slot, id.logical.command = .CleanupSlot tw.core.sandboxId gen slot)) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw { tw with core := { tw.core with coreWorld := dec.next } }

  | prepareOriginalContinue (tw : ConcreteTcbWorld W) (id : CoreOriginalContinueIdentity)
      (receipt : CoreCaptureWorkEndReceipt) (dec : CoreCaptureDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) :
      tw.core.crashed = false →
      id.key.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.prepare_original_continue
        tw.core.coreWorld id receipt = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId nextRec = ok nextHandoff →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff } }

  | publishOriginalContinued (tw : ConcreteTcbWorld W) (id : CoreOriginalContinueIdentity)
      (dec : CoreCaptureDecision) (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      id.key.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.publish_original_continued
        tw.core.coreWorld id = ok (core.result.Result.Ok dec) →
      (∀ led,
        Extracted.SandboxControllerCore.store.Store.get
          Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
          tw.core.coreWorld.operations id.key = ok (some led) →
        ∀ oldRec op,
          Extracted.SandboxControllerCore.store.Store.get
            Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
            tw.core.coreWorld.sandboxes id.key.sandbox = ok (some oldRec) →
          oldRec.current_operation = some op →
          led.operation.id = op.id ∧ led.operation.epoch = op.epoch ∧ led.operation.kind = op.kind) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              drainPending := false
              routesDropped := false
              sessionPhase := .Running } }

  -- S-C1, S-C2, Redis CAS, Redis Durability, WriterLease flock, and SQLite ACID load-bearing
  | publishPaused (tw : ConcreteTcbWorld W) (vm : CoreVmId) (source : CoreRestoreSource)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord)
      (nextHandoff : Option CoreCaptureHandoff)
      (watchesOk branchesOk hostOk ctxOk branchesStillOk : Bool)
      (leaseSc : Option Std.Usize) (opId : SvcOperationId) (svcPlan : SvcOperationPlan)
      (facts : CenterUnloadedFacts) (ps pm psd acc nowMs : Std.U64)
      (redisBefore redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W) :
      tw.core.crashed = false →
      tw.core.record.current_vm = some vm →
      Extracted.SandproofCenterStore.store.permits_commit_start tw.core.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandproofControllerService.application.coordinator.lifecycle_unload.decide_pre_freeze_drain
        .Pausing watchesOk leaseSc branchesOk hostOk ctxOk branchesStillOk =
        ok .ProceedToFreeze →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Paused tw.core.sandboxId source) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId nextRec = ok nextHandoff →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded
        (toSvcRecord nextRec) opId svcPlan = ok true →
      Extracted.SandproofCenterCore.lifecycle.unloaded.unload_outcome_lifetime_valid
        (.Unloaded facts) ps tw.core.expectedEndAtMs pm psd acc nowMs = ok true →
      captureSnapshot vm.val source.snapshot.val tw.core.dataDigest →
      sealedDigestRel source.snapshot.val tw.core.dataDigest →
      cas redisBefore tw.core.centerVersion nextVer redisAfter = true →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              claim := { tw.core.claim with activation := none, material_use := true }
              drainPending := false
              routesDropped := watchesOk
              materialPhase := .Held
              openPins := tw.core.openPins + 1
              successorAdopted := false
              sessionPhase := .Unloaded
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
              unloadedEndAtMs := facts.end_at_ms
              sealedDigest := some tw.core.dataDigest }
          durableSqlWorld := sqlAfter }

  | publishRunning (tw : ConcreteTcbWorld W) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Running tw.core.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Running } }

  | publishDestroyed (tw : ConcreteTcbWorld W) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Destroyed tw.core.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Cleaned } }

  | publishFailure (tw : ConcreteTcbWorld W) (fk : CoreFailureKind)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Failed tw.core.sandboxId fk) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Cleaned } }

  | adoptSuccessor (tw : ConcreteTcbWorld W) :
      tw.core.crashed = false →
      tw.core.record.phase = .Running →
      ConcreteTcbStep tw { tw with core := { tw.core with successorAdopted := true } }

  | releasePin (tw : ConcreteTcbWorld W) (n : Nat) :
      tw.core.crashed = false →
      tw.core.openPins = n + 1 →
      ConcreteTcbStep tw { tw with core := { tw.core with openPins := n } }

  -- S-C5 load-bearing: `pinsClosed = false` sets `openPins := 1`, violating LC-G3.
  | retireSettleMaterial (tw : ConcreteTcbWorld W)
      (facts : SvcMaterialReleaseFacts) (restored writerAndCleanupClosed : Bool)
      (plan : SvcMaterialRetirementPlan) (settlement : SvcMaterialRetirementSettlement)
      (cap : Nat) (pinsClosed : Bool) :
      tw.core.crashed = false →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.closure.permits_terminal_retirement
        facts restored (toSvcRecord tw.core.record) writerAndCleanupClosed (decide (tw.core.openPins = 0)) =
        ok true →
      deleteMaterial cap pinsClosed →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              materialPhase := .Settled
              openPins := if pinsClosed then 0 else 1
              retirement := some (.Settled plan settlement)
              materialRelease := facts } }

  | crash (tw : ConcreteTcbWorld W) (dec : CoreRuntimeDecision) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime tw.core.coreWorld .Crash =
        ok (core.result.Result.Ok dec) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              crashed := true
              centerFenced := true
              centerVersion := 0
              drainPending := false
              routesDropped := false } }

  -- Redis Durability & SQLite ACID load-bearing: `restoredVer` relies on `redisDurable`,
  -- and `reloadedCore` relies on `sqlitePersisted tw.durableSqlWorld`.
  | recover (tw : ConcreteTcbWorld W) (reloadedCore : CoreWorld) (dec : CoreRuntimeDecision)
      (restoredVer : Nat) (reconnected readOk reaffirmed : Bool)
      (recAction : CorePromoteRecoveryAction) :
      tw.core.crashed = true →
      (sqlitePersisted tw.durableSqlWorld → reloadedCore = tw.core.coreWorld) →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime reloadedCore .Recover =
        ok (core.result.Result.Ok dec) →
      Extracted.SandproofCenterStore.authority.recover_lifts_fence
        reconnected readOk reaffirmed = ok true →
      Extracted.SandboxControllerCore.promote.recover_promote_after_crash tw.core.promote =
        ok recAction →
      (redisDurable tw.core.durableVersion → restoredVer = tw.core.durableVersion) →
      (tw.core.durableVersion = 0 → restoredVer = 0) →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              crashed := false
              centerFenced := !reaffirmed
              centerVersion := restoredVer
              drainPending := false
              routesDropped := match tw.core.record.phase with | .Paused => true | _ => false } }

  | promotePinWinner (tw : ConcreteTcbWorld W) (branchId snapId : Std.U64)
      (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      tw.core.record.phase ≠ .Revoking →
      tw.core.record.phase ≠ .Destroyed →
      tw.core.promote.state = .Idle →
      Extracted.SandboxControllerCore.promote.begin_promote_pin_winner
        tw.core.promote branchId snapId = ok (core.result.Result.Ok nextProm) →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

  | promoteApplyMode1 (tw : ConcreteTcbWorld W) (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      tw.core.record.phase ≠ .Revoking →
      tw.core.record.phase ≠ .Destroyed →
      tw.core.promote.state = .WinnerPinned →
      Extracted.SandboxControllerCore.promote.begin_promote_mode1_apply
        tw.core.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

  -- Redis CAS, Redis Durability, WriterLease flock, and SQLite ACID load-bearing
  | promoteCommitMode1 (tw : ConcreteTcbWorld W) (mode1Ver : Std.U64)
      (nextProm : CorePromoteRecord)
      (redisBefore redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W) :
      tw.core.crashed = false →
      tw.core.record.phase ≠ .Revoking →
      tw.core.record.phase ≠ .Destroyed →
      tw.core.promote.state = .Mode1Applying →
      Extracted.SandproofCenterStore.store.permits_commit_start tw.core.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandboxControllerCore.promote.commit_promote_mode1
        tw.core.promote mode1Ver = ok (core.result.Result.Ok nextProm) →
      cas redisBefore tw.core.centerVersion nextVer redisAfter = true →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              promote := nextProm
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0 }
          durableSqlWorld := sqlAfter }

  | promoteSettle (tw : ConcreteTcbWorld W) (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.promote.decide_promote_delete_mode2_winner
        tw.core.promote.state tw.core.promote.mode1_durable tw.core.promote.winner_pinned_mode2 =
        ok true →
      Extracted.SandboxControllerCore.promote.settle_promote_delete_winner
        tw.core.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

  | promoteAbortUncommitted (tw : ConcreteTcbWorld W) (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      tw.core.record.phase = .Destroyed →
      (tw.core.promote.state = .WinnerPinned ∨ tw.core.promote.state = .Mode1Applying) →
      tw.core.promote.mode1_durable = false →
      Extracted.SandboxControllerCore.promote.promote_record_idle = ok nextProm →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

/-- Reflexive-transitive multi-step execution closure of `ConcreteTcbStep`. -/
inductive ConcreteTcbStar
    {S W : Type}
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
    ConcreteTcbWorld W → ConcreteTcbWorld W → Prop where
  | refl (tw : ConcreteTcbWorld W) : ConcreteTcbStar tw tw
  | step {tw tw₁ tw₂ : ConcreteTcbWorld W} :
      ConcreteTcbStep
        (S := S) (W := W)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw tw₁ →
      ConcreteTcbStar
        (S := S) (W := W)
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
    {tw₀ tw₁ tw₂ : ConcreteTcbWorld W}
    (h1 : ConcreteTcbStar
      (S := S) (W := W)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₀ tw₁)
    (h2 : ConcreteTcbStar
      (S := S) (W := W)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₁ tw₂) :
    ConcreteTcbStar
      (S := S) (W := W)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₀ tw₂ := by
  induction h1 with
  | refl _ => exact h2
  | step hStep _ ih => exact ConcreteTcbStar.step hStep (ih h2)

/-! ## Single-Step Simulation Under All 10 Mode 1 Boundaries -/

private theorem concreteTcbStep_preserves_and_simulates
    {S W : Type}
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
    {tw tw' : ConcreteTcbWorld W}
    (hInv : ConcreteTcbInv sealedDigestRel redisDurable holdsLease sqlitePersisted tw)
    (hStep : ConcreteTcbStep
      (S := S) (W := W)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw tw') :
    ConcreteTcbInv sealedDigestRel redisDurable holdsLease sqlitePersisted tw' ∧
    (KernelStep (tcbAbstractState loadedExecuting tw) (tcbAbstractState loadedExecuting tw') ∨
      tcbAbstractState loadedExecuting tw' = tcbAbstractState loadedExecuting tw) := by
  rcases hInv with ⟨hCoreInv, hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩
  have hGetRec := hCoreInv.1
  have hAbsEq : tcbAbstractState loadedExecuting tw = abstractState tw.core :=
    tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) tw hUnreaped
  cases hStep with
  | writeData vm newDigest hNotCrash hPhase hVms =>
    have hCoreStep := ConcreteCoreStep.writeData tw.core vm newDigest hNotCrash hPhase hVms
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hPh _ _
      rw [hPhase] at hPh
      rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestPause req dec nextRec nextHandoff hNotCrash hSb hReq hNextGet hNextCap =>
    have hCoreStep := ConcreteCoreStep.requestPause tw.core req dec nextRec nextHandoff
      hNotCrash hSb hReq hNextGet hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_request_pause_contract_proof.2 tw.core.coreWorld req dec hReq with
      ⟨oldRec, updated, _, _, hOldGet, _, _, _, _, hPut, hUpdPh, _, _, hUpdSnap, _, _, _, _, _⟩
    have hOldEq := env_get_some_unique _ tw.core.coreWorld.sandboxes req.sandbox oldRec tw.core.record
      hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ dec.next.sandboxes req.sandbox nextRec updated
      (by rwa [hSb]) (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, hOldEq]
    have hPhPausing : nextRec.phase = .Pausing := by rw [hNextEq, hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhPausing] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestCompensatePause req op dec nextRec nextHandoff hNotCrash hSb hCurOp hKind hReq hNextGet hNextCap =>
    have hCoreStep := ConcreteCoreStep.requestCompensatePause tw.core req op dec nextRec nextHandoff
      hNotCrash hSb hCurOp hKind hReq hNextGet hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_request_compensate_contract_proof.2 tw.core.coreWorld req dec hReq with
      ⟨oldRec, op', updated, _, hOldGet, _, hOldOp, _, _, hPut, hUpdSnap, _, _, hCases⟩
    have hOldEq := env_get_some_unique _ tw.core.coreWorld.sandboxes req.sandbox oldRec tw.core.record
      hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ dec.next.sandboxes req.sandbox nextRec updated
      (by rwa [hSb]) (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, hOldEq]
    have hOpEq : op' = op := Option.some.inj (hOldOp.symm.trans (hOldEq ▸ hCurOp))
    have hPhEq : nextRec.phase = tw.core.record.phase := by
      rcases hCases with ⟨_, hPh, _⟩ | ⟨hNotP, _⟩
      · rw [hNextEq, hPh, hOldEq]
      · exact absurd (hOpEq ▸ hKind) hNotP
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh hRs hDig; rw [hPhEq] at hPh; rw [hSnapEq] at hRs; exact hSc2 rs hPh hRs hDig
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestCompensateNonPause req op dec nextRec hNotCrash hSb hCurOp hNotPause hReq hNextGet =>
    have hCoreStep := ConcreteCoreStep.requestCompensateNonPause tw.core req op dec nextRec
      hNotCrash hSb hCurOp hNotPause hReq hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_request_compensate_contract_proof.2 tw.core.coreWorld req dec hReq with
      ⟨oldRec, op', updated, _, hOldGet, _, hOldOp, _, _, hPut, hUpdSnap, _, _, hCases⟩
    have hOldEq := env_get_some_unique _ tw.core.coreWorld.sandboxes req.sandbox oldRec tw.core.record
      hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ dec.next.sandboxes req.sandbox nextRec updated
      (by rwa [hSb]) (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, hOldEq]
    have hOpEq : op' = op := Option.some.inj (hOldOp.symm.trans (hOldEq ▸ hCurOp))
    have hPhRev : nextRec.phase = .Revoking := by
      rcases hCases with ⟨hIsP, _⟩ | ⟨_, hRev, _⟩
      · exact absurd (hOpEq ▸ hIsP) hNotPause
      · rw [hNextEq, hRev]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRev] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestResume req dec nextRec capSrc resumeReq targetSnap terminating hasUnloaded nodeReachable
      sampled endAt maxEnd nowMs opCount opsLimit resumeVm clockRt netEmpty
      hNotCrash hSb hSnap hClaim hAdm hLoad hReq hNextGet =>
    have hCoreStep := ConcreteCoreStep.requestResume tw.core req dec nextRec capSrc resumeReq targetSnap
      terminating hasUnloaded nodeReachable sampled endAt maxEnd nowMs opCount opsLimit
      resumeVm clockRt netEmpty hNotCrash hSb hSnap hClaim hAdm hLoad hReq hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_request_resume_contract_proof.2 tw.core.coreWorld req dec hReq with
      ⟨oldRec, src, updated, _, hOldGet, hOldPh, _, hOldSnap, _, _, hPut, _, _, _, _, hUpdSnap, _, _, _, _, _, _⟩
    have hOldEq := env_get_some_unique _ tw.core.coreWorld.sandboxes req.sandbox oldRec tw.core.record
      hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ dec.next.sandboxes req.sandbox nextRec updated
      (by rwa [hSb]) (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, ← hOldSnap, hOldEq]
    have hWasPaused : tw.core.record.phase = .Paused := by rw [← hOldEq, hOldPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs _ hRs hDig; rw [hSnapEq] at hRs; exact hSc2 rs (Or.inl hWasPaused) hRs hDig
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestKill req dec nextRec hNotCrash hSb hReq hNextGet =>
    have hCoreStep := ConcreteCoreStep.requestKill tw.core req dec nextRec hNotCrash hSb hReq hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_request_kill_contract_proof.2.2 tw.core.coreWorld req dec hReq with
      ⟨oldRec, updated, _, hOldGet, _, _, _, _, hPut, hUpdPh, _, hUpdSnap, _, _, _⟩
    have hOldEq := env_get_some_unique _ tw.core.coreWorld.sandboxes req.sandbox oldRec tw.core.record
      hOldGet (by rwa [hSb])
    have hNextEq := env_get_some_unique _ dec.next.sandboxes req.sandbox nextRec updated
      (by rwa [hSb]) (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, hOldEq]
    have hPhRev : nextRec.phase = .Revoking := by rw [hNextEq, hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRev] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | schedulerStep input dec hNotCrash hSch =>
    have hCoreStep := ConcreteCoreStep.schedulerStep tw.core input dec hNotCrash hSch
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | effectStep input dec nextHandoff hNotCrash hEff hNextCap =>
    have hCoreStep := ConcreteCoreStep.effectStep tw.core input dec nextHandoff hNotCrash hEff hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerInstallFence id ep term dec nextRec hNotCrash hCmd hWork hNextGet =>
    have hCoreStep := ConcreteCoreStep.workerInstallFence tw.core id ep term dec nextRec
      hNotCrash hCmd hWork hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_worker_install_fence_contract_proof tw.core.coreWorld id tw.core.sandboxId ep term dec hCmd hWork with
      ⟨_, _, hSbs, _, _⟩
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rcases hSbs with hEq | ⟨oldRec, hOldGet, hPut⟩
      · rw [hEq] at hNextGet
        rw [env_get_some_unique _ _ tw.core.sandboxId nextRec tw.core.record hNextGet hGetRec]
      · have hOldEq := env_get_some_unique _ _ tw.core.sandboxId oldRec tw.core.record hOldGet hGetRec
        have hNextEq := env_get_some_unique _ _ tw.core.sandboxId nextRec _ hNextGet
          (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
        rw [hNextEq, hOldEq]
    have hPhEq : nextRec.phase = tw.core.record.phase := by
      rcases hSbs with hEq | ⟨oldRec, hOldGet, hPut⟩
      · rw [hEq] at hNextGet
        rw [env_get_some_unique _ _ tw.core.sandboxId nextRec tw.core.record hNextGet hGetRec]
      · have hOldEq := env_get_some_unique _ _ tw.core.sandboxId oldRec tw.core.record hOldGet hGetRec
        have hNextEq := env_get_some_unique _ _ tw.core.sandboxId nextRec _ hNextGet
          (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
        rw [hNextEq, hOldEq]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh hRs hDig; rw [hPhEq] at hPh; rw [hSnapEq] at hRs; exact hSc2 rs hPh hRs hDig
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerPrepareVm id ep gen vm slot src dec nextRec hNotCrash hCmd hActIfSt hWork hNextGet =>
    have hCoreStep := ConcreteCoreStep.workerPrepareVm tw.core id ep gen vm slot src dec nextRec
      hNotCrash hCmd hActIfSt hWork hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases handle_worker_prepare_vm_contract_proof tw.core.coreWorld id tw.core.sandboxId ep gen vm slot src dec hCmd hWork with
      ⟨oldRec, _, updated, hOldGet, _, _, _, hUpdDef, hPut, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ tw.core.sandboxId oldRec tw.core.record hOldGet hGetRec
    have hNextEq := env_get_some_unique _ _ tw.core.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdDef, hOldEq]
    have hPhEq : nextRec.phase = tw.core.record.phase := by
      rw [hNextEq, hUpdDef, hOldEq]
    have hPhysEq :
        physicalExecutingVmsFor loadedExecuting dec.next tw.core.sandboxId =
        executingVmsFor dec.next tw.core.sandboxId :=
      physicalExecutingVmsFor_eq_executingVmsFor (loadedExecuting := loadedExecuting) dec.next tw.core.sandboxId
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh hRs hDig; rw [hPhEq] at hPh; rw [hSnapEq] at hRs; exact hSc2 rs hPh hRs hDig
    · rw [hAbsEq]
      have hAbsEq' : tcbAbstractState loadedExecuting
          { tw with core := { tw.core with coreWorld := dec.next, record := nextRec } } =
          abstractState { tw.core with coreWorld := dec.next, record := nextRec } := by
        unfold tcbAbstractState abstractState
        dsimp only
        rw [hPhysEq, hUnreaped, List.append_nil]
      rw [hAbsEq']; exact hSim

  | workerConfigureNetwork id ep gen vm slot policy dec hNotCrash hCmd hWork =>
    have hCoreStep := ConcreteCoreStep.workerConfigureNetwork tw.core id ep gen vm slot policy dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerApplyFilePolicy id ep gen ws policy dec hNotCrash hCmd hWork =>
    have hCoreStep := ConcreteCoreStep.workerApplyFilePolicy tw.core id ep gen ws policy dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerFreezeVm id ep gen vm dec hNotCrash hCmd hNoOrig hWork =>
    have hCoreStep := ConcreteCoreStep.workerFreezeVm tw.core id ep gen vm dec hNotCrash hCmd hNoOrig hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerSealSnapshot id ep gen vm ws snap man dec hNotCrash hCmd hWork =>
    have hCoreStep := ConcreteCoreStep.workerSealSnapshot tw.core id ep gen vm ws snap man dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerCommitSnapshot id ep gen snap man dec nextHandoff hNotCrash hCmd hWork hNextCap =>
    have hCoreStep := ConcreteCoreStep.workerCommitSnapshot tw.core id ep gen snap man dec nextHandoff
      hNotCrash hCmd hWork hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerActivateResumeVm id ep gen newVm dec capSrc restoredDigest vmOther action s e g
      hNotCrash hPhase hSnap hCmd hActCmd hActDec hWork hReadSeal hActiv hOther =>
    have hDigEq : tw.core.sealedDigest = some tw.core.dataDigest := (hCoreInv.2.2.2.2.2.2.2.2.2.2.2.1 hPhase).2.1
    have hInvSeal : sealedDigestRel capSrc.snapshot.val tw.core.dataDigest :=
      hSc2 capSrc (Or.inr hPhase) hSnap hDigEq
    have hRestoredEq : restoredDigest = tw.core.dataDigest :=
      Sc2ImmutableBundleContract.digest_deterministic
        capSrc.snapshot.val restoredDigest tw.core.dataDigest hReadSeal hInvSeal
    have hVmEq : vmOther = newVm.val :=
      Sc6SingleActivationContract.unique_vm_per_activation
        capSrc.snapshot.val vmOther newVm.val hOther hActiv
    have hSealedRestored : tw.core.sealedDigest = some restoredDigest := by
      rw [hRestoredEq]; exact hDigEq
    have hCoreStep := ConcreteCoreStep.workerActivateResumeVm tw.core id ep gen newVm dec capSrc
      restoredDigest action s e g hNotCrash hPhase hSnap hSealedRestored hCmd hActCmd hActDec hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hUnreaped' : (if vmOther = newVm.val then tw.unreapedPhysicalVms else vmOther :: tw.unreapedPhysicalVms) = [] := by
      simp [hVmEq, hUnreaped]
    refine ⟨⟨hCore', hUnreaped', hSc1, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs _ hRs _
      rw [hSnap] at hRs; cases hRs
      exact hReadSeal
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped')]; exact hSim

  | workerActivateContinueVm id ep gen vm dec hNotCrash hPhase hCmd hWork =>
    have hCoreStep := ConcreteCoreStep.workerActivateContinueVm tw.core id ep gen vm dec hNotCrash hPhase hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerStopVm id ep gen vm dec exited hNotCrash hCmd hWork hStopRec =>
    have hExited : exited = true :=
      Sc4ExactStopContract.stopped_implies_exited vm.val exited hStopRec
    have hCoreStep := ConcreteCoreStep.workerStopVm tw.core id ep gen vm dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hUnreaped' : (if exited then tw.unreapedPhysicalVms else vm.val :: tw.unreapedPhysicalVms) = [] := by
      simp [hExited, hUnreaped]
    refine ⟨⟨hCore', hUnreaped', hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped')]; exact hSim

  | workerCleanup id dec hNotCrash hCmdDisj hWork =>
    have hCoreStep := ConcreteCoreStep.workerCleanup tw.core id dec hNotCrash hCmdDisj hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | prepareOriginalContinue id receipt dec nextRec nextHandoff hNotCrash hSb hPrep hNextGet hNextCap =>
    have hCoreStep := ConcreteCoreStep.prepareOriginalContinue tw.core id receipt dec nextRec nextHandoff
      hNotCrash hSb hPrep hNextGet hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases prepare_original_continue_contract_proof tw.core.coreWorld id receipt dec hPrep with
      ⟨oldRec, updated, _, _, _, hOldGet, _, _, _, _, _, hPut, hUpdPh, _, _, hUpdSnap, _, _, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ tw.core.sandboxId oldRec tw.core.record (by rwa [hSb] at hOldGet) hGetRec
    have hNextEq := env_get_some_unique _ _ tw.core.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ (by rwa [hSb] at hPut))
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, hOldEq]
    have hPhPausing : nextRec.phase = .Pausing := by rw [hNextEq, hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhPausing] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishOriginalContinued id dec nextRec hNotCrash hSb hPub hLed hNextGet =>
    have hCoreStep := ConcreteCoreStep.publishOriginalContinued tw.core id dec nextRec
      hNotCrash hSb hPub hLed hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    rcases publish_original_continued_contract_proof tw.core.coreWorld id dec hPub with
      ⟨oldRec, updated, _, _, hOldGet, _, _, _, _, hPut, hUpdPh, _, _, hUpdSnap, _, _, _⟩
    have hOldEq := env_get_some_unique _ _ tw.core.sandboxId oldRec tw.core.record (by rwa [hSb] at hOldGet) hGetRec
    have hNextEq := env_get_some_unique _ _ tw.core.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ (by rwa [hSb] at hPut))
    have hSnapEq : nextRec.durable_snapshot = tw.core.record.durable_snapshot := by
      rw [hNextEq, hUpdSnap, hOldEq]
    have hPhRun : nextRec.phase = .Running := by rw [hNextEq, hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRun] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishPaused vm source dec nextRec nextHandoff watchesOk branchesOk hostOk ctxOk branchesStillOk
      leaseSc opId svcPlan facts ps pm psd acc nowMs redisBefore redisAfter nextVer writerId sqlAfter
      hNotCrash _hCurVm hCommitStart hDrain hPub hNextGet hNextCap hRow hLife
      hCap hSeal hCas hRedis hLease hSql =>
    have hCapPos : source.snapshot.val > 0 :=
      Sc1FreezeCaptureContract.single_quiesced_cut vm.val source.snapshot.val tw.core.dataDigest hCap
    have hNextVer : nextVer = tw.core.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard redisBefore tw.core.centerVersion nextVer redisAfter hCas
    have hDurNext : redisDurable nextVer :=
      @RedisDurabilityContract.committed_survives_restart redisCommitted redisDurable _ nextVer hRedis
    have hWrEq : writerId = tw.authorizedWriter :=
      WriterLeaseFlockContract.single_writer writerId tw.authorizedWriter hLease hLeaseAuth
    have hSqlAfter : sqlitePersisted sqlAfter :=
      SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hVerEq : tw.core.centerVersion = tw.core.durableVersion :=
      (hCoreInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNotCrash).2
    have hPubEq := (handle_publication_contract_proof.2.1 tw.core.coreWorld tw.core.sandboxId source).symm.trans hPub
    rcases handle_publish_paused_contract_ok.1.2 tw.core.coreWorld tw.core.sandboxId source dec hPubEq with
      ⟨_, _, _, _, _, _, _, updated, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, hUpdSnap, _, _, _, _, _, hPut⟩
    have hNextEq := env_get_some_unique _ dec.next.sandboxes tw.core.sandboxId nextRec updated hNextGet
      (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut)
    have hNextSnap : nextRec.durable_snapshot = some source := by rw [hNextEq, hUpdSnap]
    have hCoreStep := ConcreteCoreStep.publishPaused tw.core source dec nextRec nextHandoff
      watchesOk branchesOk hostOk ctxOk branchesStillOk leaseSc opId svcPlan facts ps pm psd acc nowMs
      hNotCrash hCommitStart hDrain hPub hNextGet hNextCap hRow hLife
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.core with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.core.claim with activation := none, material_use := true }
          drainPending := false
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.core.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.core.dataDigest } =
        { tw.core with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { tw.core.claim with activation := none, material_use := true }
          drainPending := false
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := tw.core.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := tw.core.centerVersion + 1
          durableVersion := tw.core.durableVersion + 1
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some tw.core.dataDigest } := by
      simp [hWrEq, hNextVer, hVerEq]
    have hNextVerDur : tw.core.durableVersion + 1 = nextVer := by rw [hNextVer, hVerEq]
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, ?_, ?_, ?_, hLeaseAuth, hSqlAfter⟩, ?_⟩
    · intro rs hRs; rw [hNextSnap] at hRs; cases hRs; exact hCapPos
    · intro rs _ hRs _; rw [hNextSnap] at hRs; cases hRs; exact hSeal
    · intro _; dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | publishRunning dec nextRec hNotCrash hPub hNextGet =>
    have hCoreStep := ConcreteCoreStep.publishRunning tw.core dec nextRec hNotCrash hPub hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hPubEq := (handle_publication_contract_proof.1 tw.core.coreWorld tw.core.sandboxId).symm.trans hPub
    have hSnapEq := env_handle_publish_running_preserves_snap tw.core.coreWorld tw.core.sandboxId dec hPubEq
      tw.core.record nextRec hGetRec hNextGet
    have hPhRun : nextRec.phase = .Running := by
      rcases handle_publish_running_contract_ok.1.2 tw.core.coreWorld tw.core.sandboxId dec hPubEq with
        ⟨_, _, _, _, _, _, _, updated, _,
         _, _, _, _, _, _, _,
         _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
         hUpdPh, _, _, _, _, _, _, hPut, _⟩
      rw [env_get_some_unique _ dec.next.sandboxes tw.core.sandboxId nextRec updated hNextGet
        (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut), hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRun] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishDestroyed dec nextRec hNotCrash hPub hNextGet =>
    have hCoreStep := ConcreteCoreStep.publishDestroyed tw.core dec nextRec hNotCrash hPub hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hPubEq := (handle_publication_contract_proof.2.2.1 tw.core.coreWorld tw.core.sandboxId).symm.trans hPub
    have hSnapEq := env_handle_publish_destroyed_preserves_snap tw.core.coreWorld tw.core.sandboxId dec hPubEq
      tw.core.record nextRec hGetRec hNextGet
    have hPhDes : nextRec.phase = .Destroyed := by
      rcases handle_publish_destroyed_contract_ok.1.2 tw.core.coreWorld tw.core.sandboxId dec hPubEq with
        ⟨_, _, _, updated, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdPh, _, _, _, _, _, _, _, hPut⟩
      rw [env_get_some_unique _ dec.next.sandboxes tw.core.sandboxId nextRec updated hNextGet
        (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut), hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhDes] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishFailure fk dec nextRec hNotCrash hPub hNextGet =>
    have hCoreStep := ConcreteCoreStep.publishFailure tw.core fk dec nextRec hNotCrash hPub hNextGet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hPubEq := (handle_publication_contract_proof.2.2.2.1 tw.core.coreWorld tw.core.sandboxId fk).symm.trans hPub
    have hSnapEq := env_handle_publish_failure_preserves_snap tw.core.coreWorld tw.core.sandboxId fk dec hPubEq
      tw.core.record nextRec hGetRec hNextGet
    have hPhDes : nextRec.phase = .Destroyed := by
      rcases handle_publish_failure_contract_ok.1.2 tw.core.coreWorld tw.core.sandboxId fk dec hPubEq with
        ⟨_, _, _, _, updated, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdPh, _, _, _, _, _, _, _, hPut⟩
      rw [env_get_some_unique _ dec.next.sandboxes tw.core.sandboxId nextRec updated hNextGet
        (store_get_put_same _ sandboxId_lawful_eq _ _ _ _ hPut), hUpdPh]
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhDes] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | adoptSuccessor hNotCrash hPhase =>
    have hCoreStep := ConcreteCoreStep.adoptSuccessor tw.core hNotCrash hPhase
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | releasePin n hNotCrash hPins =>
    have hCoreStep := ConcreteCoreStep.releasePin tw.core n hNotCrash hPins
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | retireSettleMaterial facts restored writerAndCleanupClosed plan settlement cap pinsClosed
      hNotCrash hRet hDel =>
    have hPinsClosed : pinsClosed = true :=
      Sc5SafeDeletionContract.no_live_readers_on_delete cap pinsClosed hDel
    have hPinsZero : tw.core.openPins = 0 :=
      of_decide_eq_true
        ((permits_terminal_retirement_iff_ok
          facts restored (toSvcRecord tw.core.record) writerAndCleanupClosed
          (decide (tw.core.openPins = 0))).mp hRet).2.2.2.2.2
    have hCoreStep := ConcreteCoreStep.retireSettleMaterial tw.core facts restored
      writerAndCleanupClosed plan settlement hNotCrash hRet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.core with
          materialPhase := .Settled
          openPins := if pinsClosed then 0 else 1
          retirement := some (.Settled plan settlement)
          materialRelease := facts } =
        { tw.core with
          materialPhase := .Settled
          retirement := some (.Settled plan settlement)
          materialRelease := facts } := by
      simp [hPinsClosed, hPinsZero]
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | crash dec hNotCrash hRt =>
    have hCoreStep := ConcreteCoreStep.crash tw.core dec hNotCrash hRt
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | recover reloadedCore dec restoredVer reconnected readOk reaffirmed recAction
      hCrash hSqlReload hRt hRec hPromRec hDurRestore hZero =>
    have hCoreWorldEq : reloadedCore = tw.core.coreWorld := hSqlReload hSqlPers
    rw [hCoreWorldEq] at hRt
    have hVerRestore : restoredVer = tw.core.durableVersion := by
      by_cases hPos : tw.core.durableVersion > 0
      · exact hDurRestore (hRedDur hPos)
      · have hZ : tw.core.durableVersion = 0 := Nat.eq_zero_of_not_pos hPos
        rw [hZero hZ, hZ]
    have hCoreStep := ConcreteCoreStep.recover tw.core dec reconnected readOk reaffirmed recAction
      hCrash hRt hRec hPromRec
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.core with
          coreWorld := dec.next
          crashed := false
          centerFenced := !reaffirmed
          centerVersion := restoredVer
          drainPending := false
          routesDropped := match tw.core.record.phase with | .Paused => true | _ => false } =
        { tw.core with
          coreWorld := dec.next
          crashed := false
          centerFenced := !reaffirmed
          centerVersion := tw.core.durableVersion
          drainPending := false
          routesDropped := match tw.core.record.phase with | .Paused => true | _ => false } := by
      simp [hVerRestore]
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | promotePinWinner branchId snapId nextProm hNotCrash hNoRev hNoDes hIdle hPin =>
    have hCoreStep := ConcreteCoreStep.promotePinWinner tw.core branchId snapId nextProm
      hNotCrash hNoRev hNoDes hIdle hPin
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | promoteApplyMode1 nextProm hNotCrash hNoRev hNoDes hWp hApp =>
    have hCoreStep := ConcreteCoreStep.promoteApplyMode1 tw.core nextProm
      hNotCrash hNoRev hNoDes hWp hApp
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | promoteCommitMode1 mode1Ver nextProm redisBefore redisAfter nextVer writerId sqlAfter
      hNotCrash hNoRev hNoDes hApplying hCommitStart hCom hCas hRedis hLease hSql =>
    have hNextVer : nextVer = tw.core.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard redisBefore tw.core.centerVersion nextVer redisAfter hCas
    have hDurNext : redisDurable nextVer :=
      @RedisDurabilityContract.committed_survives_restart redisCommitted redisDurable _ nextVer hRedis
    have hWrEq : writerId = tw.authorizedWriter :=
      WriterLeaseFlockContract.single_writer writerId tw.authorizedWriter hLease hLeaseAuth
    have hSqlAfter : sqlitePersisted sqlAfter :=
      SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hVerEq : tw.core.centerVersion = tw.core.durableVersion :=
      (hCoreInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNotCrash).2
    have hCoreStep := ConcreteCoreStep.promoteCommitMode1 tw.core mode1Ver nextProm
      hNotCrash hNoRev hNoDes hApplying hCommitStart hCom
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hCoreEq :
        { tw.core with
          promote := nextProm
          centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
          durableVersion := if writerId = tw.authorizedWriter then nextVer else 0 } =
        { tw.core with
          promote := nextProm
          centerVersion := tw.core.centerVersion + 1
          durableVersion := tw.core.durableVersion + 1 } := by
      simp [hWrEq, hNextVer, hVerEq]
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, hSc1, hSc2, ?_, hLeaseAuth, hSqlAfter⟩, ?_⟩
    · intro _; dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | promoteSettle nextProm hNotCrash hDec hSet =>
    have hCoreStep := ConcreteCoreStep.promoteSettle tw.core nextProm hNotCrash hDec hSet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | promoteAbortUncommitted nextProm hNotCrash hDes hUncom hDurF hIdle =>
    have hCoreStep := ConcreteCoreStep.promoteAbortUncommitted tw.core nextProm
      hNotCrash hDes hUncom hDurF hIdle
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedDur, hLeaseAuth, hSqlPers⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

/-! ## Operational Mode 2 Multi-Step Isolation Transition System -/

/-- Operational state for Mode 2 multi-branch isolation (`sandproof-branchd` + Linux namespaces
+ Btrfs COW subvolumes). -/
structure Mode2State (B : Type) where
  activeBranches : Nat → Bool
  fsState : B
  unauthorizedAccessLog : List (Nat × Nat)
  symlinkEscapeLog : List Nat

/-- Isolation invariant over `Mode2State`: zero unauthorized cross-branch accesses, zero symlink
escapes, and preserved filesystem contents for victim branch `victim`. -/
def Mode2IsolationInv {B : Type} (readBranch : B → Nat → Nat) (victim baseline : Nat)
    (s : Mode2State B) : Prop :=
  s.unauthorizedAccessLog = [] ∧
  s.symlinkEscapeLog = [] ∧
  readBranch s.fsState victim = baseline

/-- Operational Mode 2 transition relation calling the real extracted `sandproof-branchd` HTTP
401, PID-signal, path root-escape, and symlink-loop guards together with
`Mode2NamespaceIsolationContract` and `Mode2BtrfsSubvolumeIsolationContract`. -/
inductive Mode2Step
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch] :
    Mode2State B → Mode2State B → Prop where
  | registerBranch (s : Mode2State B) (b : Nat) :
      Mode2Step s { s with activeBranches := fun x => if x = b then true else s.activeBranches x }

  | revokeBranch (s : Mode2State B) (b : Nat) :
      Mode2Step s { s with activeBranches := fun x => if x = b then false else s.activeBranches x }

  | httpAuthAndWrite (s : Mode2State B) (b data : Nat)
      (route : Extracted.SandproofGuestService.branchd.http_plane.RouteKind)
      (hdrOk initOk : Bool)
      (decision : Extracted.SandproofGuestService.branchd.http_plane.AuthDecision) :
      Extracted.SandproofGuestService.branchd.http_plane.decide_http_auth
        (s.activeBranches b) route hdrOk initOk = ok decision →
      Mode2Step s
        (match decision with
         | .Allow => { s with fsState := writeBranch s.fsState b data }
         | .AllowHealth => s
         | .RejectUnauthorized _ => s)

  | crossBranchFsAttempt (s : Mode2State B) (src dst : Nat) :
      src ≠ dst →
      Mode2Step s
        (if canAccessFs src dst then
          { s with unauthorizedAccessLog := (src, dst) :: s.unauthorizedAccessLog }
         else s)

  | crossBranchSignalAttempt (s : Mode2State B) (src dst : Nat)
      (branchActive allowed : Bool) :
      src ≠ dst →
      Extracted.SandproofGuestService.branchd.http_plane.permits_branch_signal
        branchActive false = ok allowed →
      Mode2Step s
        (if allowed || canSignalPid src dst then
          { s with unauthorizedAccessLog := (src, dst) :: s.unauthorizedAccessLog }
         else s)

  | pathTraversalAttempt (s : Mode2State B) (b : Nat)
      (depth symlinks : Std.Usize) (badTarget absTarget : Bool)
      (dOut sOut : Extracted.SandproofGuestRuntime.branch_ns.PathStepOutcome) :
      40 ≤ symlinks.val →
      Extracted.SandproofGuestRuntime.branch_ns.step_containment_depth
        0#usize Extracted.SandproofGuestRuntime.branch_ns.SegmentKind.ParentDotDot = ok dOut →
      Extracted.SandproofGuestRuntime.branch_ns.step_symlink_redirect
        depth symlinks badTarget absTarget = ok sOut →
      Mode2Step s
        (match dOut, sOut with
         | .RejectTraversal, .RejectSymlinkLoop => s
         | _, _ => { s with symlinkEscapeLog := b :: s.symlinkEscapeLog })

/-- Reflexive-transitive multi-step execution closure of `Mode2Step`. -/
inductive Mode2Star
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch] :
    Mode2State B → Mode2State B → Prop where
  | refl (s : Mode2State B) : Mode2Star s s
  | step {s s₁ s₂ : Mode2State B} :
      Mode2Step
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s s₁ →
      Mode2Star
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s₁ s₂ →
      Mode2Star s s₂

/-- Predicate ruling out authorized writes targeting `victim` while `victim` is active. -/
def NoActiveVictimWrite {B : Type} (writeBranch : B → Nat → Nat → B) (victim : Nat)
    (s s' : Mode2State B) : Prop :=
  ∀ data route hdrOk initOk,
    s.activeBranches victim = true →
    Extracted.SandproofGuestService.branchd.http_plane.decide_http_auth true route hdrOk initOk =
      ok .Allow →
    s' = { s with fsState := writeBranch s.fsState victim data } →
    False

/-- Reflexive-transitive closure of `Mode2Step` restricted to traces that never issue an
authorized write directly to `victim` while `victim` is active. -/
inductive Mode2StarPreserving
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    (victim : Nat) :
    Mode2State B → Mode2State B → Prop where
  | refl (s : Mode2State B) : Mode2StarPreserving victim s s
  | step {s s₁ s₂ : Mode2State B} :
      Mode2Step
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s s₁ →
      NoActiveVictimWrite writeBranch victim s s₁ →
      Mode2StarPreserving victim
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s₁ s₂ →
      Mode2StarPreserving victim s s₂

theorem mode2StarPreserving_to_star
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {victim : Nat} {s s' : Mode2State B}
    (h : Mode2StarPreserving victim
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    Mode2Star
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s' := by
  induction h with
  | refl s0 => exact Mode2Star.refl s0
  | step hStep _ _ ih => exact Mode2Star.step hStep ih

/-- Every single `Mode2Step` keeps both unauthorized-access and symlink-escape logs empty. -/
theorem mode2Step_preserves_logs
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {s s' : Mode2State B}
    (hLogs : s.unauthorizedAccessLog = [] ∧ s.symlinkEscapeLog = [])
    (hStep : Mode2Step
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    s'.unauthorizedAccessLog = [] ∧ s'.symlinkEscapeLog = [] := by
  cases hStep with
  | registerBranch _ => exact hLogs
  | revokeBranch _ => exact hLogs
  | httpAuthAndWrite _ _ _ _ _ decision _ =>
    cases decision <;> exact hLogs
  | crossBranchFsAttempt src dst hNe =>
    rw [Mode2NamespaceIsolationContract.fs_namespace_disjoint
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hLogs
  | crossBranchSignalAttempt src dst branchActive allowed hNe hSig =>
    have hAllowFalse : allowed = false := by
      cases allowed with
      | false => rfl
      | true =>
        exact False.elim (Bool.noConfusion ((permits_branch_signal_iff_ok branchActive false).1 hSig).2)
    rw [hAllowFalse,
      Mode2NamespaceIsolationContract.pid_namespace_disjoint
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hLogs
  | pathTraversalAttempt _ depth symlinks badTarget absTarget dOut sOut hLoop hD hS =>
    rw [step_containment_depth_rejects_root_escape_ok] at hD
    have hDEq : dOut = .RejectTraversal := (Result.ok_injective hD).symm
    rw [(step_symlink_redirect_guards_ok depth symlinks badTarget absTarget).1 hLoop] at hS
    have hSEq : sOut = .RejectSymlinkLoop := (Result.ok_injective hS).symm
    subst hDEq; subst hSEq
    exact hLogs

/-- Single-step preservation of `Mode2IsolationInv` for any victim branch not receiving an
authorized active write. -/
theorem mode2IsolationInv_preserved
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {victim baseline : Nat} {s s' : Mode2State B}
    (hInv : Mode2IsolationInv readBranch victim baseline s)
    (hStep : Mode2Step
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s')
    (hNoWrite : NoActiveVictimWrite writeBranch victim s s') :
    Mode2IsolationInv readBranch victim baseline s' := by
  have hLogs' := mode2Step_preserves_logs ⟨hInv.1, hInv.2.1⟩ hStep
  refine ⟨hLogs'.1, hLogs'.2, ?_⟩
  cases hStep with
  | registerBranch _ => exact hInv.2.2
  | revokeBranch _ => exact hInv.2.2
  | httpAuthAndWrite b data route hdrOk initOk decision hDec =>
    cases decision with
    | AllowHealth => exact hInv.2.2
    | RejectUnauthorized _ => exact hInv.2.2
    | Allow =>
      by_cases hEq : b = victim
      · subst hEq
        cases hAct : s.activeBranches b with
        | false =>
          rw [hAct] at hDec
          rw [decide_http_auth_inactive_always_401_ok route hdrOk initOk] at hDec
          cases Result.ok_injective hDec
        | true =>
          rw [hAct] at hDec
          exact False.elim (hNoWrite data route hdrOk initOk hAct hDec rfl)
      · dsimp only
        rw [Mode2BtrfsSubvolumeIsolationContract.cow_write_isolation
          (writeBranch := writeBranch) (readBranch := readBranch) s.fsState b victim data hEq]
        exact hInv.2.2
  | crossBranchFsAttempt src dst hNe =>
    rw [Mode2NamespaceIsolationContract.fs_namespace_disjoint
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hInv.2.2
  | crossBranchSignalAttempt src dst branchActive allowed hNe hSig =>
    have hAllowFalse : allowed = false := by
      cases allowed with
      | false => rfl
      | true =>
        exact False.elim (Bool.noConfusion ((permits_branch_signal_iff_ok branchActive false).1 hSig).2)
    rw [hAllowFalse,
      Mode2NamespaceIsolationContract.pid_namespace_disjoint
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hInv.2.2
  | pathTraversalAttempt _ depth symlinks badTarget absTarget dOut sOut hLoop hD hS =>
    rw [step_containment_depth_rejects_root_escape_ok] at hD
    have hDEq : dOut = .RejectTraversal := (Result.ok_injective hD).symm
    rw [(step_symlink_redirect_guards_ok depth symlinks badTarget absTarget).1 hLoop] at hS
    have hSEq : sOut = .RejectSymlinkLoop := (Result.ok_injective hS).symm
    subst hDEq; subst hSEq
    exact hInv.2.2

/-- Multi-step preservation of empty Mode 2 unauthorized-access and symlink-escape logs over any
`Mode2Star` execution. -/
theorem mode2Star_preserves_logs
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {s s' : Mode2State B}
    (hLogs : s.unauthorizedAccessLog = [] ∧ s.symlinkEscapeLog = [])
    (hStar : Mode2Star
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    s'.unauthorizedAccessLog = [] ∧ s'.symlinkEscapeLog = [] := by
  induction hStar with
  | refl _ => exact hLogs
  | step hStep _ ih => exact ih (mode2Step_preserves_logs hLogs hStep)

/-- Multi-step preservation of `Mode2IsolationInv` across any `Mode2StarPreserving` trace. -/
theorem mode2Star_preserves_isolation
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {victim : Nat} {s s' : Mode2State B}
    (hLogs : s.unauthorizedAccessLog = [] ∧ s.symlinkEscapeLog = [])
    (hStar : Mode2StarPreserving victim
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    s'.unauthorizedAccessLog = [] ∧
    s'.symlinkEscapeLog = [] ∧
    readBranch s'.fsState victim = readBranch s.fsState victim := by
  suffices ∀ {t1 t2 : Mode2State B} (baseline : Nat),
      Mode2IsolationInv readBranch victim baseline t1 →
      Mode2StarPreserving victim
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) t1 t2 →
      Mode2IsolationInv readBranch victim baseline t2 by
    exact this (readBranch s.fsState victim) ⟨hLogs.1, hLogs.2, rfl⟩ hStar
  intro t1 t2 baseline hInv hTr
  induction hTr with
  | refl _ => exact hInv
  | step hStep hNoWrite _ ih =>
    exact ih (mode2IsolationInv_preserved hInv hStep hNoWrite)

/-! ## End-to-End Theorem Parameterized Over All 12 Load-Bearing TCB Boundaries -/

/-- End-to-end Mode 1 + Mode 2 TCB refinement theorem parameterized explicitly over ONLY the 12
pure external OS/VMM/DB/crypto primitive contracts (10 Mode 1 + 2 Mode 2, 0 Rust placeholders,
zero ghost fields):
1. Full `V9SystemCompositionMaster` + `CrossServiceLivenessMaster`;
2. Single-step & arbitrary multi-step trace safety (`ConcreteTcbStep` & `ConcreteTcbStar`)
   preserving ghost-free `ConcreteTcbInv` and refining `tcbAbstractState` to `LifecycleKernel`
   (`KernelSafe`) across all 35 zero-teleport transitions;
3. Operational Mode 2 multi-step isolation (`Mode2Step`, `Mode2Star`, `Mode2StarPreserving`)
   preserving empty cross-branch/symlink-escape logs and victim subvolume contents. -/
@[qedup.property id := "v9_end_to_end_with_tcb_boundaries",
  uses := [
    "prop:system_composition_v9#v9_system_composition_master",
    "prop:cross_service_liveness::cross_service_liveness#cross_service_liveness_master",
    "prop:system_refinement#v9_refinement_abstraction_sound",
    "prop:system_refinement#v9_refinement_core_step_simulates_kernel",
    "unit:controller_core::state_machine#handle_publish_paused_contract",
    "unit:guest_service::branchd_auth#decide_http_auth_inactive_always_401",
    "unit:guest_service::branchd_auth#permits_branch_signal_iff",
    "unit:guest_runtime::branch_path#step_containment_depth_rejects_root_escape",
    "unit:guest_runtime::branch_path#step_symlink_redirect_guards"
  ],
  stack := "pure_lean"]
def V9EndToEndWithTcbBoundaries : Prop :=
  ∀ {S W B : Type}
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
    (∀ (tw tw' : ConcreteTcbWorld W),
      ConcreteTcbInv sealedDigestRel redisDurable holdsLease sqlitePersisted tw →
      ConcreteTcbStep
        (S := S) (W := W)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw tw' →
      ConcreteTcbInv sealedDigestRel redisDurable holdsLease sqlitePersisted tw' ∧
      (KernelStep (tcbAbstractState loadedExecuting tw) (tcbAbstractState loadedExecuting tw') ∨
        tcbAbstractState loadedExecuting tw' = tcbAbstractState loadedExecuting tw)) ∧
    (∀ (tw₀ tw : ConcreteTcbWorld W),
      ConcreteTcbInv sealedDigestRel redisDurable holdsLease sqlitePersisted tw₀ →
      ConcreteTcbStar
        (S := S) (W := W)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw₀ tw →
      ConcreteTcbInv sealedDigestRel redisDurable holdsLease sqlitePersisted tw ∧
      KernelSafe (tcbAbstractState loadedExecuting tw)) ∧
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
      readBranch s'.fsState victim = readBranch s.fsState victim)

@[qedup.proof of := V9EndToEndWithTcbBoundaries]
theorem v9_end_to_end_with_tcb_boundaries_ok : V9EndToEndWithTcbBoundaries := by
  intro S W B captureSnapshot _ sealedDigestRel _ loadedExecuting _ stopReceipt _
    deleteMaterial _ activated _ cas _ redisCommitted redisDurable _
    holdsLease _ sqliteCommit sqlitePersisted _ canAccessFs canSignalPid _
    writeBranch readBranch _
  refine ⟨⟨v9_system_composition_master_ok, cross_service_liveness_master_ok⟩, ?_, ?_, ?_, ?_⟩
  · intro tw tw' hInv hStep
    exact concreteTcbStep_preserves_and_simulates hInv hStep
  · intro tw₀ tw hInv₀ hStar
    induction hStar with
    | refl tw0 =>
      refine ⟨hInv₀, ?_⟩
      rw [tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) tw0 hInv₀.2.1]
      exact v9_refinement_abstraction_sound_ok tw0.core hInv₀.1
    | step hStep _ ih =>
      exact ih (concreteTcbStep_preserves_and_simulates hInv₀ hStep).1
  · intro s s' hU hE hStar
    exact mode2Star_preserves_logs ⟨hU, hE⟩ hStar
  · intro victim s s' hU hE hStar
    exact mode2Star_preserves_isolation ⟨hU, hE⟩ hStar

/-! ## Closed, Non-Vacuous, Zero-Teleport Full-Lifecycle & Mode 2 Reachability Witness

Provides a **closed, zero-hypothesis, machine-checked** witness proving that the combined
refinement model and all 12 external TCB boundary contracts are jointly consistent, non-vacuous,
and full-lifecycle reachable (for bounded transition-state convergence out of `Pausing` and
`Frozen`, see `LC_BoundedConvergence` in `LifecycleKernel`):
- Mode 1: walks from an explicit initial world `wInit` with live VM `1`, network slot `1`,
  resource index `[1]`, applied file policy, worker fence `(1, false)`, and `dataDigest = 10`
  through real extracted Rust dispatchers (`writeData`, `request::handle`,
  `scheduler::handle_scheduler`, `effect::handle_effect`, `worker::handle_worker`,
  `publication::handle_publication`, `recovery_monitor::handle_runtime`, and `promote::*`).
- Mode 2: walks a non-trivial `Mode2Star` & `Mode2StarPreserving` trace covering branch
  registration, revocation, authorized write on branch `1`, HTTP `401` rejection on revoked
  branch `2`, cross-branch FS/signal attempts, and path-traversal/symlink-loop attempts. -/

section ReachabilityWitness

private abbrev witnessCaptureSnapshot : Nat → Nat → Nat → Prop := fun _ cap _ => cap > 0
private abbrev witnessSealedDigest : Nat → Nat → Prop := fun cap d => cap = 101 ∧ d = 42
private abbrev witnessLoadedExec : Nat → Bool := fun _ => false
private abbrev witnessStopReceipt : Nat → Bool → Prop := fun _ exited => exited = true
private abbrev witnessDeleteMaterial : Nat → Bool → Prop := fun _ pinsClosed => pinsClosed = true
private abbrev witnessActivated : Nat → Nat → Prop := fun cap vm => cap = 101 ∧ vm = 2
private abbrev witnessCas : Nat → Nat → Nat → Nat → Bool :=
  fun _ expected next _ => decide (next = expected + 1)
private abbrev witnessRedisCommitted : Nat → Prop := fun ver => ver > 0
private abbrev witnessRedisDurable : Nat → Prop := fun ver => ver > 0
private abbrev witnessHoldsLease : Nat → Prop := fun w => w = 7
private abbrev witnessSqliteCommit : Nat → Nat → Bool := fun _ after => decide (after > 0)
private abbrev witnessSqlitePersisted : Nat → Prop := fun st => st > 0
private abbrev witnessCanAccessFs : Nat → Nat → Bool := fun b1 b2 => decide (b1 = b2)
private abbrev witnessCanSignalPid : Nat → Nat → Bool := fun b1 b2 => decide (b1 = b2)
private abbrev witnessWriteBranch : (Nat → Nat) → Nat → Nat → (Nat → Nat) :=
  fun st b d b' => if b' = b then d else st b'
private abbrev witnessReadBranch : (Nat → Nat) → Nat → Nat := fun st b => st b

private instance instWitnessSc1 : Sc1FreezeCaptureContract witnessCaptureSnapshot where
  single_quiesced_cut := fun _ _ _ h => h

private instance instWitnessSc2 : Sc2ImmutableBundleContract witnessSealedDigest where
  digest_deterministic := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

private instance instWitnessSc3 : Sc3LoadPausedInactiveContract witnessLoadedExec where
  not_executing_before_activate := fun _ => rfl

private instance instWitnessSc4 : Sc4ExactStopContract witnessStopReceipt where
  stopped_implies_exited := fun _ _ h => h

private instance instWitnessSc5 : Sc5SafeDeletionContract witnessDeleteMaterial where
  no_live_readers_on_delete := fun _ _ h => h

private instance instWitnessSc6 : Sc6SingleActivationContract witnessActivated where
  unique_vm_per_activation := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm

private instance instWitnessRedisCas : RedisCasAtomicContract Nat witnessCas where
  version_guard := fun _ _ _ _ h => of_decide_eq_true h

private instance instWitnessRedisDur :
    RedisDurabilityContract witnessRedisCommitted witnessRedisDurable where
  committed_survives_restart := fun _ h => h

private instance instWitnessLease : WriterLeaseFlockContract witnessHoldsLease where
  single_writer := fun _ _ h1 h2 => h1.trans h2.symm

private instance instWitnessSqlite :
    SqliteWorldTransactionContract Nat witnessSqliteCommit witnessSqlitePersisted where
  atomic_commit := fun _ _ h => of_decide_eq_true h

private instance instWitnessMode2Ns :
    Mode2NamespaceIsolationContract witnessCanAccessFs witnessCanSignalPid where
  fs_namespace_disjoint := fun _ _ hNe => decide_eq_false hNe
  pid_namespace_disjoint := fun _ _ hNe => decide_eq_false hNe

private instance instWitnessMode2Btrfs :
    Mode2BtrfsSubvolumeIsolationContract (Nat → Nat) witnessWriteBranch witnessReadBranch where
  cow_write_isolation := fun _ _ _ _ hNe => by
    simp [witnessWriteBranch, witnessReadBranch, Ne.symm hNe]

private abbrev WStep :=
  ConcreteTcbStep
    (S := Nat) (W := Nat)
    (captureSnapshot := witnessCaptureSnapshot) (sealedDigestRel := witnessSealedDigest)
    (loadedExecuting := witnessLoadedExec) (stopReceipt := witnessStopReceipt)
    (deleteMaterial := witnessDeleteMaterial) (activated := witnessActivated)
    (cas := witnessCas) (redisCommitted := witnessRedisCommitted) (redisDurable := witnessRedisDurable)
    (holdsLease := witnessHoldsLease) (sqliteCommit := witnessSqliteCommit)
    (sqlitePersisted := witnessSqlitePersisted)

private abbrev WStar :=
  ConcreteTcbStar
    (S := Nat) (W := Nat)
    (captureSnapshot := witnessCaptureSnapshot) (sealedDigestRel := witnessSealedDigest)
    (loadedExecuting := witnessLoadedExec) (stopReceipt := witnessStopReceipt)
    (deleteMaterial := witnessDeleteMaterial) (activated := witnessActivated)
    (cas := witnessCas) (redisCommitted := witnessRedisCommitted) (redisDurable := witnessRedisDurable)
    (holdsLease := witnessHoldsLease) (sqliteCommit := witnessSqliteCommit)
    (sqlitePersisted := witnessSqlitePersisted)

private abbrev WInv :=
  ConcreteTcbInv witnessSealedDigest witnessRedisDurable witnessHoldsLease witnessSqlitePersisted

/-! ### Non-Trivial Mode 2 Operational Witness Trace -/

private theorem mode2_witness_trace :
    ∃ (s₀ sEnd : Mode2State (Nat → Nat)),
      s₀.unauthorizedAccessLog = [] ∧
      s₀.symlinkEscapeLog = [] ∧
      Mode2Star
        (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
        (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s₀ sEnd ∧
      Mode2StarPreserving 2
        (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
        (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s₀ sEnd ∧
      sEnd.activeBranches 1 = true ∧
      sEnd.activeBranches 2 = false ∧
      witnessReadBranch sEnd.fsState 1 = 99 ∧
      witnessReadBranch sEnd.fsState 2 = 0 ∧
      sEnd.unauthorizedAccessLog = [] ∧
      sEnd.symlinkEscapeLog = [] := by
  let s0 : Mode2State (Nat → Nat) :=
    { activeBranches := fun _ => false
      fsState := fun _ => 0
      unauthorizedAccessLog := []
      symlinkEscapeLog := [] }
  let s1 := { s0 with activeBranches := fun x => if x = 1 then true else s0.activeBranches x }
  let s2 := { s1 with activeBranches := fun x => if x = 2 then true else s1.activeBranches x }
  let s3 := { s2 with activeBranches := fun x => if x = 2 then false else s2.activeBranches x }
  let s4 := { s3 with fsState := witnessWriteBranch s3.fsState 1 99 }
  have hNoW : ∀ (s s' : Mode2State (Nat → Nat)),
      s.activeBranches 2 = false ∨ s'.activeBranches 2 = false →
      NoActiveVictimWrite witnessWriteBranch 2 s s' := by
    intro s s' hOff data route hdrOk initOk hAct _ hEq
    rcases hOff with hF | hF
    · rw [hAct] at hF; cases hF
    · have hA := congrArg (fun st => st.activeBranches 2) hEq
      rw [hF] at hA; dsimp only at hA; rw [hAct] at hA; cases hA
  have hStep1 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s0 s1 :=
    Mode2Step.registerBranch s0 1
  have hStep2 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s1 s2 :=
    Mode2Step.registerBranch s1 2
  have hStep3 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s2 s3 :=
    Mode2Step.revokeBranch s2 2
  have hAuth1 : Extracted.SandproofGuestService.branchd.http_plane.decide_http_auth
      (s3.activeBranches 1) .Protected true true = ok .Allow :=
    (decide_http_auth_protected_iff_ok true true true).mpr ⟨rfl, rfl⟩
  have hStep4 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s3 s4 :=
    Mode2Step.httpAuthAndWrite s3 1 99 .Protected true true .Allow hAuth1
  have hNoW4 : NoActiveVictimWrite witnessWriteBranch 2 s3 s4 := by
    intro data route hdrOk initOk hAct _ _
    simp [s3] at hAct
  have hAuth2 : Extracted.SandproofGuestService.branchd.http_plane.decide_http_auth
      (s4.activeBranches 2) .Protected true true = ok (.RejectUnauthorized true) :=
    decide_http_auth_inactive_always_401_ok .Protected true true
  have hStep5 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s4 s4 :=
    Mode2Step.httpAuthAndWrite s4 2 77 .Protected true true (.RejectUnauthorized true) hAuth2
  have hStep6 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s4 s4 :=
    Mode2Step.crossBranchFsAttempt s4 1 2 (by decide)
  have hSig : Extracted.SandproofGuestService.branchd.http_plane.permits_branch_signal
      true false = ok false := by
    unfold Extracted.SandproofGuestService.branchd.http_plane.permits_branch_signal; simp
  have hStep7 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s4 s4 :=
    Mode2Step.crossBranchSignalAttempt s4 1 2 true false (by decide) hSig
  have hD : Extracted.SandproofGuestRuntime.branch_ns.step_containment_depth
      0#usize Extracted.SandproofGuestRuntime.branch_ns.SegmentKind.ParentDotDot =
      ok .RejectTraversal :=
    step_containment_depth_rejects_root_escape_ok
  have hS : Extracted.SandproofGuestRuntime.branch_ns.step_symlink_redirect
      0#usize 40#usize false true = ok .RejectSymlinkLoop :=
    (step_symlink_redirect_guards_ok 0#usize 40#usize false true).1 (by decide)
  have hStep8 : Mode2Step
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s4 s4 :=
    Mode2Step.pathTraversalAttempt s4 1 0#usize 40#usize false true .RejectTraversal
      .RejectSymlinkLoop (by decide) hD hS
  have hPres : Mode2StarPreserving 2
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s0 s4 :=
    Mode2StarPreserving.step hStep1 (hNoW s0 s1 (Or.inl rfl))
      (Mode2StarPreserving.step hStep2 (hNoW s1 s2 (Or.inl rfl))
        (Mode2StarPreserving.step hStep3 (hNoW s2 s3 (Or.inr rfl))
          (Mode2StarPreserving.step hStep4 hNoW4
            (Mode2StarPreserving.step hStep5 (hNoW s4 s4 (Or.inl rfl))
              (Mode2StarPreserving.step hStep6 (hNoW s4 s4 (Or.inl rfl))
                (Mode2StarPreserving.step hStep7 (hNoW s4 s4 (Or.inl rfl))
                  (Mode2StarPreserving.step hStep8 (hNoW s4 s4 (Or.inl rfl))
                    (Mode2StarPreserving.refl s4))))))))
  refine ⟨s0, s4, rfl, rfl, mode2StarPreserving_to_star hPres, hPres,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Generic List-Backed `Store` & `Vec` Computational Evaluators -/

private def emptyVec {α : Type} : alloc.vec.Vec α :=
  alloc.vec.Vec.from [] (by simp)

private def singleVec {α : Type} (x : α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from [x] (by simp; scalar_tac)

private def emptyStore {K V : Type} : Extracted.SandboxControllerCore.store.Store K V :=
  { entries := emptyVec }

private def singleStore {K V : Type} (k : K) (v : V) :
    Extracted.SandboxControllerCore.store.Store K V :=
  { entries := singleVec (k, v) }

private def listLookup {K V : Type} (eqb : K → K → Bool) : List (K × V) → K → Option V
  | [], _ => none
  | (k0, v0) :: rest, k => if eqb k0 k then some v0 else listLookup eqb rest k

private def listPut {K V : Type} (eqb : K → K → Bool) :
    List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k0, v0) :: rest, k, v =>
    if eqb k0 k then (k0, v) :: rest
    else (k0, v0) :: listPut eqb rest k v

private def listContains {K : Type} (eqb : K → K → Bool) : List K → K → Bool
  | [], _ => false
  | x :: rest, k => if eqb x k then true else listContains eqb rest k

private def listInsertUnique {K : Type} (eqb : K → K → Bool) (l : List K) (x : K) : List K :=
  if listContains eqb l x then l else x :: l

private theorem listLookup_drop_eq {K V : Type} (eqb : K → K → Bool) (l : List (K × V))
    (k : K) (i : Nat) (hLt : i < l.length) :
    listLookup eqb (l.drop i) k =
      if eqb l[i].1 k then some l[i].2 else listLookup eqb (l.drop (i + 1)) k := by
  rw [List.drop_eq_getElem_cons hLt]
  rcases hP : l[i] with ⟨k0, v0⟩
  simp [listLookup]

private theorem listPut_drop_eq {K V : Type} (eqb : K → K → Bool) (l : List (K × V))
    (k : K) (v : V) (i : Nat) (hLt : i < l.length) :
    l.take i ++ listPut eqb (l.drop i) k v =
      if eqb l[i].1 k then l.set i (l[i].1, v)
      else l.take (i + 1) ++ listPut eqb (l.drop (i + 1)) k v := by
  rw [List.drop_eq_getElem_cons hLt]
  rcases hP : l[i] with ⟨k0, v0⟩
  dsimp only [listPut]
  by_cases hb : eqb k0 k = true
  · simp only [hb, ↓reduceIte]
    rw [List.set_eq_take_append_cons_drop, if_pos hLt]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hTake : l.take (i + 1) = l.take i ++ [l[i]] := List.take_succ_eq_append_getElem hLt
    rw [hTake, hP, List.append_assoc, List.singleton_append]

private theorem listContains_drop_eq {K : Type} (eqb : K → K → Bool) (l : List K)
    (k : K) (i : Nat) (hLt : i < l.length) :
    listContains eqb (l.drop i) k =
      if eqb l[i] k then true else listContains eqb (l.drop (i + 1)) k := by
  rw [List.drop_eq_getElem_cons hLt]
  simp [listContains]

private theorem vec_index_val {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  rcases wp_spec_exists (alloc.vec.Vec.index_usize_spec v i hi) with ⟨x, hx, hVal⟩
  rw [hx, hVal]

private theorem vec_index_mut_val {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    ∃ back,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
        ok (v.val[i.val], back) ∧
      ∀ y, back y = alloc.vec.Vec.set v i y := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  rcases wp_spec_exists (alloc.vec.Vec.index_mut_usize_spec v i hi) with
    ⟨⟨x, back⟩, hEq, hxVal, hBack⟩
  refine ⟨back, ?_, fun y => congrFun hBack y⟩
  rw [hxVal] at hEq; exact hEq

private theorem slice_index_val {α : Type} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  rcases wp_spec_exists (Slice.index_usize_spec s i hi) with ⟨x, hx, hVal⟩
  rw [hx, hVal]

private theorem usize_succ_eq (i : Std.Usize) (len : Nat) (hi : i.val < len)
    (hLen : len ≤ Usize.max) :
    ∃ i1 : Std.Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  have hBound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
    have hOne : (1#usize).val = 1 := by simp
    simp only [Usize.max, UScalar.max, Usize.numBits] at hLen ⊢
    omega
  rcases wp_spec_exists (UScalar.add_spec (x := i) (y := 1#usize) hBound) with ⟨i1, hEq, hVal⟩
  exact ⟨i1, hEq, by simpa using hVal⟩

private theorem loop_unfold {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a = (Aeneas.Std.bind (f a) fun r =>
      match r with | .cont x => loop f x | .done x => ok x) := by
  conv_lhs => unfold loop
  rfl

private theorem std_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    Aeneas.Std.bind (ok a) f = f a :=
  Aeneas.Std.bind_ok a f

private theorem store_get_eq_lookup {K V : Type}
    (inst : core.cmp.PartialEq K K) (eqb : K → K → Bool)
    (hEq : ∀ a b, inst.eq a b = ok (eqb a b))
    (s : Extracted.SandboxControllerCore.store.Store K V) (k : K) :
    Extracted.SandboxControllerCore.store.Store.get inst s k =
      ok (listLookup eqb s.entries.val k) := by
  unfold Extracted.SandboxControllerCore.store.Store.get
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.entries.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.store.Store.get_loop inst s k i =
        ok (listLookup eqb (s.entries.val.drop i.val) k) by
    simpa using this s.entries.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.entries.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.get_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.get_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.store.Store.get_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listLookup_drop_eq eqb s.entries.val k i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      cases hb : eqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.get_loop.body inst s k i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq inst k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq k0 k, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1, Extracted.SandboxControllerCore.store.Store.get_loop] at hRec
        simpa only [Bool.false_eq_true, ↓reduceIte] using hRec
      · have hBody : Extracted.SandboxControllerCore.store.Store.get_loop.body inst s k i =
            ok (ControlFlow.done (some v0)) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq inst k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq k0 k, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
        simp only [↓reduceIte]
    · have hGe : s.entries.val.length ≤ i.val := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.get_loop.body, if_neg hLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem store_get_copy_eq_lookup {K V : Type}
    (instEq : core.cmp.PartialEq K K) (instCopy : core.marker.Copy V)
    (eqb : K → K → Bool) (hEq : ∀ a b, instEq.eq a b = ok (eqb a b))
    (s : Extracted.SandboxControllerCore.store.Store K V) (k : K) :
    Extracted.SandboxControllerCore.store.Store.get_copy instEq instCopy s k =
      ok (listLookup eqb s.entries.val k) := by
  unfold Extracted.SandboxControllerCore.store.Store.get_copy
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.entries.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.store.Store.get_copy_loop instEq s k i =
        ok (listLookup eqb (s.entries.val.drop i.val) k) by
    simpa using this s.entries.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.entries.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listLookup_drop_eq eqb s.entries.val k i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      cases hb : eqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.get_copy_loop.body instEq s k i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq instEq k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq k0 k, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1, Extracted.SandboxControllerCore.store.Store.get_copy_loop] at hRec
        simpa only [Bool.false_eq_true, ↓reduceIte] using hRec
      · have hBody : Extracted.SandboxControllerCore.store.Store.get_copy_loop.body instEq s k i =
            ok (ControlFlow.done (some v0)) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq instEq k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq k0 k, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
        simp only [↓reduceIte]
    · have hGe : s.entries.val.length ≤ i.val := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop.body, if_neg hLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem store_contains_key_eq {K V : Type}
    (inst : core.cmp.PartialEq K K) (eqb : K → K → Bool)
    (hEq : ∀ a b, inst.eq a b = ok (eqb a b))
    (s : Extracted.SandboxControllerCore.store.Store K V) (k : K) :
    Extracted.SandboxControllerCore.store.Store.contains_key inst s k =
      ok (listLookup eqb s.entries.val k).isSome := by
  unfold Extracted.SandboxControllerCore.store.Store.contains_key
  rw [store_get_eq_lookup inst eqb hEq s k, bind_tc_ok]
  cases listLookup eqb s.entries.val k <;> rfl

private theorem store_put_eq_listPut {K V : Type}
    (inst : core.cmp.PartialEq K K) (eqb : K → K → Bool)
    (hEq : ∀ a b, inst.eq a b = ok (eqb a b))
    (s : Extracted.SandboxControllerCore.store.Store K V) (k : K) (v : V)
    (hCap : s.entries.val.length < Usize.max) :
    ∃ s', Extracted.SandboxControllerCore.store.Store.put inst s k v = ok s' ∧
      s'.entries.val = listPut eqb s.entries.val k v := by
  unfold Extracted.SandboxControllerCore.store.Store.put
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      i.val ≤ s.entries.val.length →
      s.entries.val.length - i.val ≤ fuel →
      ∃ vec,
        Extracted.SandboxControllerCore.store.Store.put_loop inst s k v i = ok vec ∧
        vec.val = s.entries.val.take i.val ++ listPut eqb (s.entries.val.drop i.val) k v by
    rcases this s.entries.val.length 0#usize (Nat.zero_le _) (by simp) with ⟨vec, hv, hVal⟩
    refine ⟨{ entries := vec }, by simp [hv, bind_tc_ok], by simpa using hVal⟩
  intro fuel
  induction fuel with
  | zero =>
    intro i hLe hFuel
    have hEqLen : i.val = s.entries.val.length := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.put_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.put_loop.body, if_neg hNotLt]
    rcases wp_spec_exists (alloc.vec.Vec.push_spec s.entries (k, v) hCap) with ⟨vec, hPush, hVal⟩
    refine ⟨vec, by rw [hPush, bind_tc_ok, std_bind_ok], ?_⟩
    rw [hVal, hEqLen, List.take_length, List.drop_length]; rfl
  | succ n ih =>
    intro i hLe hFuel
    rw [Extracted.SandboxControllerCore.store.Store.put_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listPut_drop_eq eqb s.entries.val k v i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      cases hb : eqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.put_loop.body inst s k v i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.put_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq inst k0 k; if b = true then do let ((t1, _), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (K × V)) s.entries i; ok (ControlFlow.done (back (t1, v))) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq k0 k, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        rcases ih i1 (by omega) (by omega) with ⟨vec, hRec, hVal⟩
        rw [hI1] at hVal
        rw [Extracted.SandboxControllerCore.store.Store.put_loop] at hRec
        exact ⟨vec, by simpa only [Bool.false_eq_true, ↓reduceIte] using hRec,
          by simpa only [Bool.false_eq_true, ↓reduceIte] using hVal⟩
      · rcases vec_index_mut_val s.entries i hi with ⟨back, hIm, hBack⟩
        rw [hP] at hIm
        have hBody : Extracted.SandboxControllerCore.store.Store.put_loop.body inst s k v i =
            ok (ControlFlow.done (alloc.vec.Vec.set s.entries i (k0, v))) := by
          unfold Extracted.SandboxControllerCore.store.Store.put_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq inst k0 k; if b = true then do let ((t1, _), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (K × V)) s.entries i; ok (ControlFlow.done (back (t1, v))) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq k0 k, hb, bind_tc_ok, ↓reduceIte,
            hIm, hBack (k0, v)]
        rw [hBody, std_bind_ok]
        exact ⟨alloc.vec.Vec.set s.entries i (k0, v), rfl, by simp [alloc.vec.Vec.set_val_eq, hP]⟩
    · have hEqLen : i.val = s.entries.val.length := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.put_loop.body, if_neg hLt]
      rcases wp_spec_exists (alloc.vec.Vec.push_spec s.entries (k, v) hCap) with ⟨vec, hPush, hVal⟩
      refine ⟨vec, by rw [hPush, bind_tc_ok, std_bind_ok], ?_⟩
      rw [hVal, hEqLen, List.take_length, List.drop_length]; rfl

private theorem worker_contains_eq {T : Type}
    (inst : core.cmp.PartialEq T T) (eqb : T → T → Bool)
    (hEq : ∀ a b, inst.eq a b = ok (eqb a b))
    (s : Slice T) (x : T) :
    Extracted.SandboxControllerCore.worker.contains inst s x =
      ok (listContains eqb s.val x) := by
  unfold Extracted.SandboxControllerCore.worker.contains
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.worker.contains_loop inst s x i =
        ok (listContains eqb (s.val.drop i.val) x) by
    simpa using this s.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < Slice.len s) := by scalar_tac
    rw [Extracted.SandboxControllerCore.worker.contains_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.worker.contains_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.worker.contains_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.worker.contains_loop.body]
    by_cases hLt : i < Slice.len s
    · have hi : i.val < s.val.length := by scalar_tac
      rw [if_pos hLt, slice_index_val s i hi, bind_tc_ok]
      rw [listContains_drop_eq eqb s.val x i.val hi]
      simp only [core.cmp.impls.PartialEqShared.eq, hEq s.val[i.val] x, bind_tc_ok]
      cases hb : eqb s.val[i.val] x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases usize_succ_eq i s.val.length hi (Slice.property s) with ⟨i1, hAdd, hI1⟩
        rw [hAdd, bind_tc_ok, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1] at hRec
        exact hRec
      · simp [std_bind_ok]
    · have hGe : s.val.length ≤ i.val := by scalar_tac
      rw [if_neg hLt, List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem vec_push_loop_val {T : Type}
    (instCl : core.clone.Clone T) (hCl : ∀ a, instCl.clone a = ok a)
    (v : alloc.vec.Vec T) (acc : alloc.vec.Vec T) (i : Std.Usize)
    (hCap : acc.val.length + (v.val.length - i.val) ≤ Usize.max) :
    ∃ out,
      Extracted.SandboxControllerCore.transition.insert_unique_loop1 instCl v acc i = ok out ∧
      out.val = acc.val ++ v.val.drop i.val := by
  suffices ∀ (fuel : Nat) (acc : alloc.vec.Vec T) (i : Std.Usize),
      v.val.length - i.val ≤ fuel →
      acc.val.length + (v.val.length - i.val) ≤ Usize.max →
      ∃ out,
        Extracted.SandboxControllerCore.transition.insert_unique_loop1 instCl v acc i = ok out ∧
        out.val = acc.val ++ v.val.drop i.val by
    exact this (v.val.length - i.val) acc i (Nat.le_refl _) hCap
  intro fuel
  induction fuel with
  | zero =>
    intro acc i hFuel _
    have hGe : v.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len v) := by scalar_tac
    rw [Extracted.SandboxControllerCore.transition.insert_unique_loop1, loop_unfold]
    dsimp only
    rw [Extracted.SandboxControllerCore.transition.insert_unique_loop1.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro acc i hFuel hCap'
    rw [Extracted.SandboxControllerCore.transition.insert_unique_loop1, loop_unfold]
    dsimp only
    rw [Extracted.SandboxControllerCore.transition.insert_unique_loop1.body]
    by_cases hLt : i < alloc.vec.Vec.len v
    · have hi : i.val < v.val.length := by scalar_tac
      rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok, hCl v.val[i.val], bind_tc_ok]
      rcases wp_spec_exists (alloc.vec.Vec.push_spec acc v.val[i.val] (by omega)) with
        ⟨acc1, hPush, hAcc1⟩
      rw [hPush, bind_tc_ok]
      rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
      rw [hAdd, bind_tc_ok, std_bind_ok]
      have hLen1 : acc1.val.length = acc.val.length + 1 := by rw [hAcc1]; simp
      rcases ih acc1 i1 (by omega) (by omega) with ⟨out, hRec, hOut⟩
      refine ⟨out, hRec, ?_⟩
      rw [hOut, hAcc1, hI1, List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
    · have hGe : v.val.length ≤ i.val := by scalar_tac
      rw [if_neg hLt, List.drop_eq_nil_of_le hGe, std_bind_ok]
      exact ⟨acc, rfl, by simp⟩

private theorem trans_insert_unique_eq {T : Type}
    (instCl : core.clone.Clone T) (instEq : core.cmp.PartialEq T T)
    (eqb : T → T → Bool)
    (hCl : ∀ a, instCl.clone a = ok a)
    (hEq : ∀ a b, instEq.eq a b = ok (eqb a b))
    (v : alloc.vec.Vec T) (x : T) (hCap : v.val.length < Usize.max) :
    ∃ out,
      Extracted.SandboxControllerCore.transition.insert_unique instCl instEq v x = ok out ∧
      out.val = listInsertUnique eqb v.val x := by
  unfold Extracted.SandboxControllerCore.transition.insert_unique
  have hLoop0 : ∀ (fuel : Nat) (i : Std.Usize) (found : Bool),
      v.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.transition.insert_unique_loop0 instEq v x i found =
        ok (found || listContains eqb (v.val.drop i.val) x) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i found hFuel
      have hGe : v.val.length ≤ i.val := by omega
      have hNotLt : ¬ (i < alloc.vec.Vec.len v) := by scalar_tac
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0, loop_unfold]
      dsimp only
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0.body, if_neg hNotLt,
        List.drop_eq_nil_of_le hGe]
      simp [listContains, std_bind_ok]
    | succ n ih =>
      intro i found hFuel
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0, loop_unfold]
      dsimp only
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0.body]
      by_cases hLt : i < alloc.vec.Vec.len v
      · have hi : i.val < v.val.length := by scalar_tac
        rw [if_pos hLt]
        cases found with
        | true => simp [std_bind_ok]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          rw [vec_index_val v i hi, bind_tc_ok, hEq v.val[i.val] x, bind_tc_ok]
          rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
          rw [hAdd, bind_tc_ok, std_bind_ok]
          rw [listContains_drop_eq eqb v.val x i.val hi]
          have hRec := ih i1 (eqb v.val[i.val] x) (by omega)
          rw [hI1] at hRec
          dsimp only
          rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0] at hRec
          rw [hRec]
          cases eqb v.val[i.val] x <;> rfl
      · have hGe : v.val.length ≤ i.val := by scalar_tac
        rw [if_neg hLt, List.drop_eq_nil_of_le hGe]
        simp [listContains, std_bind_ok]
  have hF := hLoop0 v.val.length 0#usize false (by simp)
  rw [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_or] at hF
  rw [hF, bind_tc_ok]
  cases hc : listContains eqb v.val x with
  | true =>
    exact ⟨v, by rw [if_pos rfl], by simp [listInsertUnique, hc]⟩
  | false =>
    rw [if_neg Bool.false_ne_true]
    have hNewCap : (alloc.vec.Vec.new T).val.length < Usize.max := by
      change 0 < Usize.max; scalar_tac
    rcases wp_spec_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new T) x hNewCap) with
      ⟨acc0, hPush0, hAcc0⟩
    have hAcc0Val : acc0.val = [x] := by simpa [alloc.vec.Vec.new] using hAcc0
    rw [hPush0, bind_tc_ok]
    rcases vec_push_loop_val instCl hCl v acc0 0#usize (by rw [hAcc0Val]; simp; omega) with
      ⟨out, hOut, hOutVal⟩
    exact ⟨out, hOut, by simp [listInsertUnique, hc, hOutVal, hAcc0Val]⟩

private theorem worker_insert_unique_eq {T : Type}
    (instCl : core.clone.Clone T) (instEq : core.cmp.PartialEq T T)
    (eqb : T → T → Bool)
    (hCl : ∀ a, instCl.clone a = ok a)
    (hEq : ∀ a b, instEq.eq a b = ok (eqb a b))
    (v : alloc.vec.Vec T) (x : T) (hCap : v.val.length < Usize.max) :
    ∃ out,
      Extracted.SandboxControllerCore.worker.insert_unique instCl instEq v x = ok out ∧
      out.val = listInsertUnique eqb v.val x := by
  unfold Extracted.SandboxControllerCore.worker.insert_unique
  have hL1 : ∀ (fuel : Nat) (acc : alloc.vec.Vec T) (i : Std.Usize),
      v.val.length - i.val ≤ fuel →
      acc.val.length + (v.val.length - i.val) ≤ Usize.max →
      ∃ out,
        Extracted.SandboxControllerCore.worker.insert_unique_loop0_loop0 instCl v i acc = ok out ∧
        out.val = acc.val ++ v.val.drop i.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro acc i hFuel _
      have hGe : v.val.length ≤ i.val := by omega
      have hNotLt : ¬ (i < alloc.vec.Vec.len v) := by scalar_tac
      rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0_loop0, loop_unfold]
      dsimp only
      rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0_loop0.body, if_neg hNotLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]
      exact ⟨acc, rfl, by simp⟩
    | succ n ih =>
      intro acc i hFuel hCap'
      rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0_loop0, loop_unfold]
      dsimp only
      rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0_loop0.body]
      by_cases hLt : i < alloc.vec.Vec.len v
      · have hi : i.val < v.val.length := by scalar_tac
        rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok, hCl v.val[i.val], bind_tc_ok]
        rcases wp_spec_exists (alloc.vec.Vec.push_spec acc v.val[i.val] (by omega)) with
          ⟨acc1, hPush, hAcc1⟩
        rw [hPush, bind_tc_ok]
        rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
        rw [hAdd, bind_tc_ok, std_bind_ok]
        have hLen1 : acc1.val.length = acc.val.length + 1 := by rw [hAcc1]; simp
        rcases ih acc1 i1 (by omega) (by omega) with ⟨out, hRec, hOut⟩
        refine ⟨out, hRec, ?_⟩
        rw [hOut, hAcc1, hI1, List.drop_eq_getElem_cons hi, List.append_assoc, List.singleton_append]
      · have hGe : v.val.length ≤ i.val := by scalar_tac
        rw [if_neg hLt, List.drop_eq_nil_of_le hGe, std_bind_ok]
        exact ⟨acc, rfl, by simp⟩
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      v.val.length - i.val ≤ fuel →
      ∃ out,
        Extracted.SandboxControllerCore.worker.insert_unique_loop0 instCl instEq v x i = ok out ∧
        out.val = if listContains eqb (v.val.drop i.val) x then v.val else x :: v.val by
    rcases this v.val.length 0#usize (by simp) with ⟨out, hOut, hVal⟩
    exact ⟨out, hOut, by simpa [listInsertUnique] using hVal⟩
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : v.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len v) := by scalar_tac
    rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0, loop_unfold]
    rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0.body, if_neg hNotLt]
    have hNewCap : (alloc.vec.Vec.new T).val.length < Usize.max := by
      have h0 : (alloc.vec.Vec.new T).val.length = 0 := by simp [alloc.vec.Vec.new]
      rw [h0]; scalar_tac
    rcases wp_spec_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new T) x hNewCap) with
      ⟨acc0, hPush0, hAcc0⟩
    have hAcc0Val : acc0.val = [x] := by simpa [alloc.vec.Vec.new] using hAcc0
    rw [hPush0, bind_tc_ok]
    rcases hL1 v.val.length acc0 0#usize (by simp) (by rw [hAcc0Val]; simp; omega) with
      ⟨out, hOut, hOutVal⟩
    exact ⟨out, by rw [hOut, bind_tc_ok, std_bind_ok],
      by simp [List.drop_eq_nil_of_le hGe, listContains, hOutVal, hAcc0Val]⟩
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0, loop_unfold]
    rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0.body]
    by_cases hLt : i < alloc.vec.Vec.len v
    · have hi : i.val < v.val.length := by scalar_tac
      rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok, hEq v.val[i.val] x, bind_tc_ok]
      rw [listContains_drop_eq eqb v.val x i.val hi]
      cases hb : eqb v.val[i.val] x with
      | true =>
        exact ⟨v, by simp [std_bind_ok], by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
        rw [hAdd, bind_tc_ok, std_bind_ok]
        rcases ih i1 (by omega) with ⟨out, hRec, hVal⟩
        rw [hI1] at hVal
        exact ⟨out, hRec, hVal⟩
    · have hGe : v.val.length ≤ i.val := by scalar_tac
      rw [if_neg hLt]
      have hNewCap : (alloc.vec.Vec.new T).val.length < Usize.max := by
        have h0 : (alloc.vec.Vec.new T).val.length = 0 := by simp [alloc.vec.Vec.new]
        rw [h0]; scalar_tac
      rcases wp_spec_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new T) x hNewCap) with
        ⟨acc0, hPush0, hAcc0⟩
      have hAcc0Val : acc0.val = [x] := by simpa [alloc.vec.Vec.new] using hAcc0
      rw [hPush0, bind_tc_ok]
      rcases hL1 v.val.length acc0 0#usize (by simp) (by rw [hAcc0Val]; simp; omega) with
        ⟨out, hOut, hOutVal⟩
      exact ⟨out, by rw [hOut, bind_tc_ok, std_bind_ok],
        by simp [List.drop_eq_nil_of_le hGe, listContains, hOutVal, hAcc0Val]⟩

/-! ### Computable Equality Predicates & `LawfulBoolEq` Instances -/

private def u64Eqb (a b : Std.U64) : Bool := decide (a = b)

private def opKeyEqb (a b : Extracted.SandboxControllerCore.model.OperationKey) : Bool :=
  decide (a.sandbox = b.sandbox && a.operation = b.operation)

private def restoreSourceEqb (a b : CoreRestoreSource) : Bool :=
  decide (a.snapshot = b.snapshot && a.manifest.digest = b.manifest.digest)

private def optRestoreSourceEqb : Option CoreRestoreSource → Option CoreRestoreSource → Bool
  | none, none => true
  | some a, some b => restoreSourceEqb a b
  | _, _ => false

private def netPolicyEqb (a b : CoreNetworkPolicy) : Bool :=
  match a, b with
  | .DenyAll, .DenyAll => true
  | _, _ => false

private def cmdEqb : Extracted.SandboxControllerCore.model.Command →
    Extracted.SandboxControllerCore.model.Command → Bool
  | .InstallFence s1 e1 t1, .InstallFence s2 e2 t2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (t1 = t2)
  | .PrepareVm s1 e1 g1 v1 l1 o1, .PrepareVm s2 e2 g2 v2 l2 o2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2) &&
    decide (l1 = l2) && optRestoreSourceEqb o1 o2
  | .ConfigureNetwork s1 e1 g1 v1 l1 p1, .ConfigureNetwork s2 e2 g2 v2 l2 p2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2) &&
    decide (l1 = l2) && netPolicyEqb p1 p2
  | .ActivateVm s1 e1 g1 v1, .ActivateVm s2 e2 g2 v2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2)
  | .FreezeVm s1 e1 g1 v1, .FreezeVm s2 e2 g2 v2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2)
  | .ApplyFilePolicy s1 e1 g1 w1 p1, .ApplyFilePolicy s2 e2 g2 w2 p2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (w1 = w2) &&
    decide (p1.digest = p2.digest)
  | .SealSnapshot s1 e1 g1 v1 w1 n1 m1, .SealSnapshot s2 e2 g2 v2 w2 n2 m2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2) &&
    decide (w1 = w2) && decide (n1 = n2) && decide (m1.digest = m2.digest)
  | .CommitSnapshot s1 e1 g1 n1 m1, .CommitSnapshot s2 e2 g2 n2 m2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (n1 = n2) &&
    decide (m1.digest = m2.digest)
  | .StopVm s1 e1 g1 v1, .StopVm s2 e2 g2 v2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2)
  | .AbortPrepare s1 e1 g1 v1 l1, .AbortPrepare s2 e2 g2 v2 l2 =>
    decide (s1 = s2) && decide (e1 = e2) && decide (g1 = g2) && decide (v1 = v2) &&
    decide (l1 = l2)
  | .CleanupVm s1 g1 v1, .CleanupVm s2 g2 v2 =>
    decide (s1 = s2) && decide (g1 = g2) && decide (v1 = v2)
  | .CleanupSlot s1 g1 l1, .CleanupSlot s2 g2 l2 =>
    decide (s1 = s2) && decide (g1 = g2) && decide (l1 = l2)
  | _, _ => false

private def logEffEqb (a b : Extracted.SandboxControllerCore.model.LogicalEffectId) : Bool :=
  cmdEqb a.command b.command

private def effEqb (a b : CoreEffectId) : Bool :=
  cmdEqb a.logical.command b.logical.command && decide (a.attempt = b.attempt)

private theorem op_key_eq_eqb (a b : Extracted.SandboxControllerCore.model.OperationKey) :
    Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq a b =
      ok (opKeyEqb a b) := by
  cases a with | mk s1 o1 => cases b with | mk s2 o2 =>
  unfold Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq
    Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq
    opKeyEqb
  by_cases h1 : s1 = s2 <;> simp [h1, bind_tc_ok]

private theorem opt_restore_eq_eqb (a b : Option CoreRestoreSource) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource a b =
      ok (optRestoreSourceEqb a b) := by
  unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq optRestoreSourceEqb
  cases a <;> cases b <;> try rfl
  rename_i x y; cases x with | mk sx mx => cases y with | mk sy my =>
  cases mx; cases my
  simp only [restoreSourceEqb,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    bind_tc_ok]
  by_cases h1 : sx = sy <;> simp [h1]

/-- For commands whose `NetworkPolicy` fields are `DenyAll` (every command in the witness),
`Command.eq` agrees identically with `cmdEqb`. -/
private def denyAllCmd : Extracted.SandboxControllerCore.model.Command → Prop
  | .ConfigureNetwork _ _ _ _ _ p => p = .DenyAll
  | _ => True

private theorem cmd_eq_eqb (a b : Extracted.SandboxControllerCore.model.Command)
    (ha : denyAllCmd a) (hb : denyAllCmd b) :
    Extracted.SandboxControllerCore.model.Command.Insts.CoreCmpPartialEqCommand.eq a b =
      ok (cmdEqb a b) := by
  unfold Extracted.SandboxControllerCore.model.Command.Insts.CoreCmpPartialEqCommand.eq
  dsimp only
  cases a <;> cases b
  all_goals try (simp [read_discriminant,
    Extracted.SandboxControllerCore.model.Command.read_discriminant, cmdEqb])
  all_goals
    simp only [cmdEqb, lift,
      core.cmp.impls.PartialEqBool.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
      Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
      Extracted.SandboxControllerCore.ids.PolicyDigest.Insts.CoreCmpPartialEqPolicyDigest.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCmpPartialEqFilePolicyRef.eq,
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
      opt_restore_eq_eqb, bind_tc_ok]
    all_goals (
      try (dsimp only [denyAllCmd] at ha hb; subst ha; subst hb)
      try simp only [netPolicyEqb,
        Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq,
        read_discriminant, Extracted.SandboxControllerCore.model.NetworkPolicy.read_discriminant,
        bind_tc_ok]
      simp only [Bool.false_eq_true, Bool.true_eq_false,
        Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
        beq_self_eq_true, beq_iff_eq, decide_eq_true_eq, decide_true, decide_false,
        ↓reduceIte]
      repeat split_ifs
      all_goals simp_all [Bool.beq_eq_decide_eq, decide_eq_true_eq])

private def denyAllEff (e : CoreEffectId) : Prop := denyAllCmd e.logical.command
private def denyAllLogEff (e : Extracted.SandboxControllerCore.model.LogicalEffectId) : Prop :=
  denyAllCmd e.command

private theorem store_get_cmd_eq {V : Type}
    (s : Extracted.SandboxControllerCore.store.Store CoreEffectId V) (k : CoreEffectId)
    (hS : ∀ p ∈ s.entries.val, denyAllEff p.1) (hK : denyAllEff k) :
    Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k =
      ok (listLookup effEqb s.entries.val k) := by
  unfold Extracted.SandboxControllerCore.store.Store.get
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.entries.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.store.Store.get_loop
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k i =
        ok (listLookup effEqb (s.entries.val.drop i.val) k) by
    simpa using this s.entries.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.entries.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.get_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.get_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.store.Store.get_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listLookup_drop_eq effEqb s.entries.val k i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      have hMem : (k0, v0) ∈ s.entries.val := hP ▸ List.getElem_mem hi
      have hEq1 : Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq k0 k =
          ok (effEqb k0 k) := by
        cases k0 with | mk l0 a0 => cases k with | mk l1 a1 =>
        cases l0 with | mk c0 => cases l1 with | mk c1 =>
        unfold Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
          Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
          effEqb
        rw [cmd_eq_eqb c0 c1 (hS _ hMem) hK, bind_tc_ok]
        cases cmdEqb c0 c1 <;> simp [bind_tc_ok]
      cases hb : effEqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.get_loop.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1, Extracted.SandboxControllerCore.store.Store.get_loop] at hRec
        simpa only [Bool.false_eq_true, ↓reduceIte] using hRec
      · have hBody : Extracted.SandboxControllerCore.store.Store.get_loop.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k i =
            ok (ControlFlow.done (some v0)) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
        simp only [↓reduceIte]
    · have hGe : s.entries.val.length ≤ i.val := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.get_loop.body, if_neg hLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem store_get_copy_log_eff_eq {V : Type}
    (instCopy : core.marker.Copy V)
    (s : Extracted.SandboxControllerCore.store.Store
      Extracted.SandboxControllerCore.model.LogicalEffectId V)
    (k : Extracted.SandboxControllerCore.model.LogicalEffectId)
    (hS : ∀ p ∈ s.entries.val, denyAllLogEff p.1) (hK : denyAllLogEff k) :
    Extracted.SandboxControllerCore.store.Store.get_copy
      Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
      instCopy s k = ok (listLookup logEffEqb s.entries.val k) := by
  unfold Extracted.SandboxControllerCore.store.Store.get_copy
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.entries.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.store.Store.get_copy_loop
        Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
        s k i = ok (listLookup logEffEqb (s.entries.val.drop i.val) k) by
    simpa using this s.entries.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.entries.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listLookup_drop_eq logEffEqb s.entries.val k i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      have hMem : (k0, v0) ∈ s.entries.val := hP ▸ List.getElem_mem hi
      have hEq1 : Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq k0 k =
          ok (logEffEqb k0 k) := by
        cases k0; cases k
        unfold Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
          logEffEqb
        exact cmd_eq_eqb _ _ (hS _ hMem) hK
      cases hb : logEffEqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
            Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId s k i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1, Extracted.SandboxControllerCore.store.Store.get_copy_loop] at hRec
        simpa only [Bool.false_eq_true, ↓reduceIte] using hRec
      · have hBody : Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
            Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId s k i =
            ok (ControlFlow.done (some v0)) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
        simp only [↓reduceIte]
    · have hGe : s.entries.val.length ≤ i.val := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop.body, if_neg hLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem store_put_eff_eq {V : Type}
    (s : Extracted.SandboxControllerCore.store.Store CoreEffectId V) (k : CoreEffectId) (v : V)
    (hS : ∀ p ∈ s.entries.val, denyAllEff p.1) (hK : denyAllEff k)
    (hCap : s.entries.val.length < Usize.max) :
    ∃ s', Extracted.SandboxControllerCore.store.Store.put
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k v = ok s' ∧
      s'.entries.val = listPut effEqb s.entries.val k v := by
  unfold Extracted.SandboxControllerCore.store.Store.put
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      i.val ≤ s.entries.val.length →
      s.entries.val.length - i.val ≤ fuel →
      ∃ vec,
        Extracted.SandboxControllerCore.store.Store.put_loop
          Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k v i = ok vec ∧
        vec.val = s.entries.val.take i.val ++ listPut effEqb (s.entries.val.drop i.val) k v by
    rcases this s.entries.val.length 0#usize (Nat.zero_le _) (by simp) with ⟨vec, hv, hVal⟩
    refine ⟨{ entries := vec }, by simp [hv, bind_tc_ok], by simpa using hVal⟩
  intro fuel
  induction fuel with
  | zero =>
    intro i hLe hFuel
    have hEqLen : i.val = s.entries.val.length := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.put_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.put_loop.body, if_neg hNotLt]
    rcases wp_spec_exists (alloc.vec.Vec.push_spec s.entries (k, v) hCap) with ⟨vec, hPush, hVal⟩
    refine ⟨vec, by rw [hPush, bind_tc_ok, std_bind_ok], ?_⟩
    rw [hVal, hEqLen, List.take_length, List.drop_length]; rfl
  | succ n ih =>
    intro i hLe hFuel
    rw [Extracted.SandboxControllerCore.store.Store.put_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listPut_drop_eq effEqb s.entries.val k v i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      have hMem : (k0, v0) ∈ s.entries.val := hP ▸ List.getElem_mem hi
      have hEq1 : Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq k0 k =
          ok (effEqb k0 k) := by
        cases k0 with | mk l0 a0 => cases k with | mk l1 a1 =>
        cases l0 with | mk c0 => cases l1 with | mk c1 =>
        unfold Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
          Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
          effEqb
        rw [cmd_eq_eqb c0 c1 (hS _ hMem) hK, bind_tc_ok]
        cases cmdEqb c0 c1 <;> simp [bind_tc_ok]
      cases hb : effEqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.put_loop.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k v i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.put_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId k0 k; if b = true then do let ((t1, _), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (CoreEffectId × V)) s.entries i; ok (ControlFlow.done (back (t1, v))) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        rcases ih i1 (by omega) (by omega) with ⟨vec, hRec, hVal⟩
        rw [hI1] at hVal
        rw [Extracted.SandboxControllerCore.store.Store.put_loop] at hRec
        exact ⟨vec, by simpa only [Bool.false_eq_true, ↓reduceIte] using hRec,
          by simpa only [Bool.false_eq_true, ↓reduceIte] using hVal⟩
      · rcases vec_index_mut_val s.entries i hi with ⟨back, hIm, hBack⟩
        rw [hP] at hIm
        have hBody : Extracted.SandboxControllerCore.store.Store.put_loop.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k v i =
            ok (ControlFlow.done (alloc.vec.Vec.set s.entries i (k0, v))) := by
          unfold Extracted.SandboxControllerCore.store.Store.put_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId k0 k; if b = true then do let ((t1, _), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (CoreEffectId × V)) s.entries i; ok (ControlFlow.done (back (t1, v))) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte,
            hIm, hBack (k0, v)]
        rw [hBody, std_bind_ok]
        exact ⟨alloc.vec.Vec.set s.entries i (k0, v), rfl, by simp [alloc.vec.Vec.set_val_eq, hP]⟩
    · have hEqLen : i.val = s.entries.val.length := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.put_loop.body, if_neg hLt]
      rcases wp_spec_exists (alloc.vec.Vec.push_spec s.entries (k, v) hCap) with ⟨vec, hPush, hVal⟩
      refine ⟨vec, by rw [hPush, bind_tc_ok, std_bind_ok], ?_⟩
      rw [hVal, hEqLen, List.take_length, List.drop_length]; rfl

private theorem store_put_log_eff_eq {V : Type}
    (s : Extracted.SandboxControllerCore.store.Store
      Extracted.SandboxControllerCore.model.LogicalEffectId V)
    (k : Extracted.SandboxControllerCore.model.LogicalEffectId) (v : V)
    (hS : ∀ p ∈ s.entries.val, denyAllLogEff p.1) (hK : denyAllLogEff k)
    (hCap : s.entries.val.length < Usize.max) :
    ∃ s', Extracted.SandboxControllerCore.store.Store.put
      Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
      s k v = ok s' ∧ s'.entries.val = listPut logEffEqb s.entries.val k v := by
  unfold Extracted.SandboxControllerCore.store.Store.put
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      i.val ≤ s.entries.val.length →
      s.entries.val.length - i.val ≤ fuel →
      ∃ vec,
        Extracted.SandboxControllerCore.store.Store.put_loop
          Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
          s k v i = ok vec ∧
        vec.val = s.entries.val.take i.val ++ listPut logEffEqb (s.entries.val.drop i.val) k v by
    rcases this s.entries.val.length 0#usize (Nat.zero_le _) (by simp) with ⟨vec, hv, hVal⟩
    refine ⟨{ entries := vec }, by simp [hv, bind_tc_ok], by simpa using hVal⟩
  intro fuel
  induction fuel with
  | zero =>
    intro i hLe hFuel
    have hEqLen : i.val = s.entries.val.length := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.put_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.store.Store.put_loop.body, if_neg hNotLt]
    rcases wp_spec_exists (alloc.vec.Vec.push_spec s.entries (k, v) hCap) with ⟨vec, hPush, hVal⟩
    refine ⟨vec, by rw [hPush, bind_tc_ok, std_bind_ok], ?_⟩
    rw [hVal, hEqLen, List.take_length, List.drop_length]; rfl
  | succ n ih =>
    intro i hLe hFuel
    rw [Extracted.SandboxControllerCore.store.Store.put_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listPut_drop_eq logEffEqb s.entries.val k v i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      have hMem : (k0, v0) ∈ s.entries.val := hP ▸ List.getElem_mem hi
      have hEq1 : Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq k0 k =
          ok (logEffEqb k0 k) := by
        cases k0; cases k
        unfold Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
          logEffEqb
        exact cmd_eq_eqb _ _ (hS _ hMem) hK
      cases hb : logEffEqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.put_loop.body
            Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId s k v i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.put_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId k0 k; if b = true then do let ((t1, _), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Extracted.SandboxControllerCore.model.LogicalEffectId × V)) s.entries i; ok (ControlFlow.done (back (t1, v))) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        rcases ih i1 (by omega) (by omega) with ⟨vec, hRec, hVal⟩
        rw [hI1] at hVal
        rw [Extracted.SandboxControllerCore.store.Store.put_loop] at hRec
        exact ⟨vec, by simpa only [Bool.false_eq_true, ↓reduceIte] using hRec,
          by simpa only [Bool.false_eq_true, ↓reduceIte] using hVal⟩
      · rcases vec_index_mut_val s.entries i hi with ⟨back, hIm, hBack⟩
        rw [hP] at hIm
        have hBody : Extracted.SandboxControllerCore.store.Store.put_loop.body
            Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId s k v i =
            ok (ControlFlow.done (alloc.vec.Vec.set s.entries i (k0, v))) := by
          unfold Extracted.SandboxControllerCore.store.Store.put_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId k0 k; if b = true then do let ((t1, _), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Extracted.SandboxControllerCore.model.LogicalEffectId × V)) s.entries i; ok (ControlFlow.done (back (t1, v))) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte,
            hIm, hBack (k0, v)]
        rw [hBody, std_bind_ok]
        exact ⟨alloc.vec.Vec.set s.entries i (k0, v), rfl, by simp [alloc.vec.Vec.set_val_eq, hP]⟩
    · have hEqLen : i.val = s.entries.val.length := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.put_loop.body, if_neg hLt]
      rcases wp_spec_exists (alloc.vec.Vec.push_spec s.entries (k, v) hCap) with ⟨vec, hPush, hVal⟩
      refine ⟨vec, by rw [hPush, bind_tc_ok, std_bind_ok], ?_⟩
      rw [hVal, hEqLen, List.take_length, List.drop_length]; rfl

private theorem worker_contains_eff_eq (s : Slice CoreEffectId) (x : CoreEffectId)
    (hS : ∀ e ∈ s.val, denyAllEff e) (hX : denyAllEff x) :
    Extracted.SandboxControllerCore.worker.contains
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s x =
      ok (listContains effEqb s.val x) := by
  unfold Extracted.SandboxControllerCore.worker.contains
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.worker.contains_loop
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s x i =
        ok (listContains effEqb (s.val.drop i.val) x) by
    simpa using this s.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < Slice.len s) := by scalar_tac
    rw [Extracted.SandboxControllerCore.worker.contains_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.worker.contains_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.worker.contains_loop, loop_unfold]
    rw [Extracted.SandboxControllerCore.worker.contains_loop.body]
    by_cases hLt : i < Slice.len s
    · have hi : i.val < s.val.length := by scalar_tac
      rw [if_pos hLt, slice_index_val s i hi, bind_tc_ok]
      rw [listContains_drop_eq effEqb s.val x i.val hi]
      have hMem : s.val[i.val] ∈ s.val := List.getElem_mem hi
      have hEq1 : Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
          s.val[i.val] x = ok (effEqb s.val[i.val] x) := by
        cases h0 : s.val[i.val] with | mk l0 a0 =>
        cases x with | mk l1 a1 =>
        cases l0 with | mk c0 => cases l1 with | mk c1 =>
        have hc0 : denyAllCmd c0 := by simpa [denyAllEff, h0] using hS _ hMem
        unfold Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
          Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
          effEqb
        rw [cmd_eq_eqb c0 c1 hc0 hX, bind_tc_ok]
        cases cmdEqb c0 c1 <;> simp [lift, bind_tc_ok]
      simp only [core.cmp.impls.PartialEqShared.eq, hEq1, bind_tc_ok]
      cases hb : effEqb s.val[i.val] x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases usize_succ_eq i s.val.length hi (Slice.property s) with ⟨i1, hAdd, hI1⟩
        rw [hAdd, bind_tc_ok, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1] at hRec
        exact hRec
      · simp [std_bind_ok]
    · have hGe : s.val.length ≤ i.val := by scalar_tac
      rw [if_neg hLt, List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem trans_insert_unique_eff_eq (v : alloc.vec.Vec CoreEffectId) (x : CoreEffectId)
    (hV : ∀ e ∈ v.val, denyAllEff e) (hX : denyAllEff x) (hCap : v.val.length < Usize.max) :
    ∃ out,
      Extracted.SandboxControllerCore.transition.insert_unique
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId v x = ok out ∧
      out.val = listInsertUnique effEqb v.val x := by
  unfold Extracted.SandboxControllerCore.transition.insert_unique
  have hLoop0 : ∀ (fuel : Nat) (i : Std.Usize) (found : Bool),
      v.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.transition.insert_unique_loop0
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId v x i found =
        ok (found || listContains effEqb (v.val.drop i.val) x) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i found hFuel
      have hGe : v.val.length ≤ i.val := by omega
      have hNotLt : ¬ (i < alloc.vec.Vec.len v) := by scalar_tac
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0, loop_unfold]
      dsimp only
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0.body, if_neg hNotLt,
        List.drop_eq_nil_of_le hGe]
      simp [listContains, std_bind_ok]
    | succ n ih =>
      intro i found hFuel
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0, loop_unfold]
      dsimp only
      rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0.body]
      by_cases hLt : i < alloc.vec.Vec.len v
      · have hi : i.val < v.val.length := by scalar_tac
        rw [if_pos hLt]
        cases found with
        | true => simp [std_bind_ok]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          have hMem : v.val[i.val] ∈ v.val := List.getElem_mem hi
          have hEq1 : Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
              v.val[i.val] x = ok (effEqb v.val[i.val] x) := by
            cases h0 : v.val[i.val] with | mk l0 a0 =>
            cases x with | mk l1 a1 =>
            cases l0 with | mk c0 => cases l1 with | mk c1 =>
            have hc0 : denyAllCmd c0 := by simpa [denyAllEff, h0] using hV _ hMem
            unfold Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
              Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
              effEqb
            rw [cmd_eq_eqb c0 c1 hc0 hX, bind_tc_ok]
            cases cmdEqb c0 c1 <;> simp [lift, bind_tc_ok]
          rw [vec_index_val v i hi, bind_tc_ok, hEq1, bind_tc_ok]
          rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
          rw [hAdd, bind_tc_ok, std_bind_ok]
          rw [listContains_drop_eq effEqb v.val x i.val hi]
          have hRec := ih i1 (effEqb v.val[i.val] x) (by omega)
          rw [hI1] at hRec
          dsimp only
          rw [Extracted.SandboxControllerCore.transition.insert_unique_loop0] at hRec
          rw [hRec]
          cases effEqb v.val[i.val] x <;> rfl
      · have hGe : v.val.length ≤ i.val := by scalar_tac
        rw [if_neg hLt, List.drop_eq_nil_of_le hGe]
        simp [listContains, std_bind_ok]
  have hF := hLoop0 v.val.length 0#usize false (by simp)
  rw [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_or] at hF
  rw [hF, bind_tc_ok]
  cases hc : listContains effEqb v.val x with
  | true => exact ⟨v, by rw [if_pos rfl], by simp [listInsertUnique, hc]⟩
  | false =>
    rw [if_neg Bool.false_ne_true]
    have hNewCap : (alloc.vec.Vec.new CoreEffectId).val.length < Usize.max := by
      change 0 < Usize.max; scalar_tac
    rcases wp_spec_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new CoreEffectId) x hNewCap) with
      ⟨acc0, hPush0, hAcc0⟩
    have hAcc0Val : acc0.val = [x] := by simpa [alloc.vec.Vec.new] using hAcc0
    rw [hPush0, bind_tc_ok]
    rcases vec_push_loop_val
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
      effect_id_clone_eq v acc0 0#usize (by rw [hAcc0Val]; simp; omega) with ⟨out, hOut, hOutVal⟩
    exact ⟨out, hOut, by simp [listInsertUnique, hc, hOutVal, hAcc0Val]⟩

/-! ### Protocol-Valid Initial World & Metadata (`PROTOCOL_VERSION = 4`, `retention.slot = 1`) -/

private def wDigest : sandproof_protocol.lifecycle.digest.ContentDigest :=
  { val := Aeneas.Std.Array.repeat 32#usize 1#u8 }

private def wCenterDigest : sandproof_protocol.lifecycle.digest.ContentDigest :=
  { val := Aeneas.Std.Array.repeat 32#usize 1#u8 }

private def wCapSrc : CoreRestoreSource :=
  { snapshot := 101#u64, manifest := { digest := 101#u64 } }

private def wSvcCapSrc : SvcRestoreSource :=
  { snapshot := 101#u64, manifest := { digest := 101#u64 } }

private def wHandoffAcc : CoreCaptureHandoff :=
  { commit := .NotRegistered
    eligibility := .Capturing
    capture_work := true
    unload_source := false
    original_continuation := none
    terminal_drain := none }

private def wHandoffDisp : CoreCaptureHandoff :=
  { wHandoffAcc with unload_source := true }

private def wHandoffReg : CoreCaptureHandoff :=
  { commit := .Registered
    eligibility := .Recoverable
    capture_work := true
    unload_source := true
    original_continuation := none
    terminal_drain := none }

private def wSvcHandoffReg : sandbox_controller_core.capture.CaptureHandoff :=
  { commit_val := .registered
    eligibility_val := .recoverable
    capture_work := true
    unload_source := true
    original_continuation := none
    terminal_drain := none }

private def wOpPause1 : CoreOperation :=
  { id := 10#u64, epoch := 2#u64, kind := .Pause, status := .Pending }

private def wOpResume : CoreOperation :=
  { id := 20#u64, epoch := 3#u64, kind := .Resume, status := .Pending }

private def wOpPause2 : CoreOperation :=
  { id := 30#u64, epoch := 4#u64, kind := .Pause, status := .Pending }

private def wOpKill : CoreOperation :=
  { id := 40#u64, epoch := 5#u64, kind := .Kill, status := .Pending }

private def wRec0 : CoreSandboxRecord :=
  { owner := 1#u64
    phase := .Running
    terminal := false
    epoch := 1#u64
    generation := 1#u64
    current_vm := some 1#u64
    workspace := 1#u64
    workspace_access := .ManagedReadWrite
    file_policy := { digest := 1#u64 }
    durable_snapshot := none
    restore_from := none
    net_slot := some 1#u64
    policy := .DenyAll
    desired := .Running 1#u64 1#u64 1#u64 1#u64 .ManagedReadWrite 1#u64 .DenyAll
    effective := .Running 1#u64 1#u64 1#u64 1#u64 .ManagedReadWrite 1#u64 .DenyAll
    current_operation := none }

private def wVm1Exec : Extracted.SandboxControllerCore.model.Vm :=
  { owner := 1#u64, sandbox := 1#u64, generation := 1#u64, status := .Executing }

private def wSlot1Active : Extracted.SandboxControllerCore.model.NetSlot :=
  { owner := 1#u64, sandbox := 1#u64, generation := 1#u64, vm := 1#u64,
    policy := .DenyAll, configured := true, active := true, reclaimed := false }

private def wWorld0 : CoreWorld :=
  { maintenance := none
    sandboxes := singleStore 1#u64 wRec0
    vms := singleStore 1#u64 wVm1Exec
    filesystems := emptyStore
    snapshots := emptyStore
    net_slots := singleStore 1#u64 wSlot1Active
    applied_file_policies := singleStore 1#u64
      { sandbox := 1#u64, generation := 1#u64, workspace := 1#u64, policy := { digest := 1#u64 } }
    worker_fences := singleStore 1#u64 { epoch := 1#u64, terminal := false }
    operations := emptyStore
    operation_plans := emptyStore
    resource_indexes := singleStore 1#u64
      { vms := singleVec 1#u64, slots := singleVec 1#u64, snapshots := emptyVec }
    logical_effects := emptyStore
    effect_keys := emptyVec
    effects := emptyStore
    next_vm_id := 2#u64
    next_slot_id := 2#u64
    next_snapshot_id := 101#u64
    next_manifest_digest := 101#u64
    inflight := emptyVec
    controller_up := true }

private def wIntent :
    Extracted.SandproofControllerService.sandproof_protocol.lifecycle.authority.AcceptedLifecycleIntent :=
  { request :=
      { binding :=
          { protocol_version := 4#u16
            node := { deployment_id := { val := "dep-1" }, node_id := { val := "node-1" },
                      node_generation := { val := 1#u64 } }
            session := { val := "sess-1" }
            key := { deployment := { val := "dep-1" }, owner := { val := "tenant-1" },
                     window := { val := 1#u64 }, sequence := { val := 1#u64 } }
            expected := .Version 2#u64 }
        operation := .Resume { val := 1#u64 } { val := 101#u64 } { val := 2#u64 } wDigest }
    accepted_version := 2#u64
    center := { deployment := { val := "dep-1" }, center := { val := "center-1" } }
    retention := { slot := 1#u16, window := { val := 1#u64 } } }

private def wClaim0 : SvcRestoreClaim :=
  { intent := wIntent
    «local» := { sandbox := 1#u64, owner := 1#u64, operation := 20#u64 }
    generation := 2#u64
    material_use := true
    activation := none
    branch_install := none
    branch_installed := none
    branch_receipt_at_ms := none
    branch_cleanup := emptyVec }

private def wResumeReq : SvcResumeRequest :=
  { actor := .Tenant 1#u64, sandbox := 1#u64, operation := 20#u64 }

private def wActivateAction : SvcWorkAction :=
  { identity :=
      { protocol_version := 4#u16
        owner := { val := "tenant-1" }
        sandbox := { val := "sb-1" }
        operation := { val := "op-20" }
        epoch := 3#u64
        generation := 2#u64
        logical_action := { val := "act-1" }
        attempt := 1#u64
        resource := { kind := .Vm, id := { val := "vm-2" } } }
    command :=
      { logical := { command := .ActivateVm 1#u64 3#u64 2#u64 2#u64 }
        attempt := 1#u64 } }

private def wSvcPlan : SvcOperationPlan :=
  { key := { sandbox := 1#u64, operation := 10#u64 }
    epoch := 2#u64
    generation := 1#u64
    vm := some 1#u64
    slot := none
    restore_from := none
    target_snapshot := some wSvcCapSrc
    capture := some wSvcHandoffReg
    stop_vms := emptyVec
    close_slots := emptyVec
    retry_limit := 3#u64
    sealed := false }

private def wUnloadedFacts : CenterUnloadedFacts :=
  { source_incarnation := { val := 1#u64 }
    capture := { val := 101#u64 }
    manifest_digest := wCenterDigest
    material_bytes := 4096#u64
    started_at_ms := 100#u64
    end_at_ms := 1000#u64
    max_end_at_ms := 2000#u64
    startup_deadline_ms := 500#u64 }

private def wReleaseWitness :
    Extracted.SandproofControllerService.controller.checkpoint.HostReleaseWitness :=
  { context :=
      { position := 1#u64
        expected_previous := none
        binding := { owner := 1#u64, sandbox := 1#u64, generation := 2#u64,
                     vm := 2#u64, network := 2#u64 } }
    input_sequence := 1#u64 }

private def wReleaseFacts : SvcMaterialReleaseFacts :=
  { producer := some wReleaseWitness, consumer := some wReleaseWitness }

private def wRetirementPlan : SvcMaterialRetirementPlan :=
  { bytes := emptyVec
    work_binding := wDigest
    plan_binding := wDigest
    closure :=
      { release_binding := wDigest
        restore_binding := none
        reason := .Terminal { sandbox := 1#u64, operation := 40#u64 } 5#u64 1#u64 } }

private def wRetirementSettlement : SvcMaterialRetirementSettlement :=
  { work_binding := wDigest, plan_binding := wDigest, released_material_bytes := 4096#u64 }

private def wPromoteIdle : CorePromoteRecord :=
  { state := .Idle
    winner_branch_id := 0#u64
    winner_snapshot_id := 0#u64
    mode1_commit_version := 0#u64
    winner_pinned_mode2 := false
    mode1_durable := false }

private def wInit : ConcreteTcbWorld Nat :=
  { core :=
      { coreWorld := wWorld0
        sandboxId := 1#u64
        record := wRec0
        handoff := none
        promote := wPromoteIdle
        claim := wClaim0
        retirement := none
        materialRelease := { producer := none, consumer := none }
        drainPending := false
        routesDropped := false
        loadPaused := true
        openPins := 0
        materialPhase := .Held
        successorAdopted := false
        sessionPhase := .Running
        centerVersion := 1
        centerFenced := false
        durableVersion := 1
        crashed := false
        expectedEndAtMs := 1000#u64
        unloadedEndAtMs := 1000#u64
        dataDigest := 10
        sealedDigest := none }
    unreapedPhysicalVms := []
    durableSqlWorld := 1
    authorizedWriter := 7 }

/-! ### `WorldView` Abstraction & Extracted Core Evaluators -/

private abbrev WOpKey := Extracted.SandboxControllerCore.model.OperationKey
private abbrev WPlan := Extracted.SandboxControllerCore.model.OperationPlan
private abbrev WResIdx := Extracted.SandboxControllerCore.model.ResourceIndex
private abbrev WVmStatus := Extracted.SandboxControllerCore.model.VmStatus
private abbrev WEffStatus := Extracted.SandboxControllerCore.model.EffectStatus
private abbrev WLogId := Extracted.SandboxControllerCore.model.LogicalEffectId
private abbrev WLogRec := Extracted.SandboxControllerCore.model.LogicalEffectRecord
private abbrev WOpRec := Extracted.SandboxControllerCore.model.OperationLedgerRecord
private abbrev WCmd := Extracted.SandboxControllerCore.model.Command

private structure WorldView where
  sbs : List (CoreSandboxId × CoreSandboxRecord)
  vms : List (CoreVmId × Extracted.SandboxControllerCore.model.Vm)
  snaps : List (CoreSnapshotId × Extracted.SandboxControllerCore.model.Snapshot)
  slots : List (CoreNetSlotId × Extracted.SandboxControllerCore.model.NetSlot)
  fpols : List (CoreSandboxId × Extracted.SandboxControllerCore.model.AppliedFilePolicy)
  fences : List (CoreSandboxId × Extracted.SandboxControllerCore.model.WorkerFence)
  ops : List (WOpKey × WOpRec)
  plans : List (WOpKey × WPlan)
  idxs : List (CoreSandboxId × WResIdx)
  logs : List (WLogId × WLogRec)
  effKeys : List CoreEffectId
  effs : List (CoreEffectId × WEffStatus)
  inflight : List CoreEffectId
  nvm : Std.U64
  nsl : Std.U64
  nsnap : Std.U64
  nman : Std.U64
  up : Bool

private structure Matches (w : CoreWorld) (v : WorldView) : Prop where
  maint : w.maintenance = none
  sbs : w.sandboxes.entries.val = v.sbs
  vms : w.vms.entries.val = v.vms
  snaps : w.snapshots.entries.val = v.snaps
  slots : w.net_slots.entries.val = v.slots
  fpols : w.applied_file_policies.entries.val = v.fpols
  fences : w.worker_fences.entries.val = v.fences
  ops : w.operations.entries.val = v.ops
  plans : w.operation_plans.entries.val = v.plans
  idxs : w.resource_indexes.entries.val = v.idxs
  logs : w.logical_effects.entries.val = v.logs
  effKeys : w.effect_keys.val = v.effKeys
  effs : w.effects.entries.val = v.effs
  inflight : w.inflight.val = v.inflight
  nvm : w.next_vm_id = v.nvm
  nsl : w.next_slot_id = v.nsl
  nsnap : w.next_snapshot_id = v.nsnap
  nman : w.next_manifest_digest = v.nman
  up : w.controller_up = v.up
  fsEmpty : w.filesystems.entries.val = []

private def DenyAllView (v : WorldView) : Prop :=
  (∀ p ∈ v.logs, denyAllLogEff p.1) ∧
  (∀ e ∈ v.effKeys, denyAllEff e) ∧
  (∀ p ∈ v.effs, denyAllEff p.1) ∧
  (∀ e ∈ v.inflight, denyAllEff e)

private def NoReleasedExec (v : WorldView) : Prop :=
  ∀ p ∈ v.logs, match p.2.result with
    | some (.ReleasedExecution _) => False
    | _ => True

private def SmallView (v : WorldView) : Prop :=
  v.sbs.length ≤ 4 ∧ v.vms.length ≤ 4 ∧ v.snaps.length ≤ 4 ∧ v.slots.length ≤ 4 ∧
  v.fpols.length ≤ 4 ∧ v.fences.length ≤ 4 ∧ v.ops.length ≤ 8 ∧ v.plans.length ≤ 8 ∧
  v.idxs.length ≤ 4 ∧ v.logs.length ≤ 20 ∧ v.effKeys.length ≤ 20 ∧ v.effs.length ≤ 20 ∧
  v.inflight.length ≤ 20

private theorem listPut_mem_fst {K V : Type} (eqb : K → K → Bool) (P : K → Prop)
    (l : List (K × V)) (k : K) (v : V) (hL : ∀ p ∈ l, P p.1) (hK : P k) :
    ∀ p ∈ listPut eqb l k v, P p.1 := by
  induction l with
  | nil => intro p hp; simp [listPut] at hp; subst hp; exact hK
  | cons hd tl ih =>
    intro p hp
    cases hd with | mk k0 v0 =>
    dsimp only [listPut] at hp
    split at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hT
      · exact hL (k0, v0) (by simp)
      · exact hL p (by simp [hT])
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hT
      · exact hL (k0, v0) (by simp)
      · exact ih (fun q hq => hL q (by simp [hq])) p hT

private theorem listPut_length_le {K V : Type} (eqb : K → K → Bool)
    (l : List (K × V)) (k : K) (v : V) :
    (listPut eqb l k v).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [listPut]
  | cons hd tl ih =>
    cases hd with | mk k0 v0 =>
    dsimp only [listPut]
    split <;> simp <;> omega

private theorem listLookup_listPut_self {K V : Type} (eqb : K → K → Bool)
    (l : List (K × V)) (k : K) (v : V) (hRefl : eqb k k = true) :
    listLookup eqb (listPut eqb l k v) k = some v := by
  induction l with
  | nil => simp [listPut, listLookup, hRefl]
  | cons hd tl ih =>
    cases hd with | mk k0 v0 =>
    dsimp only [listPut]
    cases hb : eqb k0 k
    · simp only [listLookup, hb, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [listLookup, hb, ↓reduceIte]

private theorem listLookup_listPut_ne {K V : Type} (eqb : K → K → Bool) (P : K → Prop)
    (hIff : ∀ a b, P a → (eqb a b = true ↔ a = b))
    (l : List (K × V)) (k k' : K) (v : V)
    (hL : ∀ p ∈ l, P p.1) (hK : P k) (hNe : k ≠ k') :
    listLookup eqb (listPut eqb l k v) k' = listLookup eqb l k' := by
  induction l with
  | nil =>
    have hf : eqb k k' = false := by
      cases hb : eqb k k' with
      | false => rfl
      | true => exact absurd ((hIff k k' hK).mp hb) hNe
    simp [listPut, listLookup, hf]
  | cons hd tl ih =>
    cases hd with | mk k0 v0 =>
    have hP0 : P k0 := hL (k0, v0) (by simp)
    dsimp only [listPut]
    cases hb : eqb k0 k
    · simp only [listLookup, hb, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : eqb k0 k' = true
      · simp [h0]
      · simp only [h0, ↓reduceIte]; exact ih (fun p hp => hL p (by simp [hp]))
    · have hk0 : k0 = k := (hIff k0 k hP0).mp hb
      subst hk0
      have hf : eqb k0 k' = false := by
        cases h0 : eqb k0 k' with
        | false => rfl
        | true => exact absurd ((hIff k0 k' hK).mp h0) hNe
      simp only [listLookup, hb, hf, ↓reduceIte, Bool.false_eq_true]

private theorem listInsertUnique_mem {K : Type} (eqb : K → K → Bool) (P : K → Prop)
    (l : List K) (x : K) (hL : ∀ e ∈ l, P e) (hX : P x) :
    ∀ e ∈ listInsertUnique eqb l x, P e := by
  unfold listInsertUnique
  split
  · exact hL
  · intro e he; simp only [List.mem_cons] at he; rcases he with rfl | hT
    · exact hX
    · exact hL e hT

private theorem listInsertUnique_length_le {K : Type} (eqb : K → K → Bool)
    (l : List K) (x : K) :
    (listInsertUnique eqb l x).length ≤ l.length + 1 := by
  unfold listInsertUnique; split <;> simp

private theorem lt_usize_max_of_le_64 {n : Nat} (h : n ≤ 64) : n < Usize.max := by
  scalar_tac

private theorem u64_id_eq_sb (a b : CoreSandboxId) :
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq a b =
      ok (u64Eqb a b) := by
  simp [Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, u64Eqb]

private theorem u64_id_eq_vm (a b : CoreVmId) :
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq a b =
      ok (u64Eqb a b) := by
  simp [Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq, u64Eqb]

private theorem u64_id_eq_slot (a b : CoreNetSlotId) :
    Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq a b =
      ok (u64Eqb a b) := by
  simp [Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq, u64Eqb]

private theorem u64_id_eq_snap (a b : CoreSnapshotId) :
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq a b =
      ok (u64Eqb a b) := by
  simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb]

private def vmStatusEqb : WVmStatus → WVmStatus → Bool
  | .Prepared, .Prepared => true
  | .Executing, .Executing => true
  | .Frozen, .Frozen => true
  | .Stopped, .Stopped => true
  | .Reclaimed, .Reclaimed => true
  | _, _ => false

private theorem vm_status_eq_eqb (a b : WVmStatus) :
    Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq a b =
      ok (vmStatusEqb a b) := by
  cases a <;> cases b <;>
    simp [Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
      vmStatusEqb, read_discriminant, Extracted.SandboxControllerCore.model.VmStatus.read_discriminant]

private def wCmdSb : WCmd → CoreSandboxId
  | .InstallFence s _ _ | .PrepareVm s _ _ _ _ _ | .ConfigureNetwork s _ _ _ _ _
  | .ActivateVm s _ _ _ | .FreezeVm s _ _ _ | .ApplyFilePolicy s _ _ _ _
  | .SealSnapshot s _ _ _ _ _ _ | .CommitSnapshot s _ _ _ _ | .StopVm s _ _ _
  | .AbortPrepare s _ _ _ _ | .CleanupVm s _ _ | .CleanupSlot s _ _ => s

private def wCmdEp : WCmd → Option Std.U64
  | .InstallFence _ e _ | .PrepareVm _ e _ _ _ _ | .ConfigureNetwork _ e _ _ _ _
  | .ActivateVm _ e _ _ | .FreezeVm _ e _ _ | .ApplyFilePolicy _ e _ _ _
  | .SealSnapshot _ e _ _ _ _ _ | .CommitSnapshot _ e _ _ _ | .StopVm _ e _ _
  | .AbortPrepare _ e _ _ _ => some e
  | .CleanupVm _ _ _ | .CleanupSlot _ _ _ => none

private theorem cmd_clone_eq (c : WCmd) (hC : denyAllCmd c) :
    Extracted.SandboxControllerCore.model.Command.Insts.CoreCloneClone.clone c = ok c := by
  cases c <;> try (dsimp only [denyAllCmd] at hC; subst hC)
  all_goals simp [Extracted.SandboxControllerCore.model.Command.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
    core.option.Option.Insts.CoreCloneClone.clone,
    lift, bind_tc_ok]
  rename_i o; cases o <;> simp [bind_tc_ok]

private theorem eff_id_eq_eqb (a b : CoreEffectId) (ha : denyAllEff a) (hb : denyAllEff b) :
    Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq a b =
      ok (effEqb a b) := by
  cases a with | mk l0 a0 => cases b with | mk l1 a1 =>
  cases l0 with | mk c0 => cases l1 with | mk c1 =>
  unfold Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq
    Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
    effEqb
  rw [cmd_eq_eqb c0 c1 ha hb, bind_tc_ok]
  cases cmdEqb c0 c1 <;> simp [bind_tc_ok]

private theorem eff_initial_eq (c : WCmd) :
    Extracted.SandboxControllerCore.model.EffectId.initial c =
      ok { logical := { command := c }, attempt := 0#u64 } := by
  unfold Extracted.SandboxControllerCore.model.EffectId.initial; rfl

private theorem eff_cmd_eq (e : CoreEffectId) :
    Extracted.SandboxControllerCore.model.EffectId.command e = ok e.logical.command := by
  unfold Extracted.SandboxControllerCore.model.EffectId.command; rfl

private theorem w_vec_clone_eq {T : Type} (inst : core.clone.Clone T)
    (hId : ∀ x : T, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rcases wp_spec_exists (Slice.clone_spec (s := v.slice) (fun x _ => hId x)) with
    ⟨s', hs', hEq⟩
  rw [hs', ← hEq, bind_tc_ok]

private theorem op_plan_clone_eq (p : WPlan) :
    Extracted.SandboxControllerCore.model.OperationPlan.Insts.CoreCloneClone.clone p = ok p := by
  cases p
  unfold Extracted.SandboxControllerCore.model.OperationPlan.Insts.CoreCloneClone.clone
  rename_i key ep gen vm slot rf ts cap sv cs rl sl
  cases vm <;> cases slot <;> cases rf <;> cases ts <;> cases cap <;>
    simp [Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.Insts.CoreCloneClone.clone,
      core.option.Option.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone,
      w_vec_clone_eq Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone (fun _ => rfl),
      w_vec_clone_eq Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone (fun _ => rfl),
      lift, bind_tc_ok]

private theorem res_index_get_ok {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (idx : WResIdx)
    (hL : listLookup u64Eqb v.idxs sb = some idx) :
    Extracted.SandboxControllerCore.model.World.resource_index w sb = ok idx :=
  resource_index_of_get_some w sb idx
    (by rw [store_get_eq_lookup _ u64Eqb u64_id_eq_sb w.resource_indexes sb, hM.idxs, hL])

private theorem store_get_log_eff_eq {V : Type}
    (s : Extracted.SandboxControllerCore.store.Store WLogId V)
    (k : WLogId)
    (hS : ∀ p ∈ s.entries.val, denyAllLogEff p.1) (hK : denyAllLogEff k) :
    Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
      s k = ok (listLookup logEffEqb s.entries.val k) := by
  unfold Extracted.SandboxControllerCore.store.Store.get
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.entries.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.store.Store.get_loop
        Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
        s k i = ok (listLookup logEffEqb (s.entries.val.drop i.val) k) by
    simpa using this s.entries.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.entries.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.get_loop, loop_unfold,
      Extracted.SandboxControllerCore.store.Store.get_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.store.Store.get_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listLookup_drop_eq logEffEqb s.entries.val k i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      have hMem : (k0, v0) ∈ s.entries.val := hP ▸ List.getElem_mem hi
      have hEq1 : Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq k0 k =
          ok (logEffEqb k0 k) := by
        cases k0; cases k
        unfold Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId.eq
          logEffEqb
        exact cmd_eq_eqb _ _ (hS _ hMem) hK
      cases hb : logEffEqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.get_loop.body
            Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId s k i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1, Extracted.SandboxControllerCore.store.Store.get_loop] at hRec
        simpa only [Bool.false_eq_true, ↓reduceIte] using hRec
      · have hBody : Extracted.SandboxControllerCore.store.Store.get_loop.body
            Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId s k i =
            ok (ControlFlow.done (some v0)) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
        simp only [↓reduceIte]
    · have hGe : s.entries.val.length ≤ i.val := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.get_loop.body, if_neg hLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem store_get_copy_cmd_eq {V : Type}
    (instCopy : core.marker.Copy V)
    (s : Extracted.SandboxControllerCore.store.Store CoreEffectId V) (k : CoreEffectId)
    (hS : ∀ p ∈ s.entries.val, denyAllEff p.1) (hK : denyAllEff k) :
    Extracted.SandboxControllerCore.store.Store.get_copy
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      instCopy s k = ok (listLookup effEqb s.entries.val k) := by
  unfold Extracted.SandboxControllerCore.store.Store.get_copy
  suffices ∀ (fuel : Nat) (i : Std.Usize),
      s.entries.val.length - i.val ≤ fuel →
      Extracted.SandboxControllerCore.store.Store.get_copy_loop
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
        s k i = ok (listLookup effEqb (s.entries.val.drop i.val) k) by
    simpa using this s.entries.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i hFuel
    have hGe : s.entries.val.length ≤ i.val := by omega
    have hNotLt : ¬ (i < alloc.vec.Vec.len s.entries) := by scalar_tac
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop, loop_unfold,
      Extracted.SandboxControllerCore.store.Store.get_copy_loop.body, if_neg hNotLt,
      List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl
  | succ n ih =>
    intro i hFuel
    rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len s.entries
    · have hi : i.val < s.entries.val.length := by scalar_tac
      rw [listLookup_drop_eq effEqb s.entries.val k i.val hi]
      rcases hP : s.entries.val[i.val] with ⟨k0, v0⟩
      have hMem : (k0, v0) ∈ s.entries.val := hP ▸ List.getElem_mem hi
      have hEq1 := eff_id_eq_eqb k0 k (hS _ hMem) hK
      cases hb : effEqb k0 k
      · rcases usize_succ_eq i s.entries.val.length hi (alloc.vec.Vec.property s.entries) with
          ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega)
        rw [hI1, Extracted.SandboxControllerCore.store.Store.get_copy_loop] at hRec
        simpa only [Bool.false_eq_true, ↓reduceIte] using hRec
      · have hBody : Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId s k i =
            ok (ControlFlow.done (some v0)) := by
          unfold Extracted.SandboxControllerCore.store.Store.get_copy_loop.body
          rw [if_pos hLt, vec_index_val s.entries i hi, bind_tc_ok, hP]
          change (do let b ← core.cmp.impls.PartialEqShared.eq Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId k0 k; if b = true then ok (ControlFlow.done (some v0)) else do let i1 ← i + 1#usize; ok (ControlFlow.cont i1)) = _
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
        simp only [↓reduceIte]
    · have hGe : s.entries.val.length ≤ i.val := by scalar_tac
      rw [Extracted.SandboxControllerCore.store.Store.get_copy_loop.body, if_neg hLt,
        List.drop_eq_nil_of_le hGe, std_bind_ok]; rfl

private theorem discharged_false_of_no_rel {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hNR : NoReleasedExec v)
    (id : CoreEffectId) (hId : denyAllEff id) :
    Extracted.SandboxControllerCore.maintenance.released_execution.discharged w id = ok false := by
  unfold Extracted.SandboxControllerCore.maintenance.released_execution.discharged
    Extracted.SandboxControllerCore.model.World.logical_effect
  rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId, hM.logs, bind_tc_ok]
  cases hL : listLookup logEffEqb v.logs id.logical with
  | none => rfl
  | some lr =>
    have : ∀ (l : List (WLogId × WLogRec)), listLookup logEffEqb l id.logical = some lr →
        ∃ k0, (k0, lr) ∈ l := by
      intro l; induction l with
      | nil => intro h; simp [listLookup] at h
      | cons hd tl ih =>
        intro h; cases hd with | mk k0 v0 =>
        dsimp only [listLookup] at h; split at h
        · exact ⟨k0, by simp [Option.some.inj h]⟩
        · rcases ih h with ⟨k1, hk1⟩; exact ⟨k1, by simp [hk1]⟩
    rcases this v.logs hL with ⟨k0, hMem⟩
    have := hNR _ hMem
    dsimp only
    cases hRes : lr.result with
    | none => rfl
    | some ler =>
      cases ler <;> simp_all

private theorem terminal_closed_false_of_no_rel {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hNR : NoReleasedExec v) (sb : CoreSandboxId) :
    Extracted.SandboxControllerCore.maintenance.released_execution.terminal_closed w sb = ok false := by
  unfold Extracted.SandboxControllerCore.maintenance.released_execution.terminal_closed
    Extracted.SandboxControllerCore.model.World.sandbox_record
    Extracted.SandboxControllerCore.model.World.logical_effect
  rw [store_get_eq_lookup _ u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, bind_tc_ok]
  cases hR : listLookup u64Eqb v.sbs sb with
  | none => rfl
  | some rec =>
    dsimp only
    rw [store_get_copy_log_eff_eq _ w.logical_effects { command := .InstallFence sb rec.epoch true }
      (hM.logs ▸ hD.1) (by trivial), hM.logs, bind_tc_ok]
    cases hL : listLookup logEffEqb v.logs { command := .InstallFence sb rec.epoch true } with
    | none => rfl
    | some lr =>
      exact discharged_false_of_no_rel hM hD hNR
        { logical := { command := .InstallFence sb rec.epoch true }, attempt := lr.current_attempt }
        (by trivial)

private theorem outcome_unresolved_eval {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (id : CoreEffectId) (hId : denyAllEff id)
    (st : WEffStatus)
    (hSt : listLookup effEqb v.effs id = some st)
    (hSafe : st = .Committed ∨ ∃ r, st = .Acknowledged (.Succeeded r)) :
    Extracted.SandboxControllerCore.effect.outcome_is_unresolved w id = ok false := by
  unfold Extracted.SandboxControllerCore.effect.outcome_is_unresolved
    Extracted.SandboxControllerCore.model.World.effect_status
  rw [store_get_copy_cmd_eq _ w.effects id (hM.effs ▸ hD.2.2.1) hId, hM.effs, hSt, bind_tc_ok]
  rcases hSafe with rfl | ⟨r, rfl⟩ <;>
    simp [Extracted.SandboxControllerCore.model.EffectStatus.Insts.CoreCmpPartialEqEffectStatus.eq,
      read_discriminant, Extracted.SandboxControllerCore.model.EffectStatus.read_discriminant,
      bind_tc_ok]

private theorem worker_indexed_no_exec_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (sb : CoreSandboxId) (idx : WResIdx)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hAll : ∀ vi ∈ idx.vms.val, ∃ vm,
      listLookup u64Eqb v.vms vi = some vm ∧ vm.status ≠ .Executing) :
    Extracted.SandboxControllerCore.worker.indexed_no_executing_vm w sb = ok true := by
  unfold Extracted.SandboxControllerCore.worker.indexed_no_executing_vm
  rw [res_index_get_ok hM sb idx hIdx, bind_tc_ok]
  suffices ∀ (fuel : Nat) (c : Std.Usize), idx.vms.val.length - c.val ≤ fuel →
      Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop w idx c = ok true by
    simpa using this idx.vms.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro c hF
    have hNotLt : ¬ (c < alloc.vec.Vec.len idx.vms) := by scalar_tac
    rw [Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop, loop_unfold,
      Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop.body, if_neg hNotLt,
      std_bind_ok]
  | succ n ih =>
    intro c hF
    rw [Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop, loop_unfold]
    by_cases hLt : c < alloc.vec.Vec.len idx.vms
    · have hc : c.val < idx.vms.val.length := by scalar_tac
      rcases hAll idx.vms.val[c.val] (List.getElem_mem hc) with ⟨vm, hVm, hNotExec⟩
      rcases usize_succ_eq c idx.vms.val.length hc (alloc.vec.Vec.property idx.vms) with
        ⟨c1, hAdd, hC1⟩
      have hBody : Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop.body w idx c =
          ok (ControlFlow.cont c1) := by
        unfold Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop.body
        rw [if_pos hLt, vec_index_val idx.vms c hc, bind_tc_ok,
          store_get_eq_lookup _ u64Eqb u64_id_eq_vm w.vms _, hM.vms, hVm, bind_tc_ok]
        dsimp only
        rw [vm_status_eq_eqb vm.status .Executing, bind_tc_ok,
          if_neg (by cases h : vm.status <;> simp_all [vmStatusEqb]), hAdd, bind_tc_ok]
      rw [hBody, std_bind_ok]
      have hRec := ih c1 (by omega)
      rw [Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop] at hRec
      exact hRec
    · rw [Extracted.SandboxControllerCore.worker.indexed_no_executing_vm_loop.body, if_neg hLt,
        std_bind_ok]

private theorem pub_indexed_vms_closed_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (sb : CoreSandboxId) (idx : WResIdx)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hAll : ∀ vi ∈ idx.vms.val, ∃ vm,
      listLookup u64Eqb v.vms vi = some vm ∧ (vm.status = .Stopped ∨ vm.status = .Reclaimed)) :
    Extracted.SandboxControllerCore.publication.indexed_vms_closed w sb = ok true := by
  unfold Extracted.SandboxControllerCore.publication.indexed_vms_closed
  rw [res_index_get_ok hM sb idx hIdx, bind_tc_ok]
  suffices ∀ (fuel : Nat) (c : Std.Usize), idx.vms.val.length - c.val ≤ fuel →
      Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop w idx c = ok true by
    simpa using this idx.vms.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro c hF
    have hNotLt : ¬ (c < alloc.vec.Vec.len idx.vms) := by scalar_tac
    rw [Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop, loop_unfold,
      Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop.body, if_neg hNotLt,
      std_bind_ok]
  | succ n ih =>
    intro c hF
    rw [Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop, loop_unfold]
    by_cases hLt : c < alloc.vec.Vec.len idx.vms
    · have hc : c.val < idx.vms.val.length := by scalar_tac
      rcases hAll idx.vms.val[c.val] (List.getElem_mem hc) with ⟨vm, hVm, hSt⟩
      rcases usize_succ_eq c idx.vms.val.length hc (alloc.vec.Vec.property idx.vms) with
        ⟨c1, hAdd, hC1⟩
      have hBody : Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop.body w idx c =
          ok (ControlFlow.cont c1) := by
        unfold Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop.body
        rw [if_pos hLt, vec_index_val idx.vms c hc, bind_tc_ok,
          store_get_eq_lookup _ u64Eqb u64_id_eq_vm w.vms _, hM.vms, hVm, bind_tc_ok]
        dsimp only
        rcases hSt with hSt | hSt <;> rw [hSt] <;>
          simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            vm_status_eq_eqb, vmStatusEqb, bind_tc_ok, hAdd]
      rw [hBody, std_bind_ok]
      have hRec := ih c1 (by omega)
      rw [Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop] at hRec
      exact hRec
    · rw [Extracted.SandboxControllerCore.publication.indexed_vms_closed_loop.body, if_neg hLt,
        std_bind_ok]

private theorem pub_indexed_slots_closed_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (sb : CoreSandboxId) (idx : WResIdx)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hAll : ∀ si ∈ idx.slots.val, ∃ sl,
      listLookup u64Eqb v.slots si = some sl ∧ sl.active = false) :
    Extracted.SandboxControllerCore.publication.indexed_slots_closed w sb = ok true := by
  unfold Extracted.SandboxControllerCore.publication.indexed_slots_closed
  rw [res_index_get_ok hM sb idx hIdx, bind_tc_ok]
  suffices ∀ (fuel : Nat) (c : Std.Usize), idx.slots.val.length - c.val ≤ fuel →
      Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop w idx c = ok true by
    simpa using this idx.slots.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro c hF
    have hNotLt : ¬ (c < alloc.vec.Vec.len idx.slots) := by scalar_tac
    rw [Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop, loop_unfold,
      Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop.body, if_neg hNotLt,
      std_bind_ok]
  | succ n ih =>
    intro c hF
    rw [Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop, loop_unfold]
    by_cases hLt : c < alloc.vec.Vec.len idx.slots
    · have hc : c.val < idx.slots.val.length := by scalar_tac
      rcases hAll idx.slots.val[c.val] (List.getElem_mem hc) with ⟨sl, hSl, hAct⟩
      rcases usize_succ_eq c idx.slots.val.length hc (alloc.vec.Vec.property idx.slots) with
        ⟨c1, hAdd, hC1⟩
      have hBody : Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop.body w idx c =
          ok (ControlFlow.cont c1) := by
        unfold Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop.body
        rw [if_pos hLt, vec_index_val idx.slots c hc, bind_tc_ok,
          store_get_eq_lookup _ u64Eqb u64_id_eq_slot w.net_slots _, hM.slots, hSl, bind_tc_ok]
        dsimp only
        rw [hAct, if_neg Bool.false_ne_true, hAdd, bind_tc_ok]
      rw [hBody, std_bind_ok]
      have hRec := ih c1 (by omega)
      rw [Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop] at hRec
      exact hRec
    · rw [Extracted.SandboxControllerCore.publication.indexed_slots_closed_loop.body, if_neg hLt,
        std_bind_ok]

private theorem pub_no_unresolved_effects_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (sb : CoreSandboxId)
    (hAll : ∀ ei ∈ v.effKeys, wCmdSb ei.logical.command = sb →
      ∃ st, listLookup effEqb v.effs ei = some st ∧
        (st = .Committed ∨ ∃ r, st = .Acknowledged (.Succeeded r))) :
    Extracted.SandboxControllerCore.publication.no_unresolved_effects w sb = ok true := by
  unfold Extracted.SandboxControllerCore.publication.no_unresolved_effects
  suffices ∀ (fuel : Nat) (c : Std.Usize), w.effect_keys.val.length - c.val ≤ fuel →
      Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop w sb c = ok true by
    simpa using this w.effect_keys.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro c hF
    have hNotLt : ¬ (c < alloc.vec.Vec.len w.effect_keys) := by scalar_tac
    rw [Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop, loop_unfold,
      Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop.body, if_neg hNotLt,
      std_bind_ok]
  | succ n ih =>
    intro c hF
    rw [Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop, loop_unfold]
    by_cases hLt : c < alloc.vec.Vec.len w.effect_keys
    · have hc : c.val < w.effect_keys.val.length := by scalar_tac
      have hMem : w.effect_keys.val[c.val] ∈ v.effKeys := hM.effKeys ▸ List.getElem_mem hc
      rcases usize_succ_eq c w.effect_keys.val.length hc (alloc.vec.Vec.property w.effect_keys) with
        ⟨c1, hAdd, hC1⟩
      have hSbEq : ∀ (cmd : WCmd),
          Extracted.SandboxControllerCore.model.Command.sandbox cmd = ok (wCmdSb cmd) := by
        intro cmd; cases cmd <;> rfl
      have hBody : Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop.body w sb c =
          ok (ControlFlow.cont c1) := by
        unfold Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop.body
        rw [if_pos hLt, vec_index_val w.effect_keys c hc, bind_tc_ok, eff_cmd_eq, bind_tc_ok,
          hSbEq, bind_tc_ok, u64_id_eq_sb, bind_tc_ok]
        by_cases hEqSb : wCmdSb w.effect_keys.val[c.val].logical.command = sb
        · simp only [u64Eqb, hEqSb, decide_true, ↓reduceIte]
          rcases hAll _ hMem hEqSb with ⟨st, hSt, hSafe⟩
          rw [outcome_unresolved_eval hM hD _ (hD.2.1 _ hMem) st hSt hSafe, bind_tc_ok,
            if_neg Bool.false_ne_true, hAdd, bind_tc_ok]
        · simp only [u64Eqb, hEqSb, decide_false, Bool.false_eq_true, ↓reduceIte, hAdd, bind_tc_ok]
      rw [hBody, std_bind_ok]
      have hRec := ih c1 (by omega)
      rw [Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop] at hRec
      exact hRec
    · rw [Extracted.SandboxControllerCore.publication.no_unresolved_effects_loop.body, if_neg hLt,
        std_bind_ok]

private theorem pub_vm_has_stop_receipt_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (sb : CoreSandboxId) (gen : Std.U64)
    (vm : CoreVmId) (i : Nat) (hi : i < v.effKeys.length)
    (hPre : ∀ j (hj : j < i),
      Extracted.SandboxControllerCore.publication.stop_receipt_candidate
        w sb gen vm v.effKeys[j] = ok false)
    (hHit : Extracted.SandboxControllerCore.publication.stop_receipt_candidate
      w sb gen vm v.effKeys[i] = ok true) :
    Extracted.SandboxControllerCore.publication.vm_has_stop_receipt w sb gen vm = ok true := by
  unfold Extracted.SandboxControllerCore.publication.vm_has_stop_receipt
  suffices ∀ (fuel : Nat) (c : Std.Usize), c.val ≤ i → i - c.val ≤ fuel →
      Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop w sb gen vm c = ok true by
    simpa using this i 0#usize (Nat.zero_le _) (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro c hLe hF
    have hEqI : c.val = i := by omega
    have hc : c.val < w.effect_keys.val.length := by rw [hM.effKeys, hEqI]; exact hi
    have hLt : c < alloc.vec.Vec.len w.effect_keys := by scalar_tac
    rw [Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop, loop_unfold]
    have hElem : w.effect_keys.val[c.val]'hc = v.effKeys[i]'hi := by simp [hM.effKeys, hEqI]
    have hBody : Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop.body w sb gen vm c =
        ok (ControlFlow.done true) := by
      unfold Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop.body
      rw [if_pos hLt, vec_index_val w.effect_keys c hc, bind_tc_ok, hElem, hHit, bind_tc_ok,
        if_pos rfl]
    rw [hBody, std_bind_ok]
  | succ n ih =>
    intro c hLe hF
    have hc : c.val < w.effect_keys.val.length := by rw [hM.effKeys]; omega
    have hLt : c < alloc.vec.Vec.len w.effect_keys := by scalar_tac
    rw [Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop, loop_unfold]
    by_cases hEqI : c.val = i
    · have hElem : w.effect_keys.val[c.val]'hc = v.effKeys[i]'hi := by simp [hM.effKeys, hEqI]
      have hBody : Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop.body w sb gen vm c =
          ok (ControlFlow.done true) := by
        unfold Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop.body
        rw [if_pos hLt, vec_index_val w.effect_keys c hc, bind_tc_ok, hElem, hHit, bind_tc_ok,
          if_pos rfl]
      rw [hBody, std_bind_ok]
    · have hcLtI : c.val < i := by omega
      rcases usize_succ_eq c w.effect_keys.val.length hc (alloc.vec.Vec.property w.effect_keys) with
        ⟨c1, hAdd, hC1⟩
      have hElem : w.effect_keys.val[c.val]'hc = v.effKeys[c.val]'(by omega) := by simp [hM.effKeys]
      have hBody : Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop.body w sb gen vm c =
          ok (ControlFlow.cont c1) := by
        unfold Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop.body
        rw [if_pos hLt, vec_index_val w.effect_keys c hc, bind_tc_ok, hElem,
          hPre c.val hcLtI, bind_tc_ok, if_neg Bool.false_ne_true, hAdd, bind_tc_ok]
      rw [hBody, std_bind_ok]
      have hRec := ih c1 (by omega) (by omega)
      rw [Extracted.SandboxControllerCore.publication.vm_has_stop_receipt_loop] at hRec
      exact hRec

private theorem pub_indexed_stops_succeeded_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (sb : CoreSandboxId) (idx : WResIdx)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hAll : ∀ vi ∈ idx.vms.val, ∃ vm,
      listLookup u64Eqb v.vms vi = some vm ∧
      Extracted.SandboxControllerCore.publication.vm_has_stop_receipt w sb vm.generation vi = ok true) :
    Extracted.SandboxControllerCore.publication.indexed_stops_succeeded w sb = ok true := by
  unfold Extracted.SandboxControllerCore.publication.indexed_stops_succeeded
  rw [res_index_get_ok hM sb idx hIdx, bind_tc_ok]
  suffices ∀ (fuel : Nat) (c : Std.Usize), idx.vms.val.length - c.val ≤ fuel →
      Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop w sb idx c = ok true by
    simpa using this idx.vms.val.length 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro c hF
    have hNotLt : ¬ (c < alloc.vec.Vec.len idx.vms) := by scalar_tac
    rw [Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop, loop_unfold,
      Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop.body, if_neg hNotLt,
      std_bind_ok]
  | succ n ih =>
    intro c hF
    rw [Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop, loop_unfold]
    by_cases hLt : c < alloc.vec.Vec.len idx.vms
    · have hc : c.val < idx.vms.val.length := by scalar_tac
      rcases hAll idx.vms.val[c.val] (List.getElem_mem hc) with ⟨vm, hVm, hStop⟩
      rcases usize_succ_eq c idx.vms.val.length hc (alloc.vec.Vec.property idx.vms) with
        ⟨c1, hAdd, hC1⟩
      have hBody : Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop.body w sb idx c =
          ok (ControlFlow.cont c1) := by
        unfold Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop.body
        rw [if_pos hLt, vec_index_val idx.vms c hc, bind_tc_ok,
          store_get_eq_lookup _ u64Eqb u64_id_eq_vm w.vms _, hM.vms, hVm, bind_tc_ok]
        dsimp only
        rw [hStop, bind_tc_ok, if_pos rfl, hAdd, bind_tc_ok]
      rw [hBody, std_bind_ok]
      have hRec := ih c1 (by omega)
      rw [Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop] at hRec
      exact hRec
    · rw [Extracted.SandboxControllerCore.publication.indexed_stops_succeeded_loop.body, if_neg hLt,
        std_bind_ok]

private theorem effect_succeeded_eval {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v)
    (cmd : Extracted.SandboxControllerCore.model.Command) (hCmd : denyAllCmd cmd)
    (lRec : Extracted.SandboxControllerCore.model.LogicalEffectRecord)
    (hLog : listLookup logEffEqb v.logs { command := cmd } = some lRec)
    (r : Extracted.SandboxControllerCore.ids.ResultDigest)
    (hEff : listLookup effEqb v.effs { logical := { command := cmd }, attempt := lRec.current_attempt } =
      some (.Acknowledged (.Succeeded r))) :
    Extracted.SandboxControllerCore.effect.effect_succeeded_check w cmd = ok true := by
  unfold Extracted.SandboxControllerCore.effect.effect_succeeded_check
  rw [cmd_clone_eq cmd hCmd, bind_tc_ok,
    store_get_copy_log_eff_eq _ w.logical_effects { command := cmd } (hM.logs ▸ hD.1) hCmd,
    hM.logs, hLog, bind_tc_ok]
  dsimp only
  rw [bind_tc_ok, store_get_cmd_eq w.effects _ (hM.effs ▸ hD.2.2.1) (by simpa [denyAllEff] using hCmd),
    hM.effs, hEff, bind_tc_ok]

private theorem cmd_sandbox_eq (c : WCmd) :
    Extracted.SandboxControllerCore.model.Command.sandbox c = ok (wCmdSb c) := by
  cases c <;> rfl

private theorem cmd_epoch_eq (c : WCmd) :
    Extracted.SandboxControllerCore.model.Command.epoch c = ok (wCmdEp c) := by
  cases c <;> rfl

private theorem eval_inferred_origin_op {w : CoreWorld} {sbs : List (CoreSandboxId × CoreSandboxRecord)}
    (hSbs : w.sandboxes.entries.val = sbs) (cmd : WCmd)
    (ep : Std.U64) (hEp : wCmdEp cmd = some ep)
    (rec : CoreSandboxRecord) (hRec : listLookup u64Eqb sbs (wCmdSb cmd) = some rec)
    (op : CoreOperation) (hOp : rec.current_operation = some op) (hOpEp : op.epoch = ep) :
    Extracted.SandboxControllerCore.transition.inferred_effect_origin w cmd =
      ok (.Operation { sandbox := wCmdSb cmd, operation := op.id }) := by
  unfold Extracted.SandboxControllerCore.transition.inferred_effect_origin
  rw [cmd_sandbox_eq, bind_tc_ok, cmd_epoch_eq, bind_tc_ok, hEp,
    store_get_eq_lookup _ u64Eqb u64_id_eq_sb w.sandboxes _, hSbs, hRec, bind_tc_ok]
  dsimp only
  rw [hOp]
  dsimp only
  rw [hOpEp]
  simp [Extracted.SandboxControllerCore.transition.operation_key, bind_tc_ok]

private theorem eval_enqueue_fresh {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (cmd : WCmd) (hCmd : denyAllCmd cmd)
    (ep : Std.U64) (hEp : wCmdEp cmd = some ep)
    (rec : CoreSandboxRecord) (hRec : listLookup u64Eqb v.sbs (wCmdSb cmd) = some rec)
    (op : CoreOperation) (hOp : rec.current_operation = some op) (hOpEp : op.epoch = ep)
    (hFreshE : listLookup effEqb v.effs { logical := { command := cmd }, attempt := 0#u64 } = none)
    (hFreshL : listLookup logEffEqb v.logs { command := cmd } = none) :
    ∃ w1 : CoreWorld,
      Extracted.SandboxControllerCore.transition.enqueue w cmd = ok w1 ∧
      Matches w1
        { v with
          logs := listPut logEffEqb v.logs { command := cmd }
            { origin := .Operation { sandbox := wCmdSb cmd, operation := op.id }
              current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
          effKeys := listInsertUnique effEqb v.effKeys { logical := { command := cmd }, attempt := 0#u64 }
          effs := listPut effEqb v.effs { logical := { command := cmd }, attempt := 0#u64 } .Committed
          inflight := listInsertUnique effEqb v.inflight { logical := { command := cmd }, attempt := 0#u64 } } := by
  let id : CoreEffectId := { logical := { command := cmd }, attempt := 0#u64 }
  have hCapE : w.effects.entries.val.length < Usize.max := by
    rw [hM.effs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  have hCapK : w.effect_keys.val.length < Usize.max := by
    rw [hM.effKeys]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.1; omega)
  have hCapL : w.logical_effects.entries.val.length < Usize.max := by
    rw [hM.logs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.1; omega)
  have hCapI : w.inflight.val.length < Usize.max := by
    rw [hM.inflight]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.2.2; omega)
  have hContainsE : Extracted.SandboxControllerCore.store.Store.contains_key
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId w.effects id = ok false := by
    unfold Extracted.SandboxControllerCore.store.Store.contains_key
    rw [store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) hCmd, hM.effs, hFreshE, bind_tc_ok]; rfl
  have hContainsL : Extracted.SandboxControllerCore.store.Store.contains_key
      Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
      w.logical_effects { command := cmd } = ok false := by
    unfold Extracted.SandboxControllerCore.store.Store.contains_key
    rw [store_get_log_eff_eq w.logical_effects { command := cmd } (hM.logs ▸ hD.1) hCmd,
      hM.logs, hFreshL, bind_tc_ok]; rfl
  rcases store_put_eff_eq w.effects id .Committed (hM.effs ▸ hD.2.2.1) hCmd hCapE with
    ⟨sEff, hPutE, hEffVal⟩
  rcases trans_insert_unique_eff_eq w.effect_keys id (hM.effKeys ▸ hD.2.1) hCmd hCapK with
    ⟨vKeys, hInsK, hKeysVal⟩
  rcases store_put_log_eff_eq w.logical_effects { command := cmd }
      { origin := .Operation { sandbox := wCmdSb cmd, operation := op.id }
        current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
      (hM.logs ▸ hD.1) hCmd hCapL with ⟨sLog, hPutL, hLogVal⟩
  rcases trans_insert_unique_eff_eq w.inflight id (hM.inflight ▸ hD.2.2.2) hCmd hCapI with
    ⟨vInf, hInsI, hInfVal⟩
  have hOrig : Extracted.SandboxControllerCore.transition.inferred_effect_origin
      { w with effect_keys := vKeys, effects := sEff } cmd =
      ok (.Operation { sandbox := wCmdSb cmd, operation := op.id }) :=
    eval_inferred_origin_op hM.sbs cmd ep hEp rec hRec op hOp hOpEp
  have hCommit : Extracted.SandboxControllerCore.transition.commit_effect w cmd =
      ok { w with logical_effects := sLog, effect_keys := vKeys, effects := sEff } := by
    unfold Extracted.SandboxControllerCore.transition.commit_effect
    rw [cmd_clone_eq cmd hCmd, bind_tc_ok, eff_initial_eq cmd, bind_tc_ok, hContainsE, bind_tc_ok,
      if_neg Bool.false_ne_true, effect_id_clone_eq id, bind_tc_ok, hPutE, bind_tc_ok,
      hInsK, bind_tc_ok, hContainsL, bind_tc_ok, if_neg Bool.false_ne_true, hOrig, bind_tc_ok,
      show Extracted.SandboxControllerCore.transition.DEFAULT_RETRY_LIMIT = 3#u64 from by
        unfold Extracted.SandboxControllerCore.transition.DEFAULT_RETRY_LIMIT; rfl,
      hPutL, bind_tc_ok]
  refine ⟨{ w with logical_effects := sLog, effect_keys := vKeys, effects := sEff, inflight := vInf },
    ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.transition.enqueue
    rw [cmd_clone_eq cmd hCmd, bind_tc_ok, eff_initial_eq cmd, bind_tc_ok, hCommit, bind_tc_ok,
      hInsI, bind_tc_ok]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hM.plans, hM.idxs, hLogVal.trans (by rw [hM.logs]), hKeysVal.trans (by rw [hM.effKeys]),
      hEffVal.trans (by rw [hM.effs]), hInfVal.trans (by rw [hM.inflight]),
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_current_capture_none_of_not_pause {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (hNotPause : ∀ op, rec.current_operation = some op → op.kind ≠ .Pause ∨ op.epoch ≠ rec.epoch) :
    Extracted.SandboxControllerCore.transition.current_capture w sb rec = ok none := by
  unfold Extracted.SandboxControllerCore.transition.current_capture
  cases hOp : rec.current_operation with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      bind_tc_ok]
  | some op =>
    rcases hNotPause op hOp with hK | hE
    · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
        Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        read_discriminant, Extracted.SandboxControllerCore.model.OperationKind.read_discriminant]
      cases hKind : op.kind <;> simp_all
    · cases hKind : op.kind <;> simp_all [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
        Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        read_discriminant, Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
        bind_tc_ok]

private theorem eval_current_capture_some {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (sb : CoreSandboxId) (rec : CoreSandboxRecord)
    (op : CoreOperation) (hOp : rec.current_operation = some op)
    (hKind : op.kind = .Pause) (hEp : op.epoch = rec.epoch)
    (plan : WPlan)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hKey : plan.key = { sandbox := sb, operation := op.id })
    (hPEp : plan.epoch = rec.epoch) (hPGen : plan.generation = rec.generation) :
    Extracted.SandboxControllerCore.transition.current_capture w sb rec = ok plan.capture := by
  unfold Extracted.SandboxControllerCore.transition.current_capture
  rw [hOp]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, hKind, hEp,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
    Extracted.SandboxControllerCore.transition.operation_key,
    read_discriminant, Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
    ↓reduceIte, beq_self_eq_true, decide_true]
  rw [store_get_eq_lookup _ opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan,
    bind_tc_ok]
  simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, op_key_eq_eqb, opKeyEqb,
    hKey, hPEp, hPGen, bind_tc_ok]

private theorem eval_store_new_operation {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hS : SmallView v) (sb : CoreSandboxId) (op : CoreOperation)
    (inp : Extracted.SandboxControllerCore.model.OperationInput)
    (idx : WResIdx) (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (plan : WPlan)
    (hPlanDef : Extracted.SandboxControllerCore.transition.initial_operation_plan w sb op inp =
      ok plan) :
    ∃ w1 : CoreWorld,
      Extracted.SandboxControllerCore.transition.store_new_operation w sb op inp = ok w1 ∧
      Matches w1
        { v with
          ops := listPut opKeyEqb v.ops { sandbox := sb, operation := op.id }
            { sandbox := sb, operation := op, input := inp, result := none }
          plans := listPut opKeyEqb v.plans { sandbox := sb, operation := op.id } plan } := by
  have hCapO : w.operations.entries.val.length < Usize.max := by
    rw [hM.ops]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.1; omega)
  have hCapP : w.operation_plans.entries.val.length < Usize.max := by
    rw [hM.plans]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.1; omega)
  let key : WOpKey := { sandbox := sb, operation := op.id }
  let led : Extracted.SandboxControllerCore.model.OperationLedgerRecord :=
    { sandbox := sb, operation := op, input := inp, result := none }
  rcases store_put_eq_listPut
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations key led hCapO with
    ⟨sOp, hPutO, hOpVal⟩
  rcases store_put_eq_listPut
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key plan hCapP with
    ⟨sPl, hPutP, hPlVal⟩
  refine ⟨{ w with operations := sOp, operation_plans := sPl }, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.transition.store_new_operation
    rw [show Extracted.SandboxControllerCore.transition.operation_key sb op.id = ok key from rfl,
      bind_tc_ok, hPlanDef, bind_tc_ok, hPutO, bind_tc_ok, hPutP, bind_tc_ok]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences,
      hOpVal.trans (by rw [hM.ops]), hPlVal.trans (by rw [hM.plans]),
      hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_revoke_capture_exact {w wNext : CoreWorld} {v vNext : WorldView}
    (hM : Matches w v) (hMN : Matches wNext vNext) (hS : SmallView v) (hSN : SmallView vNext)
    (sb : CoreSandboxId) :
    ∃ plansOut : List (WOpKey × WPlan),
      plansOut = v.plans.foldl (fun acc (p : WOpKey × WPlan) =>
        if p.1.sandbox = sb && p.2.capture.isSome then
          listPut opKeyEqb acc p.1
            { p.2 with capture := p.2.capture.map (fun h => { h with eligibility := .Revoked }) }
        else acc) vNext.plans ∧
      ∃ w1 : CoreWorld,
        Extracted.SandboxControllerCore.transition.revoke_capture_eligibility w wNext sb = ok w1 ∧
        Matches w1 { vNext with plans := plansOut } := by
  let stepFn := fun (acc : List (WOpKey × WPlan))
      (p : WOpKey × WPlan) =>
    if p.1.sandbox = sb && p.2.capture.isSome then
      listPut opKeyEqb acc p.1
        { p.2 with capture := p.2.capture.map (fun h => { h with eligibility := .Revoked }) }
    else acc
  suffices ∀ (fuel : Nat) (iter : core.slice.iter.Iter (WOpKey × WPlan))
      (cur : CoreWorld) (curPlans : List (WOpKey × WPlan)),
      iter.i ≤ iter.slice.val.length →
      iter.slice.val.length - iter.i ≤ fuel →
      Matches cur { vNext with plans := curPlans } →
      curPlans.length + (iter.slice.val.length - iter.i) ≤ 32 →
      ∃ w1 : CoreWorld,
        Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop iter cur sb = ok w1 ∧
        Matches w1 { vNext with plans := (iter.slice.val.drop iter.i).foldl stepFn curPlans } by
    refine ⟨v.plans.foldl stepFn vNext.plans, rfl, ?_⟩
    unfold Extracted.SandboxControllerCore.transition.revoke_capture_eligibility
    simp only [Extracted.SandboxControllerCore.store.Store.impl.entries,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    rcases this w.operation_plans.entries.val.length
        { slice := alloc.vec.Vec.deref w.operation_plans.entries, i := 0 } wNext vNext.plans
        (Nat.zero_le _) (by simp [alloc.vec.Vec.deref]) hMN
        (by
          have h1 : vNext.plans.length ≤ 8 := hSN.2.2.2.2.2.2.2.1
          have h2 : (alloc.vec.Vec.deref w.operation_plans.entries).val.length =
              w.operation_plans.entries.val.length := by
            simp [alloc.vec.Vec.deref]
          have h3 : w.operation_plans.entries.val.length ≤ 8 := by
            rw [hM.plans]; exact hS.2.2.2.2.2.2.2.1
          change vNext.plans.length + ((alloc.vec.Vec.deref w.operation_plans.entries).val.length - 0) ≤ 32
          omega) with ⟨w1, hLoop, hM1⟩
    exact ⟨w1, by simpa using hLoop, by
      have hV : (alloc.vec.Vec.deref w.operation_plans.entries).val = v.plans := by
        simpa [alloc.vec.Vec.deref] using hM.plans
      simpa only [List.drop_zero, hV] using hM1⟩
  intro fuel
  induction fuel with
  | zero =>
    intro iter cur curPlans hLe hF hMC hLen
    have hEq : iter.i = iter.slice.val.length := by omega
    have hNotLt : ¬ (iter.i < iter.slice.len) := by change ¬ iter.i < iter.slice.val.length; omega
    refine ⟨cur, ?_, ?_⟩
    · rw [Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop, loop_unfold]
      have hBody : Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
          sb iter cur = ok (ControlFlow.done cur) := by
        unfold Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
          core.slice.iter.IteratorSliceIter.next
        simp only [dif_neg hNotLt, bind_tc_ok]
        rfl
      dsimp only
      rw [hBody, std_bind_ok]
    · simpa [hEq, List.drop_length] using hMC
  | succ n ih =>
    intro iter cur curPlans hLe hF hMC hLen
    rw [Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop, loop_unfold]
    dsimp only
    by_cases hLt : iter.i < iter.slice.len
    · have hi : iter.i < iter.slice.val.length := hLt
      let iter1 : core.slice.iter.Iter (WOpKey × WPlan) :=
        { slice := iter.slice, i := iter.i + 1 }
      have hNext : core.slice.iter.IteratorSliceIter.next iter =
          ok (some iter.slice.val[iter.i], iter1) := by
        unfold core.slice.iter.IteratorSliceIter.next
        simp only [hLt, ↓reduceDIte]
        rfl
      have hDrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
        List.drop_eq_getElem_cons hi
      rcases hPair : iter.slice.val[iter.i] with ⟨key, stored⟩
      by_cases hCond : key.sandbox = sb ∧ stored.capture.isSome = true
      · rcases hCond with ⟨hSb, hSome⟩
        have hCapP : cur.operation_plans.entries.val.length < Usize.max := by
          have hLe32 : curPlans.length ≤ 32 := Nat.le_trans (Nat.le_add_right _ _) hLen
          rw [hMC.plans]; exact lt_usize_max_of_le_64 (Nat.le_trans hLe32 (by decide))
        let newPlan : WPlan :=
          { stored with capture := stored.capture.map (fun h => { h with eligibility := .Revoked }) }
        rcases store_put_eq_listPut
            Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
            opKeyEqb op_key_eq_eqb cur.operation_plans key newPlan hCapP with
          ⟨sPl, hPutP, hPlVal⟩
        have hTermOpt :
            (match stored.capture with
              | none => ok none
              | some handoff => do
                let ch ← Extracted.SandboxControllerCore.capture.CaptureHandoff.terminate handoff
                ok (some ch)) = ok (stored.capture.map (fun h => { h with eligibility := .Revoked })) := by
          cases hc : stored.capture with
          | none => simp [hc] at hSome
          | some h =>
            simp [Extracted.SandboxControllerCore.capture.CaptureHandoff.terminate, bind_tc_ok]
        have hBody : Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
            sb iter cur = ok (ControlFlow.cont (iter1, { cur with operation_plans := sPl })) := by
          unfold Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
          rw [hNext, bind_tc_ok, hPair]
          simp only [u64_id_eq_sb, u64Eqb, hSb, decide_true, ↓reduceIte, bind_tc_ok,
            core.option.Option.is_some, op_plan_clone_eq, hTermOpt, hPutP]
          cases hc : stored.capture <;> simp_all [newPlan]
        rw [hBody, std_bind_ok]
        have hM' : Matches { cur with operation_plans := sPl }
            { vNext with plans := listPut opKeyEqb curPlans key newPlan } :=
          ⟨hMC.maint, hMC.sbs, hMC.vms, hMC.snaps, hMC.slots, hMC.fpols, hMC.fences, hMC.ops,
            hPlVal.trans (by rw [hMC.plans]), hMC.idxs, hMC.logs, hMC.effKeys, hMC.effs,
            hMC.inflight, hMC.nvm, hMC.nsl, hMC.nsnap, hMC.nman, hMC.up, hMC.fsEmpty⟩
        have hLen' : (listPut opKeyEqb curPlans key newPlan).length + (iter1.slice.val.length - iter1.i) ≤ 32 := by
          have := listPut_length_le opKeyEqb curPlans key newPlan
          dsimp only [iter1]; omega
        rcases ih iter1 { cur with operation_plans := sPl }
            (listPut opKeyEqb curPlans key newPlan) (by dsimp [iter1]; omega) (by dsimp [iter1]; omega)
            hM' hLen' with ⟨w1, hRec, hM1⟩
        rw [Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop] at hRec
        refine ⟨w1, hRec, ?_⟩
        rw [hDrop, hPair, List.foldl_cons]
        simpa [stepFn, hSb, hSome, newPlan, iter1] using hM1
      · have hBody : Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
            sb iter cur = ok (ControlFlow.cont (iter1, cur)) := by
          unfold Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
          rw [hNext, bind_tc_ok, hPair]
          simp only [u64_id_eq_sb, u64Eqb, bind_tc_ok, core.option.Option.is_some]
          by_cases hSb : key.sandbox = sb
          · have hNotSome : ¬ (stored.capture.isSome = true) := fun h => hCond ⟨hSb, h⟩
            cases hc : stored.capture <;> simp_all
          · simp [hSb]
        rw [hBody, std_bind_ok]
        have hLen' : curPlans.length + (iter1.slice.val.length - iter1.i) ≤ 32 := by
          dsimp only [iter1]; omega
        rcases ih iter1 cur curPlans (by dsimp [iter1]; omega) (by dsimp [iter1]; omega) hMC hLen' with
          ⟨w1, hRec, hM1⟩
        rw [Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop] at hRec
        refine ⟨w1, hRec, ?_⟩
        rw [hDrop, hPair, List.foldl_cons]
        have hFn : stepFn curPlans (key, stored) = curPlans := by
          dsimp only [stepFn]; by_cases hSb : key.sandbox = sb
          · have hNotSome : ¬ (stored.capture.isSome = true) := fun h => hCond ⟨hSb, h⟩
            simp [hSb, hNotSome]
          · simp [hSb]
        rw [hFn]; exact hM1
    · have hEq : iter.i = iter.slice.val.length := by change ¬ iter.i < iter.slice.val.length at hLt; omega
      refine ⟨cur, ?_, ?_⟩
      · have hBody : Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
            sb iter cur = ok (ControlFlow.done cur) := by
          unfold Extracted.SandboxControllerCore.transition.revoke_capture_eligibility_loop.body
            core.slice.iter.IteratorSliceIter.next
          simp only [dif_neg hLt, bind_tc_ok]
          rfl
        rw [hBody, std_bind_ok]
      · simpa [hEq, List.drop_length] using hMC

private theorem eval_dispatch_non_commit_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (id : CoreEffectId) (hId : denyAllEff id)
    (hUp : v.up = true)
    (hNotStop : ∀ s e g vm, id.logical.command ≠ .StopVm s e g vm)
    (hNotCommit : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m)
    (hSt : listLookup effEqb v.effs id = some .Committed)
    (hNoRev : Extracted.SandboxControllerCore.effect.startup_dispatch_revoked w id.logical.command = ok false)
    (hCapOk : Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed w id = ok true)
    (hNR : NoReleasedExec v) :
    ∃ dec : CoreEffectDecision,
      Extracted.SandboxControllerCore.effect.handle_effect w (.Dispatch id) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with effs := listPut effEqb v.effs id .Dispatched } := by
  have hCapE : w.effects.entries.val.length < Usize.max := by
    rw [hM.effs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  rcases store_put_eff_eq w.effects id .Dispatched (hM.effs ▸ hD.2.2.1) hId hCapE with
    ⟨sEff, hPutE, hEffVal⟩
  have hDisp : Extracted.SandboxControllerCore.effect.dispatch_effect w id =
      ok { w with effects := sEff } := by
    unfold Extracted.SandboxControllerCore.effect.dispatch_effect
    rw [world_clone_eq, bind_tc_ok, eff_cmd_eq, bind_tc_ok, cmd_clone_eq _ hId, bind_tc_ok, hPutE, bind_tc_ok]
    cases hc : id.logical.command
    all_goals try rfl
    exact absurd hc (hNotCommit _ _ _ _ _)
  have hElig : Extracted.SandboxControllerCore.effect.dispatch_eligible w id =
      ok (core.result.Result.Ok { event := .DispatchEffect id, next := { w with effects := sEff } }) := by
    have hUpW : w.controller_up = true := hM.up.trans hUp
    unfold Extracted.SandboxControllerCore.effect.dispatch_eligible
    rw [if_pos hUpW,
      store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) hId, hM.effs, hSt, bind_tc_ok,
      eff_cmd_eq, bind_tc_ok, hNoRev, bind_tc_ok, if_neg Bool.false_ne_true,
      hCapOk, bind_tc_ok, if_pos rfl, effect_id_clone_eq id, bind_tc_ok,
      hDisp, bind_tc_ok]
  refine ⟨{ event := .DispatchEffect id, next := { w with effects := sEff } }, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.effect.handle_effect
      Extracted.SandboxControllerCore.effect.handle_effect_dispatch
      Extracted.SandboxControllerCore.effect.dispatch_stop
    dsimp only
    rw [eff_cmd_eq, bind_tc_ok]
    cases hc : id.logical.command
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · exact absurd hc (hNotStop _ _ _ _)
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
    · simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]; exact hElig
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hM.plans, hM.idxs, hM.logs, hM.effKeys, hEffVal.trans (by rw [hM.effs]),
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_dispatch_stop_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (id : CoreEffectId) (hId : denyAllEff id) (hUp : v.up = true)
    (s : CoreSandboxId) (e g : Std.U64) (vm : CoreVmId)
    (hCmd : id.logical.command = .StopVm s e g vm)
    (hSt : listLookup effEqb v.effs id = some .Committed) :
    ∃ dec : CoreEffectDecision,
      Extracted.SandboxControllerCore.effect.handle_effect w (.Dispatch id) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with effs := listPut effEqb v.effs id .Dispatched } := by
  have hCapE : w.effects.entries.val.length < Usize.max := by
    rw [hM.effs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  rcases store_put_eff_eq w.effects id .Dispatched (hM.effs ▸ hD.2.2.1) hId hCapE with
    ⟨sEff, hPutE, hEffVal⟩
  have hNoRev : Extracted.SandboxControllerCore.effect.startup_dispatch_revoked w (.StopVm s e g vm) = ok false := by
    simp [Extracted.SandboxControllerCore.effect.startup_dispatch_revoked,
      Extracted.SandboxControllerCore.effect.is_startup_command, bind_tc_ok]
  have hCapOk : Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed w id = ok true := by
    simp [Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed,
      Extracted.SandboxControllerCore.capture.continuation.capture_command,
      eff_cmd_eq, hCmd, bind_tc_ok]
  have hDisp : Extracted.SandboxControllerCore.effect.dispatch_effect w id =
      ok { w with effects := sEff } := by
    unfold Extracted.SandboxControllerCore.effect.dispatch_effect
    rw [world_clone_eq, bind_tc_ok, eff_cmd_eq, bind_tc_ok, hCmd,
      cmd_clone_eq _ (by simp [hCmd, denyAllCmd]), bind_tc_ok, hPutE, bind_tc_ok]
  refine ⟨{ event := .DispatchEffect id, next := { w with effects := sEff } }, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.effect.handle_effect
      Extracted.SandboxControllerCore.effect.handle_effect_dispatch
      Extracted.SandboxControllerCore.effect.dispatch_stop
    dsimp only
    rw [eff_cmd_eq, hCmd, bind_tc_ok]
    dsimp only
    rw [effect_id_clone_eq id, bind_tc_ok]
    have hUpW : w.controller_up = true := hM.up.trans hUp
    unfold Extracted.SandboxControllerCore.effect.dispatch_eligible
    rw [if_pos hUpW,
      store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) hId, hM.effs, hSt, bind_tc_ok,
      eff_cmd_eq, hCmd, bind_tc_ok, hNoRev, bind_tc_ok, if_neg Bool.false_ne_true,
      hCapOk, bind_tc_ok, if_pos rfl, effect_id_clone_eq id, bind_tc_ok,
      hDisp, bind_tc_ok]
    simp only [bind_tc_ok, effect_id_clone_eq id]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hM.plans, hM.idxs, hM.logs, hM.effKeys, hEffVal.trans (by rw [hM.effs]),
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_dispatch_commit_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (id : CoreEffectId) (hId : denyAllEff id) (hUp : v.up = true)
    (sb : CoreSandboxId) (ep gen : Std.U64) (snap : CoreSnapshotId) (man : CoreManifestRef)
    (hCmd : id.logical.command = .CommitSnapshot sb ep gen snap man)
    (hSt : listLookup effEqb v.effs id = some .Committed)
    (rec : CoreSandboxRecord) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen)
    (op : CoreOperation) (hOp : rec.current_operation = some op)
    (hKind : op.kind = .Pause) (hOpEp : op.epoch = ep)
    (plan : WPlan)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hKey : plan.key = { sandbox := sb, operation := op.id })
    (hPEp : plan.epoch = ep) (hPGen : plan.generation = gen)
    (hTgt : plan.target_snapshot = some { snapshot := snap, manifest := man })
    (hCapRec : plan.capture = some wHandoffAcc)
    (hPh : rec.phase = .Pausing) (hNonTerm : rec.terminal = false)
    (lRec : Extracted.SandboxControllerCore.model.LogicalEffectRecord)
    (hLog : listLookup logEffEqb v.logs id.logical = some lRec)
    (hOrig : lRec.origin = .Operation { sandbox := sb, operation := op.id })
    (hNR : NoReleasedExec v) :
    ∃ dec : CoreEffectDecision,
      Extracted.SandboxControllerCore.effect.handle_effect w (.Dispatch id) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          effs := listPut effEqb v.effs id .Dispatched
          plans := listPut opKeyEqb v.plans { sandbox := sb, operation := op.id }
            { plan with capture := some { wHandoffAcc with commit := .Unknown } } } := by
  have hCapE : w.effects.entries.val.length < Usize.max := by
    rw [hM.effs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  have hCapP : w.operation_plans.entries.val.length < Usize.max := by
    rw [hM.plans]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.1; omega)
  rcases store_put_eff_eq w.effects id .Dispatched (hM.effs ▸ hD.2.2.1) hId hCapE with
    ⟨sEff, hPutE, hEffVal⟩
  let newPlan : WPlan :=
    { plan with capture := some { wHandoffAcc with commit := .Unknown } }
  rcases store_put_eq_listPut
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans
      { sandbox := sb, operation := op.id } newPlan hCapP with ⟨sPl, hPutP, hPlVal⟩
  have hPutP' : Extracted.SandboxControllerCore.store.Store.put
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      w.operation_plans { sandbox := sb, operation := op.id }
      { key := plan.key, epoch := plan.epoch, generation := plan.generation, vm := plan.vm,
        slot := plan.slot, restore_from := plan.restore_from,
        target_snapshot := some { snapshot := snap, manifest := man },
        capture := some { commit := .Unknown, eligibility := .Capturing, capture_work := true,
                          unload_source := false, original_continuation := none, terminal_drain := none },
        stop_vms := plan.stop_vms, close_slots := plan.close_slots,
        retry_limit := plan.retry_limit, sealed := plan.sealed } = ok sPl := by
    have hEqPlan : newPlan =
        { key := plan.key, epoch := plan.epoch, generation := plan.generation, vm := plan.vm,
          slot := plan.slot, restore_from := plan.restore_from,
          target_snapshot := some { snapshot := snap, manifest := man },
          capture := some { commit := .Unknown, eligibility := .Capturing, capture_work := true,
                            unload_source := false, original_continuation := none, terminal_drain := none },
          stop_vms := plan.stop_vms, close_slots := plan.close_slots,
          retry_limit := plan.retry_limit, sealed := plan.sealed } := by
      cases plan; simp_all [newPlan, wHandoffAcc]
    rw [← hEqPlan]; exact hPutP
  have hCurCap := eval_current_capture_some hM sb rec op hOp hKind (hOpEp.trans hEp.symm)
    plan hPlan hKey (hPEp.trans hEp.symm) (hPGen.trans hGen.symm)
  have hNoRev : Extracted.SandboxControllerCore.effect.startup_dispatch_revoked w
      (.CommitSnapshot sb ep gen snap man) = ok false := by
    simp [Extracted.SandboxControllerCore.effect.startup_dispatch_revoked,
      Extracted.SandboxControllerCore.effect.is_startup_command, bind_tc_ok]
  have hCapOk : Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed w id = ok true := by
    unfold Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed
      Extracted.SandboxControllerCore.capture.continuation.capture_command
      Extracted.SandboxControllerCore.model.World.sandbox_record
      Extracted.SandboxControllerCore.model.World.logical_effect
      Extracted.SandboxControllerCore.model.World.operation_plan
    rw [eff_cmd_eq, hCmd, bind_tc_ok, cmd_sandbox_eq, bind_tc_ok]
    simp only [if_pos rfl, bind_tc_ok, wCmdSb]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    dsimp only [wCmdSb]
    rw [hOp, cmd_epoch_eq]
    rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId, hM.logs, hLog]
    simp only [bind_tc_ok, hEp, hGen, hOp, hKind, hPh, hNonTerm, hOpEp, hOrig,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.EffectOrigin.Insts.CoreCmpPartialEqEffectOrigin.eq,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.option.Option.is_some_and,
      Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure.Insts.CoreOpsFunctionFnOnceTupleLogicalEffectRecordBool,
      Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure.Insts.CoreOpsFunctionFnOnceTupleLogicalEffectRecordBool.call_once,
      read_discriminant, Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.model.EffectOrigin.read_discriminant,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant,
      wCmdEp, op_key_eq_eqb, opKeyEqb, ↓reduceIte, beq_self_eq_true, decide_true,
      Extracted.SandboxControllerCore.transition.operation_key]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan]
    simp [hEp, hGen, hPEp, hPGen, hCapRec, wHandoffAcc,
      core.option.Option.is_some_and,
      Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool,
      Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool.call_once,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
      Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
      Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant, bind_tc_ok]
  have hDisp : Extracted.SandboxControllerCore.effect.dispatch_effect w id =
      ok { w with operation_plans := sPl, effects := sEff } := by
    unfold Extracted.SandboxControllerCore.effect.dispatch_effect
    rw [world_clone_eq, bind_tc_ok, eff_cmd_eq, bind_tc_ok, hCmd, cmd_clone_eq _ (by simp [hCmd, denyAllCmd]), bind_tc_ok, hPutE, bind_tc_ok]
    dsimp only
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    simp only [hEp, hGen, hOp, bind_tc_ok, ↓reduceIte,
      Extracted.SandboxControllerCore.transition.operation_key]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan, bind_tc_ok]
    simp [hTgt, hCurCap, hCapRec, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.is_some,
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.registration_dispatched,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
      Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
      Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
      Extracted.SandboxControllerCore.effect.dispatched_capture,
      op_plan_clone_eq, opt_restore_eq_eqb, optRestoreSourceEqb, restoreSourceEqb,
      wHandoffAcc, hPutP', core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have hElig : Extracted.SandboxControllerCore.effect.dispatch_eligible w id =
      ok (core.result.Result.Ok
        { event := .DispatchEffect id, next := { w with operation_plans := sPl, effects := sEff } }) := by
    have hUpW : w.controller_up = true := hM.up.trans hUp
    unfold Extracted.SandboxControllerCore.effect.dispatch_eligible
    rw [if_pos hUpW,
      store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) hId, hM.effs, hSt, bind_tc_ok,
      eff_cmd_eq, hCmd, bind_tc_ok, hNoRev, bind_tc_ok, if_neg Bool.false_ne_true,
      hCapOk, bind_tc_ok, if_pos rfl, effect_id_clone_eq id, bind_tc_ok,
      hDisp, bind_tc_ok]
  refine ⟨{ event := .DispatchEffect id, next := { w with operation_plans := sPl, effects := sEff } },
    ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.effect.handle_effect
      Extracted.SandboxControllerCore.effect.handle_effect_dispatch
      Extracted.SandboxControllerCore.effect.dispatch_stop
    dsimp only
    rw [eff_cmd_eq, hCmd, bind_tc_ok]
    dsimp only
    simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    exact hElig
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hPlVal.trans (by rw [hM.plans]), hM.idxs, hM.logs, hM.effKeys,
      hEffVal.trans (by rw [hM.effs]), hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman,
      hM.up, hM.fsEmpty⟩

private theorem effect_insert_unique_eff_mem_eq (v : alloc.vec.Vec CoreEffectId) (x : CoreEffectId)
    (hV : ∀ e ∈ v.val, denyAllEff e) (hX : denyAllEff x)
    (hMem : listContains effEqb v.val x = true) :
    Extracted.SandboxControllerCore.effect.insert_unique
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId v x = ok v := by
  unfold Extracted.SandboxControllerCore.effect.insert_unique
  suffices ∀ (fuel : Nat) (i : Std.Usize), v.val.length - i.val ≤ fuel →
      listContains effEqb (v.val.drop i.val) x = true →
      Extracted.SandboxControllerCore.effect.insert_unique_loop0
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
        Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId v x i = ok v by
    exact this v.val.length 0#usize (by simp) (by simpa using hMem)
  intro fuel
  induction fuel with
  | zero =>
    intro i hF hC
    have hGe : v.val.length ≤ i.val := by omega
    rw [List.drop_eq_nil_of_le hGe] at hC; cases hC
  | succ n ih =>
    intro i hF hC
    rw [Extracted.SandboxControllerCore.effect.insert_unique_loop0, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len v
    · have hi : i.val < v.val.length := by scalar_tac
      rw [listContains_drop_eq effEqb v.val x i.val hi] at hC
      have hEq1 := eff_id_eq_eqb v.val[i.val] x (hV _ (List.getElem_mem hi)) hX
      cases hb : effEqb v.val[i.val] x
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hC
        rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.effect.insert_unique_loop0.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId v x i =
            ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.effect.insert_unique_loop0.body
          rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok]
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega) (by rw [hI1]; exact hC)
        rw [Extracted.SandboxControllerCore.effect.insert_unique_loop0] at hRec
        exact hRec
      · have hBody : Extracted.SandboxControllerCore.effect.insert_unique_loop0.body
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCloneClone
            Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId v x i =
            ok (ControlFlow.done v) := by
          unfold Extracted.SandboxControllerCore.effect.insert_unique_loop0.body
          rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok]
          simp only [core.cmp.impls.PartialEqShared.eq, hEq1, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
    · have hGe : v.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le hGe] at hC; cases hC

private theorem eval_receipt_succeeded_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (id : CoreEffectId) (hId : denyAllEff id)
    (dig : Extracted.SandboxControllerCore.ids.ResultDigest)
    (hSt : listLookup effEqb v.effs id = some .Dispatched)
    (hInKeys : listContains effEqb v.effKeys id = true)
    (lRec : WLogRec)
    (hLog : listLookup logEffEqb v.logs id.logical = some lRec)
    (hAtt : lRec.current_attempt = id.attempt)
    (hPres : Extracted.SandboxControllerCore.effect.command_result_present w id.logical.command = ok true)
    (hActOk : ∀ s e g vm, id.logical.command = .ActivateVm s e g vm →
      ∃ rec, listLookup u64Eqb v.sbs s = some rec ∧ rec.terminal = false)
    (hNR : NoReleasedExec v) :
    ∃ dec : CoreEffectDecision,
      Extracted.SandboxControllerCore.effect.handle_effect w (.Receipt id (.Succeeded dig)) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          logs := listPut logEffEqb v.logs id.logical
            { lRec with result := some (.Succeeded id.attempt dig) }
          effs := listPut effEqb v.effs id (.Acknowledged (.Succeeded dig)) } := by
  have hCapL : w.logical_effects.entries.val.length < Usize.max := by
    rw [hM.logs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.1; omega)
  have hCapE : w.effects.entries.val.length < Usize.max := by
    rw [hM.effs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  rcases store_put_log_eff_eq w.logical_effects id.logical
      { lRec with result := some (.Succeeded id.attempt dig) } (hM.logs ▸ hD.1) hId hCapL with
    ⟨sLog, hPutL, hLogVal⟩
  rcases store_put_eff_eq w.effects id (.Acknowledged (.Succeeded dig))
      (hM.effs ▸ hD.2.2.1) hId hCapE with ⟨sEff, hPutE, hEffVal⟩
  have hInsK := effect_insert_unique_eff_mem_eq w.effect_keys id (hM.effKeys ▸ hD.2.1) hId
    (hM.effKeys.symm ▸ hInKeys)
  have hLogCl : Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCloneClone.clone id.logical =
      ok id.logical := by
    cases id with | mk l a => cases l with | mk c =>
    unfold Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCloneClone.clone
    rw [cmd_clone_eq c hId, bind_tc_ok]
  have hAwait : Extracted.SandboxControllerCore.effect.receipt_awaiting_result
      w id (.Succeeded dig) = ok (core.result.Result.Ok true) := by
    unfold Extracted.SandboxControllerCore.effect.receipt_awaiting_result
    rw [store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) hId, hM.effs, hSt, bind_tc_ok]
  have hAck : Extracted.SandboxControllerCore.effect.acknowledge_effect w id (.Succeeded dig) =
      ok { w with logical_effects := sLog, effects := sEff } := by
    unfold Extracted.SandboxControllerCore.effect.acknowledge_effect
    rw [world_clone_eq, bind_tc_ok,
      store_get_log_eff_eq w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
      hM.logs, hLog, bind_tc_ok]
    have hLRecEq : ({ lRec with current_attempt := id.attempt, result := some (.Succeeded id.attempt dig) } : WLogRec) =
        { lRec with result := some (.Succeeded id.attempt dig) } := by
      cases lRec; dsimp only at hAtt ⊢; subst hAtt; rfl
    simp [hAtt, bind_tc_ok, hLogCl, hLRecEq, hPutL, hPutE, hInsK, effect_id_clone_eq id]
  have hFinish : Extracted.SandboxControllerCore.effect.receipt_finish
      w id (.Succeeded dig) true =
      ok (core.result.Result.Ok
        { event := .AcknowledgeEffect id (.Succeeded dig)
          next := { w with logical_effects := sLog, effects := sEff } }) := by
    unfold Extracted.SandboxControllerCore.effect.receipt_finish
      Extracted.SandboxControllerCore.effect.effect_outcome_valid
    rw [if_pos rfl, eff_cmd_eq, bind_tc_ok, hPres, bind_tc_ok, if_pos rfl,
      effect_id_clone_eq id, bind_tc_ok, hAck, bind_tc_ok]
  refine ⟨{ event := .AcknowledgeEffect id (.Succeeded dig)
            next := { w with logical_effects := sLog, effects := sEff } },
    ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.effect.handle_effect
      Extracted.SandboxControllerCore.effect.handle_effect_receipt
      Extracted.SandboxControllerCore.effect.receipt_pause
    dsimp only
    rw [eff_cmd_eq, bind_tc_ok]
    cases hc : id.logical.command with
    | StopVm s e g vm =>
      simp only [bind_tc_ok, hAwait, effect_id_clone_eq id, hFinish]
    | CommitSnapshot s e g sn m =>
      simp only [bind_tc_ok, hAwait, effect_id_clone_eq id, hFinish]
    | ActivateVm s e g vm =>
      rcases hActOk s e g vm hc with ⟨rec, hRec, hNonTerm⟩
      simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
        hAwait, core.result.Result.Insts.CoreOpsTry.branch, eff_cmd_eq, hc, cmd_sandbox_eq, wCmdSb,
        store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
          u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, hRec,
        core.option.Option.is_some_and,
        Extracted.SandboxControllerCore.effect.handle_effect_receipt.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSandboxRecordBool,
        Extracted.SandboxControllerCore.effect.handle_effect_receipt.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSandboxRecordBool.call_once,
        hNonTerm, hFinish]
    | _ =>
      simp only [discharged_false_of_no_rel hM hD hNR id hId, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
        hAwait, core.result.Result.Insts.CoreOpsTry.branch, eff_cmd_eq, hc, hFinish]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hM.plans, hM.idxs, hLogVal.trans (by rw [hM.logs]), hM.effKeys,
      hEffVal.trans (by rw [hM.effs]), hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman,
      hM.up, hM.fsEmpty⟩

/-! ### Step B2: Handler Evaluators (`request`, `scheduler`, `worker`, `publication`) -/

private theorem eval_current_effect_id {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (cmd : WCmd) (hC : denyAllCmd cmd) :
    Extracted.SandboxControllerCore.worker.current_effect_id w cmd =
      ok { logical := { command := cmd }
           attempt := match listLookup logEffEqb v.logs { command := cmd } with
                      | some r => r.current_attempt
                      | none => 0#u64 } := by
  unfold Extracted.SandboxControllerCore.worker.current_effect_id
  rw [cmd_clone_eq cmd hC, bind_tc_ok,
    store_get_copy_log_eff_eq _ w.logical_effects { command := cmd } (hM.logs ▸ hD.1) hC,
    hM.logs, bind_tc_ok]
  cases listLookup logEffEqb v.logs { command := cmd } <;> rfl

private theorem eval_late_capture_none {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (id : CoreEffectId) (rec : CoreSandboxRecord)
    (hSb : listLookup u64Eqb v.sbs (wCmdSb id.logical.command) = some rec)
    (hSafe : rec.terminal = false ∨
      (∃ s e t, id.logical.command = .InstallFence s e t) ∨
      (∃ s e g vm, id.logical.command = .StopVm s e g vm)) :
    Extracted.SandboxControllerCore.worker.late_capture.record w id = ok none := by
  unfold Extracted.SandboxControllerCore.worker.late_capture.record
    Extracted.SandboxControllerCore.model.World.sandbox_record
  rw [eff_cmd_eq, bind_tc_ok, cmd_sandbox_eq, bind_tc_ok,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes (wCmdSb id.logical.command),
    hM.sbs, hSb, bind_tc_ok]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  rcases hSafe with hNT | ⟨s, e, t, hc⟩ | ⟨s, e, g, vm, hc⟩
  · simp [hNT]
  · cases hT : rec.terminal <;> simp [hT, hc, bind_tc_ok,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant]
  · cases hT : rec.terminal <;> simp [hT, hc, bind_tc_ok,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant]

private theorem abort_epoch_relation_ok_tot (b3 : Bool) (op : CoreOperation) (ep1 ep2 : Std.U64) :
    ∃ b, Extracted.SandboxControllerCore.terminal.abort_epoch_relation_ok b3 op ep1 ep2 = ok b := by
  unfold Extracted.SandboxControllerCore.terminal.abort_epoch_relation_ok
    Extracted.SandboxControllerCore.terminal.is_startup_operation_kind
    Extracted.SandboxControllerCore.terminal.is_compensating_status
  cases b3
  · cases op.kind
    · exact ⟨false, by simp [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        Extracted.SandboxControllerCore.model.OperationKind.read_discriminant, bind_tc_ok]⟩
    · exact ⟨false, by simp [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        Extracted.SandboxControllerCore.model.OperationKind.read_discriminant, bind_tc_ok]⟩
    · exact ⟨false, by simp [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        Extracted.SandboxControllerCore.model.OperationKind.read_discriminant, bind_tc_ok]⟩
    · exact ⟨decide (ep2.val < ep1.val), by simp [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        Extracted.SandboxControllerCore.model.OperationKind.read_discriminant, bind_tc_ok]⟩
  · cases op.kind <;> cases op.status <;>
      (simp only [bind_tc_ok]
       first
       | exact ⟨true, rfl⟩
       | exact ⟨false, rfl⟩
       | exact ⟨_, by split_ifs <;> rfl⟩)

private theorem resumed_prepare_origin_tot {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (orig : WOpRec) (pl : WPlan) (c : WCmd) (rec : CoreSandboxRecord) :
    ∃ b, Extracted.SandboxControllerCore.terminal.resumed_prepare_origin w orig pl c rec = ok b := by
  unfold Extracted.SandboxControllerCore.terminal.resumed_prepare_origin
  cases orig.input with
  | Create _ _ _ => exact ⟨false, rfl⟩
  | Pause _ => exact ⟨false, rfl⟩
  | Kill _ => exact ⟨false, rfl⟩
  | Resume src0 =>
    cases c <;> try exact ⟨false, rfl⟩
    case PrepareVm _ _ _ _ _ o =>
      cases o with
      | none => exact ⟨false, rfl⟩
      | some actual =>
        cases orig.operation.kind <;>
          simp only [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
            Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
            core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
            Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
            Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
            Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
            read_discriminant, bind_tc_ok]
        · exact ⟨false, by simp [bind_tc_ok]⟩
        · exact ⟨false, by simp [bind_tc_ok]⟩
        · cases pl.restore_from with
          | none => exact ⟨false, by simp [bind_tc_ok]⟩
          | some r1 =>
            dsimp only
            by_cases h1s : r1.snapshot = src0.snapshot
            · by_cases h1m : r1.manifest.digest = src0.manifest.digest
              · by_cases h2s : actual.snapshot = src0.snapshot
                · by_cases h2m : actual.manifest.digest = src0.manifest.digest
                  · cases rec.durable_snapshot with
                    | none => exact ⟨false, by simp [h1s, h1m, h2s, h2m, bind_tc_ok]⟩
                    | some r2 =>
                      by_cases h3s : r2.snapshot = src0.snapshot
                      · by_cases h3m : r2.manifest.digest = src0.manifest.digest
                        · simp only [h1s, h1m, h2s, h2m, h3s, h3m, ↓reduceIte, decide_true, bind_tc_ok]
                          rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
                            u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
                            w.snapshots src0.snapshot, hM.snaps]
                          cases listLookup u64Eqb v.snaps src0.snapshot with
                          | none => exact ⟨false, by simp [core.option.Option.is_some_and, bind_tc_ok]⟩
                          | some sn =>
                            cases sn.stage <;>
                              simp only [core.option.Option.is_some_and,
                                Extracted.SandboxControllerCore.terminal.resumed_prepare_origin.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSnapshotBool,
                                Extracted.SandboxControllerCore.terminal.resumed_prepare_origin.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSnapshotBool.call_once,
                                Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
                                Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
                                Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
                                Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
                                Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
                                Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
                                Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
                                read_discriminant, bind_tc_ok, ↓reduceIte, beq_self_eq_true, decide_true] <;>
                            (by_cases hOwn : sn.owner = rec.owner
                             · by_cases hSb0 : sn.sandbox = orig.sandbox
                               · by_cases hWs0 : sn.workspace = rec.workspace
                                 · simp only [hOwn, hSb0, hWs0, decide_true, ↓reduceIte, lift, bind_tc_ok]
                                   cases sn.source_generation.checked_add 1#u64 with
                                   | none =>
                                     simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                                       bind_tc_ok, ↓reduceIte, decide_true, Bool.false_eq_true]
                                     exact ⟨false, by simp [hOwn, hSb0, hWs0]⟩
                                   | some nxt =>
                                     simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                                       bind_tc_ok, ↓reduceIte, decide_true, Bool.false_eq_true]
                                     by_cases hG : nxt = pl.generation
                                     · by_cases hM0 : sn.manifest.digest = src0.manifest.digest
                                       · simp only [hG, hM0, decide_true, ↓reduceIte]
                                         cases sn.stage with
                                         | Durable => exact ⟨sn.immutable, by simp [hOwn, hSb0, hWs0, hG, hM0]⟩
                                         | LocalSealed => exact ⟨false, by simp [hOwn, hSb0, hWs0, hG, hM0]⟩
                                       · exact ⟨false, by simp [hG, hM0, bind_tc_ok]⟩
                                     · exact ⟨false, by simp [hG, bind_tc_ok]⟩
                                 · exact ⟨false, by simp [hOwn, hSb0, hWs0, bind_tc_ok]⟩
                               · exact ⟨false, by simp [hOwn, hSb0, bind_tc_ok]⟩
                             · exact ⟨false, by simp [hOwn, bind_tc_ok]⟩)
                        · exact ⟨false, by simp [h1s, h1m, h2s, h2m, h3s, h3m, bind_tc_ok]⟩
                      · exact ⟨false, by simp [h1s, h1m, h2s, h2m, h3s, bind_tc_ok]⟩
                  · exact ⟨false, by simp [h1s, h1m, h2s, h2m, bind_tc_ok]⟩
                · exact ⟨false, by simp [h1s, h1m, h2s, bind_tc_ok]⟩
              · exact ⟨false, by simp [h1s, h1m, bind_tc_ok]⟩
            · exact ⟨false, by simp [h1s, bind_tc_ok]⟩
        · exact ⟨false, by simp [bind_tc_ok]⟩

private theorem eval_startup_abort_false {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (id : CoreEffectId) (hId : denyAllEff id)
    (hAllNT : (∃ s e, id.logical.command = .InstallFence s e true) ∨
      (∀ rec, listLookup u64Eqb v.sbs (wCmdSb id.logical.command) = some rec → rec.terminal = false)) :
    Extracted.SandboxControllerCore.terminal.startup_effect_in_current_abort w id = ok false := by
  unfold Extracted.SandboxControllerCore.terminal.startup_effect_in_current_abort
  have hAct : Extracted.SandboxControllerCore.capture.continuation.activation_in_current_abort w id = ok false := by
    unfold Extracted.SandboxControllerCore.capture.continuation.activation_in_current_abort
      Extracted.SandboxControllerCore.capture.continuation.activation_bound_in_current_abort
      Extracted.SandboxControllerCore.model.World.sandbox_record
      Extracted.SandboxControllerCore.model.World.logical_effect
    rw [eff_cmd_eq, bind_tc_ok]
    cases hc : id.logical.command
    all_goals try simp [bind_tc_ok]
    case ActivateVm s e g vm =>
      rcases hAllNT with ⟨_, _, hEq⟩ | hNT
      · rw [hc] at hEq; cases hEq
      rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
      cases hSb : listLookup u64Eqb v.sbs s with
      | none => simp [bind_tc_ok]
      | some rec =>
        have hF : rec.terminal = false := hNT rec (by simpa [hc, wCmdSb] using hSb)
        cases hOp : rec.current_operation with
        | none => simp [hOp, bind_tc_ok]
        | some op =>
          simp only [hOp, bind_tc_ok]
          rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
            hM.logs, bind_tc_ok]
          cases listLookup logEffEqb v.logs id.logical with
          | none => simp [bind_tc_ok]
          | some lRec =>
            cases lRec with | mk orig _ _ _ =>
            cases orig <;> simp [hF, bind_tc_ok]
  rw [hAct, bind_tc_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Extracted.SandboxControllerCore.terminal.startup_effect_in_current_abort_direct
    Extracted.SandboxControllerCore.terminal.startup_command_scope
    Extracted.SandboxControllerCore.terminal.is_prepare_command
    Extracted.SandboxControllerCore.terminal.is_non_terminal_fence_command
    Extracted.SandboxControllerCore.model.World.sandbox_record
    Extracted.SandboxControllerCore.model.World.logical_effect
    Extracted.SandboxControllerCore.model.World.operation_record
    Extracted.SandboxControllerCore.model.World.operation_plan
  have hAbortEpOk := @abort_epoch_relation_ok_tot
  have hRpoOk := @resumed_prepare_origin_tot w v hM
  rw [eff_cmd_eq, bind_tc_ok]
  cases hc : id.logical.command
  all_goals try simp [bind_tc_ok]
  case InstallFence s e b =>
    cases b
    · rcases hAllNT with ⟨_, _, hEq⟩ | hNT
      · rw [hc] at hEq; cases hEq
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
      cases hSb : listLookup u64Eqb v.sbs s with
      | none =>
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
          bind_tc_ok]
      | some rec =>
        have hF : rec.terminal = false := hNT rec (by simpa [hc, wCmdSb] using hSb)
        have hSbGet : Extracted.SandboxControllerCore.store.Store.get
            Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
            w.sandboxes s = ok (some rec) := by
          rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
            u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, hSb]
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, hSbGet]
        cases hOp : rec.current_operation with
        | none => simp [bind_tc_ok]
        | some op =>
          rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
            hM.logs]
          simp only [bind_tc_ok]
          cases listLookup logEffEqb v.logs id.logical with
          | none => simp [bind_tc_ok]
          | some lRec =>
            cases lRec with | mk orig _ _ _ =>
            cases orig with
            | Maintenance _ => simp [bind_tc_ok]
            | Operation key =>
              dsimp only
              rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
                opKeyEqb op_key_eq_eqb w.operations key, hM.ops, bind_tc_ok]
              cases listLookup opKeyEqb v.ops key with
              | none => simp [bind_tc_ok]
              | some origRec =>
                dsimp only
                rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
                  opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, bind_tc_ok]
                cases listLookup opKeyEqb v.plans key with
                | none => simp [bind_tc_ok]
                | some pl =>
                  rcases hAbortEpOk (decide (op.id = key.operation)) op rec.epoch e with ⟨ab, hAb⟩
                  simp only [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                    Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
                    Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
                    read_discriminant, bind_tc_ok, hAb, hF, Bool.false_eq_true, ↓reduceIte]
    · simp [bind_tc_ok]
  case ConfigureNetwork s e g vm sl pol =>
    rcases hAllNT with ⟨_, _, hEq⟩ | hNT
    · rw [hc] at hEq; cases hEq
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
    cases hSb : listLookup u64Eqb v.sbs s with
    | none => simp [bind_tc_ok]
    | some rec =>
      have hF : rec.terminal = false := hNT rec (by simpa [hc, wCmdSb] using hSb)
      dsimp only
      cases hOp : rec.current_operation with
      | none => simp [bind_tc_ok]
      | some op =>
        rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
          hM.logs]
        simp only [bind_tc_ok]
        cases listLookup logEffEqb v.logs id.logical with
        | none => simp [bind_tc_ok]
        | some lRec =>
          cases lRec with | mk orig _ _ _ =>
          cases orig with
          | Maintenance _ => simp [bind_tc_ok]
          | Operation key =>
            dsimp only
            rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
              opKeyEqb op_key_eq_eqb w.operations key, hM.ops, bind_tc_ok]
            cases listLookup opKeyEqb v.ops key with
            | none => simp [bind_tc_ok]
            | some origRec =>
              dsimp only
              rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
                opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, bind_tc_ok]
              cases listLookup opKeyEqb v.plans key with
              | none => simp [bind_tc_ok]
              | some pl =>
                rcases hAbortEpOk (decide (op.id = key.operation)) op rec.epoch e with ⟨ab, hAb⟩
                simp only [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                  Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
                  Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
                  read_discriminant, bind_tc_ok, hAb, hF, Bool.false_eq_true, ↓reduceIte]
                cases origRec.operation.kind <;>
                  (try simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true]) <;>
                  (try split_ifs) <;> rfl
  case ActivateVm s e g vm =>
    rcases hAllNT with ⟨_, _, hEq⟩ | hNT
    · rw [hc] at hEq; cases hEq
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
    cases hSb : listLookup u64Eqb v.sbs s with
    | none => simp [bind_tc_ok]
    | some rec =>
      have hF : rec.terminal = false := hNT rec (by simpa [hc, wCmdSb] using hSb)
      dsimp only
      cases hOp : rec.current_operation with
      | none => simp [bind_tc_ok]
      | some op =>
        rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
          hM.logs]
        simp only [bind_tc_ok]
        cases listLookup logEffEqb v.logs id.logical with
        | none => simp [bind_tc_ok]
        | some lRec =>
          cases lRec with | mk orig _ _ _ =>
          cases orig with
          | Maintenance _ => simp [bind_tc_ok]
          | Operation key =>
            dsimp only
            rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
              opKeyEqb op_key_eq_eqb w.operations key, hM.ops, bind_tc_ok]
            cases listLookup opKeyEqb v.ops key with
            | none => simp [bind_tc_ok]
            | some origRec =>
              dsimp only
              rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
                opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, bind_tc_ok]
              cases listLookup opKeyEqb v.plans key with
              | none => simp [bind_tc_ok]
              | some pl =>
                rcases hAbortEpOk (decide (op.id = key.operation)) op rec.epoch e with ⟨ab, hAb⟩
                simp only [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                  Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
                  Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
                  read_discriminant, bind_tc_ok, hAb, hF, Bool.false_eq_true, ↓reduceIte]
                cases origRec.operation.kind <;>
                  (try simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true]) <;>
                  (try split_ifs) <;> rfl
  case ApplyFilePolicy s e g ws pol =>
    rcases hAllNT with ⟨_, _, hEq⟩ | hNT
    · rw [hc] at hEq; cases hEq
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
    cases hSb : listLookup u64Eqb v.sbs s with
    | none => simp [bind_tc_ok]
    | some rec =>
      have hF : rec.terminal = false := hNT rec (by simpa [hc, wCmdSb] using hSb)
      dsimp only
      cases hOp : rec.current_operation with
      | none => simp [bind_tc_ok]
      | some op =>
        rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
          hM.logs]
        simp only [bind_tc_ok]
        cases listLookup logEffEqb v.logs id.logical with
        | none => simp [bind_tc_ok]
        | some lRec =>
          cases lRec with | mk orig _ _ _ =>
          cases orig with
          | Maintenance _ => simp [bind_tc_ok]
          | Operation key =>
            dsimp only
            rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
              opKeyEqb op_key_eq_eqb w.operations key, hM.ops, bind_tc_ok]
            cases listLookup opKeyEqb v.ops key with
            | none => simp [bind_tc_ok]
            | some origRec =>
              dsimp only
              rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
                opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, bind_tc_ok]
              cases listLookup opKeyEqb v.plans key with
              | none => simp [bind_tc_ok]
              | some pl =>
                rcases hAbortEpOk (decide (op.id = key.operation)) op rec.epoch e with ⟨ab, hAb⟩
                simp only [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                  Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
                  Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
                  read_discriminant, bind_tc_ok, hAb, hF, Bool.false_eq_true, ↓reduceIte]
                cases origRec.operation.kind <;>
                  (try simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true]) <;>
                  (try split_ifs) <;> rfl
  case PrepareVm s e g vm sl src =>
    rcases hAllNT with ⟨_, _, hEq⟩ | hNT
    · rw [hc] at hEq; cases hEq
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
    cases hSb : listLookup u64Eqb v.sbs s with
    | none => simp [bind_tc_ok]
    | some rec =>
      have hF : rec.terminal = false := hNT rec (by simpa [hc, wCmdSb] using hSb)
      dsimp only
      cases hOp : rec.current_operation with
      | none => simp [bind_tc_ok]
      | some op =>
        rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId,
          hM.logs]
        simp only [bind_tc_ok]
        cases listLookup logEffEqb v.logs id.logical with
        | none => simp [bind_tc_ok]
        | some lRec =>
          cases lRec with | mk orig _ _ _ =>
          cases orig with
          | Maintenance _ => simp [bind_tc_ok]
          | Operation key =>
            dsimp only
            rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
              opKeyEqb op_key_eq_eqb w.operations key, hM.ops, bind_tc_ok]
            cases listLookup opKeyEqb v.ops key with
            | none => simp [bind_tc_ok]
            | some origRec =>
              dsimp only
              rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
                opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, bind_tc_ok]
              cases listLookup opKeyEqb v.plans key with
              | none => simp [bind_tc_ok]
              | some pl =>
                rcases hRpoOk origRec pl (.PrepareVm s e g vm sl src) rec with ⟨rpo, hRpo⟩
                rcases hAbortEpOk (decide (op.id = key.operation)) op rec.epoch e with ⟨ab, hAb⟩
                simp only [Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
                  Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
                  Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
                  read_discriminant, bind_tc_ok, hRpo, hAb, hF, Bool.false_eq_true, ↓reduceIte]
                cases origRec.operation.kind <;>
                  simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_true] <;>
                  (try split_ifs) <;> rfl

private theorem u64_succ_eq (x y : Std.U64) (hNe : x ≠ core.num.U64.MAX) (hVal : y.val = x.val + 1) :
    x + 1#u64 = ok y := by
  have hLe : x.val + (1#u64).val ≤ Std.U64.max := by
    have h1 : x.val ≤ Std.U64.max := by scalar_tac
    have h2 : x.val ≠ Std.U64.max := by
      intro h; apply hNe
      cases x with | mk bx =>
      have hMax : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
      unfold core.num.U64.MAX
      congr 1; exact BitVec.eq_of_toNat_eq (by change bx.toNat = 2 ^ 64 - 1; rw [← hMax]; exact h)
    scalar_tac
  rcases wp_spec_exists (Std.U64.add_spec (x := x) (y := 1#u64) hLe) with ⟨r, hAdd, hR⟩
  have hEq : r = y := by scalar_tac
  subst hEq; exact hAdd

private def denyAllAuth : Extracted.SandboxControllerCore.model.Authority → Prop
  | .Running _ _ _ _ _ _ p => p = .DenyAll
  | _ => True

private theorem authority_clone_eq (a : Extracted.SandboxControllerCore.model.Authority)
    (hA : denyAllAuth a) :
    Extracted.SandboxControllerCore.model.Authority.Insts.CoreCloneClone.clone a = ok a := by
  cases a <;> simp [denyAllAuth] at hA
  all_goals
    unfold Extracted.SandboxControllerCore.model.Authority.Insts.CoreCloneClone.clone
    try subst hA
    simp [Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.WorkspaceApiAccess.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

private theorem sandbox_record_clone_eq (r : CoreSandboxRecord) (hP : r.policy = .DenyAll)
    (hDes : denyAllAuth r.desired) (hEff : denyAllAuth r.effective) :
    Extracted.SandboxControllerCore.model.SandboxRecord.Insts.CoreCloneClone.clone r = ok r := by
  cases r
  dsimp only at hP hDes hEff
  subst hP
  unfold Extracted.SandboxControllerCore.model.SandboxRecord.Insts.CoreCloneClone.clone
  rw [authority_clone_eq _ hDes, authority_clone_eq _ hEff]
  simp [Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.WorkspaceApiAccess.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
    core.option.Option.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneBool.clone, core.clone.impls.CloneU64.clone,
    lift, bind_tc_ok]
  cases ‹Option Extracted.SandboxControllerCore.ids.VmId› <;>
    cases ‹Option CoreRestoreSource› <;>
    cases ‹Option CoreRestoreSource› <;>
    cases ‹Option Extracted.SandboxControllerCore.ids.NetSlotId› <;>
    cases ‹Option CoreOperation› <;>
    simp [bind_tc_ok]

private theorem cmdEqb_iff_eq (a b : WCmd) (hA : denyAllCmd a) : cmdEqb a b = true ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;>
      simp [cmdEqb, denyAllCmd, netPolicyEqb, optRestoreSourceEqb, restoreSourceEqb] at hA h ⊢
    case InstallFence.InstallFence => exact h
    case PrepareVm.PrepareVm _ _ _ _ _ o1 _ _ _ _ _ o2 =>
      rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hOpt⟩
      cases o1 <;> cases o2 <;> simp_all [optRestoreSourceEqb, restoreSourceEqb]
      cases ‹CoreRestoreSource›; cases ‹CoreRestoreSource›; simp_all
      cases ‹CoreManifestRef›; cases ‹CoreManifestRef›; simp_all
    case ConfigureNetwork.ConfigureNetwork _ _ _ _ _ p1 _ _ _ _ _ p2 =>
      subst hA; cases p2 <;> simp_all [netPolicyEqb]
    case ActivateVm.ActivateVm => exact h
    case FreezeVm.FreezeVm => exact h
    case ApplyFilePolicy.ApplyFilePolicy _ _ _ _ p1 _ _ _ _ p2 =>
      cases p1; cases p2; simp_all
    case SealSnapshot.SealSnapshot _ _ _ _ _ _ m1 _ _ _ _ _ _ m2 =>
      cases m1; cases m2; simp_all
    case CommitSnapshot.CommitSnapshot _ _ _ _ m1 _ _ _ _ m2 =>
      cases m1; cases m2; simp_all
    case StopVm.StopVm => exact h
    case AbortPrepare.AbortPrepare => exact h
    case CleanupVm.CleanupVm => exact h
    case CleanupSlot.CleanupSlot => exact h
  · intro h; subst h
    cases a <;> simp [cmdEqb, denyAllCmd, optRestoreSourceEqb, restoreSourceEqb] at hA ⊢
    case PrepareVm _ _ _ _ _ o1 =>
      cases o1 <;> simp [optRestoreSourceEqb, restoreSourceEqb]
    case ConfigureNetwork _ _ _ _ _ p1 =>
      subst hA; simp [netPolicyEqb]

private theorem logEffEqb_iff_eq (a b : WLogId) (hA : denyAllLogEff a) :
    logEffEqb a b = true ↔ a = b := by
  cases a; cases b; simp [logEffEqb, cmdEqb_iff_eq _ _ hA]

private theorem effEqb_iff_eq (a b : CoreEffectId) (hA : denyAllEff a) :
    effEqb a b = true ↔ a = b := by
  cases a with | mk la aa => cases b with | mk lb ab =>
  cases la with | mk ca => cases lb with | mk cb =>
  simp only [effEqb, Bool.and_eq_true, logEffEqb, cmdEqb_iff_eq ca cb hA, u64Eqb, BEq.beq,
    decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩

private theorem eval_req_pause_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (opId : CoreOperationId)
    (actor : Extracted.SandboxControllerCore.ids.TenantId)
    (rec : CoreSandboxRecord) (vm : CoreVmId) (idx : WResIdx) (nextEp : Std.U64)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hUp : v.up = true) (hPh : rec.phase = .Running) (hNT : rec.terminal = false)
    (hVm : rec.current_vm = some vm) (hOwn : actor = rec.owner)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hNoOp : listLookup opKeyEqb v.ops { sandbox := sb, operation := opId } = none)
    (hNoPl : listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = none)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hEpLt : rec.epoch ≠ core.num.U64.MAX) (hEp : nextEp.val = rec.epoch.val + 1)
    (hNoC1 : listLookup logEffEqb v.logs { command := .InstallFence sb nextEp false } = none)
    (hNoC2 : listLookup logEffEqb v.logs { command := .FreezeVm sb nextEp rec.generation vm } = none)
    (hNoE1 : listLookup effEqb v.effs { logical := { command := .InstallFence sb nextEp false }, attempt := 0#u64 } = none)
    (hNoE2 : listLookup effEqb v.effs { logical := { command := .FreezeVm sb nextEp rec.generation vm }, attempt := 0#u64 } = none)
    (hCapSb : (listPut u64Eqb v.sbs sb { rec with phase := .Pausing, epoch := nextEp, desired := .Closed, current_operation := some { id := opId, epoch := nextEp, kind := .Pause, status := .Pending } }).length ≤ 4)
    (hCapOps : (listPut opKeyEqb v.ops { sandbox := sb, operation := opId } { sandbox := sb, operation := { id := opId, epoch := nextEp, kind := .Pause, status := .Pending }, input := .Pause rec.generation, result := none }).length ≤ 8)
    (hCapPlans : (listPut opKeyEqb v.plans { sandbox := sb, operation := opId } { key := { sandbox := sb, operation := opId }, epoch := nextEp, generation := rec.generation, vm := none, slot := none, restore_from := none, target_snapshot := none, capture := some wHandoffAcc, stop_vms := idx.vms, close_slots := idx.slots, retry_limit := 3#u64, sealed := false }).length ≤ 8)
    (hCapLogs : v.logs.length ≤ 19) (hCapKeys : v.effKeys.length ≤ 19)
    (hCapEffs : v.effs.length ≤ 19) (hCapInf : v.inflight.length ≤ 19) :
    let op : CoreOperation := { id := opId, epoch := nextEp, kind := .Pause, status := .Pending }
    let key : WOpKey := { sandbox := sb, operation := opId }
    let plan : WPlan :=
      { key := key, epoch := nextEp, generation := rec.generation, vm := none, slot := none,
        restore_from := none, target_snapshot := none, capture := some wHandoffAcc,
        stop_vms := idx.vms, close_slots := idx.slots, retry_limit := 3#u64, sealed := false }
    let c1 : WCmd := .InstallFence sb nextEp false
    let c2 : WCmd := .FreezeVm sb nextEp rec.generation vm
    let e1 : CoreEffectId := { logical := { command := c1 }, attempt := 0#u64 }
    let e2 : CoreEffectId := { logical := { command := c2 }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation key, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    let v1 : WorldView :=
      { v with
        sbs := listPut u64Eqb v.sbs sb
          { rec with phase := .Pausing, epoch := nextEp, desired := .Closed, current_operation := some op }
        ops := listPut opKeyEqb v.ops key
          { sandbox := sb, operation := op, input := .Pause rec.generation, result := none }
        plans := listPut opKeyEqb v.plans key plan
        logs := listPut logEffEqb (listPut logEffEqb v.logs e1.logical lr1) e2.logical lr1
        effKeys := listInsertUnique effEqb (listInsertUnique effEqb v.effKeys e1) e2
        effs := listPut effEqb (listPut effEqb v.effs e1 .Committed) e2 .Committed
        inflight := listInsertUnique effEqb (listInsertUnique effEqb v.inflight e1) e2 }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.request.handle w
        (.Pause { actor := .Tenant actor, sandbox := sb, operation := opId }) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next v1 := by
  intro op key plan c1 c2 e1 e2 lr1 v1
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  have hCapO : w.operations.entries.val.length < Usize.max := by
    rw [hM.ops]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.1; omega)
  have hCapP : w.operation_plans.entries.val.length < Usize.max := by
    rw [hM.plans]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.1; omega)
  have hEpAdd : rec.epoch + 1#u64 = ok nextEp := u64_succ_eq rec.epoch nextEp hEpLt hEp
  let rec' : CoreSandboxRecord :=
    { rec with phase := .Pausing, epoch := nextEp, desired := .Closed, current_operation := some op }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  have hUpW : w.controller_up = true := hM.up.trans hUp
  have hSlotRel : Extracted.SandboxControllerCore.request.slot_releasing w sb = ok false := by
    simp [Extracted.SandboxControllerCore.request.slot_releasing, hM.maint, bind_tc_ok]
  have hM0 : Matches { w with sandboxes := sSb } { v with sbs := listPut u64Eqb v.sbs sb rec' } :=
    ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences,
      hM.ops, hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
  have hPlanDef : Extracted.SandboxControllerCore.transition.initial_operation_plan
      { w with sandboxes := sSb } sb op (.Pause rec.generation) = ok plan := by
    unfold Extracted.SandboxControllerCore.transition.initial_operation_plan
    rw [res_index_get_ok hM0 sb idx hIdx, bind_tc_ok]
    simp [Extracted.SandboxControllerCore.transition.operation_key,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.accepted,
      Extracted.SandboxControllerCore.transition.DEFAULT_RETRY_LIMIT,
      read_discriminant, bind_tc_ok, op, key, plan, wHandoffAcc]
  have hS0 : SmallView { v with sbs := listPut u64Eqb v.sbs sb rec' } :=
    ⟨hCapSb, hS.2⟩
  rcases eval_store_new_operation hM0 hS0 sb op (.Pause rec.generation) idx hIdx plan hPlanDef with
    ⟨w1, hStoreOp, hM1⟩
  let vOp : WorldView :=
    { v with
      sbs := listPut u64Eqb v.sbs sb rec'
      ops := listPut opKeyEqb v.ops key
        { sandbox := sb, operation := op, input := .Pause rec.generation, result := none }
      plans := listPut opKeyEqb v.plans key plan }
  have hSOp : SmallView vOp :=
    ⟨hCapSb, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hCapOps, hCapPlans, hS.2.2.2.2.2.2.2.2⟩
  have hDOp : DenyAllView vOp := hD
  have hCur1 : listLookup u64Eqb vOp.sbs sb = some rec' :=
    listLookup_listPut_self u64Eqb v.sbs sb rec' (by simp [u64Eqb])
  rcases eval_enqueue_fresh hM1 hDOp hSOp c1 (by simp [c1, denyAllCmd]) nextEp (by simp [c1, wCmdEp])
      rec' hCur1 op rfl rfl hNoE1 hNoC1 with ⟨w2, hEnq1, hM2⟩
  let v2 : WorldView :=
    { vOp with
      logs := listPut logEffEqb v.logs e1.logical lr1
      effKeys := listInsertUnique effEqb v.effKeys e1
      effs := listPut effEqb v.effs e1 .Committed
      inflight := listInsertUnique effEqb v.inflight e1 }
  have hD2 : DenyAllView v2 :=
    ⟨listPut_mem_fst logEffEqb denyAllLogEff _ _ _ hD.1 (by simp [e1, c1, denyAllLogEff, denyAllCmd]),
     listInsertUnique_mem effEqb denyAllEff _ _ hD.2.1 (by simp [e1, c1, denyAllEff, denyAllCmd]),
     listPut_mem_fst effEqb denyAllEff _ _ _ hD.2.2.1 (by simp [e1, c1, denyAllEff, denyAllCmd]),
     listInsertUnique_mem effEqb denyAllEff _ _ hD.2.2.2 (by simp [e1, c1, denyAllEff, denyAllCmd])⟩
  have hS2 : SmallView v2 :=
    ⟨hSOp.1, hSOp.2.1, hSOp.2.2.1, hSOp.2.2.2.1, hSOp.2.2.2.2.1, hSOp.2.2.2.2.2.1,
      hSOp.2.2.2.2.2.2.1, hSOp.2.2.2.2.2.2.2.1, hSOp.2.2.2.2.2.2.2.2.1,
      Nat.le_trans (listPut_length_le _ _ _ _) (by omega),
      Nat.le_trans (listInsertUnique_length_le _ _ _) (by omega),
      Nat.le_trans (listPut_length_le _ _ _ _) (by omega),
      Nat.le_trans (listInsertUnique_length_le _ _ _) (by omega)⟩
  have hCur2 : listLookup u64Eqb v2.sbs sb = some rec' := hCur1
  have hNoC2' : listLookup logEffEqb v2.logs { command := c2 } = none := by
    rw [show v2.logs = listPut logEffEqb v.logs e1.logical lr1 from rfl,
      listLookup_listPut_ne logEffEqb denyAllLogEff logEffEqb_iff_eq _ _ _ _ hD.1
        (by simp [e1, c1, denyAllLogEff, denyAllCmd]) (by simp [e1, c1, c2])]
    exact hNoC2
  have hNoE2' : listLookup effEqb v2.effs e2 = none := by
    rw [show v2.effs = listPut effEqb v.effs e1 .Committed from rfl,
      listLookup_listPut_ne effEqb denyAllEff effEqb_iff_eq _ _ _ _ hD.2.2.1
        (by simp [e1, c1, denyAllEff, denyAllCmd]) (by simp [e1, e2, c1, c2])]
    exact hNoE2
  rcases eval_enqueue_fresh hM2 hD2 hS2 c2 (by simp [c2, denyAllCmd]) nextEp (by simp [c2, wCmdEp])
      rec' hCur2 op rfl rfl hNoE2' hNoC2' with ⟨w3, hEnq2, hM3⟩
  have hBegin : Extracted.SandboxControllerCore.transition.begin_pause w sb rec opId vm nextEp = ok w3 := by
    unfold Extracted.SandboxControllerCore.transition.begin_pause
    rw [world_clone_eq, bind_tc_ok, sandbox_record_clone_eq rec hPol hDes hEff, bind_tc_ok,
      hPutS, bind_tc_ok, hStoreOp, bind_tc_ok, hEnq1, bind_tc_ok, hEnq2]
  refine ⟨{ event := .AcceptPause (.Tenant actor) sb opId, next := w3 }, ?_, hM3⟩
  unfold Extracted.SandboxControllerCore.request.handle
    Extracted.SandboxControllerCore.request.handle_pause
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hNT, hVm, hOwn, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.transition.authorized,
    Extracted.SandboxControllerCore.model.Actor.Insts.CoreCmpPartialEqActor.eq,
    Extracted.SandboxControllerCore.model.Actor.read_discriminant,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    store_contains_key_eq Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations key, hM.ops, hNoOp,
    store_contains_key_eq Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, hNoPl,
    hSlotRel, hEpLt, hEpAdd, hBegin, key]
  simp [core.option.Option.is_some]

private theorem eval_req_resume_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (opId : CoreOperationId)
    (actor : Extracted.SandboxControllerCore.ids.TenantId)
    (rec : CoreSandboxRecord) (src : CoreRestoreSource) (snap : Extracted.SandboxControllerCore.model.Snapshot)
    (idx : WResIdx) (nextEp nextGen : Std.U64)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hUp : v.up = true) (hPh : rec.phase = .Paused) (hNT : rec.terminal = false)
    (hDur : rec.durable_snapshot = some src)
    (hSnap : listLookup u64Eqb v.snaps src.snapshot = some snap)
    (hSnapOk : snap.owner = rec.owner ∧ snap.sandbox = sb ∧ snap.workspace = rec.workspace ∧
      snap.manifest = src.manifest ∧ snap.stage = .Durable ∧ snap.immutable = true)
    (hNoOp : listLookup opKeyEqb v.ops { sandbox := sb, operation := opId } = none)
    (hNoPl : listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = none)
    (hOwn : actor = rec.owner)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hEpLt : rec.epoch ≠ core.num.U64.MAX) (hEp : nextEp.val = rec.epoch.val + 1)
    (hGenLt : rec.generation ≠ core.num.U64.MAX) (hGen : nextGen.val = rec.generation.val + 1)
    (hNoC : listLookup logEffEqb v.logs { command := .InstallFence sb nextEp false } = none)
    (hNoE : listLookup effEqb v.effs { logical := { command := .InstallFence sb nextEp false }, attempt := 0#u64 } = none)
    (hCapSb : (listPut u64Eqb v.sbs sb { rec with phase := .Starting, epoch := nextEp, generation := nextGen, current_vm := none, restore_from := some src, net_slot := none, desired := .Closed, effective := .Closed, current_operation := some { id := opId, epoch := nextEp, kind := .Resume, status := .Pending } }).length ≤ 4)
    (hCapOps : (listPut opKeyEqb v.ops { sandbox := sb, operation := opId } { sandbox := sb, operation := { id := opId, epoch := nextEp, kind := .Resume, status := .Pending }, input := .Resume src, result := none }).length ≤ 8)
    (hCapPlans : (listPut opKeyEqb v.plans { sandbox := sb, operation := opId } { key := { sandbox := sb, operation := opId }, epoch := nextEp, generation := nextGen, vm := none, slot := none, restore_from := some src, target_snapshot := none, capture := none, stop_vms := idx.vms, close_slots := idx.slots, retry_limit := 3#u64, sealed := false }).length ≤ 8)
    (hCapLogs : v.logs.length ≤ 19) (hCapKeys : v.effKeys.length ≤ 19)
    (hCapEffs : v.effs.length ≤ 19) (hCapInf : v.inflight.length ≤ 19) :
    let op : CoreOperation := { id := opId, epoch := nextEp, kind := .Resume, status := .Pending }
    let key : WOpKey := { sandbox := sb, operation := opId }
    let plan : WPlan :=
      { key := key, epoch := nextEp, generation := nextGen, vm := none, slot := none,
        restore_from := some src, target_snapshot := none, capture := none,
        stop_vms := idx.vms, close_slots := idx.slots, retry_limit := 3#u64, sealed := false }
    let c1 : WCmd := .InstallFence sb nextEp false
    let e1 : CoreEffectId := { logical := { command := c1 }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation key, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    let v1 : WorldView :=
      { v with
        sbs := listPut u64Eqb v.sbs sb
          { rec with phase := .Starting, epoch := nextEp, generation := nextGen, current_vm := none,
                     restore_from := some src, net_slot := none, desired := .Closed,
                     effective := .Closed, current_operation := some op }
        ops := listPut opKeyEqb v.ops key
          { sandbox := sb, operation := op, input := .Resume src, result := none }
        plans := listPut opKeyEqb v.plans key plan
        logs := listPut logEffEqb v.logs e1.logical lr1
        effKeys := listInsertUnique effEqb v.effKeys e1
        effs := listPut effEqb v.effs e1 .Committed
        inflight := listInsertUnique effEqb v.inflight e1 }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.request.handle w
        (.Resume { actor := .Tenant actor, sandbox := sb, operation := opId }) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next v1 := by
  intro op key plan c1 e1 lr1 v1
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  let rec' : CoreSandboxRecord :=
    { rec with phase := .Starting, epoch := nextEp, generation := nextGen, current_vm := none,
               restore_from := some src, net_slot := none, desired := .Closed,
               effective := .Closed, current_operation := some op }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  have hM0 : Matches { w with sandboxes := sSb } { v with sbs := listPut u64Eqb v.sbs sb rec' } :=
    ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences,
      hM.ops, hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
  have hCur0 : listLookup u64Eqb (listPut u64Eqb v.sbs sb rec') sb = some rec' :=
    listLookup_listPut_self u64Eqb v.sbs sb rec' (by simp [u64Eqb])
  have hPlanDef : Extracted.SandboxControllerCore.transition.initial_operation_plan
      { w with sandboxes := sSb } sb op (.Resume src) = ok plan := by
    unfold Extracted.SandboxControllerCore.transition.initial_operation_plan
    rw [res_index_get_ok hM0 sb idx hIdx, bind_tc_ok,
      store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb sSb sb, hM0.sbs, hCur0, bind_tc_ok]
    simp [Extracted.SandboxControllerCore.transition.operation_key,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.transition.DEFAULT_RETRY_LIMIT,
      read_discriminant, bind_tc_ok, op, key, plan, rec']
  have hS0 : SmallView { v with sbs := listPut u64Eqb v.sbs sb rec' } := ⟨hCapSb, hS.2⟩
  rcases eval_store_new_operation hM0 hS0 sb op (.Resume src) idx hIdx plan hPlanDef with
    ⟨w1, hStoreOp, hM1⟩
  let vOp : WorldView :=
    { v with
      sbs := listPut u64Eqb v.sbs sb rec'
      ops := listPut opKeyEqb v.ops key
        { sandbox := sb, operation := op, input := .Resume src, result := none }
      plans := listPut opKeyEqb v.plans key plan }
  have hSOp : SmallView vOp :=
    ⟨hCapSb, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hCapOps, hCapPlans, hS.2.2.2.2.2.2.2.2⟩
  rcases eval_enqueue_fresh hM1 hD hSOp c1 (by simp [c1, denyAllCmd]) nextEp (by simp [c1, wCmdEp])
      rec' hCur0 op rfl rfl hNoE hNoC with ⟨w2, hEnq, hM2⟩
  have hBegin : Extracted.SandboxControllerCore.transition.begin_resume
      w sb rec opId src nextEp nextGen = ok w2 := by
    unfold Extracted.SandboxControllerCore.transition.begin_resume
    rw [world_clone_eq, bind_tc_ok, sandbox_record_clone_eq rec hPol hDes hEff, bind_tc_ok,
      hPutS, bind_tc_ok, hStoreOp, bind_tc_ok, hEnq]
  have hSnapCheck : Extracted.SandboxControllerCore.request.usable_snapshot_check w sb rec src = ok true := by
    unfold Extracted.SandboxControllerCore.request.usable_snapshot_check
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots src.snapshot, hM.snaps, hSnap, bind_tc_ok]
    rcases hSnapOk with ⟨h1, h2, h3, h4, h5, h6⟩
    simp [h1, h2, h3, h4, h5, h6,
      Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
      Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
      read_discriminant, bind_tc_ok]
  have hUpW : w.controller_up = true := hM.up.trans hUp
  have hSlotRel : Extracted.SandboxControllerCore.request.slot_releasing w sb = ok false := by
    simp [Extracted.SandboxControllerCore.request.slot_releasing, hM.maint, bind_tc_ok]
  refine ⟨{ event := .AcceptResume (.Tenant actor) sb opId, next := w2 }, ?_, hM2⟩
  unfold Extracted.SandboxControllerCore.request.handle
    Extracted.SandboxControllerCore.request.handle_resume
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hNT, hDur, hSnapCheck, hOwn, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.transition.authorized,
    Extracted.SandboxControllerCore.model.Actor.Insts.CoreCmpPartialEqActor.eq,
    Extracted.SandboxControllerCore.model.Actor.read_discriminant,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    store_contains_key_eq Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations key, hM.ops, hNoOp,
    store_contains_key_eq Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, hNoPl,
    hSlotRel, hEpLt, hGenLt, u64_succ_eq rec.epoch nextEp hEpLt hEp,
    u64_succ_eq rec.generation nextGen hGenLt hGen, hBegin, key]
  simp [core.option.Option.is_some]

private theorem eval_sched_reserve_pause_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hS : SmallView v)
    (sb : CoreSandboxId) (opId : CoreOperationId) (rec : CoreSandboxRecord)
    (op : CoreOperation) (plan : WPlan) (vm : CoreVmId)
    (nextSnap nextMan : Std.U64)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hOp : rec.current_operation = some op) (hOpId : op.id = opId)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := opId } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧ plan.sealed = false ∧ plan.vm = none ∧
      plan.target_snapshot = none ∧ plan.capture = some wHandoffAcc)
    (hVm : rec.current_vm = some vm)
    (hNoSnap : listLookup u64Eqb v.snaps v.nsnap = none)
    (hSnLt : v.nsnap ≠ core.num.U64.MAX) (hSn : nextSnap.val = v.nsnap.val + 1)
    (hMnLt : v.nman ≠ core.num.U64.MAX) (hMn : nextMan.val = v.nman.val + 1) :
    let key : WOpKey := { sandbox := sb, operation := opId }
    let tgt : CoreRestoreSource := { snapshot := v.nsnap, manifest := { digest := v.nman } }
    let v1 : WorldView :=
      { v with
        plans := listPut opKeyEqb v.plans key
          { plan with vm := some vm, target_snapshot := some tgt, sealed := true }
        nsnap := nextSnap
        nman := nextMan }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w (.ReservePauseSnapshot key) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next v1 := by
  intro key tgt v1
  have hCapP : w.operation_plans.entries.val.length < Usize.max := by
    rw [hM.plans]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.1; omega)
  let plan' : WPlan := { plan with vm := some vm, target_snapshot := some tgt, sealed := true }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key plan' hCapP with ⟨sPl, hPutP, hPlVal⟩
  have hRes : Extracted.SandboxControllerCore.transition.reserve_pause_snapshot w key plan vm =
      ok (some { w with operation_plans := sPl, next_snapshot_id := nextSnap, next_manifest_digest := nextMan }) := by
    unfold Extracted.SandboxControllerCore.transition.reserve_pause_snapshot
    rw [hM.nsnap, hM.nman, if_neg hSnLt, if_neg hMnLt, world_clone_eq, bind_tc_ok,
      u64_succ_eq v.nsnap nextSnap hSnLt hSn, bind_tc_ok,
      u64_succ_eq v.nman nextMan hMnLt hMn, bind_tc_ok,
      op_plan_clone_eq plan, bind_tc_ok, hPutP, bind_tc_ok]
  rcases hPOk with ⟨hPK, hPE, hPG, hPS, hPV, hPT, hPC⟩
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .ReservePauseSnapshot key v.nsnap { digest := v.nman }
            next := { w with operation_plans := sPl, next_snapshot_id := nextSnap, next_manifest_digest := nextMan } },
    ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.scheduler.handle_scheduler
      Extracted.SandboxControllerCore.scheduler.handle_reserve_pause_snapshot
    dsimp only
    rw [if_pos hUpW,
      store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    simp only [hPh, hNT, hOp, hOpId, hPK, hPE, hPG, hPS, hPV, hPT, hPC, hVm, hM.nsnap, hM.nman,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.scheduler.capture_accepts_registration,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
      Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      core.option.Option.is_some, read_discriminant,
      store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans,
      store_contains_key_eq Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
        u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
        w.snapshots v.nsnap, hM.snaps, hNoSnap, hRes, bind_tc_ok, wHandoffAcc, ↓reduceIte]
    rw [show listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = some plan from hPlan]
    simp [bind_tc_ok, key, hPK, hPE, hPG, hPS, hPV, hPT, hPC, hVm, hNoSnap, hRes, wHandoffAcc,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
      Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      core.option.Option.is_some, read_discriminant]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hPlVal.trans (by rw [hM.plans]), hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, rfl, rfl, hM.up, hM.fsEmpty⟩

private theorem eval_sched_seal_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vmId : CoreVmId) (vm : Extracted.SandboxControllerCore.model.Vm)
    (snap : CoreSnapshotId) (man : CoreManifestRef)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hOp : rec.current_operation = some op)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧ plan.sealed = true ∧
      plan.target_snapshot = some { snapshot := snap, manifest := man } ∧
      plan.capture = some wHandoffAcc ∧ plan.vm = some vmId)
    (hCurVm : rec.current_vm = some vmId)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.owner = rec.owner ∧ vm.sandbox = sb ∧ vm.generation = rec.generation ∧ vm.status = .Frozen)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := rec.epoch, terminal := false })
    (hFreezeOk : Extracted.SandboxControllerCore.effect.effect_succeeded_check w
      (.FreezeVm sb rec.epoch rec.generation vmId) = ok true)
    (hNoSnap : listLookup u64Eqb v.snaps snap = none)
    (hOpEp : op.epoch = rec.epoch)
    (hNoC : listLookup logEffEqb v.logs { command := .SealSnapshot sb rec.epoch rec.generation vmId rec.workspace snap man } = none)
    (hNoE : listLookup effEqb v.effs { logical := { command := .SealSnapshot sb rec.epoch rec.generation vmId rec.workspace snap man }, attempt := 0#u64 } = none) :
    let cmd : WCmd := .SealSnapshot sb rec.epoch rec.generation vmId rec.workspace snap man
    let e1 : CoreEffectId := { logical := { command := cmd }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation { sandbox := sb, operation := op.id }, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w (.SealSnapshot sb snap man) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          logs := listPut logEffEqb v.logs e1.logical lr1
          effKeys := listInsertUnique effEqb v.effKeys e1
          effs := listPut effEqb v.effs e1 .Committed
          inflight := listInsertUnique effEqb v.inflight e1 } := by
  intro cmd e1 lr1
  rcases eval_enqueue_fresh hM hD hS cmd (by simp [cmd, denyAllCmd]) rec.epoch (by simp [cmd, wCmdEp])
      rec hRec op hOp hOpEp hNoE hNoC with ⟨w1, hEnq, hM1⟩
  rcases hPOk with ⟨hPK, hPE, hPG, hPS, hPT, hPC, hPV⟩
  rcases hVmOk with ⟨hVO, hVS, hVG, hVSt⟩
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .ScheduleSealSnapshot sb snap man, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.scheduler.handle_scheduler
    Extracted.SandboxControllerCore.scheduler.handle_schedule_seal_snapshot
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hOp, hPK, hPE, hPG, hPS, hPT, hPC, hPV, hCurVm, hVO, hVS, hVG, hVSt,
    hFreezeOk, cmd, wHandoffAcc, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
    Extracted.SandboxControllerCore.model.VmStatus.read_discriminant,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    Extracted.SandboxControllerCore.scheduler.capture_accepts_registration,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
    Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
    Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    store_contains_key_eq Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snap, hM.snaps, hNoSnap,
    world_clone_eq, hEnq]
  simp [bind_tc_ok, Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq]

private theorem eval_sched_commit_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vmId : CoreVmId) (snapId : CoreSnapshotId) (snap : Extracted.SandboxControllerCore.model.Snapshot)
    (hUp : v.up = true) (hSnap : listLookup u64Eqb v.snaps snapId = some snap)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hSnapOk : snap.sandbox = sb ∧ snap.source_generation = rec.generation ∧
      snap.workspace = rec.workspace ∧ snap.stage = .LocalSealed)
    (hPh : rec.phase = .Pausing) (hOp : rec.current_operation = some op)
    (hKind : op.kind = .Pause) (hOpEp : op.epoch = rec.epoch)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧ plan.capture = some wHandoffAcc)
    (hCurVm : rec.current_vm = some vmId)
    (hSealOk : Extracted.SandboxControllerCore.effect.effect_succeeded_check w
      (.SealSnapshot sb rec.epoch rec.generation vmId rec.workspace snapId snap.manifest) = ok true)
    (hNoC : listLookup logEffEqb v.logs { command := .CommitSnapshot sb rec.epoch rec.generation snapId snap.manifest } = none)
    (hNoE : listLookup effEqb v.effs { logical := { command := .CommitSnapshot sb rec.epoch rec.generation snapId snap.manifest }, attempt := 0#u64 } = none) :
    let cmd : WCmd := .CommitSnapshot sb rec.epoch rec.generation snapId snap.manifest
    let e1 : CoreEffectId := { logical := { command := cmd }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation { sandbox := sb, operation := op.id }, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w (.CommitSnapshot sb snapId) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          logs := listPut logEffEqb v.logs e1.logical lr1
          effKeys := listInsertUnique effEqb v.effKeys e1
          effs := listPut effEqb v.effs e1 .Committed
          inflight := listInsertUnique effEqb v.inflight e1 } := by
  intro cmd e1 lr1
  rcases eval_enqueue_fresh hM hD hS cmd (by simp [cmd, denyAllCmd]) rec.epoch (by simp [cmd, wCmdEp])
      rec hRec op hOp hOpEp hNoE hNoC with ⟨w1, hEnq, hM1⟩
  rcases hSnapOk with ⟨hSS, hSG, hSW, hSSt⟩
  rcases hPOk with ⟨hPK, hPE, hPG, hPC⟩
  have hCurCap := eval_current_capture_some hM sb rec op hOp hKind hOpEp plan hPlan hPK hPE hPG
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .ScheduleCommitSnapshot sb snapId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.scheduler.handle_scheduler
    Extracted.SandboxControllerCore.scheduler.handle_schedule_commit_snapshot
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snapId, hM.snaps, hSnap, bind_tc_ok]
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hSS, hSG, hSW, hSSt, hPh, hCurCap, hPC, hCurVm, hSealOk, cmd, wHandoffAcc,
    bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
    Extracted.SandboxControllerCore.scheduler.capture_accepts_registration,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
    Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
    Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
    world_clone_eq, hEnq]
  simp [bind_tc_ok]

private theorem eval_sched_reserve_startup_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hS : SmallView v)
    (sb : CoreSandboxId) (opId : CoreOperationId) (rec : CoreSandboxRecord)
    (op : CoreOperation) (plan : WPlan) (nextVm nextSlot : Std.U64)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hOp : rec.current_operation = some op) (hOpId : op.id = opId)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := opId } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧ plan.sealed = false ∧ plan.vm = none ∧
      plan.slot = none ∧ plan.restore_from = rec.restore_from)
    (hNoVm : listLookup u64Eqb v.vms v.nvm = none)
    (hNoSl : listLookup u64Eqb v.slots v.nsl = none)
    (hVmLt : v.nvm ≠ core.num.U64.MAX) (hVmS : nextVm.val = v.nvm.val + 1)
    (hSlLt : v.nsl ≠ core.num.U64.MAX) (hSlS : nextSlot.val = v.nsl.val + 1)
    (hCapV : plan.stop_vms.val.length ≤ 8) (hCapSl : plan.close_slots.val.length ≤ 8) :
    let key : WOpKey := { sandbox := sb, operation := opId }
    ∃ (vStop : alloc.vec.Vec CoreVmId) (vClose : alloc.vec.Vec CoreNetSlotId)
      (dec : CoreRequestDecision),
      vStop.val = listInsertUnique u64Eqb plan.stop_vms.val v.nvm ∧
      vClose.val = listInsertUnique u64Eqb plan.close_slots.val v.nsl ∧
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w (.ReserveStartup key) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          plans := listPut opKeyEqb v.plans key
            { plan with vm := some v.nvm, slot := some v.nsl, stop_vms := vStop, close_slots := vClose, sealed := true }
          nvm := nextVm
          nsl := nextSlot } := by
  intro key
  have hCapP : w.operation_plans.entries.val.length < Usize.max := by
    rw [hM.plans]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.1; omega)
  rcases trans_insert_unique_eq Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb (fun _ => rfl) u64_id_eq_vm plan.stop_vms v.nvm (by scalar_tac) with
    ⟨vStop, hInsV, hStopVal⟩
  rcases trans_insert_unique_eq Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb (fun _ => rfl) u64_id_eq_slot plan.close_slots v.nsl (by scalar_tac) with
    ⟨vClose, hInsSl, hCloseVal⟩
  let plan' : WPlan :=
    { plan with vm := some v.nvm, slot := some v.nsl, stop_vms := vStop, close_slots := vClose, sealed := true }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key plan' hCapP with ⟨sPl, hPutP, hPlVal⟩
  have hRes : Extracted.SandboxControllerCore.transition.reserve_startup_resources w key plan =
      ok (some { w with operation_plans := sPl, next_vm_id := nextVm, next_slot_id := nextSlot }) := by
    unfold Extracted.SandboxControllerCore.transition.reserve_startup_resources
    rw [hM.nvm, hM.nsl, if_neg hVmLt, if_neg hSlLt, world_clone_eq, bind_tc_ok,
      u64_succ_eq v.nvm nextVm hVmLt hVmS, bind_tc_ok,
      u64_succ_eq v.nsl nextSlot hSlLt hSlS, bind_tc_ok,
      op_plan_clone_eq plan, bind_tc_ok, hInsV, bind_tc_ok, hInsSl, bind_tc_ok, hPutP, bind_tc_ok]
  rcases hPOk with ⟨hPK, hPE, hPG, hPS, hPV, hPSl, hPR⟩
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨vStop, vClose,
    { event := .ReserveStartupResources key v.nvm v.nsl
      next := { w with operation_plans := sPl, next_vm_id := nextVm, next_slot_id := nextSlot } },
    hStopVal, hCloseVal, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.scheduler.handle_scheduler
      Extracted.SandboxControllerCore.scheduler.handle_reserve_startup
    dsimp only
    rw [if_pos hUpW,
      store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    simp only [hPh, hNT, hOp, hOpId, hPK, hPE, hPG, hPS, hPV, hPSl, hPR, hM.nvm, hM.nsl,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      core.option.Option.is_some, core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      opt_restore_eq_eqb, optRestoreSourceEqb, read_discriminant,
      store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans,
      store_contains_key_eq Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
        u64Eqb u64_id_eq_vm w.vms v.nvm, hM.vms, hNoVm,
      store_contains_key_eq Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        u64Eqb u64_id_eq_slot w.net_slots v.nsl, hM.slots, hNoSl, hRes, bind_tc_ok]
    rw [show listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = some plan from hPlan]
    simp [bind_tc_ok, key, hPK, hPE, hPG, hPS, hPV, hPSl, hPR, hNoVm, hNoSl, hRes,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      core.option.Option.is_some, core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      opt_restore_eq_eqb, optRestoreSourceEqb, read_discriminant]
    cases rec.restore_from <;> simp [restoreSourceEqb]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences, hM.ops,
      hPlVal.trans (by rw [hM.plans]), hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      rfl, rfl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_sched_dispatch_prepare_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vmId : CoreVmId) (slotId : CoreNetSlotId) (src : CoreRestoreSource)
    (snap : Extracted.SandboxControllerCore.model.Snapshot)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hOp : rec.current_operation = some op) (hOpEp : op.epoch = rec.epoch)
    (hResFrom : rec.restore_from = some src) (hDur : rec.durable_snapshot = some src)
    (hSnap : listLookup u64Eqb v.snaps src.snapshot = some snap)
    (hSnapOk : snap.owner = rec.owner ∧ snap.sandbox = sb ∧ snap.workspace = rec.workspace ∧
      snap.manifest = src.manifest ∧ snap.stage = .Durable ∧ snap.immutable = true)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧ plan.sealed = true ∧ plan.vm = some vmId ∧
      plan.slot = some slotId ∧ plan.restore_from = some src)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := rec.epoch, terminal := false })
    (hNoVm : listLookup u64Eqb v.vms vmId = none)
    (hNoSl : listLookup u64Eqb v.slots slotId = none)
    (hNoC : listLookup logEffEqb v.logs { command := .PrepareVm sb rec.epoch rec.generation vmId slotId (some src) } = none)
    (hNoE : listLookup effEqb v.effs { logical := { command := .PrepareVm sb rec.epoch rec.generation vmId slotId (some src) }, attempt := 0#u64 } = none) :
    let cmd : WCmd := .PrepareVm sb rec.epoch rec.generation vmId slotId (some src)
    let e1 : CoreEffectId := { logical := { command := cmd }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation { sandbox := sb, operation := op.id }, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w (.DispatchPrepare sb vmId slotId) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          logs := listPut logEffEqb v.logs e1.logical lr1
          effKeys := listInsertUnique effEqb v.effKeys e1
          effs := listPut effEqb v.effs e1 .Committed
          inflight := listInsertUnique effEqb v.inflight e1 } := by
  intro cmd e1 lr1
  rcases eval_enqueue_fresh hM hD hS cmd (by simp [cmd, denyAllCmd]) rec.epoch (by simp [cmd, wCmdEp])
      rec hRec op hOp hOpEp hNoE hNoC with ⟨w1, hEnq, hM1⟩
  rcases hPOk with ⟨hPK, hPE, hPG, hPS, hPV, hPSl, hPR⟩
  rcases hSnapOk with ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .DispatchPrepare sb vmId slotId (some src), next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.scheduler.handle_scheduler
    Extracted.SandboxControllerCore.scheduler.handle_dispatch_prepare
    Extracted.SandboxControllerCore.scheduler.restore_source_ready_check
    Extracted.SandboxControllerCore.scheduler.usable_snapshot_check
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hNT, hOp, hPK, hPE, hPG, hPS, hPV, hPSl, hPR, hResFrom, hDur,
    hS1, hS2, hS3, hS4, hS5, hS6, cmd, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    store_contains_key_eq Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hNoVm,
    store_contains_key_eq Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hNoSl,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots src.snapshot, hM.snaps, hSnap,
    world_clone_eq, hEnq]
  simp [bind_tc_ok, Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq]

private theorem eval_sched_stop_vm_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (gen : Std.U64) (vmId : CoreVmId)
    (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vm : Extracted.SandboxControllerCore.model.Vm)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Revoking) (hTerm : rec.terminal = true)
    (hOp : rec.current_operation = some op) (hOpEp : op.epoch = rec.epoch)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation)
    (hPlanned : listContains u64Eqb plan.stop_vms.val vmId = true)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := rec.epoch, terminal := true })
    (hFenceOk : Extracted.SandboxControllerCore.effect.effect_succeeded_check w
      (.InstallFence sb rec.epoch true) = ok true)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.sandbox = sb ∧ vm.generation = gen ∧ vm.status = .Executing)
    (hNoC : listLookup logEffEqb v.logs { command := .StopVm sb rec.epoch gen vmId } = none)
    (hNoE : listLookup effEqb v.effs { logical := { command := .StopVm sb rec.epoch gen vmId }, attempt := 0#u64 } = none) :
    let cmd : WCmd := .StopVm sb rec.epoch gen vmId
    let e1 : CoreEffectId := { logical := { command := cmd }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation { sandbox := sb, operation := op.id }, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.scheduler.handle_scheduler w (.StopVm sb gen vmId) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          logs := listPut logEffEqb v.logs e1.logical lr1
          effKeys := listInsertUnique effEqb v.effKeys e1
          effs := listPut effEqb v.effs e1 .Committed
          inflight := listInsertUnique effEqb v.inflight e1 } := by
  intro cmd e1 lr1
  rcases eval_enqueue_fresh hM hD hS cmd (by simp [cmd, denyAllCmd]) rec.epoch (by simp [cmd, wCmdEp])
      rec hRec op hOp hOpEp hNoE hNoC with ⟨w1, hEnq, hM1⟩
  rcases hPOk with ⟨hPK, hPE, hPG⟩
  rcases hVmOk with ⟨hVS, hVG, hVSt⟩
  have hCont : core.slice.Slice.contains
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      (alloc.vec.Vec.deref plan.stop_vms) vmId = ok true := by
    unfold core.slice.Slice.contains
    have hMem : vmId ∈ (alloc.vec.Vec.deref plan.stop_vms).val := by
      have : ∀ (l : List CoreVmId), listContains u64Eqb l vmId = true → vmId ∈ l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons hd tl ih =>
          intro h; dsimp only [listContains] at h
          cases hEq : u64Eqb hd vmId with
          | true => exact List.mem_cons.mpr (Or.inl (by simpa [u64Eqb] using hEq : hd = vmId).symm)
          | false =>
            rw [if_neg (by rw [hEq]; decide)] at h
            exact List.mem_cons.mpr (Or.inr (ih h))
      simpa [alloc.vec.Vec.deref] using this plan.stop_vms.val hPlanned
    have hAny : ∀ (l : List CoreVmId), vmId ∈ l →
        List.anyM (Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq vmId) l = ok true := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons hd tl ih =>
        intro h; simp only [List.anyM, List.mem_cons] at h ⊢
        rw [u64_id_eq_vm vmId hd, bind_tc_ok]
        rcases h with rfl | hT
        · simp [u64Eqb, pure]
        · cases hb : u64Eqb vmId hd <;> simp [ih hT, pure]
    exact hAny _ hMem
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .ScheduleStopVm sb gen vmId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.scheduler.handle_scheduler
    Extracted.SandboxControllerCore.scheduler.handle_schedule_stop_vm
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hTerm, hOp, hPK, hPE, hPG, hVS, hVG, hVSt, hFenceOk, hCont, cmd, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    Extracted.SandboxControllerCore.scheduler.stoppable_vm_status,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm,
    world_clone_eq, hEnq]
  simp [bind_tc_ok, Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq]

/-! ### Step B2 Batch 2: `handle_kill`, `worker.handle_worker`, `publication.handle_publication` -/

private theorem eval_req_kill_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (opId : CoreOperationId)
    (actor : Extracted.SandboxControllerCore.ids.TenantId)
    (rec : CoreSandboxRecord) (prevOp : CoreOperation) (prevLed : WOpRec)
    (idx : WResIdx) (nextEp : Std.U64)
    (effOut : Extracted.SandboxControllerCore.model.Authority)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hNotDest : rec.phase ≠ .Destroyed) (hNT : rec.terminal = false)
    (hPrevOp : rec.current_operation = some prevOp) (hPrevPend : prevOp.status = .Pending)
    (hPrevLed : listLookup opKeyEqb v.ops { sandbox := sb, operation := prevOp.id } = some prevLed)
    (hPrevOk : prevLed.operation = prevOp ∧ prevLed.result = none)
    (hPrevNotCreate : ∀ f p np, prevLed.input ≠ .Create f p np)
    (hNoOp : listLookup opKeyEqb v.ops { sandbox := sb, operation := opId } = none)
    (hNoPl : listLookup opKeyEqb v.plans { sandbox := sb, operation := opId } = none)
    (hOwn : actor = rec.owner)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hWithout : Extracted.SandboxControllerCore.model.Authority.without_resume rec.effective = ok effOut)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hEpLt : rec.epoch ≠ core.num.U64.MAX) (hEp : nextEp.val = rec.epoch.val + 1)
    (hNoC : listLookup logEffEqb v.logs { command := .InstallFence sb nextEp true } = none)
    (hNoE : listLookup effEqb v.effs { logical := { command := .InstallFence sb nextEp true }, attempt := 0#u64 } = none)
    (hPlansBound : ∀ plans',
      plans' = v.plans.foldl (fun acc (p : WOpKey × WPlan) =>
        if p.1.sandbox = sb && p.2.capture.isSome then
          listPut opKeyEqb acc p.1
            { p.2 with capture := p.2.capture.map (fun h => { h with eligibility := .Revoked }) }
        else acc) v.plans →
      plans'.length ≤ 7)
    (hCapOps : (listPut opKeyEqb v.ops { sandbox := sb, operation := prevOp.id }
      { prevLed with
        operation := { prevLed.operation with status := .Failed .Cancelled }
        result := some (.Failed .Cancelled) }).length ≤ 7)
    (hCapSb : (listPut u64Eqb v.sbs sb
      { rec with phase := .Revoking, terminal := true, epoch := nextEp,
                 desired := .Closed, effective := effOut,
                 current_operation := some { id := opId, epoch := nextEp, kind := .Kill, status := .Pending } }).length ≤ 4)
    (hCapLogs : v.logs.length ≤ 19) (hCapKeys : v.effKeys.length ≤ 19)
    (hCapEffs : v.effs.length ≤ 19) (hCapInf : v.inflight.length ≤ 19) :
    let op : CoreOperation := { id := opId, epoch := nextEp, kind := .Kill, status := .Pending }
    let key : WOpKey := { sandbox := sb, operation := opId }
    let prevKey : WOpKey := { sandbox := sb, operation := prevOp.id }
    let plansRev := v.plans.foldl (fun acc (p : WOpKey × WPlan) =>
      if p.1.sandbox = sb && p.2.capture.isSome then
        listPut opKeyEqb acc p.1
          { p.2 with capture := p.2.capture.map (fun h => { h with eligibility := .Revoked }) }
      else acc) v.plans
    let opsSup := listPut opKeyEqb v.ops prevKey
      { prevLed with
        operation := { prevLed.operation with status := .Failed .Cancelled }
        result := some (.Failed .Cancelled) }
    let plan : WPlan :=
      { key := key, epoch := nextEp, generation := rec.generation, vm := none, slot := none,
        restore_from := none, target_snapshot := none, capture := none,
        stop_vms := idx.vms, close_slots := idx.slots, retry_limit := 3#u64, sealed := true }
    let c1 : WCmd := .InstallFence sb nextEp true
    let e1 : CoreEffectId := { logical := { command := c1 }, attempt := 0#u64 }
    let lr1 : WLogRec := { origin := .Operation key, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ dec : CoreRequestDecision,
      Extracted.SandboxControllerCore.request.handle w
        (.Kill { actor := .Tenant actor, sandbox := sb, operation := opId }) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          sbs := listPut u64Eqb v.sbs sb
            { rec with phase := .Revoking, terminal := true, epoch := nextEp,
                       desired := .Closed, effective := effOut, current_operation := some op }
          ops := listPut opKeyEqb opsSup key
            { sandbox := sb, operation := op, input := .Kill rec.generation, result := none }
          plans := listPut opKeyEqb plansRev key plan
          logs := listPut logEffEqb v.logs e1.logical lr1
          effKeys := listInsertUnique effEqb v.effKeys e1
          effs := listPut effEqb v.effs e1 .Committed
          inflight := listInsertUnique effEqb v.inflight e1 } := by
  intro op key prevKey plansRev opsSup plan c1 e1 lr1
  rcases eval_revoke_capture_exact hM hM hS hS sb with ⟨pOut, hPOutEq, w1, hRev, hM1⟩
  have hPLen : pOut.length ≤ 7 := hPlansBound pOut hPOutEq
  have hCapO : w1.operations.entries.val.length < Usize.max := by
    rw [hM1.ops]; exact lt_usize_max_of_le_64 (by have h := hS.2.2.2.2.2.2.1; change v.ops.length ≤ 64; omega)
  let supLed : WOpRec :=
    { prevLed with
      operation := { prevLed.operation with status := .Failed .Cancelled }
      result := some (.Failed .Cancelled) }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w1.operations prevKey supLed hCapO with ⟨sOpSup, hPutSup, hOpSupVal⟩
  rcases hPrevOk with ⟨hPrevO, hPrevR⟩
  have hLedCl : Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone prevLed =
      ok prevLed := by
    cases prevLed with | mk s o inp res =>
    dsimp only at hPrevO hPrevR; subst hPrevR; subst hPrevO
    cases o with | mk oid oep okind ost =>
    dsimp only at hPrevPend; subst hPrevPend
    unfold Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone
    cases hInp : inp with
    | Create f p np => exact absurd hInp (hPrevNotCreate f p np)
    | Pause g =>
      simp [Extracted.SandboxControllerCore.model.OperationInput.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]
    | Resume sr =>
      simp [Extracted.SandboxControllerCore.model.OperationInput.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]
    | Kill g =>
      simp [Extracted.SandboxControllerCore.model.OperationInput.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]
  have hSup : Extracted.SandboxControllerCore.transition.supersede_current_operation w1 sb
      (some prevOp) = ok { w1 with operations := sOpSup } := by
    unfold Extracted.SandboxControllerCore.transition.supersede_current_operation
    dsimp only
    rw [hPrevPend]
    simp only [Extracted.SandboxControllerCore.transition.operation_key, bind_tc_ok]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w1.operations prevKey, hM1.ops, hPrevLed, bind_tc_ok]
    have hPutSup' : Extracted.SandboxControllerCore.store.Store.put
        Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        w1.operations { sandbox := sb, operation := prevOp.id }
        { sandbox := prevLed.sandbox,
          operation := { id := prevOp.id, epoch := prevOp.epoch, kind := prevOp.kind, status := .Failed .Cancelled },
          input := prevLed.input,
          result := some (.Failed .Cancelled) } = ok sOpSup := by
      simpa only [supLed, prevKey, hPrevO] using hPutSup
    simp [hPrevO, hPrevR, hPrevPend, hLedCl, hPutSup', prevKey,
      Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.model.OperationStatus.Insts.CoreCmpPartialEqOperationStatus.eq,
      Extracted.SandboxControllerCore.model.OperationStatus.read_discriminant,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      core.option.Option.is_some, read_discriminant, bind_tc_ok]
  have hCapS : w1.sandboxes.entries.val.length < Usize.max := by
    rw [hM1.sbs]; exact lt_usize_max_of_le_64 (by have h := hS.1; change v.sbs.length ≤ 64; omega)
  let rec' : CoreSandboxRecord :=
    { rec with phase := .Revoking, terminal := true, epoch := nextEp,
               desired := .Closed, effective := effOut, current_operation := some op }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w1.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  let v2 : WorldView :=
    { v with
      sbs := listPut u64Eqb v.sbs sb rec'
      ops := opsSup
      plans := pOut }
  have hM2 : Matches { w1 with sandboxes := sSb, operations := sOpSup } v2 :=
    ⟨hM1.maint, hSbVal.trans (by rw [hM1.sbs]), hM1.vms, hM1.snaps, hM1.slots, hM1.fpols, hM1.fences,
      hOpSupVal.trans (by rw [hM1.ops]), hM1.plans, hM1.idxs, hM1.logs, hM1.effKeys, hM1.effs, hM1.inflight,
      hM1.nvm, hM1.nsl, hM1.nsnap, hM1.nman, hM1.up, hM1.fsEmpty⟩
  have hPlanDef : Extracted.SandboxControllerCore.transition.initial_operation_plan
      { w1 with sandboxes := sSb, operations := sOpSup } sb op (.Kill rec.generation) = ok plan := by
    unfold Extracted.SandboxControllerCore.transition.initial_operation_plan
    rw [res_index_get_ok hM2 sb idx hIdx, bind_tc_ok]
    simp [Extracted.SandboxControllerCore.transition.operation_key,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.transition.DEFAULT_RETRY_LIMIT,
      read_discriminant, bind_tc_ok, op, key, plan]
  have hS2 : SmallView v2 :=
    ⟨hCapSb, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      Nat.le_trans hCapOps (by decide), Nat.le_trans hPLen (by decide), hS.2.2.2.2.2.2.2.2⟩
  rcases eval_store_new_operation hM2 hS2 sb op (.Kill rec.generation) idx hIdx plan hPlanDef with
    ⟨w3, hStoreOp, hM3⟩
  let v3 : WorldView :=
    { v2 with
      ops := listPut opKeyEqb opsSup key
        { sandbox := sb, operation := op, input := .Kill rec.generation, result := none }
      plans := listPut opKeyEqb pOut key plan }
  have hS3 : SmallView v3 :=
    ⟨hS2.1, hS2.2.1, hS2.2.2.1, hS2.2.2.2.1, hS2.2.2.2.2.1, hS2.2.2.2.2.2.1,
      Nat.le_trans (listPut_length_le _ _ _ _) (Nat.succ_le_succ hCapOps),
      Nat.le_trans (listPut_length_le _ _ _ _) (Nat.succ_le_succ hPLen),
      hS.2.2.2.2.2.2.2.2.1,
      Nat.le_trans hCapLogs (by decide),
      Nat.le_trans hCapKeys (by decide),
      Nat.le_trans hCapEffs (by decide),
      Nat.le_trans hCapInf (by decide)⟩
  have hCur3 : listLookup u64Eqb v3.sbs sb = some rec' :=
    listLookup_listPut_self u64Eqb v.sbs sb rec' (by simp [u64Eqb])
  rcases eval_enqueue_fresh hM3 hD hS3 c1 (by simp [c1, denyAllCmd]) nextEp (by simp [c1, wCmdEp])
      rec' hCur3 op rfl rfl hNoE hNoC with ⟨w4, hEnq, hM4⟩
  have hBegin : Extracted.SandboxControllerCore.transition.begin_kill w sb rec opId nextEp = ok w4 := by
    unfold Extracted.SandboxControllerCore.transition.begin_kill
    rw [world_clone_eq, bind_tc_ok, hRev, bind_tc_ok, hPrevOp, hSup, bind_tc_ok,
      sandbox_record_clone_eq rec hPol hDes hEff, bind_tc_ok, hWithout, bind_tc_ok,
      hPutS, bind_tc_ok, hStoreOp, bind_tc_ok, hEnq]
  have hSupReady : Extracted.SandboxControllerCore.transition.supersede_ready_check w sb
      rec.current_operation = ok true := by
    unfold Extracted.SandboxControllerCore.transition.supersede_ready_check
    rw [hPrevOp]; dsimp only; rw [hPrevPend]
    simp only [Extracted.SandboxControllerCore.transition.operation_key, bind_tc_ok]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations prevKey, hM.ops, hPrevLed, bind_tc_ok]
    simp [hPrevO, hPrevR, hPrevPend,
      Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.model.OperationStatus.Insts.CoreCmpPartialEqOperationStatus.eq,
      Extracted.SandboxControllerCore.model.OperationStatus.read_discriminant,
      core.option.Option.is_none, read_discriminant, bind_tc_ok]
  have hUpW : w.controller_up = true := hM.up.trans hUp
  have hSlotRel : Extracted.SandboxControllerCore.request.slot_releasing w sb = ok false := by
    simp [Extracted.SandboxControllerCore.request.slot_releasing, hM.maint, bind_tc_ok]
  refine ⟨{ event := .AcceptKill (.Tenant actor) sb opId, next := w4 }, ?_,
    by simpa only [hPOutEq, plansRev, opsSup, supLed, v3, v2, c1, wCmdSb] using hM4⟩
  unfold Extracted.SandboxControllerCore.request.handle
    Extracted.SandboxControllerCore.request.handle_kill
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hNT, hSupReady, hOwn, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    read_discriminant,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.transition.authorized,
    Extracted.SandboxControllerCore.model.Actor.Insts.CoreCmpPartialEqActor.eq,
    Extracted.SandboxControllerCore.model.Actor.read_discriminant,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    store_contains_key_eq Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations key, hM.ops, hNoOp,
    store_contains_key_eq Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, hNoPl,
    hSlotRel, hEpLt, u64_succ_eq rec.epoch nextEp hEpLt hEp, hBegin, key]
  cases hPh : rec.phase <;> simp_all [Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    read_discriminant, core.option.Option.is_some]

private theorem effect_id_eq_self (id : CoreEffectId) (hId : denyAllEff id) :
    Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId.eq id id = ok true := by
  rw [eff_id_eq_eqb id id hId hId, (effEqb_iff_eq id id hId).mpr rfl]

private theorem eval_worker_pre {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hNR : NoReleasedExec v)
    (id : CoreEffectId) (hId : denyAllEff id)
    (hNotPS : (∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m) ∧
              (∀ s e g vm, id.logical.command ≠ .StopVm s e g vm))
    (lRec : WLogRec) (hLog : listLookup logEffEqb v.logs id.logical = some lRec)
    (hAtt : lRec.current_attempt = id.attempt)
    (hInf : listContains effEqb v.inflight id = true)
    (hSt : listLookup effEqb v.effs id = some .Dispatched)
    (hAllNT : (∃ s e, id.logical.command = .InstallFence s e true) ∨
      (∀ rec, listLookup u64Eqb v.sbs (wCmdSb id.logical.command) = some rec → rec.terminal = false))
    (hLcSafe : ∃ rec, listLookup u64Eqb v.sbs (wCmdSb id.logical.command) = some rec ∧
      (rec.terminal = false ∨ (∃ s e t, id.logical.command = .InstallFence s e t) ∨
       (∃ s e g vm, id.logical.command = .StopVm s e g vm))) :
    Extracted.SandboxControllerCore.worker.pause_stop.record w id = ok none ∧
    Extracted.SandboxControllerCore.maintenance.released_execution.discharged w id = ok false ∧
    Extracted.SandboxControllerCore.worker.current_effect_id w id.logical.command = ok id ∧
    Extracted.SandboxControllerCore.worker.contains
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      (alloc.vec.Vec.deref w.inflight) id = ok true ∧
    Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      w.effects id = ok (some .Dispatched) ∧
    Extracted.SandboxControllerCore.terminal.startup_effect_in_current_abort w id = ok false ∧
    Extracted.SandboxControllerCore.worker.late_capture.record w id = ok none := by
  refine ⟨?_, discharged_false_of_no_rel hM hD hNR id hId, ?_, ?_, ?_,
    eval_startup_abort_false hM hD id hId hAllNT, ?_⟩
  · unfold Extracted.SandboxControllerCore.worker.pause_stop.record
    rw [eff_cmd_eq, bind_tc_ok]
    cases hc : id.logical.command
    all_goals try rfl
    · exact absurd hc (hNotPS.1 _ _ _ _ _)
    · exact absurd hc (hNotPS.2 _ _ _ _)
  · rw [eval_current_effect_id hM hD id.logical.command hId]
    have hL' : listLookup logEffEqb v.logs { command := id.logical.command } = some lRec := by
      cases id with | mk l a => cases l; exact hLog
    rw [hL']; dsimp only; rw [hAtt]
  · have hC := worker_contains_eff_eq (alloc.vec.Vec.deref w.inflight) id
      (by simpa [alloc.vec.Vec.deref, hM.inflight] using hD.2.2.2) hId
    simpa [alloc.vec.Vec.deref, hM.inflight, hInf] using hC
  · rw [store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) hId, hM.effs, hSt]
  · rcases hLcSafe with ⟨rec, hRec, hSafe⟩
    exact eval_late_capture_none hM id rec hRec hSafe

private theorem eval_worker_install_fence_start_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep : Std.U64) (att : Std.U64)
    (rec : CoreSandboxRecord) (oldF : Extracted.SandboxControllerCore.model.WorkerFence)
    (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false) (hEp : rec.epoch = ep)
    (hFence : listLookup u64Eqb v.fences sb = some oldF)
    (hFLe : oldF.epoch.val ≤ ep.val) (hFNT : oldF.terminal = false)
    (hLog : listLookup logEffEqb v.logs { command := .InstallFence sb ep false } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .InstallFence sb ep false }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .InstallFence sb ep false }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .InstallFence sb ep false }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with fences := listPut u64Eqb v.fences sb { epoch := ep, terminal := false } } := by
  intro id
  have hCapF : w.worker_fences.entries.val.length < Usize.max := by
    rw [hM.fences]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb { epoch := ep, terminal := false } hCapF with
    ⟨sF, hPutF, hFVal⟩
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm, id.logical.command ≠ .StopVm s e g vm := by
    intro s e g vm h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by
        simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS, hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨{ event := .InstallFence sb, next := { w with worker_fences := sF } }, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.worker.handle_worker
      Extracted.SandboxControllerCore.worker.apply_start_fence
      Extracted.SandboxControllerCore.worker.fence_can_advance
      Extracted.SandboxControllerCore.worker.effect_awaiting
    rw [hPS, bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
      show id.logical.command = .InstallFence sb ep false from rfl,
      cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
    simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
      hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte,
      Bool.false_eq_true, not_true_eq_false]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    dsimp only
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
    simp [hPh, hNT, hEp, hFLe, hFNT, world_clone_eq, hPutF,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant, bind_tc_ok]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hFVal.trans (by rw [hM.fences]),
      hM.ops, hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_worker_install_fence_rev_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep : Std.U64) (term : Bool) (att : Std.U64)
    (rec : CoreSandboxRecord) (slotId : CoreNetSlotId)
    (slot : Extracted.SandboxControllerCore.model.NetSlot)
    (oldF : Extracted.SandboxControllerCore.model.WorkerFence) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing ∨ rec.phase = .Revoking)
    (hTerm : rec.terminal = term) (hEp : rec.epoch = ep)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hSlotPtr : rec.net_slot = some slotId)
    (hSlot : listLookup u64Eqb v.slots slotId = some slot)
    (hSlotSb : slot.sandbox = sb) (hSlotPol : slot.policy = .DenyAll)
    (hFence : listLookup u64Eqb v.fences sb = some oldF)
    (hFLe : oldF.epoch.val ≤ ep.val) (hFNT : oldF.terminal = false)
    (hIdx : ∃ idx, listLookup u64Eqb v.idxs sb = some idx ∧ listContains u64Eqb idx.slots.val slotId = true)
    (hLog : listLookup logEffEqb v.logs { command := .InstallFence sb ep term } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .InstallFence sb ep term }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .InstallFence sb ep term }, attempt := att } = some .Dispatched)
    (hTermOk : term = true ∨ rec.terminal = false) :
    let id : CoreEffectId := { logical := { command := .InstallFence sb ep term }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          sbs := listPut u64Eqb v.sbs sb { rec with effective := .Closed }
          fences := listPut u64Eqb v.fences sb { epoch := ep, terminal := term }
          slots := listPut u64Eqb v.slots slotId { slot with active := false } } := by
  intro id
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  have hCapF : w.worker_fences.entries.val.length < Usize.max := by
    rw [hM.fences]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.1; omega)
  have hCapSl : w.net_slots.entries.val.length < Usize.max := by
    rw [hM.slots]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.1; omega)
  have hCapIdx : w.resource_indexes.entries.val.length < Usize.max := by
    rw [hM.idxs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb { rec with effective := .Closed } hCapS with ⟨sSb, hPutS, hSbVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb { epoch := ep, terminal := term } hCapF with ⟨sF, hPutF, hFVal⟩
  rcases hIdx with ⟨idx, hIdxGet, hSlotMem⟩
  have hSlotCl : Extracted.SandboxControllerCore.model.NetSlot.Insts.CoreCloneClone.clone slot = ok slot := by
    cases slot; dsimp only at hSlotPol; subst hSlotPol
    simp [Extracted.SandboxControllerCore.model.NetSlot.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone, lift, bind_tc_ok]
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.resource_indexes sb idx hCapIdx with ⟨sIdx, hPutIdx, hIdxVal⟩
  have hIdxNoop : listPut u64Eqb v.idxs sb idx = v.idxs := by
    have : ∀ (l : List (CoreSandboxId × WResIdx)),
        listLookup u64Eqb l sb = some idx → listPut u64Eqb l sb idx = l := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons hd tl ih =>
        cases hd with | mk k0 v0 =>
        intro h; dsimp only [listLookup, listPut] at h ⊢
        cases hb : u64Eqb k0 sb
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [ih h]
        · simp only [hb, ↓reduceIte] at h ⊢; cases h; rfl
    exact this v.idxs hIdxGet
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId { slot with active := false } hCapSl with ⟨sSl, hPutSl, hSlVal⟩
  have hRegSl : Extracted.SandboxControllerCore.worker.register_slot
      { w with sandboxes := sSb, worker_fences := sF } sb slotId =
      ok { w with sandboxes := sSb, worker_fences := sF, resource_indexes := sIdx } := by
    have hM0 : Matches { w with sandboxes := sSb, worker_fences := sF }
        { v with
          sbs := listPut u64Eqb v.sbs sb { rec with effective := .Closed }
          fences := listPut u64Eqb v.fences sb { epoch := ep, terminal := term } } :=
      ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hM.slots, hM.fpols,
        hFVal.trans (by rw [hM.fences]), hM.ops, hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs,
        hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
    unfold Extracted.SandboxControllerCore.worker.register_slot
    rw [res_index_get_ok hM0 sb idx hIdxGet, bind_tc_ok]
    have hWIns : Extracted.SandboxControllerCore.worker.insert_unique
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        idx.slots slotId = ok idx.slots := by
      unfold Extracted.SandboxControllerCore.worker.insert_unique
      suffices ∀ (fuel : Nat) (i : Std.Usize), idx.slots.val.length - i.val ≤ fuel →
          listContains u64Eqb (idx.slots.val.drop i.val) slotId = true →
          Extracted.SandboxControllerCore.worker.insert_unique_loop0
            Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone
            Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
            idx.slots slotId i = ok idx.slots by
        exact this idx.slots.val.length 0#usize (by simp) (by simpa using hSlotMem)
      intro fuel; induction fuel with
      | zero =>
        intro i hF hC; rw [List.drop_eq_nil_of_le (by omega)] at hC; cases hC
      | succ n ih =>
        intro i hF hC
        rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0, loop_unfold]
        by_cases hLt : i < alloc.vec.Vec.len idx.slots
        · have hi : i.val < idx.slots.val.length := by scalar_tac
          rw [listContains_drop_eq u64Eqb idx.slots.val slotId i.val hi] at hC
          cases hb : u64Eqb idx.slots.val[i.val] slotId
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hC
            rcases usize_succ_eq i idx.slots.val.length hi (alloc.vec.Vec.property idx.slots) with
              ⟨i1, hAdd, hI1⟩
            have hBody : Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
                Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone
                Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
                idx.slots slotId i = ok (ControlFlow.cont i1) := by
              unfold Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
              rw [if_pos hLt, vec_index_val idx.slots i hi, bind_tc_ok]
              simp only [core.cmp.impls.PartialEqShared.eq, u64_id_eq_slot, hb, bind_tc_ok,
                Bool.false_eq_true, ↓reduceIte, hAdd]
            rw [hBody, std_bind_ok]
            have hRec := ih i1 (by omega) (by rw [hI1]; exact hC)
            rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0] at hRec
            exact hRec
          · have hBody : Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
                Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone
                Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
                idx.slots slotId i = ok (ControlFlow.done idx.slots) := by
              unfold Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
              rw [if_pos hLt, vec_index_val idx.slots i hi, bind_tc_ok]
              simp only [core.cmp.impls.PartialEqShared.eq, u64_id_eq_slot, hb, bind_tc_ok, ↓reduceIte]
            rw [hBody, std_bind_ok]
        · rw [List.drop_eq_nil_of_le (by scalar_tac)] at hC; cases hC
    rw [hWIns, bind_tc_ok, hPutIdx, bind_tc_ok]
  have hAllNT : (∃ s e, id.logical.command = .InstallFence s e true) ∨
      (∀ r, listLookup u64Eqb v.sbs (wCmdSb id.logical.command) = some r → r.terminal = false) := by
    rcases hTermOk with hT | hNT
    · left; exact ⟨sb, ep, by simp [id, hT]⟩
    · right; intro r hr; simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm, id.logical.command ≠ .StopVm s e g vm := by
    intro s e g vm h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      hAllNT ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inr (Or.inl ⟨sb, ep, term, rfl⟩)⟩ with
    ⟨hPS, hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨{ event := .InstallFence sb
            next := { w with sandboxes := sSb, worker_fences := sF, resource_indexes := sIdx, net_slots := sSl } },
    ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.worker.handle_worker
      Extracted.SandboxControllerCore.worker.apply_revocation_fence
      Extracted.SandboxControllerCore.worker.put_slot
      Extracted.SandboxControllerCore.worker.revocation_phase
      Extracted.SandboxControllerCore.worker.fence_can_advance
      Extracted.SandboxControllerCore.worker.effect_awaiting
    rw [hPS, bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
      show id.logical.command = .InstallFence sb ep term from rfl,
      cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
    simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
      hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte,
      Bool.false_eq_true, not_true_eq_false]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    dsimp only
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
    have hPutSl' : Extracted.SandboxControllerCore.store.Store.put
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        w.net_slots slotId
        { owner := slot.owner, sandbox := sb, generation := slot.generation, vm := slot.vm,
          policy := slot.policy, configured := slot.configured, active := false, reclaimed := slot.reclaimed } = ok sSl := by
      simpa only [hSlotSb] using hPutSl
    have hFLe' : oldF.epoch ≤ ep := by simpa using hFLe
    rcases hPh with hP | hP
    · simp only [hP, hTerm, hEp, hFLe', hFNT, bind_tc_ok, ↓reduceIte,
        Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
        Extracted.SandboxControllerCore.model.Phase.read_discriminant,
        read_discriminant, hSlotPtr]
      rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSlot]
      simp [hSlotSb, world_clone_eq, sandbox_record_clone_eq rec hPol hDes hEff, hSlotCl,
        hPutS, hPutF, hRegSl, hPutSl', hFLe',
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, bind_tc_ok]
    · simp only [hP, hTerm, hEp, hFLe', hFNT, bind_tc_ok, ↓reduceIte,
        Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
        Extracted.SandboxControllerCore.model.Phase.read_discriminant,
        read_discriminant, hSlotPtr]
      rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSlot]
      simp [hSlotSb, world_clone_eq, sandbox_record_clone_eq rec hPol hDes hEff, hSlotCl,
        hPutS, hPutF, hRegSl, hPutSl', hFLe',
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, bind_tc_ok]
  · exact ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hSlVal.trans (by rw [hM.slots]),
      hM.fpols, hFVal.trans (by rw [hM.fences]), hM.ops, hM.plans,
      hIdxVal.trans (by rw [hM.idxs, hIdxNoop]), hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

/-! ### Step B2 Batch 3: Remaining Worker & Publication Evaluators -/

private theorem worker_insert_unique_u64_mem_eq {T : Type}
    (instCl : core.clone.Clone T) (instEq : core.cmp.PartialEq T T)
    (eqb : T → T → Bool) (hEq : ∀ a b, instEq.eq a b = ok (eqb a b))
    (v : alloc.vec.Vec T) (x : T) (hMem : listContains eqb v.val x = true) :
    Extracted.SandboxControllerCore.worker.insert_unique instCl instEq v x = ok v := by
  unfold Extracted.SandboxControllerCore.worker.insert_unique
  suffices ∀ (fuel : Nat) (i : Std.Usize), v.val.length - i.val ≤ fuel →
      listContains eqb (v.val.drop i.val) x = true →
      Extracted.SandboxControllerCore.worker.insert_unique_loop0 instCl instEq v x i = ok v by
    exact this v.val.length 0#usize (by simp) (by simpa using hMem)
  intro fuel; induction fuel with
  | zero => intro i hF hC; rw [List.drop_eq_nil_of_le (by omega)] at hC; cases hC
  | succ n ih =>
    intro i hF hC
    rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0, loop_unfold]
    by_cases hLt : i < alloc.vec.Vec.len v
    · have hi : i.val < v.val.length := by scalar_tac
      rw [listContains_drop_eq eqb v.val x i.val hi] at hC
      cases hb : eqb v.val[i.val] x
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hC
        rcases usize_succ_eq i v.val.length hi (alloc.vec.Vec.property v) with ⟨i1, hAdd, hI1⟩
        have hBody : Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
            instCl instEq v x i = ok (ControlFlow.cont i1) := by
          unfold Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
          rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok]
          simp only [core.cmp.impls.PartialEqShared.eq, hEq, hb, bind_tc_ok,
            Bool.false_eq_true, ↓reduceIte, hAdd]
        rw [hBody, std_bind_ok]
        have hRec := ih i1 (by omega) (by rw [hI1]; exact hC)
        rw [Extracted.SandboxControllerCore.worker.insert_unique_loop0] at hRec
        exact hRec
      · have hBody : Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
            instCl instEq v x i = ok (ControlFlow.done v) := by
          unfold Extracted.SandboxControllerCore.worker.insert_unique_loop0.body
          rw [if_pos hLt, vec_index_val v i hi, bind_tc_ok]
          simp only [core.cmp.impls.PartialEqShared.eq, hEq, hb, bind_tc_ok, ↓reduceIte]
        rw [hBody, std_bind_ok]
    · rw [List.drop_eq_nil_of_le (by scalar_tac)] at hC; cases hC

private theorem listPut_lookup_same {K V : Type} (eqb : K → K → Bool)
    (l : List (K × V)) (k : K) (v : V) (h : listLookup eqb l k = some v) :
    listPut eqb l k v = l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    cases hd with | mk k0 v0 =>
    dsimp only [listLookup, listPut] at h ⊢
    cases hb : eqb k0 k
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [ih h]
    · simp only [hb, ↓reduceIte] at h ⊢; cases h; rfl

private theorem eval_worker_put_vm_existing {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hS : SmallView v)
    (vmId : CoreVmId) (vm : Extracted.SandboxControllerCore.model.Vm)
    (idx : WResIdx) (hIdx : listLookup u64Eqb v.idxs vm.sandbox = some idx)
    (hMem : listContains u64Eqb idx.vms.val vmId = true) :
    ∃ w1 : CoreWorld,
      Extracted.SandboxControllerCore.worker.put_vm w vmId vm = ok w1 ∧
      Matches w1 { v with vms := listPut u64Eqb v.vms vmId vm } := by
  have hCapI : w.resource_indexes.entries.val.length < Usize.max := by
    rw [hM.idxs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.1; omega)
  have hCapV : w.vms.entries.val.length < Usize.max := by
    rw [hM.vms]; exact lt_usize_max_of_le_64 (by have := hS.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.resource_indexes vm.sandbox idx hCapI with ⟨sIdx, hPutI, hIdxVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId vm hCapV with ⟨sVm, hPutV, hVmVal⟩
  refine ⟨{ w with resource_indexes := sIdx, vms := sVm }, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.worker.put_vm
      Extracted.SandboxControllerCore.worker.register_vm
    rw [res_index_get_ok hM vm.sandbox idx hIdx, bind_tc_ok,
      worker_insert_unique_u64_mem_eq _ _ u64Eqb u64_id_eq_vm idx.vms vmId hMem,
      bind_tc_ok, hPutI, bind_tc_ok]
    simp only [bind_tc_ok, hPutV]
  · exact ⟨hM.maint, hM.sbs, hVmVal.trans (by rw [hM.vms]), hM.snaps, hM.slots, hM.fpols, hM.fences,
      hM.ops, hM.plans, hIdxVal.trans (by rw [hM.idxs, listPut_lookup_same _ _ _ _ hIdx]),
      hM.logs, hM.effKeys, hM.effs, hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_worker_put_slot_existing {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hS : SmallView v)
    (slId : CoreNetSlotId) (sl : Extracted.SandboxControllerCore.model.NetSlot)
    (idx : WResIdx) (hIdx : listLookup u64Eqb v.idxs sl.sandbox = some idx)
    (hMem : listContains u64Eqb idx.slots.val slId = true) :
    ∃ w1 : CoreWorld,
      Extracted.SandboxControllerCore.worker.put_slot w slId sl = ok w1 ∧
      Matches w1 { v with slots := listPut u64Eqb v.slots slId sl } := by
  have hCapI : w.resource_indexes.entries.val.length < Usize.max := by
    rw [hM.idxs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.1; omega)
  have hCapSl : w.net_slots.entries.val.length < Usize.max := by
    rw [hM.slots]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.resource_indexes sl.sandbox idx hCapI with ⟨sIdx, hPutI, hIdxVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slId sl hCapSl with ⟨sSl, hPutSl, hSlVal⟩
  refine ⟨{ w with resource_indexes := sIdx, net_slots := sSl }, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.worker.put_slot
      Extracted.SandboxControllerCore.worker.register_slot
    rw [res_index_get_ok hM sl.sandbox idx hIdx, bind_tc_ok,
      worker_insert_unique_u64_mem_eq _ _ u64Eqb u64_id_eq_slot idx.slots slId hMem,
      bind_tc_ok, hPutI, bind_tc_ok]
    simp only [bind_tc_ok, hPutSl]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hSlVal.trans (by rw [hM.slots]), hM.fpols, hM.fences,
      hM.ops, hM.plans, hIdxVal.trans (by rw [hM.idxs, listPut_lookup_same _ _ _ _ hIdx]),
      hM.logs, hM.effKeys, hM.effs, hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_worker_freeze_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (att : Std.U64)
    (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vm : Extracted.SandboxControllerCore.model.Vm) (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen) (hCurVm : rec.current_vm = some vmId)
    (hOp : rec.current_operation = some op) (hKind : op.kind = .Pause) (hOpEp : op.epoch = ep)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = ep ∧
      plan.generation = gen ∧ plan.capture = some wHandoffAcc)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.owner = rec.owner ∧ vm.sandbox = sb ∧ vm.generation = gen ∧ vm.status = .Executing)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hMem : listContains u64Eqb idx.vms.val vmId = true)
    (hLog : listLookup logEffEqb v.logs { command := .FreezeVm sb ep gen vmId } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .FreezeVm sb ep gen vmId }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .FreezeVm sb ep gen vmId }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .FreezeVm sb ep gen vmId }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with vms := listPut u64Eqb v.vms vmId { vm with status := .Frozen } } := by
  intro id
  rcases hPOk with ⟨hPK, hPE, hPG, hPC⟩
  rcases hVmOk with ⟨hVO, hVS, hVG, hVSt⟩
  have hCurCap := eval_current_capture_some hM sb rec op hOp hKind (hOpEp.trans hEp.symm)
    plan hPlan hPK (hPE.trans hEp.symm) (hPG.trans hGen.symm)
  rcases eval_worker_put_vm_existing hM hS vmId { vm with status := .Frozen } idx
      (by simpa [hVS] using hIdx) hMem with ⟨w1, hPutVm, hM1⟩
  have hPutVm' : Extracted.SandboxControllerCore.worker.put_vm w vmId
      { owner := rec.owner, sandbox := sb, generation := gen, status := .Frozen } = ok w1 := by
    simpa only [hVO, hVS, hVG] using hPutVm
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm', id.logical.command ≠ .StopVm s e g vm' := by
    intro s e g vm' h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS, hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨{ event := .FreezeVm sb vmId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.effect_awaiting
    Extracted.SandboxControllerCore.worker.capture_has_work
  rw [hPS, bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
    show id.logical.command = .FreezeVm sb ep gen vmId from rfl,
    cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hCurCap, hPC, hEp, hGen, hCurVm, bind_tc_ok, ↓reduceIte, wHandoffAcc,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.has_capture_work,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    read_discriminant]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
    u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
  simp only [hVO, hVS, hVG, hVSt, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
    Extracted.SandboxControllerCore.model.VmStatus.read_discriminant, read_discriminant]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
  simp [world_clone_eq, hPutVm',
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_tc_ok]

private theorem eval_worker_seal_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (ws : CoreFsId)
    (snapId : CoreSnapshotId) (man : CoreManifestRef) (att : Std.U64)
    (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vm : Extracted.SandboxControllerCore.model.Vm) (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen) (hWs : rec.workspace = ws)
    (hCurVm : rec.current_vm = some vmId) (hOp : rec.current_operation = some op)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = ep ∧
      plan.generation = gen ∧ plan.sealed = true ∧ plan.vm = some vmId ∧
      plan.target_snapshot = some { snapshot := snapId, manifest := man } ∧
      plan.capture = some wHandoffAcc)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.owner = rec.owner ∧ vm.sandbox = sb ∧ vm.generation = gen ∧ vm.status = .Frozen)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hNoSnap : listLookup u64Eqb v.snaps snapId = none)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hIdxCap : idx.snapshots.val.length ≤ 8)
    (hLog : listLookup logEffEqb v.logs { command := .SealSnapshot sb ep gen vmId ws snapId man } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .SealSnapshot sb ep gen vmId ws snapId man }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .SealSnapshot sb ep gen vmId ws snapId man }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .SealSnapshot sb ep gen vmId ws snapId man }, attempt := att }
    let snap : Extracted.SandboxControllerCore.model.Snapshot :=
      { owner := rec.owner, sandbox := sb, source_generation := gen, workspace := ws,
        manifest := man, stage := .LocalSealed, immutable := false }
    ∃ (vSn : alloc.vec.Vec CoreSnapshotId) (dec : CoreWorkerDecision),
      vSn.val = listInsertUnique u64Eqb idx.snapshots.val snapId ∧
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          snaps := listPut u64Eqb v.snaps snapId snap
          idxs := listPut u64Eqb v.idxs sb { idx with snapshots := vSn } } := by
  intro id snap
  have hCapI : w.resource_indexes.entries.val.length < Usize.max := by
    rw [hM.idxs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.1; omega)
  have hCapSn : w.snapshots.entries.val.length < Usize.max := by
    rw [hM.snaps]; exact lt_usize_max_of_le_64 (by have := hS.2.2.1; omega)
  rcases worker_insert_unique_eq Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun _ => rfl)
      (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      idx.snapshots snapId (by scalar_tac) with ⟨vSn, hInsSn, hVSnVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.resource_indexes sb { idx with snapshots := vSn } hCapI with ⟨sIdx, hPutI, hIdxVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snapId snap hCapSn with ⟨sSn, hPutSn, hSnVal⟩
  have hPutSnap : Extracted.SandboxControllerCore.worker.put_snapshot w snapId snap =
      ok { w with resource_indexes := sIdx, snapshots := sSn } := by
    unfold Extracted.SandboxControllerCore.worker.put_snapshot
      Extracted.SandboxControllerCore.worker.register_snapshot
    rw [res_index_get_ok hM sb idx hIdx, bind_tc_ok, hInsSn, bind_tc_ok, hPutI, bind_tc_ok]
    simp only [bind_tc_ok, hPutSn]
  rcases hPOk with ⟨hPK, hPE, hPG, hPS, hPV, hPT, hPC⟩
  rcases hVmOk with ⟨hVO, hVS, hVG, hVSt⟩
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm', id.logical.command ≠ .StopVm s e g vm' := by
    intro s e g vm' h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS', hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨vSn, { event := .SealSnapshot sb snapId man, next := { w with resource_indexes := sIdx, snapshots := sSn } },
    hVSnVal, ?_, ?_⟩
  · unfold Extracted.SandboxControllerCore.worker.handle_worker
      Extracted.SandboxControllerCore.worker.effect_awaiting
      Extracted.SandboxControllerCore.worker.capture_has_work
      Extracted.SandboxControllerCore.worker.current_plan
    rw [hPS', bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
      show id.logical.command = .SealSnapshot sb ep gen vmId ws snapId man from rfl,
      cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
    simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
      hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    simp only [hPh, hEp, hGen, hWs, hOp, bind_tc_ok, ↓reduceIte,
      core.result.Result.Insts.CoreOpsTry.branch,
      Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
      Extracted.SandboxControllerCore.transition.operation_key,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan, bind_tc_ok]
    simp only [hPK, hPE, hPG, hPS, hPV, hPT, hPC, hCurVm, bind_tc_ok, ↓reduceIte, wHandoffAcc,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.has_capture_work,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, beq_self_eq_true, decide_true]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
    simp only [hVO, hVS, hVG, hVSt, bind_tc_ok, ↓reduceIte,
      Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
      Extracted.SandboxControllerCore.model.VmStatus.read_discriminant, read_discriminant]
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence, bind_tc_ok,
      store_contains_key_eq Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
        u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
        w.snapshots snapId, hM.snaps, hNoSnap]
    simp [world_clone_eq, hPutSnap, hGen, hWs, hPK, hPE, hPG, hPS, hPV, hPT, hPC, hCurVm, wHandoffAcc,
      Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
      Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.has_capture_work,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_tc_ok, snap]
  · exact ⟨hM.maint, hM.sbs, hM.vms, hSnVal.trans (by rw [hM.snaps]), hM.slots, hM.fpols, hM.fences,
      hM.ops, hM.plans, hIdxVal.trans (by rw [hM.idxs]), hM.logs, hM.effKeys, hM.effs,
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩

private theorem eval_worker_commit_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (snapId : CoreSnapshotId) (man : CoreManifestRef)
    (att : Std.U64) (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vmId : CoreVmId) (snap : Extracted.SandboxControllerCore.model.Snapshot)
    (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen) (hCurVm : rec.current_vm = some vmId)
    (hOp : rec.current_operation = some op) (hKind : op.kind = .Pause) (hOpEp : op.epoch = ep)
    (hSnap : listLookup u64Eqb v.snaps snapId = some snap)
    (hSnapOk : snap.sandbox = sb ∧ snap.manifest = man ∧ snap.source_generation = gen ∧
      snap.workspace = rec.workspace ∧ snap.stage = .LocalSealed)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = ep ∧
      plan.generation = gen ∧ plan.vm = some vmId ∧
      plan.target_snapshot = some { snapshot := snapId, manifest := man } ∧
      plan.capture = some { wHandoffAcc with commit := .Unknown })
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hSnapMem : listContains u64Eqb idx.snapshots.val snapId = true)
    (hLog : listLookup logEffEqb v.logs { command := .CommitSnapshot sb ep gen snapId man } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .CommitSnapshot sb ep gen snapId man }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .CommitSnapshot sb ep gen snapId man }, attempt := att } = some .Dispatched)
    (hNoStopC : listLookup logEffEqb v.logs { command := .StopVm sb ep gen vmId } = none)
    (hNoStopE : listLookup effEqb v.effs { logical := { command := .StopVm sb ep gen vmId }, attempt := 0#u64 } = none)
    (hCapLogs : v.logs.length ≤ 19) (hCapKeys : v.effKeys.length ≤ 19)
    (hCapEffs : v.effs.length ≤ 19) (hCapInf : v.inflight.length ≤ 19)
    (hCapSnaps : (listPut u64Eqb v.snaps snapId { snap with stage := .Durable, immutable := true }).length ≤ 4)
    (hCapPlans : (listPut opKeyEqb v.plans { sandbox := sb, operation := op.id } { plan with capture := some wHandoffReg }).length ≤ 8) :
    let id : CoreEffectId := { logical := { command := .CommitSnapshot sb ep gen snapId man }, attempt := att }
    let stopCmd : WCmd := .StopVm sb ep gen vmId
    let eStop : CoreEffectId := { logical := { command := stopCmd }, attempt := 0#u64 }
    let lrStop : WLogRec := { origin := .Operation { sandbox := sb, operation := op.id }, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          plans := listPut opKeyEqb v.plans { sandbox := sb, operation := op.id }
            { plan with capture := some wHandoffReg }
          snaps := listPut u64Eqb v.snaps snapId { snap with stage := .Durable, immutable := true }
          logs := listPut logEffEqb v.logs eStop.logical lrStop
          effKeys := listInsertUnique effEqb v.effKeys eStop
          effs := listPut effEqb v.effs eStop .Committed
          inflight := listInsertUnique effEqb v.inflight eStop } := by
  intro id stopCmd eStop lrStop
  rcases hSnapOk with ⟨hSS, hSM, hSG, hSW, hSSt⟩
  rcases hPOk with ⟨hPK, hPE, hPG, hPV, hPT, hPC⟩
  have hCapP : w.operation_plans.entries.val.length < Usize.max := by
    rw [hM.plans]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.1; omega)
  have hCapI : w.resource_indexes.entries.val.length < Usize.max := by
    rw [hM.idxs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.1; omega)
  have hCapSn : w.snapshots.entries.val.length < Usize.max := by
    rw [hM.snaps]; exact lt_usize_max_of_le_64 (by have := hS.2.2.1; omega)
  have hCurCap := eval_current_capture_some hM sb rec op hOp hKind (hOpEp.trans hEp.symm)
    plan hPlan hPK (hPE.trans hEp.symm) (hPG.trans hGen.symm)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans { sandbox := sb, operation := op.id }
      { plan with capture := some wHandoffReg } hCapP with ⟨sPl, hPutP, hPlVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.resource_indexes sb idx hCapI with ⟨sIdx, hPutI, hIdxVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snapId { snap with stage := .Durable, immutable := true } hCapSn with ⟨sSn, hPutSn, hSnVal⟩
  have hM1 : Matches { w with operation_plans := sPl, resource_indexes := sIdx, snapshots := sSn }
      { v with
        plans := listPut opKeyEqb v.plans { sandbox := sb, operation := op.id } { plan with capture := some wHandoffReg }
        snaps := listPut u64Eqb v.snaps snapId { snap with stage := .Durable, immutable := true } } :=
    ⟨hM.maint, hM.sbs, hM.vms, hSnVal.trans (by rw [hM.snaps]), hM.slots, hM.fpols, hM.fences,
      hM.ops, hPlVal.trans (by rw [hM.plans]),
      hIdxVal.trans (by rw [hM.idxs, listPut_lookup_same _ _ _ _ hIdx]),
      hM.logs, hM.effKeys, hM.effs, hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
  have hS1 : SmallView
      { v with
        plans := listPut opKeyEqb v.plans { sandbox := sb, operation := op.id } { plan with capture := some wHandoffReg }
        snaps := listPut u64Eqb v.snaps snapId { snap with stage := .Durable, immutable := true } } :=
    ⟨hS.1, hS.2.1, hCapSnaps, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
      hCapPlans, hS.2.2.2.2.2.2.2.2.1,
      Nat.le_trans hCapLogs (by decide), Nat.le_trans hCapKeys (by decide),
      Nat.le_trans hCapEffs (by decide), Nat.le_trans hCapInf (by decide)⟩
  rcases eval_enqueue_fresh hM1 hD hS1 stopCmd (by simp [stopCmd, denyAllCmd]) ep
      (by simp [stopCmd, wCmdEp]) rec hRec op hOp hOpEp hNoStopE hNoStopC with
    ⟨w2, hEnq, hM2⟩
  have hPutSnap : Extracted.SandboxControllerCore.worker.put_snapshot
      { w with operation_plans := sPl } snapId
      { owner := snap.owner, sandbox := sb, source_generation := snap.source_generation,
        workspace := snap.workspace, manifest := snap.manifest, stage := .Durable, immutable := true } =
      ok { w with operation_plans := sPl, resource_indexes := sIdx, snapshots := sSn } := by
    let plReg : WPlan := { plan with capture := some wHandoffReg }
    let vP : WorldView := { v with plans := listPut opKeyEqb v.plans { sandbox := sb, operation := op.id } plReg }
    have hMP : Matches { w with operation_plans := sPl } vP :=
      ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences,
        hM.ops, hPlVal.trans (by rw [hM.plans]), hM.idxs, hM.logs, hM.effKeys, hM.effs,
        hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
    unfold Extracted.SandboxControllerCore.worker.put_snapshot
      Extracted.SandboxControllerCore.worker.register_snapshot
    rw [res_index_get_ok hMP sb idx hIdx, bind_tc_ok,
      worker_insert_unique_u64_mem_eq _ _ u64Eqb
        (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
        idx.snapshots snapId hSnapMem,
      bind_tc_ok, hPutI, bind_tc_ok]
    have hPutSn' : Extracted.SandboxControllerCore.store.Store.put
        Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
        w.snapshots snapId
        { owner := snap.owner, sandbox := sb, source_generation := snap.source_generation,
          workspace := snap.workspace, manifest := snap.manifest,
          stage := .Durable, immutable := true } = ok sSn := by
      simpa only [hSS] using hPutSn
    simp only [bind_tc_ok, hPutSn']
  have hCurId : Extracted.SandboxControllerCore.worker.current_effect_id w id.logical.command = ok id := by
    rw [eval_current_effect_id hM hD id.logical.command (by simp [id, denyAllCmd])]
    have hL' : listLookup logEffEqb v.logs { command := id.logical.command } = some lRec := hLog
    rw [hL']; dsimp only; rw [hAtt]
  have hCont : Extracted.SandboxControllerCore.worker.contains
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      (alloc.vec.Vec.deref w.inflight) id = ok true := by
    have hC := worker_contains_eff_eq (alloc.vec.Vec.deref w.inflight) id
      (by simpa [alloc.vec.Vec.deref, hM.inflight] using hD.2.2.2) (by simp [id, denyAllEff, denyAllCmd])
    rw [hC, show (alloc.vec.Vec.deref w.inflight).val = v.inflight from by simp [alloc.vec.Vec.deref, hM.inflight], hInf]
  have hGetE : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      w.effects id = ok (some .Dispatched) := by
    rw [store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) (by simp [id, denyAllEff, denyAllCmd]),
      hM.effs, hSt]
  have hLC := eval_late_capture_none hM id rec (by simpa [id, wCmdSb] using hRec) (Or.inl hNT)
  have hEnq' : Extracted.SandboxControllerCore.transition.enqueue
      { w with operation_plans := sPl, resource_indexes := sIdx, snapshots := sSn }
      (.StopVm sb ep gen vmId) = ok w2 := hEnq
  refine ⟨{ event := .CommitSnapshot snapId, next := w2 }, ?_, hM2⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.pause_stop.record
    Extracted.SandboxControllerCore.worker.pause_stop.execute
    Extracted.SandboxControllerCore.worker.pause_stop.commit_snapshot
    Extracted.SandboxControllerCore.worker.effect_awaiting
    Extracted.SandboxControllerCore.worker.current_plan
  rw [eff_cmd_eq, show id.logical.command = .CommitSnapshot sb ep gen snapId man from rfl,
    bind_tc_ok, cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCurId, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snapId, hM.snaps, hSnap,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec]
  simp only [hSS, hSM, hSG, hSW, hSSt, hEp, hGen, hPh, hCurVm, hOp, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
    opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan, bind_tc_ok]
  have hObs : Extracted.SandboxControllerCore.capture.CaptureHandoff.observe_bundle
      { wHandoffAcc with commit := .Unknown } = ok (some wHandoffReg) := by
    simp [wHandoffAcc, wHandoffReg,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.observe_bundle,
      Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
      read_discriminant, bind_tc_ok]
  have hAndObs : core.option.Option.and_then
      Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffOptionCaptureHandoff
      (some { wHandoffAcc with commit := .Unknown })
      Extracted.SandboxControllerCore.capture.CaptureHandoff.observe_bundle =
      ok (some wHandoffReg) := by
    simpa [core.option.Option.and_then,
      Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffOptionCaptureHandoff,
      Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffOptionCaptureHandoff.call_once]
      using hObs
  simp [hPV, hPT, hCurCap, hPC, world_clone_eq, op_plan_clone_eq,
    core.result.Result.Insts.CoreOpsTry.branch,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, hAndObs, bind_tc_ok]
  have hPutSnap' : Extracted.SandboxControllerCore.worker.put_snapshot
      { w with operation_plans := sPl } snapId
      { owner := snap.owner, sandbox := sb, source_generation := gen,
        workspace := rec.workspace, manifest := man, stage := .Durable, immutable := true } =
      ok { w with operation_plans := sPl, resource_indexes := sIdx, snapshots := sSn } := by
    simpa only [hSG, hSW, hSM] using hPutSnap
  have hPutP' : Extracted.SandboxControllerCore.store.Store.put
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      w.operation_plans { sandbox := sb, operation := op.id }
      { key := plan.key, epoch := plan.epoch, generation := plan.generation, vm := some vmId,
        slot := plan.slot, restore_from := plan.restore_from,
        target_snapshot := some { snapshot := snapId, manifest := man },
        capture := some wHandoffReg, stop_vms := plan.stop_vms, close_slots := plan.close_slots,
        retry_limit := plan.retry_limit, sealed := plan.sealed } = ok sPl := by
    simpa only [hPV, hPT] using hPutP
  rw [hPutP', bind_tc_ok, hPutSnap', bind_tc_ok]
  simp [wHandoffReg,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.may_stop_original,
    Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
    Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
    read_discriminant, bind_tc_ok, hEnq']

private theorem eval_worker_stop_pausing_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (att : Std.U64)
    (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (vm : Extracted.SandboxControllerCore.model.Vm) (snapId : CoreSnapshotId) (man : CoreManifestRef)
    (snap : Extracted.SandboxControllerCore.model.Snapshot) (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen) (hCurVm : rec.current_vm = some vmId)
    (hOp : rec.current_operation = some op) (hKind : op.kind = .Pause) (hOpEp : op.epoch = ep)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = ep ∧
      plan.generation = gen ∧ plan.vm = some vmId ∧
      plan.target_snapshot = some { snapshot := snapId, manifest := man } ∧
      plan.capture = some wHandoffReg)
    (hSnap : listLookup u64Eqb v.snaps snapId = some snap)
    (hSnapOk : snap.owner = rec.owner ∧ snap.sandbox = sb ∧ snap.source_generation = gen ∧
      snap.workspace = rec.workspace ∧ snap.manifest = man ∧ snap.stage = .Durable ∧ snap.immutable = true)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.sandbox = sb ∧ vm.generation = gen ∧ vm.status = .Frozen)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hVmMem : listContains u64Eqb idx.vms.val vmId = true)
    (hLog : listLookup logEffEqb v.logs { command := .StopVm sb ep gen vmId } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .StopVm sb ep gen vmId }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .StopVm sb ep gen vmId }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .StopVm sb ep gen vmId }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with vms := listPut u64Eqb v.vms vmId { vm with status := .Stopped } } := by
  intro id
  rcases hPOk with ⟨hPK, hPE, hPG, hPV, hPT, hPC⟩
  rcases hSnapOk with ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩
  rcases hVmOk with ⟨hVS, hVG, hVSt⟩
  have hCurCap := eval_current_capture_some hM sb rec op hOp hKind (hOpEp.trans hEp.symm)
    plan hPlan hPK (hPE.trans hEp.symm) (hPG.trans hGen.symm)
  rcases eval_worker_put_vm_existing hM hS vmId { vm with status := .Stopped } idx
      (by simpa [hVS] using hIdx) hVmMem with ⟨w1, hPutVm, hM1⟩
  have hPutVm' : Extracted.SandboxControllerCore.worker.put_vm w vmId
      { owner := vm.owner, sandbox := sb, generation := gen, status := .Stopped } = ok w1 := by
    simpa only [hVS, hVG] using hPutVm
  have hCurId : Extracted.SandboxControllerCore.worker.current_effect_id w id.logical.command = ok id := by
    rw [eval_current_effect_id hM hD id.logical.command (by simp [id, denyAllCmd])]
    have hL' : listLookup logEffEqb v.logs { command := id.logical.command } = some lRec := hLog
    rw [hL']; dsimp only; rw [hAtt]
  have hCont : Extracted.SandboxControllerCore.worker.contains
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      (alloc.vec.Vec.deref w.inflight) id = ok true := by
    have hC := worker_contains_eff_eq (alloc.vec.Vec.deref w.inflight) id
      (by simpa [alloc.vec.Vec.deref, hM.inflight] using hD.2.2.2) (by simp [id, denyAllEff, denyAllCmd])
    rw [hC, show (alloc.vec.Vec.deref w.inflight).val = v.inflight from by simp [alloc.vec.Vec.deref, hM.inflight], hInf]
  have hGetE : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      w.effects id = ok (some .Dispatched) := by
    rw [store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) (by simp [id, denyAllEff, denyAllCmd]),
      hM.effs, hSt]
  have hLC := eval_late_capture_none hM id rec (by simpa [id, wCmdSb] using hRec) (Or.inl hNT)
  refine ⟨{ event := .StopVm sb vmId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.pause_stop.record
    Extracted.SandboxControllerCore.worker.pause_stop.execute
    Extracted.SandboxControllerCore.worker.pause_stop.stop_vm
    Extracted.SandboxControllerCore.worker.effect_awaiting
    Extracted.SandboxControllerCore.worker.stoppable_vm_status
    Extracted.SandboxControllerCore.worker.current_plan
  rw [eff_cmd_eq, show id.logical.command = .StopVm sb ep gen vmId from rfl,
    bind_tc_ok, cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCurId, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
    u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
  simp only [hEp, hVG, hVS, hVSt, hPh, hCurVm, hNT, hOp, bind_tc_ok, ↓reduceIte,
    decide_true, decide_false, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
    Extracted.SandboxControllerCore.model.VmStatus.read_discriminant,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq, read_discriminant]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence, bind_tc_ok,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
    opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan, bind_tc_ok]
  simp only [hPV, hCurCap, hPC, hPT, hEp, bind_tc_ok, ↓reduceIte,
    decide_true, decide_false, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.may_stop_original,
    Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
    Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant, wHandoffReg,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snapId, hM.snaps, hSnap]
  have hSnapGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      w.snapshots snapId = ok (some snap) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots snapId, hM.snaps, hSnap]
  simp [hPV, hPT, hPC, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hEp, hGen, world_clone_eq, hPutVm', hSnapGet,
    wHandoffReg,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.is_some_and,
    Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffBool,
    Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffBool.call_once,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.may_stop_original,
    Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
    Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
    read_discriminant, bind_tc_ok]

private theorem eval_worker_stop_revoking_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (att : Std.U64)
    (rec : CoreSandboxRecord) (vm : Extracted.SandboxControllerCore.model.Vm)
    (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Revoking) (hTerm : rec.terminal = true) (hEp : rec.epoch = ep)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.sandbox = sb ∧ vm.generation = gen ∧ vm.status = .Executing)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := true })
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hVmMem : listContains u64Eqb idx.vms.val vmId = true)
    (hLog : listLookup logEffEqb v.logs { command := .StopVm sb ep gen vmId } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .StopVm sb ep gen vmId }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .StopVm sb ep gen vmId }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .StopVm sb ep gen vmId }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with vms := listPut u64Eqb v.vms vmId { vm with status := .Stopped } } := by
  intro id
  rcases hVmOk with ⟨hVS, hVG, hVSt⟩
  rcases eval_worker_put_vm_existing hM hS vmId { vm with status := .Stopped } idx
      (by simpa [hVS] using hIdx) hVmMem with ⟨w1, hPutVm, hM1⟩
  have hPutVm' : Extracted.SandboxControllerCore.worker.put_vm w vmId
      { owner := vm.owner, sandbox := sb, generation := gen, status := .Stopped } = ok w1 := by
    simpa only [hVS, hVG] using hPutVm
  have hCurId : Extracted.SandboxControllerCore.worker.current_effect_id w id.logical.command = ok id := by
    rw [eval_current_effect_id hM hD id.logical.command (by simp [id, denyAllCmd])]
    have hL' : listLookup logEffEqb v.logs { command := id.logical.command } = some lRec := hLog
    rw [hL']; dsimp only; rw [hAtt]
  have hCont : Extracted.SandboxControllerCore.worker.contains
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      (alloc.vec.Vec.deref w.inflight) id = ok true := by
    have hC := worker_contains_eff_eq (alloc.vec.Vec.deref w.inflight) id
      (by simpa [alloc.vec.Vec.deref, hM.inflight] using hD.2.2.2) (by simp [id, denyAllEff, denyAllCmd])
    rw [hC, show (alloc.vec.Vec.deref w.inflight).val = v.inflight from by simp [alloc.vec.Vec.deref, hM.inflight], hInf]
  have hGetE : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.EffectId.Insts.CoreCmpPartialEqEffectId
      w.effects id = ok (some .Dispatched) := by
    rw [store_get_cmd_eq w.effects id (hM.effs ▸ hD.2.2.1) (by simp [id, denyAllEff, denyAllCmd]),
      hM.effs, hSt]
  have hLC := eval_late_capture_none hM id rec (by simpa [id, wCmdSb] using hRec)
    (Or.inr (Or.inr ⟨sb, ep, gen, vmId, rfl⟩))
  refine ⟨{ event := .StopVm sb vmId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.pause_stop.record
    Extracted.SandboxControllerCore.worker.pause_stop.execute
    Extracted.SandboxControllerCore.worker.pause_stop.stop_vm
    Extracted.SandboxControllerCore.worker.effect_awaiting
    Extracted.SandboxControllerCore.worker.stoppable_vm_status
  rw [eff_cmd_eq, show id.logical.command = .StopVm sb ep gen vmId from rfl,
    bind_tc_ok, cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCurId, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
    u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
  simp only [hEp, hVG, hVS, hVSt, hPh, hTerm, bind_tc_ok, ↓reduceIte,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant]
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
  simp [hEp, world_clone_eq, hPutVm',
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_tc_ok]

/-! ### Step B2 Batch 4a: Prepare/Net/FilePolicy/Activate/Publication & `command_result_present` -/

private theorem eval_worker_prepare_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (slotId : CoreNetSlotId)
    (src : CoreRestoreSource) (att : Std.U64)
    (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan)
    (snap : Extracted.SandboxControllerCore.model.Snapshot) (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hResFrom : rec.restore_from = some src) (hDur : rec.durable_snapshot = some src)
    (hOp : rec.current_operation = some op) (hOpEp : op.epoch = ep)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = ep ∧
      plan.generation = gen ∧ plan.sealed = true ∧ plan.vm = some vmId ∧
      plan.slot = some slotId ∧ plan.restore_from = some src)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hNoVm : listLookup u64Eqb v.vms vmId = none)
    (hNoSl : listLookup u64Eqb v.slots slotId = none)
    (hSnap : listLookup u64Eqb v.snaps src.snapshot = some snap)
    (hSnapOk : snap.owner = rec.owner ∧ snap.sandbox = sb ∧ snap.workspace = rec.workspace ∧
      snap.manifest = src.manifest ∧ snap.stage = .Durable ∧ snap.immutable = true)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hIdxVmCap : idx.vms.val.length ≤ 8) (hIdxSlCap : idx.slots.val.length ≤ 8)
    (hLog : listLookup logEffEqb v.logs { command := .PrepareVm sb ep gen vmId slotId (some src) } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .PrepareVm sb ep gen vmId slotId (some src) }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .PrepareVm sb ep gen vmId slotId (some src) }, attempt := att } = some .Dispatched)
    (hNoC1 : listLookup logEffEqb v.logs { command := .ConfigureNetwork sb ep gen vmId slotId .DenyAll } = none)
    (hNoC2 : listLookup logEffEqb v.logs { command := .ActivateVm sb ep gen vmId } = none)
    (hNoC3 : listLookup logEffEqb v.logs { command := .ApplyFilePolicy sb ep gen rec.workspace rec.file_policy } = none)
    (hNoE1 : listLookup effEqb v.effs { logical := { command := .ConfigureNetwork sb ep gen vmId slotId .DenyAll }, attempt := 0#u64 } = none)
    (hNoE2 : listLookup effEqb v.effs { logical := { command := .ActivateVm sb ep gen vmId }, attempt := 0#u64 } = none)
    (hNoE3 : listLookup effEqb v.effs { logical := { command := .ApplyFilePolicy sb ep gen rec.workspace rec.file_policy }, attempt := 0#u64 } = none)
    (hCapVms : (listPut u64Eqb v.vms vmId { owner := rec.owner, sandbox := sb, generation := gen, status := .Prepared }).length ≤ 4)
    (hCapSlots : (listPut u64Eqb v.slots slotId { owner := rec.owner, sandbox := sb, generation := gen, vm := vmId, policy := .DenyAll, configured := false, active := false, reclaimed := false }).length ≤ 4)
    (hCapSbs : (listPut u64Eqb v.sbs sb { rec with current_vm := some vmId, net_slot := some slotId }).length ≤ 4)
    (hCapIdxs : (listPut u64Eqb v.idxs sb idx).length ≤ 4)
    (hCapLogs : v.logs.length ≤ 17) (hCapKeys : v.effKeys.length ≤ 17)
    (hCapEffs : v.effs.length ≤ 17) (hCapInf : v.inflight.length ≤ 17) :
    let id : CoreEffectId := { logical := { command := .PrepareVm sb ep gen vmId slotId (some src) }, attempt := att }
    let c1 : WCmd := .ConfigureNetwork sb ep gen vmId slotId .DenyAll
    let c2 : WCmd := .ActivateVm sb ep gen vmId
    let c3 : WCmd := .ApplyFilePolicy sb ep gen rec.workspace rec.file_policy
    let e1 : CoreEffectId := { logical := { command := c1 }, attempt := 0#u64 }
    let e2 : CoreEffectId := { logical := { command := c2 }, attempt := 0#u64 }
    let e3 : CoreEffectId := { logical := { command := c3 }, attempt := 0#u64 }
    let lr : WLogRec := { origin := .Operation { sandbox := sb, operation := op.id }, current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
    ∃ (vVm : alloc.vec.Vec CoreVmId) (vSl : alloc.vec.Vec CoreNetSlotId) (dec : CoreWorkerDecision),
      vVm.val = listInsertUnique u64Eqb idx.vms.val vmId ∧
      vSl.val = listInsertUnique u64Eqb idx.slots.val slotId ∧
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          sbs := listPut u64Eqb v.sbs sb { rec with current_vm := some vmId, net_slot := some slotId }
          vms := listPut u64Eqb v.vms vmId { owner := rec.owner, sandbox := sb, generation := gen, status := .Prepared }
          slots := listPut u64Eqb v.slots slotId { owner := rec.owner, sandbox := sb, generation := gen, vm := vmId, policy := .DenyAll, configured := false, active := false, reclaimed := false }
          idxs := listPut u64Eqb v.idxs sb { idx with vms := vVm, slots := vSl }
          logs := listPut logEffEqb (listPut logEffEqb (listPut logEffEqb v.logs e1.logical lr) e2.logical lr) e3.logical lr
          effKeys := listInsertUnique effEqb (listInsertUnique effEqb (listInsertUnique effEqb v.effKeys e1) e2) e3
          effs := listPut effEqb (listPut effEqb (listPut effEqb v.effs e1 .Committed) e2 .Committed) e3 .Committed
          inflight := listInsertUnique effEqb (listInsertUnique effEqb (listInsertUnique effEqb v.inflight e1) e2) e3 } := by
  intro id c1 c2 c3 e1 e2 e3 lr
  rcases hPOk with ⟨hPK, hPE, hPG, hPS, hPV, hPSl, hPR⟩
  rcases hSnapOk with ⟨hSn1, hSn2, hS3, hS4, hS5, hS6⟩
  have hCapI : w.resource_indexes.entries.val.length < Usize.max := by
    rw [hM.idxs]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.2.2.1; omega)
  have hCapV : w.vms.entries.val.length < Usize.max := by
    rw [hM.vms]; exact lt_usize_max_of_le_64 (by have := hS.2.1; omega)
  have hCapSl : w.net_slots.entries.val.length < Usize.max := by
    rw [hM.slots]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.1; omega)
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  let newVm : Extracted.SandboxControllerCore.model.Vm :=
    { owner := rec.owner, sandbox := sb, generation := gen, status := .Prepared }
  let newSl : Extracted.SandboxControllerCore.model.NetSlot :=
    { owner := rec.owner, sandbox := sb, generation := gen, vm := vmId, policy := .DenyAll,
      configured := false, active := false, reclaimed := false }
  let rec' : CoreSandboxRecord := { rec with current_vm := some vmId, net_slot := some slotId }
  rcases worker_insert_unique_eq Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb (fun _ => rfl) u64_id_eq_vm idx.vms vmId (by scalar_tac) with ⟨vVm, hInsVm, hVVm⟩
  rcases worker_insert_unique_eq Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone
      Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb (fun _ => rfl) u64_id_eq_slot idx.slots slotId (by scalar_tac) with ⟨vSl, hInsSl, hVSl⟩
  let idx1 : WResIdx := { idx with vms := vVm }
  let idx2 : WResIdx := { idx with vms := vVm, slots := vSl }
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.resource_indexes sb idx1 hCapI with ⟨sIdx1, hPutI1, hIdx1Val⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId newVm hCapV with ⟨sVm, hPutV, hVmVal⟩
  have hM1 : Matches { w with resource_indexes := sIdx1, vms := sVm }
      { v with vms := listPut u64Eqb v.vms vmId newVm, idxs := listPut u64Eqb v.idxs sb idx1 } :=
    ⟨hM.maint, hM.sbs, hVmVal.trans (by rw [hM.vms]), hM.snaps, hM.slots, hM.fpols, hM.fences,
      hM.ops, hM.plans, hIdx1Val.trans (by rw [hM.idxs]), hM.logs, hM.effKeys, hM.effs,
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
  have hCapI2 : sIdx1.entries.val.length < Usize.max := by
    rw [hIdx1Val, hM.idxs]
    exact lt_usize_max_of_le_64 (Nat.le_trans (listPut_length_le _ _ _ _) (by have := hS.2.2.2.2.2.2.2.2.1; omega))
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb sIdx1 sb idx2 hCapI2 with ⟨sIdx2, hPutI2, hIdx2Val⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId newSl hCapSl with ⟨sSl, hPutSl, hSlVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  have hPutVm : Extracted.SandboxControllerCore.worker.put_vm w vmId newVm =
      ok { w with resource_indexes := sIdx1, vms := sVm } := by
    unfold Extracted.SandboxControllerCore.worker.put_vm Extracted.SandboxControllerCore.worker.register_vm
    rw [res_index_get_ok hM sb idx hIdx, bind_tc_ok, hInsVm, bind_tc_ok, hPutI1, bind_tc_ok]
    simp only [bind_tc_ok, hPutV]
  have hIdx1Get : listLookup u64Eqb (listPut u64Eqb v.idxs sb idx1) sb = some idx1 :=
    listLookup_listPut_self u64Eqb v.idxs sb idx1 (by simp [u64Eqb])
  have hPutSlot : Extracted.SandboxControllerCore.worker.put_slot
      { w with resource_indexes := sIdx1, vms := sVm } slotId newSl =
      ok { w with resource_indexes := sIdx2, vms := sVm, net_slots := sSl } := by
    unfold Extracted.SandboxControllerCore.worker.put_slot Extracted.SandboxControllerCore.worker.register_slot
    rw [res_index_get_ok hM1 sb idx1 hIdx1Get, bind_tc_ok, hInsSl, bind_tc_ok, hPutI2, bind_tc_ok]
    simp only [bind_tc_ok, hPutSl]
  have hIdx2Eq : listPut u64Eqb (listPut u64Eqb v.idxs sb idx1) sb idx2 = listPut u64Eqb v.idxs sb idx2 := by
    have : ∀ (l : List (CoreSandboxId × WResIdx)),
        listPut u64Eqb (listPut u64Eqb l sb idx1) sb idx2 = listPut u64Eqb l sb idx2 := by
      intro l; induction l with
      | nil => simp [listPut, u64Eqb]
      | cons hd tl ih =>
        cases hd with | mk k0 v0 =>
        unfold listPut
        cases hb : u64Eqb k0 sb
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, listPut, ih]
        · simp only [hb, ↓reduceIte, listPut]
    exact this v.idxs
  have hIdxsLen : (listPut u64Eqb v.idxs sb idx2).length ≤ 4 := by
    have hEqLen : ∀ (l : List (CoreSandboxId × WResIdx)),
        (listPut u64Eqb l sb idx2).length = (listPut u64Eqb l sb idx).length := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih =>
        cases hd with | mk k0 v0 =>
        simp only [listPut]
        cases hb : u64Eqb k0 sb <;> simp [hb, ih]
    rw [hEqLen v.idxs]; exact hCapIdxs
  let v0 : WorldView :=
    { v with
      sbs := listPut u64Eqb v.sbs sb rec'
      vms := listPut u64Eqb v.vms vmId newVm
      slots := listPut u64Eqb v.slots slotId newSl
      idxs := listPut u64Eqb v.idxs sb idx2 }
  have hM0 : Matches { w with sandboxes := sSb, resource_indexes := sIdx2, vms := sVm, net_slots := sSl } v0 :=
    ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hVmVal.trans (by rw [hM.vms]), hM.snaps,
      hSlVal.trans (by rw [hM.slots]), hM.fpols, hM.fences, hM.ops, hM.plans,
      hIdx2Val.trans (by rw [hIdx1Val, hM.idxs, hIdx2Eq]), hM.logs, hM.effKeys, hM.effs,
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩
  have hS0 : SmallView v0 :=
    ⟨hCapSbs, hCapVms, hS.2.2.1, hCapSlots, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hIdxsLen,
      Nat.le_trans hCapLogs (by decide), Nat.le_trans hCapKeys (by decide),
      Nat.le_trans hCapEffs (by decide), Nat.le_trans hCapInf (by decide)⟩
  have hCur0 : listLookup u64Eqb v0.sbs sb = some rec' :=
    listLookup_listPut_self u64Eqb v.sbs sb rec' (by simp [u64Eqb])
  rcases eval_enqueue_fresh hM0 hD hS0 c1 (by simp [c1, denyAllCmd]) ep (by simp [c1, wCmdEp])
      rec' hCur0 op hOp hOpEp hNoE1 hNoC1 with ⟨w1, hEnq1, hM_1⟩
  let v1 : WorldView :=
    { v0 with
      logs := listPut logEffEqb v.logs e1.logical lr
      effKeys := listInsertUnique effEqb v.effKeys e1
      effs := listPut effEqb v.effs e1 .Committed
      inflight := listInsertUnique effEqb v.inflight e1 }
  have hD1 : DenyAllView v1 :=
    ⟨listPut_mem_fst logEffEqb denyAllLogEff _ _ _ hD.1 (by simp [e1, c1, denyAllLogEff, denyAllCmd]),
     listInsertUnique_mem effEqb denyAllEff _ _ hD.2.1 (by simp [e1, c1, denyAllEff, denyAllCmd]),
     listPut_mem_fst effEqb denyAllEff _ _ _ hD.2.2.1 (by simp [e1, c1, denyAllEff, denyAllCmd]),
     listInsertUnique_mem effEqb denyAllEff _ _ hD.2.2.2 (by simp [e1, c1, denyAllEff, denyAllCmd])⟩
  have hS1 : SmallView v1 :=
    ⟨hS0.1, hS0.2.1, hS0.2.2.1, hS0.2.2.2.1, hS0.2.2.2.2.1, hS0.2.2.2.2.2.1,
      hS0.2.2.2.2.2.2.1, hS0.2.2.2.2.2.2.2.1, hS0.2.2.2.2.2.2.2.2.1,
      Nat.le_trans (listPut_length_le _ _ _ _) (by omega),
      Nat.le_trans (listInsertUnique_length_le _ _ _) (by omega),
      Nat.le_trans (listPut_length_le _ _ _ _) (by omega),
      Nat.le_trans (listInsertUnique_length_le _ _ _) (by omega)⟩
  have hNoC2' : listLookup logEffEqb v1.logs { command := c2 } = none := by
    rw [show v1.logs = listPut logEffEqb v.logs e1.logical lr from rfl,
      listLookup_listPut_ne logEffEqb denyAllLogEff logEffEqb_iff_eq _ _ _ _ hD.1
        (by simp [e1, c1, denyAllLogEff, denyAllCmd]) (by simp [e1, c1, c2])]
    exact hNoC2
  have hNoE2' : listLookup effEqb v1.effs e2 = none := by
    rw [show v1.effs = listPut effEqb v.effs e1 .Committed from rfl,
      listLookup_listPut_ne effEqb denyAllEff effEqb_iff_eq _ _ _ _ hD.2.2.1
        (by simp [e1, c1, denyAllEff, denyAllCmd]) (by simp [e1, e2, c1, c2])]
    exact hNoE2
  rcases eval_enqueue_fresh hM_1 hD1 hS1 c2 (by simp [c2, denyAllCmd]) ep (by simp [c2, wCmdEp])
      rec' hCur0 op hOp hOpEp hNoE2' hNoC2' with ⟨w2, hEnq2, hM_2⟩
  let v2 : WorldView :=
    { v1 with
      logs := listPut logEffEqb v1.logs e2.logical lr
      effKeys := listInsertUnique effEqb v1.effKeys e2
      effs := listPut effEqb v1.effs e2 .Committed
      inflight := listInsertUnique effEqb v1.inflight e2 }
  have hD2 : DenyAllView v2 :=
    ⟨listPut_mem_fst logEffEqb denyAllLogEff _ _ _ hD1.1 (by simp [e2, c2, denyAllLogEff, denyAllCmd]),
     listInsertUnique_mem effEqb denyAllEff _ _ hD1.2.1 (by simp [e2, c2, denyAllEff, denyAllCmd]),
     listPut_mem_fst effEqb denyAllEff _ _ _ hD1.2.2.1 (by simp [e2, c2, denyAllEff, denyAllCmd]),
     listInsertUnique_mem effEqb denyAllEff _ _ hD1.2.2.2 (by simp [e2, c2, denyAllEff, denyAllCmd])⟩
  have hS2 : SmallView v2 :=
    ⟨hS0.1, hS0.2.1, hS0.2.2.1, hS0.2.2.2.1, hS0.2.2.2.2.1, hS0.2.2.2.2.2.1,
      hS0.2.2.2.2.2.2.1, hS0.2.2.2.2.2.2.2.1, hS0.2.2.2.2.2.2.2.2.1,
      Nat.le_trans (listPut_length_le _ _ _ _) (Nat.succ_le_succ (Nat.le_trans (listPut_length_le _ _ _ _) (by omega))),
      Nat.le_trans (listInsertUnique_length_le _ _ _) (Nat.succ_le_succ (Nat.le_trans (listInsertUnique_length_le _ _ _) (by omega))),
      Nat.le_trans (listPut_length_le _ _ _ _) (Nat.succ_le_succ (Nat.le_trans (listPut_length_le _ _ _ _) (by omega))),
      Nat.le_trans (listInsertUnique_length_le _ _ _) (Nat.succ_le_succ (Nat.le_trans (listInsertUnique_length_le _ _ _) (by omega)))⟩
  have hNoC3' : listLookup logEffEqb v2.logs { command := c3 } = none := by
    rw [show v2.logs = listPut logEffEqb v1.logs e2.logical lr from rfl,
      listLookup_listPut_ne logEffEqb denyAllLogEff logEffEqb_iff_eq _ _ _ _ hD1.1
        (by simp [e2, c2, denyAllLogEff, denyAllCmd]) (by simp [e2, c2, c3]),
      show v1.logs = listPut logEffEqb v.logs e1.logical lr from rfl,
      listLookup_listPut_ne logEffEqb denyAllLogEff logEffEqb_iff_eq _ _ _ _ hD.1
        (by simp [e1, c1, denyAllLogEff, denyAllCmd]) (by simp [e1, c1, c3])]
    exact hNoC3
  have hNoE3' : listLookup effEqb v2.effs e3 = none := by
    rw [show v2.effs = listPut effEqb v1.effs e2 .Committed from rfl,
      listLookup_listPut_ne effEqb denyAllEff effEqb_iff_eq _ _ _ _ hD1.2.2.1
        (by simp [e2, c2, denyAllEff, denyAllCmd]) (by simp [e2, e3, c2, c3]),
      show v1.effs = listPut effEqb v.effs e1 .Committed from rfl,
      listLookup_listPut_ne effEqb denyAllEff effEqb_iff_eq _ _ _ _ hD.2.2.1
        (by simp [e1, c1, denyAllEff, denyAllCmd]) (by simp [e1, e3, c1, c3])]
    exact hNoE3
  rcases eval_enqueue_fresh hM_2 hD2 hS2 c3 (by simp [c3, denyAllCmd]) ep (by simp [c3, wCmdEp])
      rec' hCur0 op hOp hOpEp hNoE3' hNoC3' with ⟨w3, hEnq3, hM_3⟩
  have hPrepRes : Extracted.SandboxControllerCore.worker.prepare_resources w sb rec vmId slotId = ok w3 := by
    unfold Extracted.SandboxControllerCore.worker.prepare_resources
    rw [world_clone_eq, bind_tc_ok]
    have hPutVm' : Extracted.SandboxControllerCore.worker.put_vm w vmId
        { owner := rec.owner, sandbox := sb, generation := rec.generation, status := .Prepared } =
        ok { w with resource_indexes := sIdx1, vms := sVm } := by
      simpa only [hGen, newVm] using hPutVm
    have hPutSlot' : Extracted.SandboxControllerCore.worker.put_slot
        { w with resource_indexes := sIdx1, vms := sVm } slotId
        { owner := rec.owner, sandbox := sb, generation := rec.generation, vm := vmId,
          policy := .DenyAll, configured := false, active := false, reclaimed := false } =
        ok { w with resource_indexes := sIdx2, vms := sVm, net_slots := sSl } := by
      simpa only [hGen, newSl] using hPutSlot
    have hPutS' : Extracted.SandboxControllerCore.store.Store.put
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        w.sandboxes sb
        { owner := rec.owner, phase := rec.phase, terminal := false, epoch := rec.epoch,
          generation := rec.generation, current_vm := some vmId, workspace := rec.workspace,
          workspace_access := rec.workspace_access, file_policy := rec.file_policy,
          durable_snapshot := rec.durable_snapshot, restore_from := rec.restore_from,
          net_slot := some slotId, policy := .DenyAll, desired := rec.desired,
          effective := rec.effective, current_operation := rec.current_operation } = ok sSb := by
      simpa only [hNT, hPol, rec'] using hPutS
    rw [hPutVm', bind_tc_ok]
    simp only [hPol, bind_tc_ok,
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
      hPutSlot', sandbox_record_clone_eq rec hPol hDes hEff, hPutS', hNT, Bool.false_eq_true, ↓reduceIte]
    have hE1' : Extracted.SandboxControllerCore.transition.enqueue
        { w with sandboxes := sSb, resource_indexes := sIdx2, vms := sVm, net_slots := sSl }
        (.ConfigureNetwork sb rec.epoch rec.generation vmId slotId .DenyAll) = ok w1 := by
      simpa only [hEp, hGen, c1] using hEnq1
    have hE2' : Extracted.SandboxControllerCore.transition.enqueue w1
        (.ActivateVm sb rec.epoch rec.generation vmId) = ok w2 := by
      simpa only [hEp, hGen, c2] using hEnq2
    have hE3' : Extracted.SandboxControllerCore.transition.enqueue w2
        (.ApplyFilePolicy sb rec.epoch rec.generation rec.workspace rec.file_policy) = ok w3 := by
      simpa only [hEp, hGen, c3] using hEnq3
    rw [hE1', bind_tc_ok, hE2', bind_tc_ok, hE3']
  have hUsable : Extracted.SandboxControllerCore.worker.usable_snapshot w sb rec src = ok true := by
    unfold Extracted.SandboxControllerCore.worker.usable_snapshot
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots src.snapshot, hM.snaps, hSnap]
    simp [hSn1, hSn2, hS3, hS4, hS5, hS6, ↓reduceIte,
      Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
      Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant, read_discriminant,
      decide_true, beq_self_eq_true, bind_tc_ok]
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm', id.logical.command ≠ .StopVm s e g vm' := by
    intro s e g vm' h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS', hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨vVm, vSl, { event := .PrepareVm sb vmId slotId (some src), next := w3 }, hVVm, hVSl, ?_, hM_3⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.effect_awaiting
    Extracted.SandboxControllerCore.worker.current_plan
  rw [hPS', bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
    show id.logical.command = .PrepareVm sb ep gen vmId slotId (some src) from rfl,
    cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false]
  simp [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok,
    hPh, hNT, hEp, hGen, hOp, ↓reduceIte,
    Extracted.SandboxControllerCore.transition.operation_key,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan,
    core.result.Result.Insts.CoreOpsTry.branch,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    store_contains_key_eq Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hNoVm,
    store_contains_key_eq Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hNoSl,
    hPK, hPE, hPG, hPS, hPV, hPSl, hPR, hResFrom, hDur, hUsable, hPrepRes,
    Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, decide_true, decide_false,
    not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, beq_self_eq_true]

private theorem eval_worker_net_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (slotId : CoreNetSlotId) (att : Std.U64)
    (rec : CoreSandboxRecord) (slot : Extracted.SandboxControllerCore.model.NetSlot)
    (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen)
    (hPol : rec.policy = .DenyAll) (hCurVm : rec.current_vm = some vmId) (hCurSl : rec.net_slot = some slotId)
    (hSl : listLookup u64Eqb v.slots slotId = some slot)
    (hSlOk : slot.owner = rec.owner ∧ slot.sandbox = sb ∧ slot.generation = gen ∧
      slot.vm = vmId ∧ slot.policy = .DenyAll)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hMem : listContains u64Eqb idx.slots.val slotId = true)
    (hLog : listLookup logEffEqb v.logs { command := .ConfigureNetwork sb ep gen vmId slotId .DenyAll } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .ConfigureNetwork sb ep gen vmId slotId .DenyAll }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .ConfigureNetwork sb ep gen vmId slotId .DenyAll }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .ConfigureNetwork sb ep gen vmId slotId .DenyAll }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with slots := listPut u64Eqb v.slots slotId { slot with configured := true } } := by
  intro id
  rcases hSlOk with ⟨hSO, hSS, hSG, hSV, hSP⟩
  have hSlCl : Extracted.SandboxControllerCore.model.NetSlot.Insts.CoreCloneClone.clone slot = ok slot := by
    cases slot; dsimp only at hSP; subst hSP
    simp [Extracted.SandboxControllerCore.model.NetSlot.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone, lift, bind_tc_ok]
  rcases eval_worker_put_slot_existing hM hS slotId { slot with configured := true } idx
      (by simpa [hSS] using hIdx) hMem with ⟨w1, hPutSl, hM1⟩
  have hPutSl' : Extracted.SandboxControllerCore.worker.put_slot w slotId
      { owner := rec.owner, sandbox := sb, generation := gen, vm := vmId,
        policy := .DenyAll, configured := true, active := slot.active, reclaimed := slot.reclaimed } = ok w1 := by
    simpa only [hSO, hSS, hSG, hSV, hSP] using hPutSl
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm', id.logical.command ≠ .StopVm s e g vm' := by
    intro s e g vm' h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS', hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨{ event := .ConfigureNetwork sb slotId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.effect_awaiting
  rw [hPS', bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
    show id.logical.command = .ConfigureNetwork sb ep gen vmId slotId .DenyAll from rfl,
    cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSl,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
  simp [hPh, hNT, hEp, hGen, hPol, hCurVm, hCurSl, hSO, hSS, hSG, hSV, hSP,
    world_clone_eq, hSlCl, hPutSl',
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq,
    Extracted.SandboxControllerCore.model.NetworkPolicy.read_discriminant,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant,
    decide_true, decide_false, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true,
    beq_self_eq_true, bind_tc_ok]

private theorem eval_worker_fpol_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (ws : CoreFsId) (pol : CoreFilePolicyRef) (att : Std.U64)
    (rec : CoreSandboxRecord) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen)
    (hWs : rec.workspace = ws) (hFp : rec.file_policy = pol)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hLog : listLookup logEffEqb v.logs { command := .ApplyFilePolicy sb ep gen ws pol } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .ApplyFilePolicy sb ep gen ws pol }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .ApplyFilePolicy sb ep gen ws pol }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .ApplyFilePolicy sb ep gen ws pol }, attempt := att }
    let fp : Extracted.SandboxControllerCore.model.AppliedFilePolicy :=
      { sandbox := sb, generation := gen, workspace := ws, policy := pol }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with fpols := listPut u64Eqb v.fpols sb fp } := by
  intro id fp
  have hCapFp : w.applied_file_policies.entries.val.length < Usize.max := by
    rw [hM.fpols]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.applied_file_policies sb fp hCapFp with ⟨sFp, hPutFp, hFpVal⟩
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm', id.logical.command ≠ .StopVm s e g vm' := by
    intro s e g vm' h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS', hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨{ event := .ApplyFilePolicy sb gen, next := { w with applied_file_policies := sFp } }, ?_,
    ⟨hM.maint, hM.sbs, hM.vms, hM.snaps, hM.slots, hFpVal.trans (by rw [hM.fpols]), hM.fences,
      hM.ops, hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs, hM.inflight,
      hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.effect_awaiting
  rw [hPS', bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
    show id.logical.command = .ApplyFilePolicy sb ep gen ws pol from rfl,
    cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
  simp only [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hAb, hLC, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
  simp [hPh, hNT, hEp, hGen, hWs, hFp, world_clone_eq, hPutFp, fp,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCmpPartialEqFilePolicyRef.eq,
    Extracted.SandboxControllerCore.ids.PolicyDigest.Insts.CoreCmpPartialEqPolicyDigest.eq,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant,
    decide_true, decide_false, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true,
    beq_self_eq_true, bind_tc_ok]

private theorem eval_worker_activate_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (slotId : CoreNetSlotId) (att : Std.U64)
    (rec : CoreSandboxRecord) (vm : Extracted.SandboxControllerCore.model.Vm)
    (slot : Extracted.SandboxControllerCore.model.NetSlot) (idx : WResIdx) (lRec : WLogRec)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen)
    (hCurVm : rec.current_vm = some vmId) (hCurSl : rec.net_slot = some slotId)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.owner = rec.owner ∧ vm.sandbox = sb ∧ vm.generation = gen ∧ vm.status = .Prepared)
    (hSl : listLookup u64Eqb v.slots slotId = some slot)
    (hSlOk : slot.vm = vmId ∧ slot.configured = true)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := ep, terminal := false })
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hMem : listContains u64Eqb idx.vms.val vmId = true)
    (hNoExec : ∀ vi ∈ idx.vms.val, ∃ vm', listLookup u64Eqb v.vms vi = some vm' ∧ vm'.status ≠ .Executing)
    (hLog : listLookup logEffEqb v.logs { command := .ActivateVm sb ep gen vmId } = some lRec)
    (hAtt : lRec.current_attempt = att)
    (hInf : listContains effEqb v.inflight { logical := { command := .ActivateVm sb ep gen vmId }, attempt := att } = true)
    (hSt : listLookup effEqb v.effs { logical := { command := .ActivateVm sb ep gen vmId }, attempt := att } = some .Dispatched) :
    let id : CoreEffectId := { logical := { command := .ActivateVm sb ep gen vmId }, attempt := att }
    ∃ dec : CoreWorkerDecision,
      Extracted.SandboxControllerCore.worker.handle_worker w id = ok (core.result.Result.Ok dec) ∧
      Matches dec.next { v with vms := listPut u64Eqb v.vms vmId { vm with status := .Executing } } := by
  intro id
  rcases hVmOk with ⟨hVO, hVS, hVG, hVSt⟩
  rcases hSlOk with ⟨hSV, hSC⟩
  rcases eval_worker_put_vm_existing hM hS vmId { vm with status := .Executing } idx
      (by simpa [hVS] using hIdx) hMem with ⟨w1, hPutVm, hM1⟩
  have hPutVm' : Extracted.SandboxControllerCore.worker.put_vm w vmId
      { owner := rec.owner, sandbox := sb, generation := gen, status := .Executing } = ok w1 := by
    simpa only [hVO, hVS, hVG] using hPutVm
  have hNoCont : Extracted.SandboxControllerCore.capture.continuation.continuation_activation_pending
      w (.ActivateVm sb ep gen vmId) = ok false := by
    unfold Extracted.SandboxControllerCore.capture.continuation.continuation_activation_pending
      Extracted.SandboxControllerCore.model.World.sandbox_record
    dsimp only
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
    cases hOp : rec.current_operation <;>
      simp [hOp, hPh, hNT, Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
        Extracted.SandboxControllerCore.model.Phase.read_discriminant, read_discriminant, bind_tc_ok]
  have hIdxNoExec := worker_indexed_no_exec_ok hM sb idx hIdx hNoExec
  have hNotPS1 : ∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m := by
    intro s e g sn m h; cases h
  have hNotPS2 : ∀ s e g vm', id.logical.command ≠ .StopVm s e g vm' := by
    intro s e g vm' h; cases h
  rcases eval_worker_pre hM hD hNR id (by simp [id, denyAllEff, denyAllCmd])
      ⟨hNotPS1, hNotPS2⟩ lRec hLog hAtt hInf hSt
      (Or.inr (fun r hr => by simp [id, wCmdSb] at hr; rw [hRec] at hr; cases hr; exact hNT))
      ⟨rec, by simpa [id, wCmdSb] using hRec, Or.inl hNT⟩ with
    ⟨hPS', hDis, hCur, hCont, hGetE, hAb, hLC⟩
  refine ⟨{ event := .ActivateVm sb vmId, next := w1 }, ?_, hM1⟩
  unfold Extracted.SandboxControllerCore.worker.handle_worker
    Extracted.SandboxControllerCore.worker.effect_awaiting
  rw [hPS', bind_tc_ok, hDis, bind_tc_ok, if_neg Bool.false_ne_true,
    show id.logical.command = .ActivateVm sb ep gen vmId from rfl,
    cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok, hCur, bind_tc_ok]
  have hSlGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      w.net_slots slotId = ok (some slot) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSl]
  have hVmGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      w.vms vmId = ok (some vm) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm]
  have hFenceGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      w.worker_fences sb = ok (some { epoch := ep, terminal := false }) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence]
  have hSbGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      w.sandboxes sb = ok (some rec) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec]
  simp [core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    effect_id_eq_self id (by simp [id, denyAllEff, denyAllCmd]),
    hCont, hGetE, hAb, hLC, hSbGet, hNoCont, hVmGet, hSlGet, hFenceGet, hIdxNoExec,
    hPh, hNT, hEp, hGen, hCurVm, hCurSl, hVO, hVS, hVG, hVSt, hSV, hSC,
    world_clone_eq, hPutVm',
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
    Extracted.SandboxControllerCore.model.VmStatus.read_discriminant,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant,
    decide_true, decide_false, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true,
    beq_self_eq_true, bind_tc_ok]

private theorem eval_pub_paused_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (src : CoreRestoreSource) (rec : CoreSandboxRecord)
    (op : CoreOperation) (led : WOpRec) (plan : WPlan)
    (vmId : CoreVmId) (snap : Extracted.SandboxControllerCore.model.Snapshot) (idx : WResIdx)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hCurVm : rec.current_vm = some vmId)
    (hOp : rec.current_operation = some op) (hKind : op.kind = .Pause) (hOpEp : op.epoch = rec.epoch)
    (hSnap : listLookup u64Eqb v.snaps src.snapshot = some snap)
    (hSnapOk : snap.owner = rec.owner ∧ snap.sandbox = sb ∧ snap.source_generation = rec.generation ∧
      snap.workspace = rec.workspace ∧ snap.manifest = src.manifest ∧ snap.stage = .Durable ∧ snap.immutable = true)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := rec.epoch, terminal := false })
    (hPre1 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.InstallFence sb rec.epoch false) = ok true)
    (hPre2 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.FreezeVm sb rec.epoch rec.generation vmId) = ok true)
    (hPre3 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.SealSnapshot sb rec.epoch rec.generation vmId rec.workspace src.snapshot src.manifest) = ok true)
    (hPre4 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.CommitSnapshot sb rec.epoch rec.generation src.snapshot src.manifest) = ok true)
    (hPre5 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.StopVm sb rec.epoch rec.generation vmId) = ok true)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hVmsClosed : ∀ vi ∈ idx.vms.val, ∃ vm, listLookup u64Eqb v.vms vi = some vm ∧ (vm.status = .Stopped ∨ vm.status = .Reclaimed))
    (hSlotsClosed : ∀ si ∈ idx.slots.val, ∃ sl, listLookup u64Eqb v.slots si = some sl ∧ sl.active = false)
    (hLed : listLookup opKeyEqb v.ops { sandbox := sb, operation := op.id } = some led)
    (hLedOk : led.sandbox = sb ∧ led.operation = op ∧ led.result = none)
    (hLedNoCreate : ∀ o ws fp, led.input ≠ .Create o ws fp)
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPOk : plan.key = { sandbox := sb, operation := op.id } ∧ plan.epoch = rec.epoch ∧
      plan.generation = rec.generation ∧ plan.target_snapshot = some src ∧
      plan.vm = some vmId ∧ plan.capture = some wHandoffReg) :
    let op' : CoreOperation := { op with status := .Succeeded }
    let rec' : CoreSandboxRecord :=
      { rec with phase := .Paused, current_vm := none, durable_snapshot := some src,
                 restore_from := none, net_slot := none,
                 desired := .Paused sb src, effective := .Paused sb src,
                 current_operation := some op' }
    let led' : WOpRec := { led with operation := op', result := some (.Paused src) }
    ∃ dec : CorePublicationDecision,
      Extracted.SandboxControllerCore.publication.handle_publication w (.Paused sb src) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          sbs := listPut u64Eqb v.sbs sb rec'
          ops := listPut opKeyEqb v.ops { sandbox := sb, operation := op.id } led' } := by
  intro op' rec' led'
  rcases hSnapOk with ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩
  rcases hLedOk with ⟨hLS, hLO, hLR⟩
  rcases hPOk with ⟨hPK, hPE, hPG, hPT, hPV, hPC⟩
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  have hCapO : w.operations.entries.val.length < Usize.max := by
    rw [hM.ops]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations { sandbox := sb, operation := op.id } led' hCapO with
    ⟨sOp, hPutO, hOpVal⟩
  have hLedCl : Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone led = ok led := by
    rw [show led = { sandbox := sb, operation := op, input := led.input, result := none } from by cases led; simp_all]
    cases hIn : led.input with
    | Create o ws fp => exact absurd hIn (hLedNoCreate o ws fp)
    | Pause _ | Resume _ | Kill _ =>
      simp [Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.OperationInput.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]
  have hUpd : Extracted.SandboxControllerCore.publication.update_operation_result
      { w with sandboxes := sSb } sb op' (.Paused src) = ok { w with sandboxes := sSb, operations := sOp } := by
    unfold Extracted.SandboxControllerCore.publication.update_operation_result
    simp only [Extracted.SandboxControllerCore.transition.operation_key, bind_tc_ok,
      store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operations _, hM.ops, hLed, hLedCl, hPutO, led', op']
  have hPub : Extracted.SandboxControllerCore.publication.publish_paused w sb rec src =
      ok { w with sandboxes := sSb, operations := sOp } := by
    unfold Extracted.SandboxControllerCore.publication.publish_paused
    rw [world_clone_eq, bind_tc_ok, sandbox_record_clone_eq rec hPol hDes hEff, bind_tc_ok]
    simp only [hOp, bind_tc_ok, authority_clone_eq (.Paused sb src) (by simp [denyAllAuth])]
    have hRecCl : Extracted.SandboxControllerCore.model.SandboxRecord.Insts.CoreCloneClone.clone
        { owner := rec.owner, phase := .Paused, terminal := rec.terminal, epoch := rec.epoch,
          generation := rec.generation, current_vm := none, workspace := rec.workspace,
          workspace_access := rec.workspace_access, file_policy := rec.file_policy,
          durable_snapshot := some src, restore_from := none, net_slot := none,
          policy := rec.policy, desired := .Paused sb src, effective := .Paused sb src,
          current_operation := some op' } = ok rec' := by
      simpa only [rec'] using sandbox_record_clone_eq
        { rec with phase := .Paused, current_vm := none, durable_snapshot := some src,
                   restore_from := none, net_slot := none, desired := .Paused sb src,
                   effective := .Paused sb src, current_operation := some op' }
        hPol (by simp [denyAllAuth]) (by simp [denyAllAuth])
    rw [hRecCl, bind_tc_ok, hPutS, bind_tc_ok, hUpd]
  have hCurCap := eval_current_capture_some hM sb rec op hOp hKind hOpEp plan hPlan hPK hPE hPG
  have hVms := pub_indexed_vms_closed_ok hM sb idx hIdx hVmsClosed
  have hSlots := pub_indexed_slots_closed_ok hM sb idx hIdx hSlotsClosed
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .PublishPaused sb src.snapshot, next := { w with sandboxes := sSb, operations := sOp } }, ?_,
    ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences,
      hOpVal.trans (by rw [hM.ops]), hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs,
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩⟩
  unfold Extracted.SandboxControllerCore.publication.handle_publication
    Extracted.SandboxControllerCore.publication.handle_publish_paused
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  have hOpEqSelf : Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq op op = ok true := by
    unfold Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq
    cases op.status <;>
      simp [Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
        Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
        Extracted.SandboxControllerCore.model.OperationStatus.Insts.CoreCmpPartialEqOperationStatus.eq,
        Extracted.SandboxControllerCore.model.OperationStatus.read_discriminant,
        Extracted.SandboxControllerCore.model.FailureKind.Insts.CoreCmpPartialEqFailureKind.eq,
        Extracted.SandboxControllerCore.model.FailureKind.read_discriminant,
        read_discriminant, bind_tc_ok]
  simp only [hPh, hNT, hCurVm, hOp, bind_tc_ok, ↓reduceIte,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
      u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
      w.snapshots src.snapshot, hM.snaps, hSnap,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    hS1, hS2, hS3, hS4, hS5, hS6, hS7, hPre1, hPre2, hPre3, hPre4, hPre5, hVms, hSlots,
    Extracted.SandboxControllerCore.transition.operation_key,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations _, hM.ops, hLed,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan,
    hLS, hLO, hLR, hPT, hPV, hCurCap, hPC, hPub, wHandoffReg, hOpEqSelf,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
    Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.is_some, Option.isSome, core.option.Option.is_some_and,
    Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffBool,
    Extracted.SandboxControllerCore.P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffBool.call_once,
    Extracted.SandboxControllerCore.capture.CaptureHandoff.may_stop_original,
    Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
    Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
    Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    core.cmp.impls.PartialEqShared.eq,
    read_discriminant, decide_true, decide_false, not_true_eq_false, bne_self_eq_false,
    Bool.false_eq_true, beq_self_eq_true]

private theorem eval_pub_running_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v)
    (sb : CoreSandboxId) (rec : CoreSandboxRecord) (op : CoreOperation) (led : WOpRec)
    (vmId : CoreVmId) (slotId : CoreNetSlotId)
    (vm : Extracted.SandboxControllerCore.model.Vm)
    (slot : Extracted.SandboxControllerCore.model.NetSlot)
    (fpol : Extracted.SandboxControllerCore.model.AppliedFilePolicy) (idx : WResIdx)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Starting) (hNT : rec.terminal = false)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hCurVm : rec.current_vm = some vmId) (hCurSl : rec.net_slot = some slotId)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hVmOk : vm.owner = rec.owner ∧ vm.sandbox = sb ∧ vm.generation = rec.generation ∧ vm.status = .Executing)
    (hSl : listLookup u64Eqb v.slots slotId = some slot)
    (hSlOk : slot.owner = rec.owner ∧ slot.sandbox = sb ∧ slot.generation = rec.generation ∧
      slot.vm = vmId ∧ slot.policy = .DenyAll ∧ slot.configured = true ∧ slot.active = false)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hSlotsClosed : ∀ si ∈ idx.slots.val, ∃ sl, listLookup u64Eqb v.slots si = some sl ∧ sl.active = false)
    (hFp : listLookup u64Eqb v.fpols sb = some fpol)
    (hFpOk : fpol = { sandbox := sb, generation := rec.generation, workspace := rec.workspace, policy := rec.file_policy })
    (hPre1 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.InstallFence sb rec.epoch false) = ok true)
    (hPre2 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.PrepareVm sb rec.epoch rec.generation vmId slotId rec.restore_from) = ok true)
    (hPre3 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.ConfigureNetwork sb rec.epoch rec.generation vmId slotId .DenyAll) = ok true)
    (hPre4 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.ActivateVm sb rec.epoch rec.generation vmId) = ok true)
    (hPre5 : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.ApplyFilePolicy sb rec.epoch rec.generation rec.workspace rec.file_policy) = ok true)
    (hOp : rec.current_operation = some op)
    (hLed : listLookup opKeyEqb v.ops { sandbox := sb, operation := op.id } = some led)
    (hLedOk : led.sandbox = sb ∧ led.operation = op ∧ led.result = none)
    (hLedNoCreate : ∀ o ws fp, led.input ≠ .Create o ws fp)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := rec.epoch, terminal := false }) :
    let op' : CoreOperation := { op with status := .Succeeded }
    let auth : Extracted.SandboxControllerCore.model.Authority :=
      .Running sb rec.generation vmId rec.workspace rec.workspace_access slotId .DenyAll
    let rec' : CoreSandboxRecord :=
      { rec with phase := .Running, terminal := false, restore_from := none,
                 desired := auth, effective := auth, current_operation := some op' }
    let led' : WOpRec := { led with operation := op', result := some (.Running rec.generation) }
    ∃ dec : CorePublicationDecision,
      Extracted.SandboxControllerCore.publication.handle_publication w (.Running sb) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          sbs := listPut u64Eqb v.sbs sb rec'
          slots := listPut u64Eqb v.slots slotId { slot with active := true }
          ops := listPut opKeyEqb v.ops { sandbox := sb, operation := op.id } led' } := by
  intro op' auth rec' led'
  rcases hVmOk with ⟨hVO, hVS, hVG, hVSt⟩
  rcases hSlOk with ⟨hSO, hSS, hSG, hSV, hSP, hSC, hSA⟩
  rcases hLedOk with ⟨hLS, hLO, hLR⟩
  have hCapSl : w.net_slots.entries.val.length < Usize.max := by
    rw [hM.slots]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.1; omega)
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  have hCapO : w.operations.entries.val.length < Usize.max := by
    rw [hM.ops]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId { slot with active := true } hCapSl with ⟨sSl, hPutSl, hSlVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations { sandbox := sb, operation := op.id } led' hCapO with
    ⟨sOp, hPutO, hOpVal⟩
  have hSlCl : Extracted.SandboxControllerCore.model.NetSlot.Insts.CoreCloneClone.clone slot = ok slot := by
    cases slot; dsimp only at hSP; subst hSP
    simp [Extracted.SandboxControllerCore.model.NetSlot.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone, lift, bind_tc_ok]
  have hLedCl : Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone led = ok led := by
    rw [show led = { sandbox := sb, operation := op, input := led.input, result := none } from by cases led; simp_all]
    cases hIn : led.input with
    | Create o ws fp => exact absurd hIn (hLedNoCreate o ws fp)
    | Pause _ | Resume _ | Kill _ =>
      simp [Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.OperationInput.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]
  have hUpd : Extracted.SandboxControllerCore.publication.update_operation_result
      { w with sandboxes := sSb, net_slots := sSl } sb op' (.Running rec.generation) =
      ok { w with sandboxes := sSb, net_slots := sSl, operations := sOp } := by
    unfold Extracted.SandboxControllerCore.publication.update_operation_result
    simp only [Extracted.SandboxControllerCore.transition.operation_key, bind_tc_ok,
      store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operations _, hM.ops, hLed, hLedCl, hPutO, led', op']
  have hPub : Extracted.SandboxControllerCore.publication.publish_running w sb rec slotId slot =
      ok { w with sandboxes := sSb, net_slots := sSl, operations := sOp } := by
    unfold Extracted.SandboxControllerCore.publication.publish_running
    rw [world_clone_eq, bind_tc_ok, sandbox_record_clone_eq rec hPol hDes hEff, bind_tc_ok]
    have hPutSl' : Extracted.SandboxControllerCore.store.Store.put
        Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        w.net_slots slotId
        { owner := slot.owner, sandbox := slot.sandbox, generation := slot.generation,
          vm := vmId, policy := slot.policy, configured := slot.configured,
          active := true, reclaimed := slot.reclaimed } = ok sSl := by
      simpa only [hSV] using hPutSl
    have hRecCl : Extracted.SandboxControllerCore.model.SandboxRecord.Insts.CoreCloneClone.clone
        { owner := rec.owner, phase := .Running, terminal := false, epoch := rec.epoch,
          generation := rec.generation, current_vm := rec.current_vm, workspace := rec.workspace,
          workspace_access := rec.workspace_access, file_policy := rec.file_policy,
          durable_snapshot := rec.durable_snapshot, restore_from := none, net_slot := rec.net_slot,
          policy := .DenyAll, desired := auth, effective := auth,
          current_operation := some op' } = ok rec' := by
      simpa only [rec', hPol] using sandbox_record_clone_eq
        { rec with phase := .Running, terminal := false, restore_from := none,
                   desired := auth, effective := auth, current_operation := some op' }
        hPol (by simp [auth, denyAllAuth]) (by simp [auth, denyAllAuth])
    have hPutS' : Extracted.SandboxControllerCore.store.Store.put
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        w.sandboxes sb
        { owner := rec.owner, phase := .Running, terminal := false, epoch := rec.epoch,
          generation := rec.generation, current_vm := rec.current_vm, workspace := rec.workspace,
          workspace_access := rec.workspace_access, file_policy := rec.file_policy,
          durable_snapshot := rec.durable_snapshot, restore_from := none, net_slot := rec.net_slot,
          policy := .DenyAll, desired := auth, effective := auth,
          current_operation := some op' } = ok sSb := by
      simpa only [rec', hPol] using hPutS
    simp only [hOp, hSV, hPol, bind_tc_ok, hSlCl, hPutSl',
      Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
      authority_clone_eq auth (by simp [auth, denyAllAuth]), hRecCl, hPutS', hUpd, rec', op', auth]
  have hSlots := pub_indexed_slots_closed_ok hM sb idx hIdx hSlotsClosed
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .PublishRunning sb, next := { w with sandboxes := sSb, net_slots := sSl, operations := sOp } }, ?_,
    ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hSlVal.trans (by rw [hM.slots]),
      hM.fpols, hM.fences, hOpVal.trans (by rw [hM.ops]), hM.plans, hM.idxs, hM.logs,
      hM.effKeys, hM.effs, hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩⟩
  unfold Extracted.SandboxControllerCore.publication.handle_publication
    Extracted.SandboxControllerCore.publication.handle_publish_running
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  have hOpEqSelf : Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq op op = ok true := by
    unfold Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq
    cases op.status <;>
      simp [Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
        Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
        Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
        Extracted.SandboxControllerCore.model.OperationStatus.Insts.CoreCmpPartialEqOperationStatus.eq,
        Extracted.SandboxControllerCore.model.OperationStatus.read_discriminant,
        Extracted.SandboxControllerCore.model.FailureKind.Insts.CoreCmpPartialEqFailureKind.eq,
        Extracted.SandboxControllerCore.model.FailureKind.read_discriminant,
        read_discriminant, bind_tc_ok]
  simp only [hPh, hNT, hCurVm, hCurSl, hPol, hOp, bind_tc_ok, ↓reduceIte,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSl,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.applied_file_policies sb, hM.fpols, hFp,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    hVO, hVS, hVG, hVSt, hSO, hSS, hSG, hSV, hSP, hSC, hSA, hSlots, hFpOk,
    hPre1, hPre2, hPre3, hPre4, hPre5,
    Extracted.SandboxControllerCore.transition.operation_key,
    store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations _, hM.ops, hLed,
    hLS, hLO, hLR, hPub, hOpEqSelf,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
    Extracted.SandboxControllerCore.model.VmStatus.read_discriminant,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq,
    Extracted.SandboxControllerCore.model.NetworkPolicy.read_discriminant,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone,
    Extracted.SandboxControllerCore.model.AppliedFilePolicy.Insts.CoreCmpPartialEqAppliedFilePolicy.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCmpPartialEqFilePolicyRef.eq,
    Extracted.SandboxControllerCore.ids.PolicyDigest.Insts.CoreCmpPartialEqPolicyDigest.eq,
    Extracted.SandboxControllerCore.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.is_some, Option.isSome, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    core.cmp.impls.PartialEqShared.eq,
    read_discriminant, decide_true, decide_false, not_true_eq_false, bne_self_eq_false,
    Bool.false_eq_true, beq_self_eq_true]

private theorem eval_pub_destroyed_ok {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v) (hS : SmallView v) (hNR : NoReleasedExec v)
    (sb : CoreSandboxId) (rec : CoreSandboxRecord) (op : CoreOperation) (led : WOpRec) (idx : WResIdx)
    (hUp : v.up = true) (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Revoking) (hTerm : rec.terminal = true)
    (hPol : rec.policy = .DenyAll) (hDes : denyAllAuth rec.desired) (hEff : denyAllAuth rec.effective)
    (hFence : listLookup u64Eqb v.fences sb = some { epoch := rec.epoch, terminal := true })
    (hFenceOk : Extracted.SandboxControllerCore.effect.effect_succeeded_check w (.InstallFence sb rec.epoch true) = ok true)
    (hIdx : listLookup u64Eqb v.idxs sb = some idx)
    (hVmsClosed : ∀ vi ∈ idx.vms.val, ∃ vm, listLookup u64Eqb v.vms vi = some vm ∧ (vm.status = .Stopped ∨ vm.status = .Reclaimed))
    (hStops : ∀ vi ∈ idx.vms.val, ∃ vm, listLookup u64Eqb v.vms vi = some vm ∧
      Extracted.SandboxControllerCore.publication.vm_has_stop_receipt w sb vm.generation vi = ok true)
    (hSlotsClosed : ∀ si ∈ idx.slots.val, ∃ sl, listLookup u64Eqb v.slots si = some sl ∧ sl.active = false)
    (hNoUnres : ∀ ei ∈ v.effKeys, wCmdSb ei.logical.command = sb →
      ∃ st, listLookup effEqb v.effs ei = some st ∧
        (st = .Committed ∨ ∃ r, st = .Acknowledged (.Succeeded r)))
    (hOp : rec.current_operation = some op) (hKind : op.kind = .Kill) (hOpSt : op.status = .Pending)
    (hLed : listLookup opKeyEqb v.ops { sandbox := sb, operation := op.id } = some led)
    (hLedOk : led.sandbox = sb ∧ led.operation = op ∧ led.result = none)
    (hLedNoCreate : ∀ o ws fp, led.input ≠ .Create o ws fp) :
    let op' : CoreOperation := { op with status := .Succeeded }
    let rec' : CoreSandboxRecord :=
      { rec with phase := .Destroyed, terminal := true, current_vm := none, net_slot := none,
                 desired := .Closed, effective := .Closed, current_operation := some op' }
    let led' : WOpRec := { led with operation := op', result := some .Destroyed }
    ∃ dec : CorePublicationDecision,
      Extracted.SandboxControllerCore.publication.handle_publication w (.Destroyed sb) =
        ok (core.result.Result.Ok dec) ∧
      Matches dec.next
        { v with
          sbs := listPut u64Eqb v.sbs sb rec'
          ops := listPut opKeyEqb v.ops { sandbox := sb, operation := op.id } led' } := by
  intro op' rec' led'
  rcases hLedOk with ⟨hLS, hLO, hLR⟩
  have hCapS : w.sandboxes.entries.val.length < Usize.max := by
    rw [hM.sbs]; exact lt_usize_max_of_le_64 (by have := hS.1; omega)
  have hCapO : w.operations.entries.val.length < Usize.max := by
    rw [hM.ops]; exact lt_usize_max_of_le_64 (by have := hS.2.2.2.2.2.2.1; omega)
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb rec' hCapS with ⟨sSb, hPutS, hSbVal⟩
  rcases store_put_eq_listPut Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operations { sandbox := sb, operation := op.id } led' hCapO with
    ⟨sOp, hPutO, hOpVal⟩
  have hLedCl : Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone led = ok led := by
    rw [show led = { sandbox := sb, operation := op, input := led.input, result := none } from by cases led; simp_all]
    cases hIn : led.input with
    | Create o ws fp => exact absurd hIn (hLedNoCreate o ws fp)
    | Pause _ | Resume _ | Kill _ =>
      simp [Extracted.SandboxControllerCore.model.OperationLedgerRecord.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.OperationInput.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.Operation.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.RestoreSource.Insts.CoreCloneClone.clone,
        Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCloneClone.clone,
        core.option.Option.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU64.clone, lift, bind_tc_ok]
  have hUpd : Extracted.SandboxControllerCore.publication.update_operation_result
      { w with sandboxes := sSb } sb op' .Destroyed = ok { w with sandboxes := sSb, operations := sOp } := by
    unfold Extracted.SandboxControllerCore.publication.update_operation_result
    simp only [Extracted.SandboxControllerCore.transition.operation_key, bind_tc_ok,
      store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operations _, hM.ops, hLed, hLedCl, hPutO, led', op']
  have hPub : Extracted.SandboxControllerCore.publication.publish_destroyed w sb rec =
      ok { w with sandboxes := sSb, operations := sOp } := by
    unfold Extracted.SandboxControllerCore.publication.publish_destroyed
    rw [world_clone_eq, bind_tc_ok, sandbox_record_clone_eq rec hPol hDes hEff, bind_tc_ok]
    have hRecCl : Extracted.SandboxControllerCore.model.SandboxRecord.Insts.CoreCloneClone.clone
        { owner := rec.owner, phase := .Destroyed, terminal := true, epoch := rec.epoch,
          generation := rec.generation, current_vm := none, workspace := rec.workspace,
          workspace_access := rec.workspace_access, file_policy := rec.file_policy,
          durable_snapshot := rec.durable_snapshot, restore_from := rec.restore_from,
          net_slot := none, policy := rec.policy, desired := .Closed, effective := .Closed,
          current_operation := some op' } = ok rec' := by
      simpa only [rec'] using sandbox_record_clone_eq
        { rec with phase := .Destroyed, terminal := true, current_vm := none, net_slot := none,
                   desired := .Closed, effective := .Closed, current_operation := some op' }
        hPol (by simp [denyAllAuth]) (by simp [denyAllAuth])
    simp only [hOp, bind_tc_ok, hRecCl, hPutS, hUpd, rec', op']
  have hGuard : Extracted.SandboxControllerCore.publication.publish_destroyed_closure_guard w sb rec =
      ok (core.result.Result.Ok ()) := by
    unfold Extracted.SandboxControllerCore.publication.publish_destroyed_closure_guard
    rw [pub_indexed_vms_closed_ok hM sb idx hIdx hVmsClosed, bind_tc_ok,
      pub_indexed_stops_succeeded_ok hM sb idx hIdx hStops, bind_tc_ok,
      pub_indexed_slots_closed_ok hM sb idx hIdx hSlotsClosed, bind_tc_ok,
      pub_no_unresolved_effects_ok hM hD sb hNoUnres, bind_tc_ok]
    simp only [hOp, hKind, hOpSt, bind_tc_ok, ↓reduceIte,
      Extracted.SandboxControllerCore.publication.operation_pending_or_unknown,
      Extracted.SandboxControllerCore.transition.operation_key,
      store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
        opKeyEqb op_key_eq_eqb w.operations _, hM.ops, hLed,
      hLS, hLO, hLR,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.model.Operation.Insts.CoreCmpPartialEqOperation.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      Extracted.SandboxControllerCore.model.OperationStatus.Insts.CoreCmpPartialEqOperationStatus.eq,
      Extracted.SandboxControllerCore.model.OperationStatus.read_discriminant,
      core.option.Option.is_some, Option.isSome,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
      read_discriminant, decide_true, decide_false, not_true_eq_false, bne_self_eq_false,
      Bool.false_eq_true, beq_self_eq_true]
  have hUpW : w.controller_up = true := hM.up.trans hUp
  refine ⟨{ event := .PublishDestroyed sb, next := { w with sandboxes := sSb, operations := sOp } }, ?_,
    ⟨hM.maint, hSbVal.trans (by rw [hM.sbs]), hM.vms, hM.snaps, hM.slots, hM.fpols, hM.fences,
      hOpVal.trans (by rw [hM.ops]), hM.plans, hM.idxs, hM.logs, hM.effKeys, hM.effs,
      hM.inflight, hM.nvm, hM.nsl, hM.nsnap, hM.nman, hM.up, hM.fsEmpty⟩⟩
  unfold Extracted.SandboxControllerCore.publication.handle_publication
    Extracted.SandboxControllerCore.publication.handle_publish_destroyed
  dsimp only
  rw [if_pos hUpW,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec, bind_tc_ok]
  simp only [hPh, hTerm, terminal_closed_false_of_no_rel hM hD hNR sb,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hFence,
    hFenceOk, hGuard, hPub,
    Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.SandboxControllerCore.model.Phase.read_discriminant,
    Extracted.SandboxControllerCore.model.WorkerFence.Insts.CoreCmpPartialEqWorkerFence.eq,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default,
    core.cmp.impls.PartialEqShared.eq,
    read_discriminant, bind_tc_ok, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
    decide_true, decide_false, bne_self_eq_false, beq_self_eq_true]

private theorem eval_cmd_res_present_fence {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep : Std.U64) (term : Bool)
    (f : Extracted.SandboxControllerCore.model.WorkerFence)
    (hF : listLookup u64Eqb v.fences sb = some f)
    (hLe : ep.val ≤ f.epoch.val) (hT : term = false ∨ f.terminal = true) :
    Extracted.SandboxControllerCore.effect.command_result_present w (.InstallFence sb ep term) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.worker_fences sb, hM.fences, hF, bind_tc_ok]
  rcases hT with rfl | hFT
  · simp [show ep ≤ f.epoch from by simpa using hLe]
  · simp [show ep ≤ f.epoch from by simpa using hLe, hFT]

private theorem eval_cmd_res_present_freeze {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId)
    (vm : Extracted.SandboxControllerCore.model.Vm)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hS : vm.sandbox = sb) (hG : vm.generation = gen) (hSt : vm.status = .Frozen) :
    Extracted.SandboxControllerCore.effect.command_result_present w (.FreezeVm sb ep gen vmId) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
    u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
  simp [hS, hG, hSt, Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, bind_tc_ok]

private theorem eval_cmd_res_present_seal {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (ws : CoreFsId)
    (snapId : CoreSnapshotId) (man : CoreManifestRef)
    (snap : Extracted.SandboxControllerCore.model.Snapshot)
    (hSn : listLookup u64Eqb v.snaps snapId = some snap)
    (hS : snap.sandbox = sb) (hG : snap.source_generation = gen)
    (hW : snap.workspace = ws) (hMan : snap.manifest = man) :
    Extracted.SandboxControllerCore.effect.command_result_present w
      (.SealSnapshot sb ep gen vmId ws snapId man) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
    u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
    w.snapshots snapId, hM.snaps, hSn, bind_tc_ok]
  simp [hS, hG, hW, hMan,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq, bind_tc_ok]

private theorem eval_cmd_res_present_commit {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (snapId : CoreSnapshotId) (man : CoreManifestRef)
    (snap : Extracted.SandboxControllerCore.model.Snapshot)
    (hSn : listLookup u64Eqb v.snaps snapId = some snap)
    (hS : snap.sandbox = sb) (hG : snap.source_generation = gen)
    (hMan : snap.manifest = man) (hSt : snap.stage = .Durable) (hImm : snap.immutable = true) :
    Extracted.SandboxControllerCore.effect.command_result_present w
      (.CommitSnapshot sb ep gen snapId man) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId
    u64Eqb (fun a b => by simp [Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq, u64Eqb])
    w.snapshots snapId, hM.snaps, hSn, bind_tc_ok]
  simp [hS, hG, hMan, hSt, hImm,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
    Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.Insts.CoreCmpPartialEqSnapshotStage.eq,
    Extracted.SandboxControllerCore.model.SnapshotStage.read_discriminant, read_discriminant, bind_tc_ok]

private theorem eval_cmd_res_present_stop {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId)
    (vm : Extracted.SandboxControllerCore.model.Vm)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hS : vm.sandbox = sb) (hG : vm.generation = gen) (hSt : vm.status = .Stopped) :
    Extracted.SandboxControllerCore.effect.command_result_present w (.StopVm sb ep gen vmId) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
    u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
  simp [hS, hG, hSt, Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, bind_tc_ok]

private theorem eval_cmd_res_present_prepare {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (slotId : CoreNetSlotId)
    (src : Option CoreRestoreSource)
    (vm : Extracted.SandboxControllerCore.model.Vm)
    (sl : Extracted.SandboxControllerCore.model.NetSlot)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hSl : listLookup u64Eqb v.slots slotId = some sl)
    (hVS : vm.sandbox = sb) (hVG : vm.generation = gen) (hVNR : vm.status ≠ .Reclaimed)
    (hSS : sl.sandbox = sb) (hSG : sl.generation = gen) (hSV : sl.vm = vmId) (hSNR : sl.reclaimed = false) :
    Extracted.SandboxControllerCore.effect.command_result_present w
      (.PrepareVm sb ep gen vmId slotId src) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
    u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
      u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSl, bind_tc_ok]
  cases hSt : vm.status <;>
    simp_all [Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      Extracted.SandboxControllerCore.model.VmStatus.Insts.CoreCmpPartialEqVmStatus.eq,
      Extracted.SandboxControllerCore.model.VmStatus.read_discriminant,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, read_discriminant, bind_tc_ok]

private theorem eval_cmd_res_present_net {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId) (slotId : CoreNetSlotId)
    (sl : Extracted.SandboxControllerCore.model.NetSlot)
    (hSl : listLookup u64Eqb v.slots slotId = some sl)
    (hSS : sl.sandbox = sb) (hSG : sl.generation = gen) (hSV : sl.vm = vmId)
    (hSP : sl.policy = .DenyAll) (hSC : sl.configured = true) :
    Extracted.SandboxControllerCore.effect.command_result_present w
      (.ConfigureNetwork sb ep gen vmId slotId .DenyAll) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
    u64Eqb u64_id_eq_slot w.net_slots slotId, hM.slots, hSl, bind_tc_ok]
  simp [hSS, hSG, hSV, hSP, hSC,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCmpPartialEqNetworkPolicy.eq,
    Extracted.SandboxControllerCore.model.NetworkPolicy.read_discriminant,
    Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone, read_discriminant, bind_tc_ok]

private theorem eval_cmd_res_present_fpol {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (ws : CoreFsId) (pol : CoreFilePolicyRef)
    (fp : Extracted.SandboxControllerCore.model.AppliedFilePolicy)
    (hFp : listLookup u64Eqb v.fpols sb = some fp)
    (hS : fp.sandbox = sb) (hG : gen.val ≤ fp.generation.val)
    (hW : fp.workspace = ws) (hP : fp.policy = pol) :
    Extracted.SandboxControllerCore.effect.command_result_present w
      (.ApplyFilePolicy sb ep gen ws pol) = ok true := by
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.applied_file_policies sb, hM.fpols, hFp, bind_tc_ok]
  simp [hS, show gen ≤ fp.generation from by simpa using hG, hW, hP,
    Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCmpPartialEqFsId.eq,
    Extracted.SandboxControllerCore.model.FilePolicyRef.Insts.CoreCmpPartialEqFilePolicyRef.eq,
    Extracted.SandboxControllerCore.ids.PolicyDigest.Insts.CoreCmpPartialEqPolicyDigest.eq, bind_tc_ok]

private theorem eval_cmd_res_present_activate {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (hD : DenyAllView v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId)
    (vm : Extracted.SandboxControllerCore.model.Vm)
    (lRec : WLogRec) (key : WOpKey) (pl : WPlan)
    (hLog : listLookup logEffEqb v.logs { command := .ActivateVm sb ep gen vmId } = some lRec)
    (hOrig : lRec.origin = .Operation key)
    (hPlan : listLookup opKeyEqb v.plans key = some pl)
    (hCapNone : pl.capture = none)
    (hVm : listLookup u64Eqb v.vms vmId = some vm)
    (hS : vm.sandbox = sb) (hG : vm.generation = gen) (hSt : vm.status = .Executing) :
    Extracted.SandboxControllerCore.effect.command_result_present w
      (.ActivateVm sb ep gen vmId) = ok true := by
  have hCont : Extracted.SandboxControllerCore.effect.continuation_activation w
      (.ActivateVm sb ep gen vmId) = ok false := by
    unfold Extracted.SandboxControllerCore.effect.continuation_activation
    rw [cmd_clone_eq _ (by simp [denyAllCmd]), bind_tc_ok,
      store_get_log_eff_eq w.logical_effects { command := .ActivateVm sb ep gen vmId }
        (hM.logs ▸ hD.1) (by simp [denyAllLogEff, denyAllCmd]), hM.logs, hLog, bind_tc_ok]
    dsimp only
    rw [hOrig]
    dsimp only
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans key, hM.plans, hPlan, bind_tc_ok]
    simp [core.option.Option.is_some_and,
      Extracted.SandboxControllerCore.effect.continuation_activation.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool,
      Extracted.SandboxControllerCore.effect.continuation_activation.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool.call_once,
      Extracted.SandboxControllerCore.capture.continuation.activation_belongs_to_continuation,
      Extracted.SandboxControllerCore.capture.continuation.prepared,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      hCapNone, bind_tc_ok]
  unfold Extracted.SandboxControllerCore.effect.command_result_present
  dsimp only
  rw [hCont, bind_tc_ok,
    store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
      u64Eqb u64_id_eq_vm w.vms vmId, hM.vms, hVm, bind_tc_ok]
  simp [hS, hG, hSt, Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq, bind_tc_ok]

/-! ### Step B2 Batch 4b: Full 30-Milestone Zero-Teleport Witness Trace -/

private theorem eval_startup_revoked_false {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (cmd : WCmd) (hSafe : (∃ s e, cmd = .InstallFence s e true) ∨
      (∀ rec, listLookup u64Eqb v.sbs (wCmdSb cmd) = some rec → rec.terminal = false)) :
    Extracted.SandboxControllerCore.effect.startup_dispatch_revoked w cmd = ok false := by
  unfold Extracted.SandboxControllerCore.effect.startup_dispatch_revoked
    Extracted.SandboxControllerCore.effect.is_startup_command
  cases cmd
  all_goals try simp [bind_tc_ok]
  case InstallFence s e b =>
    cases b
    · rcases hSafe with ⟨_, _, h⟩ | hNT
      · cases h
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, cmd_sandbox_eq, wCmdSb]
      unfold Extracted.SandboxControllerCore.model.World.sandbox_record
      rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
      cases hSb : listLookup u64Eqb v.sbs s with
      | none => rfl
      | some rec => exact congrArg ok (hNT rec hSb)
    · simp [bind_tc_ok]
  case PrepareVm s _ _ _ _ _ | ConfigureNetwork s _ _ _ _ _ | ActivateVm s _ _ _ | ApplyFilePolicy s _ _ _ _ =>
    rcases hSafe with ⟨_, _, h⟩ | hNT
    · cases h
    simp only [↓reduceIte, bind_tc_ok, cmd_sandbox_eq, wCmdSb]
    unfold Extracted.SandboxControllerCore.model.World.sandbox_record
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes s, hM.sbs, bind_tc_ok]
    cases hSb : listLookup u64Eqb v.sbs s with
    | none => rfl
    | some rec => exact congrArg ok (hNT rec hSb)

private theorem eval_capture_allowed_non_cap {w : CoreWorld} (id : CoreEffectId)
    (hNC : (∀ s e g vm, id.logical.command ≠ .FreezeVm s e g vm) ∧
           (∀ s e g vm ws sn m, id.logical.command ≠ .SealSnapshot s e g vm ws sn m) ∧
           (∀ s e g sn m, id.logical.command ≠ .CommitSnapshot s e g sn m)) :
    Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed w id = ok true := by
  unfold Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed
    Extracted.SandboxControllerCore.capture.continuation.capture_command
  rw [eff_cmd_eq, bind_tc_ok]
  cases hc : id.logical.command
  all_goals (try simp [bind_tc_ok])
  case FreezeVm => exact absurd hc (hNC.1 _ _ _ _)
  case SealSnapshot => exact absurd hc (hNC.2.1 _ _ _ _ _ _ _)
  case CommitSnapshot => exact absurd hc (hNC.2.2 _ _ _ _ _)

private theorem eval_capture_allowed_freeze_or_seal {w : CoreWorld} {v : WorldView}
    (hM : Matches w v) (hD : DenyAllView v)
    (id : CoreEffectId) (hId : denyAllEff id)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vmId : CoreVmId)
    (rec : CoreSandboxRecord) (op : CoreOperation) (plan : WPlan) (lRec : WLogRec)
    (hCmd : id.logical.command = .FreezeVm sb ep gen vmId ∨
      ∃ ws sn m, id.logical.command = .SealSnapshot sb ep gen vmId ws sn m)
    (hRec : listLookup u64Eqb v.sbs sb = some rec)
    (hPh : rec.phase = .Pausing) (hNT : rec.terminal = false)
    (hEp : rec.epoch = ep) (hGen : rec.generation = gen) (hCurVm : rec.current_vm = some vmId)
    (hOp : rec.current_operation = some op) (hKind : op.kind = .Pause) (hOpEp : op.epoch = ep)
    (hLog : listLookup logEffEqb v.logs id.logical = some lRec)
    (hOrig : lRec.origin = .Operation { sandbox := sb, operation := op.id })
    (hPlan : listLookup opKeyEqb v.plans { sandbox := sb, operation := op.id } = some plan)
    (hPEp : plan.epoch = ep) (hPGen : plan.generation = gen)
    (hPCap : plan.capture = some wHandoffAcc) :
    Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed w id = ok true := by
  unfold Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed
    Extracted.SandboxControllerCore.capture.continuation.capture_command
    Extracted.SandboxControllerCore.model.World.sandbox_record
    Extracted.SandboxControllerCore.model.World.logical_effect
    Extracted.SandboxControllerCore.model.World.operation_plan
  have hLogGet : Extracted.SandboxControllerCore.store.Store.get_copy
      Extracted.SandboxControllerCore.model.LogicalEffectId.Insts.CoreCmpPartialEqLogicalEffectId
      Extracted.SandboxControllerCore.model.LogicalEffectRecord.Insts.CoreMarkerCopy
      w.logical_effects id.logical = ok (some lRec) := by
    rw [store_get_copy_log_eff_eq _ w.logical_effects id.logical (hM.logs ▸ hD.1) hId, hM.logs, hLog]
  have hSbGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      w.sandboxes sb = ok (some rec) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, hRec]
  have hPlGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      w.operation_plans { sandbox := sb, operation := op.id } = ok (some plan) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey
      opKeyEqb op_key_eq_eqb w.operation_plans _, hM.plans, hPlan]
  have hCl1 : Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure.Insts.CoreOpsFunctionFnOnceTupleLogicalEffectRecordBool.call_once
      { sandbox := sb, operation := op.id } lRec = ok true := by
    simp [Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure.Insts.CoreOpsFunctionFnOnceTupleLogicalEffectRecordBool.call_once,
      hOrig, Extracted.SandboxControllerCore.model.EffectOrigin.Insts.CoreCmpPartialEqEffectOrigin.eq,
      Extracted.SandboxControllerCore.model.OperationKey.Insts.CoreCmpPartialEqOperationKey.eq,
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq, bind_tc_ok]
  have hCl2 : Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool.call_once
      rec plan = ok true := by
    simp [Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool.call_once,
      hPEp, hPGen, hEp, hGen, hPCap, wHandoffAcc,
      Extracted.SandboxControllerCore.capture.CaptureHandoff.accepts_registration,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.Insts.CoreCmpPartialEqRestoreEligibility.eq,
      Extracted.SandboxControllerCore.capture.RestoreEligibility.read_discriminant,
      Extracted.SandboxControllerCore.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      Extracted.SandboxControllerCore.capture.CaptureCommit.read_discriminant,
      core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, read_discriminant, bind_tc_ok]
  rcases hCmd with hc | ⟨ws, sn, m, hc⟩ <;>
    simp [eff_cmd_eq, hc, cmd_sandbox_eq, cmd_epoch_eq, wCmdSb, wCmdEp,
      hSbGet, hLogGet, hPlGet, hPh, hNT, hEp, hGen, hCurVm, hOp, hKind, hOpEp,
      core.option.Option.is_some_and,
      Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure.Insts.CoreOpsFunctionFnOnceTupleLogicalEffectRecordBool,
      Extracted.SandboxControllerCore.capture.continuation.capture_dispatch_allowed.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOperationPlanBool,
      hCl1, hCl2,
      Extracted.SandboxControllerCore.model.OperationKind.Insts.CoreCmpPartialEqOperationKind.eq,
      Extracted.SandboxControllerCore.model.OperationKind.read_discriminant,
      Extracted.SandboxControllerCore.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      Extracted.SandboxControllerCore.model.Phase.read_discriminant,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant,
      decide_true, beq_self_eq_true, bind_tc_ok]

private theorem w_step_trans {tw1 tw2 : ConcreteTcbWorld Nat} (h : WStep tw1 tw2) : WStar tw1 tw2 :=
  ConcreteTcbStar.step h (ConcreteTcbStar.refl tw2)

private theorem w_star_trans {tw1 tw2 tw3 : ConcreteTcbWorld Nat}
    (h1 : WStar tw1 tw2) (h2 : WStar tw2 tw3) : WStar tw1 tw3 :=
  concreteTcbStar_trans h1 h2

private theorem wInit_matches :
    Matches wWorld0
      { sbs := [(1#u64, wRec0)]
        vms := [(1#u64, wVm1Exec)]
        snaps := []
        slots := [(1#u64, wSlot1Active)]
        fpols := [(1#u64, { sandbox := 1#u64, generation := 1#u64, workspace := 1#u64, policy := { digest := 1#u64 } })]
        fences := [(1#u64, { epoch := 1#u64, terminal := false })]
        ops := []
        plans := []
        idxs := [(1#u64, { vms := singleVec 1#u64, slots := singleVec 1#u64, snapshots := emptyVec })]
        logs := []
        effKeys := []
        effs := []
        inflight := []
        nvm := 2#u64
        nsl := 2#u64
        nsnap := 101#u64
        nman := 101#u64
        up := true } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sb_get_of_matches {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (rec : CoreSandboxRecord) (h : listLookup u64Eqb v.sbs sb = some rec) :
    Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      w.sandboxes sb = ok (some rec) := by
  rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    u64Eqb u64_id_eq_sb w.sandboxes sb, hM.sbs, h]

private theorem w_exec_vms_of_view {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) :
    executingVmsFor w sb = (v.vms.filter (isExecutingVmFor sb)).map (fun entry => entry.1.val) := by
  simp [executingVmsFor, hM.vms]

private theorem wInit_inv : WInv wInit := by
  have hSbGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      wWorld0.sandboxes 1#u64 = ok (some wRec0) :=
    sb_get_of_matches wInit_matches 1#u64 wRec0 rfl
  have hIdxGet : Extracted.SandboxControllerCore.store.Store.get
      Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      wWorld0.resource_indexes 1#u64 =
      ok (some { vms := singleVec 1#u64, slots := singleVec 1#u64, snapshots := emptyVec }) := by
    rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
      u64Eqb u64_id_eq_sb wWorld0.resource_indexes 1#u64, wInit_matches.idxs]; rfl
  have hExec : executingVmsFor wWorld0 1#u64 = [1] := by
    rw [w_exec_vms_of_view wInit_matches]; rfl
  refine ⟨?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
  · refine ⟨hSbGet, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ([1#u64] : List CoreSandboxId).Nodup; decide
    · change ([1#u64] : List CoreVmId).Nodup; decide
    · intro vi vm hMem _
      change (vi, vm) ∈ [(1#u64, wVm1Exec)] at hMem
      simp only [List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      exact ⟨{ vms := singleVec 1#u64, slots := singleVec 1#u64, snapshots := emptyVec },
        hIdxGet, by change 1#u64 ∈ [1#u64]; simp⟩
    · intro vmId vm hCur hVm
      simp [wInit, wRec0] at hCur; subst hCur
      change Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
        wWorld0.vms 1#u64 = ok (some vm) at hVm
      rw [store_get_eq_lookup Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
        u64Eqb u64_id_eq_vm wWorld0.vms 1#u64, wInit_matches.vms] at hVm
      have hEq := Result.ok_injective hVm
      change some wVm1Exec = some vm at hEq
      exact (Option.some.inj hEq).symm ▸ rfl
    · exact eval_current_capture_none_of_not_pause wInit_matches 1#u64 wRec0 (fun op h => by cases h)
    · intro h hSome; cases hSome
    · intro _; exact ⟨⟨1#u64, rfl, hExec⟩, rfl, rfl⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro act hAct; cases hAct
    · intro h; cases h
    · intro _; exact ⟨rfl, rfl⟩
    · rfl
    · intro h; rcases h with h | h <;> cases h
  · intro rs h; cases h
  · intro rs _ h; cases h
  · intro _; exact Nat.zero_lt_one
  · exact Nat.zero_lt_one

-- Canonical effect commands and IDs for the 14-effect full-lifecycle witness trace
private abbrev wcF1 : WCmd := .InstallFence 1#u64 2#u64 false
private abbrev wcFr1 : WCmd := .FreezeVm 1#u64 2#u64 1#u64 1#u64
private abbrev wcSeal1 : WCmd := .SealSnapshot 1#u64 2#u64 1#u64 1#u64 1#u64 101#u64 { digest := 101#u64 }
private abbrev wcCom1 : WCmd := .CommitSnapshot 1#u64 2#u64 1#u64 101#u64 { digest := 101#u64 }
private abbrev wcSt1 : WCmd := .StopVm 1#u64 2#u64 1#u64 1#u64
private abbrev wcF2 : WCmd := .InstallFence 1#u64 3#u64 false
private abbrev wcPr1 : WCmd := .PrepareVm 1#u64 3#u64 2#u64 2#u64 2#u64 (some wCapSrc)
private abbrev wcNet1 : WCmd := .ConfigureNetwork 1#u64 3#u64 2#u64 2#u64 2#u64 .DenyAll
private abbrev wcAct1 : WCmd := .ActivateVm 1#u64 3#u64 2#u64 2#u64
private abbrev wcFp1 : WCmd := .ApplyFilePolicy 1#u64 3#u64 2#u64 1#u64 { digest := 1#u64 }
private abbrev wcF3 : WCmd := .InstallFence 1#u64 4#u64 false
private abbrev wcFr2 : WCmd := .FreezeVm 1#u64 4#u64 2#u64 2#u64
private abbrev wcF4 : WCmd := .InstallFence 1#u64 5#u64 true
private abbrev wcSt2 : WCmd := .StopVm 1#u64 5#u64 2#u64 2#u64

private abbrev we (c : WCmd) : CoreEffectId := { logical := { command := c }, attempt := 0#u64 }
private abbrev wl (op : Std.U64) : WLogRec :=
  { origin := .Operation { sandbox := 1#u64, operation := op },
    current_attempt := 0#u64, remaining_retries := 3#u64, result := none }
private abbrev wlOk (op : Std.U64) (d : Std.U64) : WLogRec :=
  { origin := .Operation { sandbox := 1#u64, operation := op },
    current_attempt := 0#u64, remaining_retries := 3#u64, result := some (.Succeeded 0#u64 d) }

-- Canonical records, VMs, slots, snapshots, policies, indexes, plans, and ledgers
private abbrev wFp1 : Extracted.SandboxControllerCore.model.AppliedFilePolicy :=
  { sandbox := 1#u64, generation := 1#u64, workspace := 1#u64, policy := { digest := 1#u64 } }
private abbrev wFp2 : Extracted.SandboxControllerCore.model.AppliedFilePolicy :=
  { sandbox := 1#u64, generation := 2#u64, workspace := 1#u64, policy := { digest := 1#u64 } }
private abbrev wIdx0 : WResIdx :=
  { vms := singleVec 1#u64, slots := singleVec 1#u64, snapshots := emptyVec }
private abbrev wIdx1 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WResIdx :=
  { vms := singleVec 1#u64, slots := singleVec 1#u64, snapshots := vSn1 }
private abbrev wIdx2 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId)
    (vSl2 : alloc.vec.Vec CoreNetSlotId) : WResIdx :=
  { vms := vVm2, slots := vSl2, snapshots := vSn1 }

private abbrev wRecP1 : CoreSandboxRecord :=
  { wRec0 with phase := .Pausing, epoch := 2#u64, desired := .Closed, current_operation := some wOpPause1 }
private abbrev wRecF1 : CoreSandboxRecord :=
  { wRecP1 with effective := .Closed }
private abbrev wRecPd : CoreSandboxRecord :=
  { wRecF1 with phase := .Paused, current_vm := none, durable_snapshot := some wCapSrc,
                restore_from := none, net_slot := none, desired := .Paused 1#u64 wCapSrc,
                effective := .Paused 1#u64 wCapSrc, current_operation := some { wOpPause1 with status := .Succeeded } }
private abbrev wRecSt : CoreSandboxRecord :=
  { wRecPd with phase := .Starting, epoch := 3#u64, generation := 2#u64, current_vm := none,
                restore_from := some wCapSrc, net_slot := none, desired := .Closed, effective := .Closed,
                current_operation := some wOpResume }
private abbrev wRecPr : CoreSandboxRecord :=
  { wRecSt with current_vm := some 2#u64, net_slot := some 2#u64 }
private abbrev wAuthRun2 : Extracted.SandboxControllerCore.model.Authority :=
  .Running 1#u64 2#u64 2#u64 1#u64 .ManagedReadWrite 2#u64 .DenyAll
private abbrev wRecRun2 : CoreSandboxRecord :=
  { wRecPr with phase := .Running, terminal := false, restore_from := none,
                desired := wAuthRun2, effective := wAuthRun2,
                current_operation := some { wOpResume with status := .Succeeded } }
private abbrev wRecP2 : CoreSandboxRecord :=
  { wRecRun2 with phase := .Pausing, epoch := 4#u64, desired := .Closed, current_operation := some wOpPause2 }
private abbrev wRecKill : CoreSandboxRecord :=
  { wRecP2 with phase := .Revoking, terminal := true, epoch := 5#u64, desired := .Closed,
                effective := wAuthRun2, current_operation := some wOpKill }
private abbrev wRecKillCl : CoreSandboxRecord :=
  { wRecKill with effective := .Closed }
private abbrev wRecDest : CoreSandboxRecord :=
  { wRecKill with phase := .Destroyed, terminal := true, current_vm := none, net_slot := none,
                  desired := .Closed, effective := .Closed,
                  current_operation := some { wOpKill with status := .Succeeded } }

private abbrev wVm1Fr : Extracted.SandboxControllerCore.model.Vm := { wVm1Exec with status := .Frozen }
private abbrev wVm1St : Extracted.SandboxControllerCore.model.Vm := { wVm1Exec with status := .Stopped }
private abbrev wVm2Prep : Extracted.SandboxControllerCore.model.Vm :=
  { owner := 1#u64, sandbox := 1#u64, generation := 2#u64, status := .Prepared }
private abbrev wVm2Exec : Extracted.SandboxControllerCore.model.Vm := { wVm2Prep with status := .Executing }
private abbrev wVm2St : Extracted.SandboxControllerCore.model.Vm := { wVm2Prep with status := .Stopped }

private abbrev wSl1Off : Extracted.SandboxControllerCore.model.NetSlot := { wSlot1Active with active := false }
private abbrev wSl2Raw : Extracted.SandboxControllerCore.model.NetSlot :=
  { owner := 1#u64, sandbox := 1#u64, generation := 2#u64, vm := 2#u64, policy := .DenyAll,
    configured := false, active := false, reclaimed := false }
private abbrev wSl2Cfg : Extracted.SandboxControllerCore.model.NetSlot := { wSl2Raw with configured := true }
private abbrev wSl2Act : Extracted.SandboxControllerCore.model.NetSlot := { wSl2Cfg with active := true }

private abbrev wSnap1Loc : Extracted.SandboxControllerCore.model.Snapshot :=
  { owner := 1#u64, sandbox := 1#u64, source_generation := 1#u64, workspace := 1#u64,
    manifest := { digest := 101#u64 }, stage := .LocalSealed, immutable := false }
private abbrev wSnap1Dur : Extracted.SandboxControllerCore.model.Snapshot :=
  { wSnap1Loc with stage := .Durable, immutable := true }

private abbrev wPlP1 : WPlan :=
  { key := { sandbox := 1#u64, operation := 10#u64 }, epoch := 2#u64, generation := 1#u64,
    vm := none, slot := none, restore_from := none, target_snapshot := none,
    capture := some wHandoffAcc, stop_vms := singleVec 1#u64, close_slots := singleVec 1#u64,
    retry_limit := 3#u64, sealed := false }
private abbrev wPlP1S : WPlan := { wPlP1 with vm := some 1#u64, target_snapshot := some wCapSrc, sealed := true }
private abbrev wPlP1Unk : WPlan := { wPlP1S with capture := some { wHandoffAcc with commit := .Unknown } }
private abbrev wPlP1Reg : WPlan := { wPlP1S with capture := some wHandoffReg }
private abbrev wPlP1Rev : WPlan := { wPlP1S with capture := some { wHandoffReg with eligibility := .Revoked } }

private abbrev wPlRes : WPlan :=
  { key := { sandbox := 1#u64, operation := 20#u64 }, epoch := 3#u64, generation := 2#u64,
    vm := none, slot := none, restore_from := some wCapSrc, target_snapshot := none,
    capture := none, stop_vms := singleVec 1#u64, close_slots := singleVec 1#u64,
    retry_limit := 3#u64, sealed := false }
private abbrev wPlResS (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WPlan :=
  { wPlRes with vm := some 2#u64, slot := some 2#u64, stop_vms := vStop2, close_slots := vClose2, sealed := true }
private abbrev wPlP2 (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) : WPlan :=
  { key := { sandbox := 1#u64, operation := 30#u64 }, epoch := 4#u64, generation := 2#u64,
    vm := none, slot := none, restore_from := none, target_snapshot := none,
    capture := some wHandoffAcc, stop_vms := vVm2, close_slots := vSl2,
    retry_limit := 3#u64, sealed := false }
private abbrev wPlP2Rev (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) : WPlan :=
  { wPlP2 vVm2 vSl2 with capture := some { wHandoffAcc with eligibility := .Revoked } }
private abbrev wPlKill (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) : WPlan :=
  { key := { sandbox := 1#u64, operation := 40#u64 }, epoch := 5#u64, generation := 2#u64,
    vm := none, slot := none, restore_from := none, target_snapshot := none,
    capture := none, stop_vms := vVm2, close_slots := vSl2,
    retry_limit := 3#u64, sealed := true }

private abbrev wOpLedP1 : WOpRec :=
  { sandbox := 1#u64, operation := wOpPause1, input := .Pause 1#u64, result := none }
private abbrev wOpLedP1Ok : WOpRec :=
  { wOpLedP1 with operation := { wOpPause1 with status := .Succeeded }, result := some (.Paused wCapSrc) }
private abbrev wOpLedRes : WOpRec :=
  { sandbox := 1#u64, operation := wOpResume, input := .Resume wCapSrc, result := none }
private abbrev wOpLedResOk : WOpRec :=
  { wOpLedRes with operation := { wOpResume with status := .Succeeded }, result := some (.Running 2#u64) }
private abbrev wOpLedP2 : WOpRec :=
  { sandbox := 1#u64, operation := wOpPause2, input := .Pause 2#u64, result := none }
private abbrev wOpLedP2Can : WOpRec :=
  { wOpLedP2 with operation := { wOpPause2 with status := .Failed .Cancelled }, result := some (.Failed .Cancelled) }
private abbrev wOpLedKill : WOpRec :=
  { sandbox := 1#u64, operation := wOpKill, input := .Kill 2#u64, result := none }
private abbrev wOpLedKillOk : WOpRec :=
  { wOpLedKill with operation := { wOpKill with status := .Succeeded }, result := some .Destroyed }

private theorem w_stop_cand_false {w : CoreWorld} {v : WorldView} (hM : Matches w v)
    (sb : CoreSandboxId) (gen : Std.U64) (vm : CoreVmId) (id : CoreEffectId)
    (hF : match id.logical.command with
      | .StopVm s _ g v0 => ¬ (s = sb ∧ g = gen ∧ v0 = vm)
      | .AbortPrepare s _ g v0 _ => ¬ (s = sb ∧ g = gen ∧ v0 = vm)
      | _ => True) :
    Extracted.SandboxControllerCore.publication.stop_receipt_candidate w sb gen vm id = ok false := by
  unfold Extracted.SandboxControllerCore.publication.stop_receipt_candidate
  rw [eff_cmd_eq, bind_tc_ok]
  cases hc : id.logical.command
  all_goals try rfl
  case StopVm s e g v0 =>
    simp only [hc] at hF
    simp [Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok]
    intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hF
  case AbortPrepare s e g v0 sl =>
    simp only [hc] at hF
    simp [Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok]
    intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hF

private theorem w_stop_cand_true {w : CoreWorld} {v : WorldView} (hM : Matches w v) (hD : DenyAllView v)
    (sb : CoreSandboxId) (ep gen : Std.U64) (vm : CoreVmId)
    (lRec : WLogRec) (dig : Extracted.SandboxControllerCore.ids.ResultDigest)
    (hLog : listLookup logEffEqb v.logs { command := .StopVm sb ep gen vm } = some lRec)
    (hAtt : lRec.current_attempt = 0#u64)
    (hEff : listLookup effEqb v.effs (we (.StopVm sb ep gen vm)) = some (.Acknowledged (.Succeeded dig))) :
    Extracted.SandboxControllerCore.publication.stop_receipt_candidate
      w sb gen vm (we (.StopVm sb ep gen vm)) = ok true := by
  unfold Extracted.SandboxControllerCore.publication.stop_receipt_candidate
  rw [eff_cmd_eq, bind_tc_ok]
  simp only [Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
    Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
    decide_true, ↓reduceIte, bind_tc_ok]
  exact effect_succeeded_eval hM hD (.StopVm sb ep gen vm) (by simp [denyAllCmd]) lRec hLog dig
    (by simpa [hAtt] using hEff)

-- Field-wise cast normalizing nested `listPut` / `listInsertUnique` terms to flat `WorldView` literals.
private theorem w_mcast {w : CoreWorld} {v1 v2 : WorldView} (h : Matches w v1)
    (hsbs : v1.sbs = v2.sbs := by rfl)
    (hvms : v1.vms = v2.vms := by rfl)
    (hsnaps : v1.snaps = v2.snaps := by rfl)
    (hslots : v1.slots = v2.slots := by rfl)
    (hfpols : v1.fpols = v2.fpols := by rfl)
    (hfences : v1.fences = v2.fences := by rfl)
    (hops : v1.ops = v2.ops := by rfl)
    (hplans : v1.plans = v2.plans := by rfl)
    (hidxs : v1.idxs = v2.idxs := by rfl)
    (hlogs : v1.logs = v2.logs := by rfl)
    (heffKeys : v1.effKeys = v2.effKeys := by rfl)
    (heffs : v1.effs = v2.effs := by rfl)
    (hinflight : v1.inflight = v2.inflight := by rfl)
    (hnvm : v1.nvm = v2.nvm := by rfl)
    (hnsl : v1.nsl = v2.nsl := by rfl)
    (hnsnap : v1.nsnap = v2.nsnap := by rfl)
    (hnman : v1.nman = v2.nman := by rfl)
    (hup : v1.up = v2.up := by rfl) :
    Matches w v2 :=
  ⟨h.maint, h.sbs.trans hsbs, h.vms.trans hvms, h.snaps.trans hsnaps,
   h.slots.trans hslots, h.fpols.trans hfpols, h.fences.trans hfences,
   h.ops.trans hops, h.plans.trans hplans, h.idxs.trans hidxs,
   h.logs.trans hlogs, h.effKeys.trans heffKeys, h.effs.trans heffs,
   h.inflight.trans hinflight, h.nvm.trans hnvm, h.nsl.trans hnsl,
   h.nsnap.trans hnsnap, h.nman.trans hnman, h.up.trans hup, h.fsEmpty⟩

private theorem w_nre_of_check {v : WorldView}
    (h : v.logs.all (fun p => match p.2.result with
      | some (.ReleasedExecution _) => false | _ => true) = true) : NoReleasedExec v := by
  intro p hp
  have hElem := List.all_eq_true.mp h p hp
  cases hr : p.2.result with
  | none => trivial
  | some r => cases r <;> simp [hr] at hElem ⊢

private theorem w_deny_of_all {v : WorldView}
    (h1 : v.logs.all (fun p => match p.1.command with | .ConfigureNetwork _ _ _ _ _ .DenyAll => true | .ConfigureNetwork _ _ _ _ _ _ => false | _ => true) = true)
    (h2 : v.effKeys.all (fun e => match e.logical.command with | .ConfigureNetwork _ _ _ _ _ .DenyAll => true | .ConfigureNetwork _ _ _ _ _ _ => false | _ => true) = true)
    (h3 : v.effs.all (fun p => match p.1.logical.command with | .ConfigureNetwork _ _ _ _ _ .DenyAll => true | .ConfigureNetwork _ _ _ _ _ _ => false | _ => true) = true)
    (h4 : v.inflight.all (fun e => match e.logical.command with | .ConfigureNetwork _ _ _ _ _ .DenyAll => true | .ConfigureNetwork _ _ _ _ _ _ => false | _ => true) = true) :
    DenyAllView v := by
  have hc : ∀ (c : WCmd), (match c with | .ConfigureNetwork _ _ _ _ _ .DenyAll => true | .ConfigureNetwork _ _ _ _ _ _ => false | _ => true) = true → denyAllCmd c := by
    intro c h
    cases c <;> try exact trivial
    case ConfigureNetwork _ _ _ _ _ pol => cases pol <;> simp_all [denyAllCmd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp; exact hc _ (List.all_eq_true.mp h1 p hp)
  · intro e he; exact hc _ (List.all_eq_true.mp h2 e he)
  · intro p hp; exact hc _ (List.all_eq_true.mp h3 p hp)
  · intro e he; exact hc _ (List.all_eq_true.mp h4 e he)

private def wv0 : WorldView :=
  { sbs := [(1#u64, wRec0)]
    vms := [(1#u64, wVm1Exec)]
    snaps := []
    slots := [(1#u64, wSlot1Active)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 1#u64, terminal := false })]
    ops := []
    plans := []
    idxs := [(1#u64, wIdx0)]
    logs := []
    effKeys := []
    effs := []
    inflight := []
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv2 : WorldView :=
  { sbs := [(1#u64, wRecP1)]
    vms := [(1#u64, wVm1Exec)]
    snaps := []
    slots := [(1#u64, wSlot1Active)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 1#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wl 10#u64), ({ command := wcFr1 }, wl 10#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Committed), (we wcFr1, .Committed)]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv3a : WorldView :=
  { sbs := [(1#u64, wRecP1)]
    vms := [(1#u64, wVm1Exec)]
    snaps := []
    slots := [(1#u64, wSlot1Active)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 1#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wl 10#u64), ({ command := wcFr1 }, wl 10#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Dispatched), (we wcFr1, .Committed)]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv3b : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Exec)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wl 10#u64), ({ command := wcFr1 }, wl 10#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Dispatched), (we wcFr1, .Committed)]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv3 : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Exec)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wl 10#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Committed)]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv4a : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Exec)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wl 10#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Dispatched)]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv4b : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wl 10#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Dispatched)]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv4 : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64))]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 101#u64, nman := 101#u64, up := true }

private def wv5 : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1S)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64)]
    effKeys := [we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64))]
    inflight := [we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv6 : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1S)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wl 10#u64)]
    effKeys := [we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Committed)]
    inflight := [we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv7a : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := []
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1S)]
    idxs := [(1#u64, wIdx0)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wl 10#u64)]
    effKeys := [we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Dispatched)]
    inflight := [we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv7b (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Loc)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1S)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wl 10#u64)]
    effKeys := [we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Dispatched)]
    inflight := [we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv7 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Loc)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1S)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64)]
    effKeys := [we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64))]
    inflight := [we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv8 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Loc)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1S)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wl 10#u64)]
    effKeys := [we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Committed)]
    inflight := [we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv9a (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Loc)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Unk)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wl 10#u64)]
    effKeys := [we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Dispatched)]
    inflight := [we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv9b (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wl 10#u64), ({ command := wcSt1 }, wl 10#u64)]
    effKeys := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Dispatched), (we wcSt1, .Committed)]
    inflight := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv9 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wl 10#u64)]
    effKeys := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Committed)]
    inflight := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv10a (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1Fr)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wl 10#u64)]
    effKeys := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Dispatched)]
    inflight := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv10b (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wl 10#u64)]
    effKeys := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Dispatched)]
    inflight := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv10 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecF1)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64)]
    effKeys := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64))]
    inflight := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv11 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecPd)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64)]
    effKeys := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64))]
    inflight := [we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv12 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlRes)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wl 20#u64)]
    effKeys := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Committed)]
    inflight := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv13a (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 2#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlRes)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wl 20#u64)]
    effKeys := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Dispatched)]
    inflight := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv13b (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlRes)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wl 20#u64)]
    effKeys := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Dispatched)]
    inflight := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv13 (vSn1 : alloc.vec.Vec CoreSnapshotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlRes)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64)]
    effKeys := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64))]
    inflight := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 2#u64, nsl := 2#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv14 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64)]
    effKeys := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64))]
    inflight := [we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv15 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wl 20#u64)]
    effKeys := [we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Committed)]
    inflight := [we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv16a (vSn1 : alloc.vec.Vec CoreSnapshotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecSt)]
    vms := [(1#u64, wVm1St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx1 vSn1)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wl 20#u64)]
    effKeys := [we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Dispatched)]
    inflight := [we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv16b (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Raw)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wl 20#u64), ({ command := wcNet1 }, wl 20#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Dispatched), (we wcNet1, .Committed), (we wcAct1, .Committed), (we wcFp1, .Committed)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv16 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Raw)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wl 20#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Committed), (we wcAct1, .Committed), (we wcFp1, .Committed)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv17a (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Raw)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wl 20#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Dispatched), (we wcAct1, .Committed), (we wcFp1, .Committed)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv17b (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wl 20#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Dispatched), (we wcAct1, .Committed), (we wcFp1, .Committed)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv17 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Committed), (we wcFp1, .Committed)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv18a (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp1)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Committed), (we wcFp1, .Dispatched)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv18b (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wl 20#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Committed), (we wcFp1, .Dispatched)]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv18 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Committed), (we wcFp1, .Acknowledged (.Succeeded 9#u64))]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv19a (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Prep)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Dispatched), (we wcFp1, .Acknowledged (.Succeeded 9#u64))]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv19b (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wl 20#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Dispatched), (we wcFp1, .Acknowledged (.Succeeded 9#u64))]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv19 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecPr)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedRes)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64))]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv20 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecRun2)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Act)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64)]
    effKeys := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64))]
    inflight := [we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv21 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecP2)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Act)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Reg), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2 vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64)]
    effKeys := [we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed)]
    inflight := [we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv25 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKill)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Act)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wl 40#u64)]
    effKeys := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Committed)]
    inflight := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv26a (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKill)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Act)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 3#u64, terminal := false })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wl 40#u64)]
    effKeys := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Dispatched)]
    inflight := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv26b (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKillCl)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wl 40#u64)]
    effKeys := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Dispatched)]
    inflight := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv26 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKillCl)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wlOk 40#u64 11#u64)]
    effKeys := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Acknowledged (.Succeeded 11#u64))]
    inflight := [we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv27 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKillCl)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wlOk 40#u64 11#u64), ({ command := wcSt2 }, wl 40#u64)]
    effKeys := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Acknowledged (.Succeeded 11#u64)), (we wcSt2, .Committed)]
    inflight := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv28a (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKillCl)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2Exec)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wlOk 40#u64 11#u64), ({ command := wcSt2 }, wl 40#u64)]
    effKeys := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Acknowledged (.Succeeded 11#u64)), (we wcSt2, .Dispatched)]
    inflight := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv28b (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKillCl)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wlOk 40#u64 11#u64), ({ command := wcSt2 }, wl 40#u64)]
    effKeys := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Acknowledged (.Succeeded 11#u64)), (we wcSt2, .Dispatched)]
    inflight := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv28 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecKillCl)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKill)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wlOk 40#u64 11#u64), ({ command := wcSt2 }, wlOk 40#u64 12#u64)]
    effKeys := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Acknowledged (.Succeeded 11#u64)), (we wcSt2, .Acknowledged (.Succeeded 12#u64))]
    inflight := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private def wv29 (vSn1 : alloc.vec.Vec CoreSnapshotId) (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId) (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId) : WorldView :=
  { sbs := [(1#u64, wRecDest)]
    vms := [(1#u64, wVm1St), (2#u64, wVm2St)]
    snaps := [(101#u64, wSnap1Dur)]
    slots := [(1#u64, wSl1Off), (2#u64, wSl2Cfg)]
    fpols := [(1#u64, wFp2)]
    fences := [(1#u64, { epoch := 5#u64, terminal := true })]
    ops := [({ sandbox := 1#u64, operation := 10#u64 }, wOpLedP1Ok), ({ sandbox := 1#u64, operation := 20#u64 }, wOpLedResOk), ({ sandbox := 1#u64, operation := 30#u64 }, wOpLedP2Can), ({ sandbox := 1#u64, operation := 40#u64 }, wOpLedKillOk)]
    plans := [({ sandbox := 1#u64, operation := 10#u64 }, wPlP1Rev), ({ sandbox := 1#u64, operation := 20#u64 }, wPlResS vStop2 vClose2), ({ sandbox := 1#u64, operation := 30#u64 }, wPlP2Rev vVm2 vSl2), ({ sandbox := 1#u64, operation := 40#u64 }, wPlKill vVm2 vSl2)]
    idxs := [(1#u64, wIdx2 vSn1 vVm2 vSl2)]
    logs := [({ command := wcF1 }, wlOk 10#u64 1#u64), ({ command := wcFr1 }, wlOk 10#u64 2#u64), ({ command := wcSeal1 }, wlOk 10#u64 3#u64), ({ command := wcCom1 }, wlOk 10#u64 4#u64), ({ command := wcSt1 }, wlOk 10#u64 5#u64), ({ command := wcF2 }, wlOk 20#u64 6#u64), ({ command := wcPr1 }, wlOk 20#u64 7#u64), ({ command := wcNet1 }, wlOk 20#u64 8#u64), ({ command := wcAct1 }, wlOk 20#u64 10#u64), ({ command := wcFp1 }, wlOk 20#u64 9#u64), ({ command := wcF3 }, wl 30#u64), ({ command := wcFr2 }, wl 30#u64), ({ command := wcF4 }, wlOk 40#u64 11#u64), ({ command := wcSt2 }, wlOk 40#u64 12#u64)]
    effKeys := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    effs := [(we wcF1, .Acknowledged (.Succeeded 1#u64)), (we wcFr1, .Acknowledged (.Succeeded 2#u64)), (we wcSeal1, .Acknowledged (.Succeeded 3#u64)), (we wcCom1, .Acknowledged (.Succeeded 4#u64)), (we wcSt1, .Acknowledged (.Succeeded 5#u64)), (we wcF2, .Acknowledged (.Succeeded 6#u64)), (we wcPr1, .Acknowledged (.Succeeded 7#u64)), (we wcNet1, .Acknowledged (.Succeeded 8#u64)), (we wcAct1, .Acknowledged (.Succeeded 10#u64)), (we wcFp1, .Acknowledged (.Succeeded 9#u64)), (we wcF3, .Committed), (we wcFr2, .Committed), (we wcF4, .Acknowledged (.Succeeded 11#u64)), (we wcSt2, .Acknowledged (.Succeeded 12#u64))]
    inflight := [we wcSt2, we wcF4, we wcFr2, we wcF3, we wcFp1, we wcAct1, we wcNet1, we wcPr1, we wcF2, we wcSt1, we wcCom1, we wcSeal1, we wcFr1, we wcF1]
    nvm := 3#u64, nsl := 3#u64, nsnap := 102#u64, nman := 102#u64, up := true }

private theorem w_trace_part1 :
    ∃ (vSn1 : alloc.vec.Vec CoreSnapshotId) (tw11 : ConcreteTcbWorld Nat),
      vSn1.val = [101#u64] ∧
      Matches tw11.core.coreWorld (wv11 vSn1) ∧
      WStar wInit tw11 ∧
      tw11.core.sandboxId = 1#u64 ∧
      tw11.core.record = wRecPd ∧
      tw11.core.handoff = some wHandoffReg ∧
      tw11.core.promote = wPromoteIdle ∧
      tw11.core.claim = { wClaim0 with activation := none, material_use := true } ∧
      tw11.core.drainPending = false ∧
      tw11.core.routesDropped = true ∧
      tw11.core.loadPaused = true ∧
      tw11.core.openPins = 1 ∧
      tw11.core.materialPhase = .Held ∧
      tw11.core.successorAdopted = false ∧
      tw11.core.sessionPhase = .Unloaded ∧
      tw11.core.centerVersion = 2 ∧
      tw11.core.centerFenced = false ∧
      tw11.core.durableVersion = 2 ∧
      tw11.core.crashed = false ∧
      tw11.core.expectedEndAtMs = 1000#u64 ∧
      tw11.core.unloadedEndAtMs = 1000#u64 ∧
      tw11.core.dataDigest = 42 ∧
      tw11.core.sealedDigest = some 42 ∧
      tw11.unreapedPhysicalVms = [] ∧
      tw11.durableSqlWorld = 2 ∧
      tw11.authorizedWriter = 7 := by
  have hM0 : Matches wWorld0 wv0 := w_mcast wInit_matches
  -- M1: writeData 10 → 42
  have hExec0 : executingVmsFor wInit.core.coreWorld wInit.core.sandboxId = [1] := by
    change executingVmsFor wWorld0 1#u64 = [1]
    rw [w_exec_vms_of_view hM0]; rfl
  let tw1 : ConcreteTcbWorld Nat := { wInit with core := { wInit.core with dataDigest := 42 } }
  have hs1 : WStep wInit tw1 := ConcreteTcbStep.writeData wInit 1#u64 42 rfl rfl hExec0
  -- M2: requestPause (op 10, ep 2)
  rcases eval_req_pause_ok hM0 (by simp [wv0, DenyAllView]) (by simp [wv0, SmallView, singleVec, alloc.vec.Vec.from])
      1#u64 10#u64 1#u64 wRec0 1#u64 wIdx0 2#u64
      rfl rfl rfl rfl rfl rfl rfl (by simp [denyAllAuth, wRec0]) (by simp [denyAllAuth, wRec0])
      rfl rfl rfl (by decide) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨dP1, hP1, hMP1'⟩
  have hM2 : Matches dP1.next wv2 := w_mcast hMP1'
  let tw2 : ConcreteTcbWorld Nat :=
    { tw1 with core := { tw1.core with coreWorld := dP1.next, record := wRecP1, handoff := some wHandoffAcc,
                                       drainPending := true, routesDropped := false, sessionPhase := .Unloading } }
  have hs2 : WStep tw1 tw2 := ConcreteTcbStep.requestPause tw1
    { actor := .Tenant 1#u64, sandbox := 1#u64, operation := 10#u64 } dP1 wRecP1 (some wHandoffAcc)
    rfl rfl hP1 (sb_get_of_matches hM2 1#u64 wRecP1 rfl)
    (by exact eval_current_capture_some hM2 1#u64 wRecP1 wOpPause1 rfl rfl rfl wPlP1 rfl rfl rfl rfl)
  -- M3: Fence1
  rcases eval_dispatch_non_commit_ok hM2
      (w_deny_of_all (by simp [wv2]) (by simp [wv2]) (by simp [wv2]) (by simp [wv2]))
      (by simp [wv2, SmallView]) (we wcF1) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM2 wcF1 (Or.inr (fun r hr => by simp [wv2, listLookup, u64Eqb, wcF1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_non_cap (we wcF1) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv2])) with ⟨dDF1, hDF1, hMDF1'⟩
  have hM3a : Matches dDF1.next wv3a := w_mcast hMDF1'
  let tw3a : ConcreteTcbWorld Nat := { tw2 with core := { tw2.core with coreWorld := dDF1.next, handoff := some wHandoffAcc } }
  have hs3a : WStep tw2 tw3a := ConcreteTcbStep.effectStep tw2 (.Dispatch (we wcF1)) dDF1 (some wHandoffAcc)
    rfl hDF1 (by exact eval_current_capture_some hM3a 1#u64 wRecP1 wOpPause1 rfl rfl rfl wPlP1 rfl rfl rfl rfl)
  rcases eval_worker_install_fence_rev_ok hM3a
      (w_deny_of_all (by simp [wv3a]) (by simp [wv3a]) (by simp [wv3a]) (by simp [wv3a]))
      (by simp [wv3a, SmallView]) (w_nre_of_check (by simp [wv3a]))
      1#u64 2#u64 false 0#u64 wRecP1 1#u64 wSlot1Active { epoch := 1#u64, terminal := false } (wl 10#u64)
      rfl (Or.inl rfl) rfl rfl rfl (by simp [denyAllAuth, wRecP1, wRec0]) (by simp [denyAllAuth, wRecP1, wRec0])
      rfl rfl rfl rfl rfl (by decide) rfl
      ⟨wIdx0, rfl, by change listContains u64Eqb [1#u64] 1#u64 = true; rfl⟩
      rfl rfl rfl rfl (Or.inr rfl) with ⟨dWF1, hWF1, hMWF1'⟩
  have hM3b : Matches dWF1.next wv3b := w_mcast hMWF1'
  let tw3b : ConcreteTcbWorld Nat := { tw3a with core := { tw3a.core with coreWorld := dWF1.next, record := wRecF1 } }
  have hs3b : WStep tw3a tw3b := ConcreteTcbStep.workerInstallFence tw3a (we wcF1) 2#u64 false dWF1 wRecF1 rfl rfl hWF1
    (sb_get_of_matches hM3b 1#u64 wRecF1 rfl)
  rcases eval_receipt_succeeded_ok hM3b
      (w_deny_of_all (by simp [wv3b]) (by simp [wv3b]) (by simp [wv3b]) (by simp [wv3b]))
      (by simp [wv3b, SmallView]) (we wcF1) (by simp [denyAllEff, denyAllCmd]) 1#u64
      rfl rfl (wl 10#u64) rfl rfl
      (eval_cmd_res_present_fence hM3b 1#u64 2#u64 false { epoch := 2#u64, terminal := false } rfl (by decide) (Or.inl rfl))
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv3b])) with ⟨dRF1, hRF1, hMRF1'⟩
  have hM3 : Matches dRF1.next wv3 := w_mcast hMRF1'
  let tw3 : ConcreteTcbWorld Nat := { tw3b with core := { tw3b.core with coreWorld := dRF1.next, handoff := some wHandoffAcc } }
  have hs3c : WStep tw3b tw3 := ConcreteTcbStep.effectStep tw3b (.Receipt (we wcF1) (.Succeeded 1#u64)) dRF1 (some wHandoffAcc)
    rfl hRF1 (by exact eval_current_capture_some hM3 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1 rfl rfl rfl rfl)
  -- M4: Freeze1
  rcases eval_dispatch_non_commit_ok hM3
      (w_deny_of_all (by simp [wv3]) (by simp [wv3]) (by simp [wv3]) (by simp [wv3]))
      (by simp [wv3, SmallView]) (we wcFr1) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM3 wcFr1 (Or.inr (fun r hr => by simp [wv3, listLookup, u64Eqb, wcFr1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_freeze_or_seal hM3
        (w_deny_of_all (by simp [wv3]) (by simp [wv3]) (by simp [wv3]) (by simp [wv3]))
        (we wcFr1) (by simp [denyAllEff, denyAllCmd]) 1#u64 2#u64 1#u64 1#u64 wRecF1 wOpPause1 wPlP1 (wl 10#u64)
        (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (w_nre_of_check (by simp [wv3])) with ⟨dDFr1, hDFr1, hMDFr1'⟩
  have hM4a : Matches dDFr1.next wv4a := w_mcast hMDFr1'
  let tw4a : ConcreteTcbWorld Nat := { tw3 with core := { tw3.core with coreWorld := dDFr1.next, handoff := some wHandoffAcc } }
  have hs4a : WStep tw3 tw4a := ConcreteTcbStep.effectStep tw3 (.Dispatch (we wcFr1)) dDFr1 (some wHandoffAcc)
    rfl hDFr1 (by exact eval_current_capture_some hM4a 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1 rfl rfl rfl rfl)
  rcases eval_worker_freeze_ok hM4a
      (w_deny_of_all (by simp [wv4a]) (by simp [wv4a]) (by simp [wv4a]) (by simp [wv4a]))
      (by simp [wv4a, SmallView]) (w_nre_of_check (by simp [wv4a]))
      1#u64 2#u64 1#u64 1#u64 0#u64 wRecF1 wOpPause1 wPlP1 wVm1Exec wIdx0 (wl 10#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩
      rfl rfl (by change listContains u64Eqb [1#u64] 1#u64 = true; rfl) rfl rfl rfl rfl with
    ⟨dWFr1, hWFr1, hMWFr1'⟩
  have hM4b : Matches dWFr1.next wv4b := w_mcast hMWFr1'
  let tw4b : ConcreteTcbWorld Nat := { tw4a with core := { tw4a.core with coreWorld := dWFr1.next } }
  have hs4b : WStep tw4a tw4b := ConcreteTcbStep.workerFreezeVm tw4a (we wcFr1) 2#u64 1#u64 1#u64 dWFr1 rfl rfl (fun _ => rfl) hWFr1
  rcases eval_receipt_succeeded_ok hM4b
      (w_deny_of_all (by simp [wv4b]) (by simp [wv4b]) (by simp [wv4b]) (by simp [wv4b]))
      (by simp [wv4b, SmallView]) (we wcFr1) (by simp [denyAllEff, denyAllCmd]) 2#u64
      rfl rfl (wl 10#u64) rfl rfl
      (eval_cmd_res_present_freeze hM4b 1#u64 2#u64 1#u64 1#u64 wVm1Fr rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv4b])) with ⟨dRFr1, hRFr1, hMRFr1'⟩
  have hM4 : Matches dRFr1.next wv4 := w_mcast hMRFr1'
  let tw4 : ConcreteTcbWorld Nat := { tw4b with core := { tw4b.core with coreWorld := dRFr1.next, handoff := some wHandoffAcc } }
  have hs4c : WStep tw4b tw4 := ConcreteTcbStep.effectStep tw4b (.Receipt (we wcFr1) (.Succeeded 2#u64)) dRFr1 (some wHandoffAcc)
    rfl hRFr1 (by exact eval_current_capture_some hM4 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1 rfl rfl rfl rfl)
  -- M5: ReservePauseSnapshot
  rcases eval_sched_reserve_pause_ok hM4 (by simp [wv4, SmallView])
      1#u64 10#u64 wRecF1 wOpPause1 wPlP1 1#u64 102#u64 102#u64
      rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by decide) rfl (by decide) rfl with ⟨dRP, hRP, hMRP'⟩
  have hM5 : Matches dRP.next wv5 := w_mcast hMRP'
  let tw5 : ConcreteTcbWorld Nat := { tw4 with core := { tw4.core with coreWorld := dRP.next } }
  have hs5 : WStep tw4 tw5 := ConcreteTcbStep.schedulerStep tw4 (.ReservePauseSnapshot { sandbox := 1#u64, operation := 10#u64 }) dRP rfl hRP
  -- M6: Schedule SealSnapshot
  have hFrOk : Extracted.SandboxControllerCore.effect.effect_succeeded_check tw5.core.coreWorld wcFr1 = ok true :=
    effect_succeeded_eval hM5 (w_deny_of_all (by simp [wv5]) (by simp [wv5]) (by simp [wv5]) (by simp [wv5]))
      wcFr1 (by simp [denyAllCmd]) (wlOk 10#u64 2#u64) rfl 2#u64 rfl
  rcases eval_sched_seal_ok hM5
      (w_deny_of_all (by simp [wv5]) (by simp [wv5]) (by simp [wv5]) (by simp [wv5]))
      (by simp [wv5, SmallView])
      1#u64 wRecF1 wOpPause1 wPlP1S 1#u64 wVm1Fr 101#u64 { digest := 101#u64 }
      rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl hFrOk rfl rfl rfl rfl with
    ⟨dSSeal, hSSeal, hMSSeal'⟩
  have hM6 : Matches dSSeal.next wv6 := w_mcast hMSSeal'
  let tw6 : ConcreteTcbWorld Nat := { tw5 with core := { tw5.core with coreWorld := dSSeal.next } }
  have hs6 : WStep tw5 tw6 := ConcreteTcbStep.schedulerStep tw5 (.SealSnapshot 1#u64 101#u64 { digest := 101#u64 }) dSSeal rfl hSSeal
  -- M7: Seal1
  rcases eval_dispatch_non_commit_ok hM6
      (w_deny_of_all (by simp [wv6]) (by simp [wv6]) (by simp [wv6]) (by simp [wv6]))
      (by simp [wv6, SmallView]) (we wcSeal1) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM6 wcSeal1 (Or.inr (fun r hr => by simp [wv6, listLookup, u64Eqb, wcSeal1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_freeze_or_seal hM6
        (w_deny_of_all (by simp [wv6]) (by simp [wv6]) (by simp [wv6]) (by simp [wv6]))
        (we wcSeal1) (by simp [denyAllEff, denyAllCmd]) 1#u64 2#u64 1#u64 1#u64 wRecF1 wOpPause1 wPlP1S (wl 10#u64)
        (Or.inr ⟨1#u64, 101#u64, { digest := 101#u64 }, rfl⟩) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (w_nre_of_check (by simp [wv6])) with ⟨dDSe, hDSe, hMDSe'⟩
  have hM7a : Matches dDSe.next wv7a := w_mcast hMDSe'
  let tw7a : ConcreteTcbWorld Nat := { tw6 with core := { tw6.core with coreWorld := dDSe.next, handoff := some wHandoffAcc } }
  have hs7a : WStep tw6 tw7a := ConcreteTcbStep.effectStep tw6 (.Dispatch (we wcSeal1)) dDSe (some wHandoffAcc)
    rfl hDSe (by exact eval_current_capture_some hM7a 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1S rfl rfl rfl rfl)
  rcases eval_worker_seal_ok hM7a
      (w_deny_of_all (by simp [wv7a]) (by simp [wv7a]) (by simp [wv7a]) (by simp [wv7a]))
      (by simp [wv7a, SmallView]) (w_nre_of_check (by simp [wv7a]))
      1#u64 2#u64 1#u64 1#u64 1#u64 101#u64 { digest := 101#u64 } 0#u64 wRecF1 wOpPause1 wPlP1S
      wVm1Fr wIdx0 (wl 10#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩
      rfl rfl rfl (by change ([] : List CoreSnapshotId).length ≤ 8; decide) rfl rfl rfl rfl with
    ⟨vSn1, dWSe, hVSn1', hWSe, hMWSe'⟩
  have hVSn1 : vSn1.val = [101#u64] := by rw [hVSn1']; change listInsertUnique u64Eqb [] 101#u64 = [101#u64]; rfl
  have hM7b : Matches dWSe.next (wv7b vSn1) := w_mcast hMWSe'
  let tw7b : ConcreteTcbWorld Nat := { tw7a with core := { tw7a.core with coreWorld := dWSe.next } }
  have hs7b : WStep tw7a tw7b := ConcreteTcbStep.workerSealSnapshot tw7a (we wcSeal1) 2#u64 1#u64 1#u64 1#u64 101#u64 { digest := 101#u64 } dWSe rfl rfl hWSe
  rcases eval_receipt_succeeded_ok hM7b
      (w_deny_of_all (by simp [wv7b]) (by simp [wv7b]) (by simp [wv7b]) (by simp [wv7b]))
      (by simp [wv7b, SmallView]) (we wcSeal1) (by simp [denyAllEff, denyAllCmd]) 3#u64
      rfl rfl (wl 10#u64) rfl rfl
      (eval_cmd_res_present_seal hM7b 1#u64 2#u64 1#u64 1#u64 1#u64 101#u64 { digest := 101#u64 } wSnap1Loc rfl rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv7b])) with ⟨dRSe, hRSe, hMRSe'⟩
  have hM7 : Matches dRSe.next (wv7 vSn1) := w_mcast hMRSe'
  let tw7 : ConcreteTcbWorld Nat := { tw7b with core := { tw7b.core with coreWorld := dRSe.next, handoff := some wHandoffAcc } }
  have hs7c : WStep tw7b tw7 := ConcreteTcbStep.effectStep tw7b (.Receipt (we wcSeal1) (.Succeeded 3#u64)) dRSe (some wHandoffAcc)
    rfl hRSe (by exact eval_current_capture_some hM7 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1S rfl rfl rfl rfl)
  -- M8: Schedule CommitSnapshot
  have hSeOk : Extracted.SandboxControllerCore.effect.effect_succeeded_check tw7.core.coreWorld wcSeal1 = ok true :=
    effect_succeeded_eval hM7 (w_deny_of_all (by simp [wv7]) (by simp [wv7]) (by simp [wv7]) (by simp [wv7]))
      wcSeal1 (by simp [denyAllCmd]) (wlOk 10#u64 3#u64) rfl 3#u64 rfl
  rcases eval_sched_commit_ok hM7
      (w_deny_of_all (by simp [wv7]) (by simp [wv7]) (by simp [wv7]) (by simp [wv7]))
      (by simp [wv7, SmallView])
      1#u64 wRecF1 wOpPause1 wPlP1S 1#u64 101#u64 wSnap1Loc
      rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl hSeOk rfl rfl with
    ⟨dSCom, hSCom, hMSCom'⟩
  have hM8 : Matches dSCom.next (wv8 vSn1) := w_mcast hMSCom'
  let tw8 : ConcreteTcbWorld Nat := { tw7 with core := { tw7.core with coreWorld := dSCom.next } }
  have hs8 : WStep tw7 tw8 := ConcreteTcbStep.schedulerStep tw7 (.CommitSnapshot 1#u64 101#u64) dSCom rfl hSCom
  -- M9: Commit1 (auto-enqueues Stop1)
  rcases eval_dispatch_commit_ok hM8
      (w_deny_of_all (by simp [wv8]) (by simp [wv8]) (by simp [wv8]) (by simp [wv8]))
      (by simp [wv8, SmallView]) (we wcCom1) (by simp [denyAllEff, denyAllCmd]) rfl
      1#u64 2#u64 1#u64 101#u64 { digest := 101#u64 } rfl rfl wRecF1 rfl rfl rfl wOpPause1 rfl rfl rfl wPlP1S
      rfl rfl rfl rfl rfl rfl rfl rfl (wl 10#u64) rfl rfl (w_nre_of_check (by simp [wv8])) with
    ⟨dDCo, hDCo, hMDCo'⟩
  have hM9a : Matches dDCo.next (wv9a vSn1) := w_mcast hMDCo'
  let tw9a : ConcreteTcbWorld Nat := { tw8 with core := { tw8.core with coreWorld := dDCo.next, handoff := some { wHandoffAcc with commit := .Unknown } } }
  have hs9a : WStep tw8 tw9a := ConcreteTcbStep.effectStep tw8 (.Dispatch (we wcCom1)) dDCo (some { wHandoffAcc with commit := .Unknown })
    rfl hDCo (by exact eval_current_capture_some hM9a 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1Unk rfl rfl rfl rfl)
  rcases eval_worker_commit_ok hM9a
      (w_deny_of_all (by simp [wv9a]) (by simp [wv9a]) (by simp [wv9a]) (by simp [wv9a]))
      (by simp [wv9a, SmallView])
      1#u64 2#u64 1#u64 101#u64 { digest := 101#u64 } 0#u64 wRecF1 wOpPause1 wPlP1Unk 1#u64 wSnap1Loc
      (wIdx1 vSn1) (wl 10#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl (by simp [wIdx1, hVSn1, listContains, u64Eqb])
      rfl rfl rfl rfl rfl rfl (by simp [wv9a]) (by simp [wv9a])
      (by simp [wv9a]) (by simp [wv9a])
      (by simp [wv9a, listPut, u64Eqb]) (by simp [wv9a, listPut, opKeyEqb, u64Eqb, wOpPause1]) with ⟨dWCo, hWCo, hMWCo'⟩
  have hM9b : Matches dWCo.next (wv9b vSn1) := w_mcast hMWCo'
  let tw9b : ConcreteTcbWorld Nat := { tw9a with core := { tw9a.core with coreWorld := dWCo.next, handoff := some wHandoffReg } }
  have hs9b : WStep tw9a tw9b := ConcreteTcbStep.workerCommitSnapshot tw9a (we wcCom1) 2#u64 1#u64 101#u64 { digest := 101#u64 } dWCo (some wHandoffReg)
    rfl rfl hWCo (by exact eval_current_capture_some hM9b 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1Reg rfl rfl rfl rfl)
  rcases eval_receipt_succeeded_ok hM9b
      (w_deny_of_all (by simp [wv9b]) (by simp [wv9b]) (by simp [wv9b]) (by simp [wv9b]))
      (by simp [wv9b, SmallView]) (we wcCom1) (by simp [denyAllEff, denyAllCmd]) 4#u64
      rfl rfl (wl 10#u64) rfl rfl
      (eval_cmd_res_present_commit hM9b 1#u64 2#u64 1#u64 101#u64 { digest := 101#u64 } wSnap1Dur rfl rfl rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (by intro p hp; simp only [wv9b, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> trivial) with ⟨dRCo, hRCo, hMRCo'⟩
  have hM9 : Matches dRCo.next (wv9 vSn1) := w_mcast hMRCo'
  let tw9 : ConcreteTcbWorld Nat := { tw9b with core := { tw9b.core with coreWorld := dRCo.next, handoff := some wHandoffReg } }
  have hs9c : WStep tw9b tw9 := ConcreteTcbStep.effectStep tw9b (.Receipt (we wcCom1) (.Succeeded 4#u64)) dRCo (some wHandoffReg)
    rfl hRCo (by exact eval_current_capture_some hM9 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1Reg rfl rfl rfl rfl)
  -- M10: Stop1 (exited = true)
  rcases eval_dispatch_stop_ok hM9
      (w_deny_of_all (by simp [wv9]) (by simp [wv9]) (by simp [wv9]) (by simp [wv9]))
      (by simp [wv9, SmallView]) (we wcSt1) (by simp [denyAllEff, denyAllCmd]) rfl
      1#u64 2#u64 1#u64 1#u64 rfl rfl with ⟨dDSt1, hDSt1, hMDSt1'⟩
  have hM10a : Matches dDSt1.next (wv10a vSn1) := w_mcast hMDSt1'
  let tw10a : ConcreteTcbWorld Nat := { tw9 with core := { tw9.core with coreWorld := dDSt1.next, handoff := some wHandoffReg } }
  have hs10a : WStep tw9 tw10a := ConcreteTcbStep.effectStep tw9 (.Dispatch (we wcSt1)) dDSt1 (some wHandoffReg)
    rfl hDSt1 (by exact eval_current_capture_some hM10a 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1Reg rfl rfl rfl rfl)
  rcases eval_worker_stop_pausing_ok hM10a
      (w_deny_of_all (by simp [wv10a]) (by simp [wv10a]) (by simp [wv10a]) (by simp [wv10a]))
      (by simp [wv10a, SmallView])
      1#u64 2#u64 1#u64 1#u64 0#u64 wRecF1 wOpPause1 wPlP1Reg wVm1Fr 101#u64 { digest := 101#u64 } wSnap1Dur
      (wIdx1 vSn1) (wl 10#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl ⟨rfl, rfl, rfl⟩ rfl rfl (by change listContains u64Eqb [1#u64] 1#u64 = true; rfl)
      rfl rfl rfl rfl with ⟨dWSt1, hWSt1, hMWSt1'⟩
  have hM10b : Matches dWSt1.next (wv10b vSn1) := w_mcast hMWSt1'
  let tw10b : ConcreteTcbWorld Nat := { tw10a with core := { tw10a.core with coreWorld := dWSt1.next } }
  have hs10b : WStep tw10a tw10b := ConcreteTcbStep.workerStopVm tw10a (we wcSt1) 2#u64 1#u64 1#u64 dWSt1 true rfl rfl hWSt1 rfl
  rcases eval_receipt_succeeded_ok hM10b
      (w_deny_of_all (by simp [wv10b]) (by simp [wv10b]) (by simp [wv10b]) (by simp [wv10b]))
      (by simp [wv10b, SmallView]) (we wcSt1) (by simp [denyAllEff, denyAllCmd]) 5#u64
      rfl rfl (wl 10#u64) rfl rfl
      (eval_cmd_res_present_stop hM10b 1#u64 2#u64 1#u64 1#u64 wVm1St rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv10b])) with ⟨dRSt1, hRSt1, hMRSt1'⟩
  have hM10 : Matches dRSt1.next (wv10 vSn1) := w_mcast hMRSt1'
  let tw10 : ConcreteTcbWorld Nat := { tw10b with core := { tw10b.core with coreWorld := dRSt1.next, handoff := some wHandoffReg } }
  have hs10c : WStep tw10b tw10 := ConcreteTcbStep.effectStep tw10b (.Receipt (we wcSt1) (.Succeeded 5#u64)) dRSt1 (some wHandoffReg)
    rfl hRSt1 (by exact eval_current_capture_some hM10 1#u64 wRecF1 wOpPause1 rfl rfl rfl wPlP1Reg rfl rfl rfl rfl)
  -- M11: publishPaused (openPins 0 → 1, ver 1 → 2, sql 1 → 2, sealedDigest := some 42)
  have hD10 : DenyAllView (wv10 vSn1) := w_deny_of_all (by simp [wv10]) (by simp [wv10]) (by simp [wv10]) (by simp [wv10])
  rcases eval_pub_paused_ok hM10 hD10 (by simp [wv10, SmallView])
      1#u64 wCapSrc wRecF1 wOpPause1 wOpLedP1 wPlP1Reg 1#u64 wSnap1Dur (wIdx1 vSn1)
      rfl rfl rfl rfl rfl (by simp [denyAllAuth, wRecF1, wRecP1, wRec0]) (by simp [denyAllAuth, wRecF1, wRecP1, wRec0])
      rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (effect_succeeded_eval hM10 hD10 wcF1 (by simp [denyAllCmd]) (wlOk 10#u64 1#u64) rfl 1#u64 rfl)
      (effect_succeeded_eval hM10 hD10 wcFr1 (by simp [denyAllCmd]) (wlOk 10#u64 2#u64) rfl 2#u64 rfl)
      (effect_succeeded_eval hM10 hD10 wcSeal1 (by simp [denyAllCmd]) (wlOk 10#u64 3#u64) rfl 3#u64 rfl)
      (effect_succeeded_eval hM10 hD10 wcCom1 (by simp [denyAllCmd]) (wlOk 10#u64 4#u64) rfl 4#u64 rfl)
      (effect_succeeded_eval hM10 hD10 wcSt1 (by simp [denyAllCmd]) (wlOk 10#u64 5#u64) rfl 5#u64 rfl)
      rfl (fun vi hv => by change vi ∈ [1#u64] at hv; simp at hv; rw [hv]; exact ⟨wVm1St, rfl, Or.inl rfl⟩)
      (fun si hs => by change si ∈ [1#u64] at hs; simp at hs; rw [hs]; exact ⟨wSl1Off, rfl, rfl⟩)
      rfl ⟨rfl, rfl, rfl⟩ (fun _ _ _ h => by cases h) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ with
    ⟨dPubP, hPubP, hMPubP'⟩
  have hM11 : Matches dPubP.next (wv11 vSn1) := w_mcast hMPubP'
  let tw11 : ConcreteTcbWorld Nat :=
    { tw10 with
      core := { tw10.core with
        coreWorld := dPubP.next, record := wRecPd, handoff := some wHandoffReg,
        claim := { tw10.core.claim with activation := none, material_use := true },
        drainPending := false, routesDropped := true, materialPhase := .Held, openPins := 1,
        successorAdopted := false, sessionPhase := .Unloaded, centerVersion := 2, durableVersion := 2,
        unloadedEndAtMs := 1000#u64, sealedDigest := some 42 }
      durableSqlWorld := 2 }
  have hRowReady : Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded
      (toSvcRecord wRecPd) 10#u64 wSvcPlan = ok true := by
    unfold Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded
    simp [toSvcRecord, wRecPd, wRecF1, wRecP1, wRec0, wOpPause1, wSvcPlan, wSvcCapSrc, wCapSrc, wSvcHandoffReg,
      sandbox_controller_core.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      sandbox_controller_core.capture.CaptureHandoff.may_stop_original,
      sandbox_controller_core.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      sandbox_controller_core.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
      core.option.Option.is_none, core.option.Option.is_some, core.option.Option.is_some_and,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded.closure.Insts.CoreOpsFunctionFnOnceTupleOperationBool,
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.row_ready_for_unloaded.closure.Insts.CoreOpsFunctionFnOnceTupleOperationBool.call_once,
      toSvcOperation, sandbox_controller_core.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      toSvcPhase, toSvcRestoreSource, read_discriminant, bind_tc_ok]
    simp [P.Insts.CoreOpsFunctionFnOnceTupleCaptureHandoffBool.call_once,
      sandbox_controller_core.capture.CaptureHandoff.may_stop_original,
      sandbox_controller_core.capture.CaptureCommit.Insts.CoreCmpPartialEqCaptureCommit.eq,
      read_discriminant, bind_tc_ok]
  have hs11 : WStep tw10 tw11 := by
    have hStep := ConcreteTcbStep.publishPaused
      (S := Nat) (W := Nat)
      (captureSnapshot := witnessCaptureSnapshot) (sealedDigestRel := witnessSealedDigest)
      (loadedExecuting := witnessLoadedExec) (stopReceipt := witnessStopReceipt)
      (deleteMaterial := witnessDeleteMaterial) (activated := witnessActivated)
      (cas := witnessCas) (redisCommitted := witnessRedisCommitted) (redisDurable := witnessRedisDurable)
      (holdsLease := witnessHoldsLease) (sqliteCommit := witnessSqliteCommit)
      (sqlitePersisted := witnessSqlitePersisted)
      tw10 1#u64 wCapSrc dPubP wRecPd (some wHandoffReg)
      true true true true true none 10#u64 wSvcPlan wUnloadedFacts 100#u64 2000#u64 500#u64 150#u64 200#u64 0 0 2 7 2
      rfl rfl rfl (by simp [Extracted.SandproofControllerService.application.coordinator.lifecycle_unload.decide_pre_freeze_drain,
        sandbox_controller_core.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, read_discriminant, bind_tc_ok])
      hPubP (sb_get_of_matches hM11 1#u64 wRecPd rfl)
      (by exact eval_current_capture_some hM11 1#u64 wRecPd { wOpPause1 with status := .Succeeded } rfl rfl rfl wPlP1Reg rfl rfl rfl rfl)
      hRowReady
      (by simp [Extracted.SandproofCenterCore.lifecycle.unloaded.unload_outcome_lifetime_valid, wUnloadedFacts]; rfl)
      (by change (101 : Nat) > 0; decide) ⟨rfl, rfl⟩ (by change decide (2 = 1 + 1) = true; rfl) (by change 2 > 0; decide)
      (by change witnessHoldsLease 7; rfl) (by change decide (2 > 0) = true; rfl)
    exact hStep
  have hStar : WStar wInit tw11 :=
    w_star_trans (w_step_trans hs1) <|
    w_star_trans (w_step_trans hs2) <|
    w_star_trans (w_step_trans hs3a) <| w_star_trans (w_step_trans hs3b) <| w_star_trans (w_step_trans hs3c) <|
    w_star_trans (w_step_trans hs4a) <| w_star_trans (w_step_trans hs4b) <| w_star_trans (w_step_trans hs4c) <|
    w_star_trans (w_step_trans hs5) <|
    w_star_trans (w_step_trans hs6) <|
    w_star_trans (w_step_trans hs7a) <| w_star_trans (w_step_trans hs7b) <| w_star_trans (w_step_trans hs7c) <|
    w_star_trans (w_step_trans hs8) <|
    w_star_trans (w_step_trans hs9a) <| w_star_trans (w_step_trans hs9b) <| w_star_trans (w_step_trans hs9c) <|
    w_star_trans (w_step_trans hs10a) <| w_star_trans (w_step_trans hs10b) <| w_star_trans (w_step_trans hs10c) <|
    w_step_trans hs11
  exact ⟨vSn1, tw11, hVSn1, hM11, hStar, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem w_trace_part2
    (vSn1 : alloc.vec.Vec CoreSnapshotId) (hVSn1 : vSn1.val = [101#u64])
    (tw11 : ConcreteTcbWorld Nat) (hM11 : Matches tw11.core.coreWorld (wv11 vSn1))
    (hSb : tw11.core.sandboxId = 1#u64) (hRec : tw11.core.record = wRecPd)
    (hHo : tw11.core.handoff = some wHandoffReg) (hPr : tw11.core.promote = wPromoteIdle)
    (hCl : tw11.core.claim = { wClaim0 with activation := none, material_use := true })
    (hDr : tw11.core.drainPending = false) (hRd : tw11.core.routesDropped = true)
    (hLp : tw11.core.loadPaused = true) (hOp : tw11.core.openPins = 1)
    (hMp : tw11.core.materialPhase = .Held) (hSa : tw11.core.successorAdopted = false)
    (hSp : tw11.core.sessionPhase = .Unloaded) (hCv : tw11.core.centerVersion = 2)
    (hCf : tw11.core.centerFenced = false) (hDv : tw11.core.durableVersion = 2)
    (hCr : tw11.core.crashed = false) (hEe : tw11.core.expectedEndAtMs = 1000#u64)
    (hUe : tw11.core.unloadedEndAtMs = 1000#u64) (hDd : tw11.core.dataDigest = 42)
    (hSd : tw11.core.sealedDigest = some 42) (hUn : tw11.unreapedPhysicalVms = [])
    (hSq : tw11.durableSqlWorld = 2) (hAw : tw11.authorizedWriter = 7) :
    ∃ (vVm2 : alloc.vec.Vec CoreVmId) (vSl2 : alloc.vec.Vec CoreNetSlotId)
      (vStop2 : alloc.vec.Vec CoreVmId) (vClose2 : alloc.vec.Vec CoreNetSlotId)
      (tw20 : ConcreteTcbWorld Nat),
      vVm2.val = [2#u64, 1#u64] ∧
      vSl2.val = [2#u64, 1#u64] ∧
      vStop2.val = [2#u64, 1#u64] ∧
      vClose2.val = [2#u64, 1#u64] ∧
      Matches tw20.core.coreWorld (wv20 vSn1 vVm2 vSl2 vStop2 vClose2) ∧
      WStar tw11 tw20 ∧
      tw20.core.sandboxId = 1#u64 ∧
      tw20.core.record = wRecRun2 ∧
      tw20.core.handoff = none ∧
      tw20.core.promote = wPromoteIdle ∧
      tw20.core.claim = { wClaim0 with activation := some wActivateAction, material_use := true } ∧
      tw20.core.drainPending = false ∧
      tw20.core.routesDropped = true ∧
      tw20.core.loadPaused = true ∧
      tw20.core.openPins = 1 ∧
      tw20.core.materialPhase = .Held ∧
      tw20.core.successorAdopted = false ∧
      tw20.core.sessionPhase = .Running ∧
      tw20.core.centerVersion = 2 ∧
      tw20.core.centerFenced = false ∧
      tw20.core.durableVersion = 2 ∧
      tw20.core.crashed = false ∧
      tw20.core.expectedEndAtMs = 1000#u64 ∧
      tw20.core.unloadedEndAtMs = 1000#u64 ∧
      tw20.core.dataDigest = 42 ∧
      tw20.core.sealedDigest = some 42 ∧
      tw20.unreapedPhysicalVms = [] ∧
      tw20.durableSqlWorld = 2 ∧
      tw20.authorizedWriter = 7 := by
  -- M12: requestResume (op 20, ep 3, gen 2)
  have hResClaim : Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.permits_resume_claim
      tw11.core.claim wResumeReq (toSvcRecord wRecPd) (some wSvcCapSrc) = ok true := by
    rw [hCl]
    simp [Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.permits_resume_claim,
      wClaim0, wResumeReq, toSvcRecord, wRecF1, wRecP1, wRec0, wCapSrc, wSvcCapSrc,
      sandbox_controller_core.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      sandbox_controller_core.ids.OperationId.Insts.CoreCmpPartialEqOperationId.eq,
      sandbox_controller_core.ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      sandbox_controller_core.model.Actor.Insts.CoreCmpPartialEqActor.eq,
      sandbox_controller_core.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      sandbox_controller_core.model.RestoreSource.Insts.CoreCmpPartialEqRestoreSource.eq,
      Extracted.SandboxControllerCore.ids.SnapshotId.Insts.CoreCmpPartialEqSnapshotId.eq,
      Extracted.SandboxControllerCore.model.SnapshotManifestRef.Insts.CoreCmpPartialEqSnapshotManifestRef.eq,
      Extracted.SandboxControllerCore.ids.ManifestDigest.Insts.CoreCmpPartialEqManifestDigest.eq,
      core.option.Option.is_none, core.option.Option.is_some,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      toSvcPhase, toSvcRestoreSource, read_discriminant, bind_tc_ok, U64.checked_add, lift]
    have hAdd : core.num.checked_add_UScalar 1#u64 1#u64 = some 2#u64 := by
      have hS := core.num.checked_add_UScalar_bv_spec 1#u64 1#u64
      cases hc : core.num.checked_add_UScalar 1#u64 1#u64 with
      | none =>
        rw [hc] at hS
        dsimp only at hS; scalar_tac
      | some z =>
        rw [hc] at hS
        exact congrArg some (by apply UScalar.eq_of_val_eq; exact hS.2.1)
    rw [hAdd]; simp [bind_tc_ok]
  have hResAdm : Extracted.SandproofCenterCore.lifecycle.resume.permits_resume_admission
      .Unloaded false true 100#u64 1000#u64 2000#u64 200#u64 true 0#usize 4#usize =
      ok (core.result.Result.Ok ()) := by
    simp [Extracted.SandproofCenterCore.lifecycle.resume.permits_resume_admission,
      Extracted.SandproofCenterCore.lifecycle.SessionPhase.Insts.CoreCmpPartialEqSessionPhase.eq,
      Extracted.SandproofCenterCore.lifecycle.SessionPhase.read_discriminant,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, read_discriminant, bind_tc_ok]
  rcases eval_req_resume_ok hM11
      (w_deny_of_all (by simp [wv11]) (by simp [wv11]) (by simp [wv11]) (by simp [wv11]))
      (by simp [wv11, SmallView])
      1#u64 20#u64 1#u64 wRecPd wCapSrc wSnap1Dur (wIdx1 vSn1) 3#u64 2#u64
      rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      (by simp [denyAllAuth, wRecPd]) (by simp [denyAllAuth, wRecPd]) rfl
      (by decide) rfl (by decide) rfl rfl rfl
      (by simp [wv11, listPut, u64Eqb]) (by simp [wv11, listPut, opKeyEqb, u64Eqb]) (by simp [wv11, listPut, opKeyEqb, u64Eqb]) (by simp [wv11]) (by simp [wv11]) (by simp [wv11]) (by simp [wv11]) with
    ⟨dRes, hRes, hMRes'⟩
  have hM12 : Matches dRes.next (wv12 vSn1) := w_mcast hMRes'
  let tw12 : ConcreteTcbWorld Nat :=
    { tw11 with core := { tw11.core with coreWorld := dRes.next, record := wRecSt, handoff := none,
                                         loadPaused := true, sessionPhase := .Resuming } }
  have hs12 : WStep tw11 tw12 := ConcreteTcbStep.requestResume tw11
    { actor := .Tenant 1#u64, sandbox := 1#u64, operation := 20#u64 } dRes wRecSt wCapSrc wResumeReq
    (some wSvcCapSrc) false true true 100#u64 1000#u64 2000#u64 200#u64 0#usize 4#usize false false true
    hCr hSb.symm (hRec ▸ rfl) (by rw [hRec]; exact hResClaim) (by rw [hSp]; exact hResAdm)
    rfl hRes (by rw [hSb]; exact sb_get_of_matches hM12 1#u64 wRecSt rfl)
  -- M13: Fence2
  rcases eval_dispatch_non_commit_ok hM12
      (w_deny_of_all (by simp [wv12]) (by simp [wv12]) (by simp [wv12]) (by simp [wv12]))
      (by simp [wv12, SmallView]) (we wcF2) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM12 wcF2 (Or.inr (fun r hr => by simp [wv12, listLookup, u64Eqb, wcF2, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_non_cap (we wcF2) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv12])) with ⟨dDF2, hDF2, hMDF2'⟩
  have hM13a : Matches dDF2.next (wv13a vSn1) := w_mcast hMDF2'
  let tw13a : ConcreteTcbWorld Nat := { tw12 with core := { tw12.core with coreWorld := dDF2.next, handoff := none } }
  have hs13a : WStep tw12 tw13a := ConcreteTcbStep.effectStep tw12 (.Dispatch (we wcF2)) dDF2 none
    hCr hDF2 (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM13a 1#u64 wRecSt (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_install_fence_start_ok hM13a
      (w_deny_of_all (by simp [wv13a]) (by simp [wv13a]) (by simp [wv13a]) (by simp [wv13a]))
      (by simp [wv13a, SmallView]) (w_nre_of_check (by simp [wv13a]))
      1#u64 3#u64 0#u64 wRecSt { epoch := 2#u64, terminal := false } (wl 20#u64)
      rfl rfl rfl rfl rfl (by change 2 ≤ 3; decide) rfl rfl rfl rfl rfl with ⟨dWF2, hWF2, hMWF2'⟩
  have hM13b : Matches dWF2.next (wv13b vSn1) := w_mcast hMWF2'
  let tw13b : ConcreteTcbWorld Nat := { tw13a with core := { tw13a.core with coreWorld := dWF2.next, record := wRecSt } }
  have hs13b : WStep tw13a tw13b := ConcreteTcbStep.workerInstallFence tw13a (we wcF2) 3#u64 false dWF2 wRecSt hCr (by rw [hSb]) hWF2
    (by rw [hSb]; exact sb_get_of_matches hM13b 1#u64 wRecSt rfl)
  rcases eval_receipt_succeeded_ok hM13b
      (w_deny_of_all (by simp [wv13b]) (by simp [wv13b]) (by simp [wv13b]) (by simp [wv13b]))
      (by simp [wv13b, SmallView]) (we wcF2) (by simp [denyAllEff, denyAllCmd]) 6#u64
      rfl rfl (wl 20#u64) rfl rfl
      (eval_cmd_res_present_fence hM13b 1#u64 3#u64 false { epoch := 3#u64, terminal := false } rfl (by decide) (Or.inl rfl))
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv13b])) with ⟨dRF2, hRF2, hMRF2'⟩
  have hM13 : Matches dRF2.next (wv13 vSn1) := w_mcast hMRF2'
  let tw13 : ConcreteTcbWorld Nat := { tw13b with core := { tw13b.core with coreWorld := dRF2.next, handoff := none } }
  have hs13c : WStep tw13b tw13 := ConcreteTcbStep.effectStep tw13b (.Receipt (we wcF2) (.Succeeded 6#u64)) dRF2 none
    hCr hRF2 (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM13 1#u64 wRecSt (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M14: ReserveStartup
  rcases eval_sched_reserve_startup_ok hM13 (by simp [wv13, SmallView])
      1#u64 20#u64 wRecSt wOpResume wPlRes 3#u64 3#u64
      rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by simp [wv13]; decide) rfl (by simp [wv13]; decide) rfl (by change ([1#u64] : List CoreVmId).length ≤ 8; decide) (by change ([1#u64] : List CoreNetSlotId).length ≤ 8; decide) with
    ⟨vStop2, vClose2, dRSU, hVStop2', hVClose2', hRSU, hMRSU'⟩
  have hVStop2 : vStop2.val = [2#u64, 1#u64] := by rw [hVStop2']; change listInsertUnique u64Eqb [1#u64] 2#u64 = [2#u64, 1#u64]; rfl
  have hVClose2 : vClose2.val = [2#u64, 1#u64] := by rw [hVClose2']; change listInsertUnique u64Eqb [1#u64] 2#u64 = [2#u64, 1#u64]; rfl
  have hM14 : Matches dRSU.next (wv14 vSn1 vStop2 vClose2) := w_mcast hMRSU'
  let tw14 : ConcreteTcbWorld Nat := { tw13 with core := { tw13.core with coreWorld := dRSU.next } }
  have hs14 : WStep tw13 tw14 := ConcreteTcbStep.schedulerStep tw13 (.ReserveStartup { sandbox := 1#u64, operation := 20#u64 }) dRSU hCr hRSU
  -- M15: DispatchPrepare
  rcases eval_sched_dispatch_prepare_ok hM14
      (w_deny_of_all (by simp [wv14]) (by simp [wv14]) (by simp [wv14]) (by simp [wv14]))
      (by simp [wv14, SmallView])
      1#u64 wRecSt wOpResume (wPlResS vStop2 vClose2) 2#u64 2#u64 wCapSrc wSnap1Dur
      rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl with ⟨dDP, hDP, hMDP'⟩
  have hM15 : Matches dDP.next (wv15 vSn1 vStop2 vClose2) := w_mcast hMDP'
  let tw15 : ConcreteTcbWorld Nat := { tw14 with core := { tw14.core with coreWorld := dDP.next } }
  have hs15 : WStep tw14 tw15 := ConcreteTcbStep.schedulerStep tw14 (.DispatchPrepare 1#u64 2#u64 2#u64) dDP hCr hDP
  -- M16: Prep1 (auto-enqueues Net1, Act1, Fp1)
  rcases eval_dispatch_non_commit_ok hM15
      (w_deny_of_all (by simp [wv15]) (by simp [wv15]) (by simp [wv15]) (by simp [wv15]))
      (by simp [wv15, SmallView]) (we wcPr1) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM15 wcPr1 (Or.inr (fun r hr => by simp [wv15, listLookup, u64Eqb, wcPr1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_non_cap (we wcPr1) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv15])) with ⟨dDPr, hDPr, hMDPr'⟩
  have hM16a : Matches dDPr.next (wv16a vSn1 vStop2 vClose2) := w_mcast hMDPr'
  let tw16a : ConcreteTcbWorld Nat := { tw15 with core := { tw15.core with coreWorld := dDPr.next, handoff := none } }
  have hs16a : WStep tw15 tw16a := ConcreteTcbStep.effectStep tw15 (.Dispatch (we wcPr1)) dDPr none
    hCr hDPr (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM16a 1#u64 wRecSt (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_prepare_ok hM16a
      (w_deny_of_all (by simp [wv16a]) (by simp [wv16a]) (by simp [wv16a]) (by simp [wv16a]))
      (by simp [wv16a, SmallView]) (w_nre_of_check (by simp [wv16a]))
      1#u64 3#u64 2#u64 2#u64 2#u64 wCapSrc 0#u64 wRecSt wOpResume (wPlResS vStop2 vClose2) wSnap1Dur
      (wIdx1 vSn1) (wl 20#u64)
      rfl rfl rfl rfl rfl rfl (by simp [denyAllAuth, wRecSt]) (by simp [denyAllAuth, wRecSt])
      rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl (by change ([1#u64] : List CoreVmId).length ≤ 8; decide) (by change ([1#u64] : List CoreNetSlotId).length ≤ 8; decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [wv16a, listPut, u64Eqb]) (by simp [wv16a, listPut, u64Eqb]) (by simp [wv16a, listPut, u64Eqb]) (by simp [wv16a, listPut, u64Eqb]) (by simp [wv16a]) (by simp [wv16a]) (by simp [wv16a]) (by simp [wv16a]) with
    ⟨vVm2, vSl2, dWPr, hVVm2', hVSl2', hWPr, hMWPr'⟩
  have hVVm2 : vVm2.val = [2#u64, 1#u64] := by rw [hVVm2']; change listInsertUnique u64Eqb [1#u64] 2#u64 = [2#u64, 1#u64]; rfl
  have hVSl2 : vSl2.val = [2#u64, 1#u64] := by rw [hVSl2']; change listInsertUnique u64Eqb [1#u64] 2#u64 = [2#u64, 1#u64]; rfl
  have hM16b : Matches dWPr.next (wv16b vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMWPr'
  let tw16b : ConcreteTcbWorld Nat := { tw16a with core := { tw16a.core with coreWorld := dWPr.next, record := wRecPr } }
  have hs16b : WStep tw16a tw16b := ConcreteTcbStep.workerPrepareVm tw16a (we wcPr1) 3#u64 2#u64 2#u64 2#u64 (some wCapSrc) dWPr wRecPr
    hCr (by rw [hSb]) (fun _ => by change tw11.core.claim.activation = none; rw [hCl]) hWPr (by rw [hSb]; exact sb_get_of_matches hM16b 1#u64 wRecPr rfl)
  rcases eval_receipt_succeeded_ok hM16b
      (w_deny_of_all (by simp [wv16b]) (by simp [wv16b]) (by simp [wv16b]) (by simp [wv16b]))
      (by simp [wv16b, SmallView]) (we wcPr1) (by simp [denyAllEff, denyAllCmd]) 7#u64
      rfl rfl (wl 20#u64) rfl rfl
      (eval_cmd_res_present_prepare hM16b 1#u64 3#u64 2#u64 2#u64 2#u64 (some wCapSrc) wVm2Prep wSl2Raw
        rfl rfl rfl rfl (fun h => by cases h) rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv16b])) with ⟨dRPr, hRPr, hMRPr'⟩
  have hM16 : Matches dRPr.next (wv16 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMRPr'
  let tw16 : ConcreteTcbWorld Nat := { tw16b with core := { tw16b.core with coreWorld := dRPr.next, handoff := none } }
  have hs16c : WStep tw16b tw16 := ConcreteTcbStep.effectStep tw16b (.Receipt (we wcPr1) (.Succeeded 7#u64)) dRPr none
    hCr hRPr (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM16 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M17: Net1
  have hD16 : DenyAllView (wv16 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv16]) (by simp [wv16]) (by simp [wv16]) (by simp [wv16])
  rcases eval_dispatch_non_commit_ok hM16 hD16 (by simp [wv16, SmallView])
      (we wcNet1) (by simp [denyAllEff, denyAllCmd]) rfl (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM16 wcNet1 (Or.inr (fun r hr => by simp [wv16, listLookup, u64Eqb, wcNet1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_non_cap (we wcNet1) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv16])) with ⟨dDNet, hDNet, hMDNet'⟩
  have hM17a : Matches dDNet.next (wv17a vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMDNet'
  let tw17a : ConcreteTcbWorld Nat := { tw16 with core := { tw16.core with coreWorld := dDNet.next, handoff := none } }
  have hs17a : WStep tw16 tw17a := ConcreteTcbStep.effectStep tw16 (.Dispatch (we wcNet1)) dDNet none
    hCr hDNet (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM17a 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_net_ok hM17a (w_deny_of_all (by simp [wv17a]) (by simp [wv17a]) (by simp [wv17a]) (by simp [wv17a]))
      (by simp [wv17a, SmallView]) (w_nre_of_check (by simp [wv17a]))
      1#u64 3#u64 2#u64 2#u64 2#u64 0#u64 wRecPr wSl2Raw (wIdx2 vSn1 vVm2 vSl2) (wl 20#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (by simp [wIdx2, hVSl2, listContains, u64Eqb])
      rfl rfl rfl rfl with ⟨dWNet, hWNet, hMWNet'⟩
  have hM17b : Matches dWNet.next (wv17b vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMWNet'
  let tw17b : ConcreteTcbWorld Nat := { tw17a with core := { tw17a.core with coreWorld := dWNet.next } }
  have hs17b : WStep tw17a tw17b := ConcreteTcbStep.workerConfigureNetwork tw17a (we wcNet1) 3#u64 2#u64 2#u64 2#u64 .DenyAll dWNet hCr (by rw [hSb]) hWNet
  rcases eval_receipt_succeeded_ok hM17b (w_deny_of_all (by simp [wv17b]) (by simp [wv17b]) (by simp [wv17b]) (by simp [wv17b]))
      (by simp [wv17b, SmallView]) (we wcNet1) (by simp [denyAllEff, denyAllCmd]) 8#u64 rfl rfl (wl 20#u64) rfl rfl
      (eval_cmd_res_present_net hM17b 1#u64 3#u64 2#u64 2#u64 2#u64 wSl2Cfg rfl rfl rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv17b])) with ⟨dRNet, hRNet, hMRNet'⟩
  have hM17 : Matches dRNet.next (wv17 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMRNet'
  let tw17 : ConcreteTcbWorld Nat := { tw17b with core := { tw17b.core with coreWorld := dRNet.next, handoff := none } }
  have hs17c : WStep tw17b tw17 := ConcreteTcbStep.effectStep tw17b (.Receipt (we wcNet1) (.Succeeded 8#u64)) dRNet none
    hCr hRNet (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM17 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M18: Fp1
  rcases eval_dispatch_non_commit_ok hM17 (w_deny_of_all (by simp [wv17]) (by simp [wv17]) (by simp [wv17]) (by simp [wv17]))
      (by simp [wv17, SmallView]) (we wcFp1) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM17 wcFp1 (Or.inr (fun r hr => by simp [wv17, listLookup, u64Eqb, wcFp1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_non_cap (we wcFp1) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv17])) with ⟨dDFp, hDFp, hMDFp'⟩
  have hM18a : Matches dDFp.next (wv18a vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMDFp'
  let tw18a : ConcreteTcbWorld Nat := { tw17 with core := { tw17.core with coreWorld := dDFp.next, handoff := none } }
  have hs18a : WStep tw17 tw18a := ConcreteTcbStep.effectStep tw17 (.Dispatch (we wcFp1)) dDFp none
    hCr hDFp (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM18a 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_fpol_ok hM18a (w_deny_of_all (by simp [wv18a]) (by simp [wv18a]) (by simp [wv18a]) (by simp [wv18a]))
      (by simp [wv18a, SmallView]) (w_nre_of_check (by simp [wv18a]))
      1#u64 3#u64 2#u64 1#u64 { digest := 1#u64 } 0#u64 wRecPr (wl 20#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with ⟨dWFp, hWFp, hMWFp'⟩
  have hM18b : Matches dWFp.next (wv18b vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMWFp'
  let tw18b : ConcreteTcbWorld Nat := { tw18a with core := { tw18a.core with coreWorld := dWFp.next } }
  have hs18b : WStep tw18a tw18b := ConcreteTcbStep.workerApplyFilePolicy tw18a (we wcFp1) 3#u64 2#u64 1#u64 { digest := 1#u64 } dWFp hCr (by rw [hSb]) hWFp
  rcases eval_receipt_succeeded_ok hM18b (w_deny_of_all (by simp [wv18b]) (by simp [wv18b]) (by simp [wv18b]) (by simp [wv18b]))
      (by simp [wv18b, SmallView]) (we wcFp1) (by simp [denyAllEff, denyAllCmd]) 9#u64 rfl rfl (wl 20#u64) rfl rfl
      (eval_cmd_res_present_fpol hM18b 1#u64 3#u64 2#u64 1#u64 { digest := 1#u64 } wFp2 rfl rfl (by decide) rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv18b])) with ⟨dRFp, hRFp, hMRFp'⟩
  have hM18 : Matches dRFp.next (wv18 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMRFp'
  let tw18 : ConcreteTcbWorld Nat := { tw18b with core := { tw18b.core with coreWorld := dRFp.next, handoff := none } }
  have hs18c : WStep tw18b tw18 := ConcreteTcbStep.effectStep tw18b (.Receipt (we wcFp1) (.Succeeded 9#u64)) dRFp none
    hCr hRFp (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM18 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M19: Act1 (S-C2 + S-C6!)
  rcases eval_dispatch_non_commit_ok hM18 (w_deny_of_all (by simp [wv18]) (by simp [wv18]) (by simp [wv18]) (by simp [wv18]))
      (by simp [wv18, SmallView]) (we wcAct1) (by simp [denyAllEff, denyAllCmd]) rfl
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM18 wcAct1 (Or.inr (fun r hr => by simp [wv18, listLookup, u64Eqb, wcAct1, wCmdSb] at hr; subst hr; rfl)))
      (eval_capture_allowed_non_cap (we wcAct1) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv18])) with ⟨dDAct, hDAct, hMDAct'⟩
  have hM19a : Matches dDAct.next (wv19a vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMDAct'
  let tw19a : ConcreteTcbWorld Nat := { tw18 with core := { tw18.core with coreWorld := dDAct.next, handoff := none } }
  have hs19a : WStep tw18 tw19a := ConcreteTcbStep.effectStep tw18 (.Dispatch (we wcAct1)) dDAct none
    hCr hDAct (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM19a 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_activate_ok hM19a (w_deny_of_all (by simp [wv19a]) (by simp [wv19a]) (by simp [wv19a]) (by simp [wv19a]))
      (by simp [wv19a, SmallView]) (w_nre_of_check (by simp [wv19a]))
      1#u64 3#u64 2#u64 2#u64 2#u64 0#u64 wRecPr wVm2Prep wSl2Cfg (wIdx2 vSn1 vVm2 vSl2) (wl 20#u64)
      rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl⟩ rfl rfl
      (by simp [wIdx2, hVVm2, listContains, u64Eqb])
      (fun vi hv => by
        simp [wIdx2, hVVm2] at hv
        rcases hv with rfl | rfl
        · exact ⟨wVm2Prep, rfl, (fun h => by cases h)⟩
        · exact ⟨wVm1St, rfl, (fun h => by cases h)⟩)
      rfl rfl rfl rfl with ⟨dWAct, hWAct, hMWAct'⟩
  have hM19b : Matches dWAct.next (wv19b vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMWAct'
  let tw19b : ConcreteTcbWorld Nat :=
    { tw19a with core := { tw19a.core with coreWorld := dWAct.next, claim := { tw19a.core.claim with activation := some wActivateAction }, dataDigest := 42 } }
  have hs19b : WStep tw19a tw19b := ConcreteTcbStep.workerActivateResumeVm tw19a (we wcAct1) 3#u64 2#u64 2#u64 dWAct
    wCapSrc 42 2 wActivateAction 1#u64 3#u64 2#u64 hCr rfl rfl (by rw [hSb]) rfl
    (by change Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.decide_activation_claim
          tw11.core.claim wActivateAction = ok .RecordNew
        rw [hCl]
        simp [Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.restore.decide_activation_claim,
          sandbox_controller_core.model.EffectId.command,
          wClaim0, wActivateAction, bind_tc_ok])
    hWAct ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hD19b : DenyAllView (wv19b vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv19b]) (by simp [wv19b]) (by simp [wv19b]) (by simp [wv19b])
  rcases eval_receipt_succeeded_ok hM19b hD19b (by simp [wv19b, SmallView])
      (we wcAct1) (by simp [denyAllEff, denyAllCmd]) 10#u64 rfl rfl (wl 20#u64) rfl rfl
      (eval_cmd_res_present_activate hM19b hD19b 1#u64 3#u64 2#u64 2#u64 wVm2Exec (wl 20#u64)
        { sandbox := 1#u64, operation := 20#u64 } (wPlResS vStop2 vClose2) rfl rfl rfl rfl rfl rfl rfl rfl)
      (fun s _ _ _ h => by cases h; exact ⟨wRecPr, rfl, rfl⟩) (w_nre_of_check (by simp [wv19b])) with ⟨dRAct, hRAct, hMRAct'⟩
  have hM19 : Matches dRAct.next (wv19 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMRAct'
  let tw19 : ConcreteTcbWorld Nat := { tw19b with core := { tw19b.core with coreWorld := dRAct.next, handoff := none } }
  have hs19c : WStep tw19b tw19 := ConcreteTcbStep.effectStep tw19b (.Receipt (we wcAct1) (.Succeeded 10#u64)) dRAct none
    hCr hRAct (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM19 1#u64 wRecPr (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M20: publishRunning
  have hD19 : DenyAllView (wv19 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv19]) (by simp [wv19]) (by simp [wv19]) (by simp [wv19])
  rcases eval_pub_running_ok hM19 hD19 (by simp [wv19, SmallView])
      1#u64 wRecPr wOpResume wOpLedRes 2#u64 2#u64 wVm2Exec wSl2Cfg wFp2 (wIdx2 vSn1 vVm2 vSl2)
      rfl rfl rfl rfl rfl (by simp [denyAllAuth, wRecPr, wRecSt, wRecPd]) (by simp [denyAllAuth, wRecPr, wRecSt, wRecPd])
      rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (fun si hs => by
        simp [wIdx2, hVSl2] at hs
        rcases hs with rfl | rfl
        · exact ⟨wSl2Cfg, rfl, rfl⟩
        · exact ⟨wSl1Off, rfl, rfl⟩)
      rfl rfl
      (effect_succeeded_eval hM19 hD19 wcF2 (by simp [denyAllCmd]) (wlOk 20#u64 6#u64) rfl 6#u64 rfl)
      (effect_succeeded_eval hM19 hD19 wcPr1 (by simp [denyAllCmd]) (wlOk 20#u64 7#u64) rfl 7#u64 rfl)
      (effect_succeeded_eval hM19 hD19 wcNet1 (by simp [denyAllCmd]) (wlOk 20#u64 8#u64) rfl 8#u64 rfl)
      (effect_succeeded_eval hM19 hD19 wcAct1 (by simp [denyAllCmd]) (wlOk 20#u64 10#u64) rfl 10#u64 rfl)
      (effect_succeeded_eval hM19 hD19 wcFp1 (by simp [denyAllCmd]) (wlOk 20#u64 9#u64) rfl 9#u64 rfl)
      rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ _ h => by cases h) rfl with ⟨dPubR, hPubR, hMPubR'⟩
  have hM20 : Matches dPubR.next (wv20 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMPubR'
  let tw20 : ConcreteTcbWorld Nat :=
    { tw19 with core := { tw19.core with coreWorld := dPubR.next, record := wRecRun2, sessionPhase := .Running } }
  have hs20 : WStep tw19 tw20 := ConcreteTcbStep.publishRunning tw19 dPubR wRecRun2 hCr (by rw [hSb]; exact hPubR)
    (by rw [hSb]; exact sb_get_of_matches hM20 1#u64 wRecRun2 rfl)
  have hStar : WStar tw11 tw20 :=
    w_star_trans (w_step_trans hs12) <|
    w_star_trans (w_step_trans hs13a) <| w_star_trans (w_step_trans hs13b) <| w_star_trans (w_step_trans hs13c) <|
    w_star_trans (w_step_trans hs14) <|
    w_star_trans (w_step_trans hs15) <|
    w_star_trans (w_step_trans hs16a) <| w_star_trans (w_step_trans hs16b) <| w_star_trans (w_step_trans hs16c) <|
    w_star_trans (w_step_trans hs17a) <| w_star_trans (w_step_trans hs17b) <| w_star_trans (w_step_trans hs17c) <|
    w_star_trans (w_step_trans hs18a) <| w_star_trans (w_step_trans hs18b) <| w_star_trans (w_step_trans hs18c) <|
    w_star_trans (w_step_trans hs19a) <| w_star_trans (w_step_trans hs19b) <| w_star_trans (w_step_trans hs19c) <|
    w_step_trans hs20
  exact ⟨vVm2, vSl2, vStop2, vClose2, tw20, hVVm2, hVSl2, hVStop2, hVClose2, hM20, hStar,
    hSb, rfl, rfl, hPr, (by dsimp only [tw20, tw19, tw19b, tw19a, tw18, tw18b, tw18a, tw17, tw17b, tw17a, tw16, tw16b, tw16a, tw15, tw14, tw13, tw13b, tw13a, tw12]; rw [hCl]), hDr, hRd, rfl, hOp, hMp, hSa, rfl, hCv, hCf, hDv, hCr, hEe, hUe, rfl, hSd, hUn, hSq, hAw⟩

private theorem w_trace_part3
    (vSn1 : alloc.vec.Vec CoreSnapshotId) (hVSn1 : vSn1.val = [101#u64])
    (vVm2 : alloc.vec.Vec CoreVmId) (hVVm2 : vVm2.val = [2#u64, 1#u64])
    (vSl2 : alloc.vec.Vec CoreNetSlotId) (hVSl2 : vSl2.val = [2#u64, 1#u64])
    (vStop2 : alloc.vec.Vec CoreVmId) (hVStop2 : vStop2.val = [2#u64, 1#u64])
    (vClose2 : alloc.vec.Vec CoreNetSlotId) (hVClose2 : vClose2.val = [2#u64, 1#u64])
    (tw20 : ConcreteTcbWorld Nat) (hM20 : Matches tw20.core.coreWorld (wv20 vSn1 vVm2 vSl2 vStop2 vClose2))
    (hSb : tw20.core.sandboxId = 1#u64) (hRec : tw20.core.record = wRecRun2)
    (hHo : tw20.core.handoff = none) (hPr : tw20.core.promote = wPromoteIdle)
    (hCl : tw20.core.claim = { wClaim0 with activation := some wActivateAction, material_use := true })
    (hDr : tw20.core.drainPending = false) (hRd : tw20.core.routesDropped = true)
    (hLp : tw20.core.loadPaused = true) (hOp : tw20.core.openPins = 1)
    (hMp : tw20.core.materialPhase = .Held) (hSa : tw20.core.successorAdopted = false)
    (hSp : tw20.core.sessionPhase = .Running) (hCv : tw20.core.centerVersion = 2)
    (hCf : tw20.core.centerFenced = false) (hDv : tw20.core.durableVersion = 2)
    (hCr : tw20.core.crashed = false) (hEe : tw20.core.expectedEndAtMs = 1000#u64)
    (hUe : tw20.core.unloadedEndAtMs = 1000#u64) (hDd : tw20.core.dataDigest = 42)
    (hSd : tw20.core.sealedDigest = some 42) (hUn : tw20.unreapedPhysicalVms = [])
    (hSq : tw20.durableSqlWorld = 2) (hAw : tw20.authorizedWriter = 7) :
    ∃ twFinal : ConcreteTcbWorld Nat,
      WStar tw20 twFinal ∧
      twFinal.core.dataDigest = 42 ∧
      twFinal.core.sealedDigest = some 42 ∧
      twFinal.core.record.phase = .Destroyed ∧
      twFinal.core.record.terminal = true ∧
      twFinal.core.promote.state = .Settled ∧
      twFinal.core.openPins = 0 ∧
      twFinal.core.materialPhase = .Settled ∧
      twFinal.core.centerVersion = 3 ∧
      twFinal.core.durableVersion = 3 ∧
      twFinal.durableSqlWorld = 3 ∧
      twFinal.unreapedPhysicalVms = [] ∧
      twFinal.core.crashed = false ∧
      twFinal.core.centerFenced = false := by
  -- M21: requestPause (op 30, ep 4, gen 2)
  rcases eval_req_pause_ok hM20 (w_deny_of_all (by simp [wv20]) (by simp [wv20]) (by simp [wv20]) (by simp [wv20]))
      (by simp [wv20, SmallView])
      1#u64 30#u64 1#u64 wRecRun2 2#u64 (wIdx2 vSn1 vVm2 vSl2) 4#u64
      rfl rfl rfl rfl rfl rfl rfl (by simp [denyAllAuth, wRecRun2, wAuthRun2]) (by simp [denyAllAuth, wRecRun2, wAuthRun2])
      rfl rfl rfl (by decide) rfl rfl rfl rfl rfl
      (by simp [wv20, listPut, u64Eqb]) (by simp [wv20, listPut, opKeyEqb, u64Eqb]) (by simp [wv20, listPut, opKeyEqb, u64Eqb]) (by simp [wv20]) (by simp [wv20]) (by simp [wv20]) (by simp [wv20]) with
    ⟨dP2, hP2, hMP2'⟩
  have hM21 : Matches dP2.next (wv21 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMP2'
  let tw21 : ConcreteTcbWorld Nat :=
    { tw20 with core := { tw20.core with coreWorld := dP2.next, record := wRecP2, handoff := some wHandoffAcc,
                                         drainPending := true, routesDropped := false, sessionPhase := .Unloading } }
  have hs21 : WStep tw20 tw21 := ConcreteTcbStep.requestPause tw20
    { actor := .Tenant 1#u64, sandbox := 1#u64, operation := 30#u64 } dP2 wRecP2 (some wHandoffAcc)
    hCr hSb.symm hP2 (by rw [hSb]; exact sb_get_of_matches hM21 1#u64 wRecP2 rfl)
    (by rw [hSb]; exact eval_current_capture_some hM21 1#u64 wRecP2 wOpPause2 rfl rfl rfl (wPlP2 vVm2 vSl2) rfl rfl rfl rfl)
  -- M22: crash
  have hCrash : Extracted.SandboxControllerCore.recovery_monitor.handle_runtime dP2.next .Crash =
      ok (core.result.Result.Ok { event := .ControllerCrash, next := { dP2.next with controller_up := false } }) := by
    unfold Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
      Extracted.SandboxControllerCore.recovery_monitor.handle_controller_crash
    have hUp21 : dP2.next.controller_up = true := hM21.up
    rw [if_pos hUp21, world_clone_eq, bind_tc_ok]
  let tw22 : ConcreteTcbWorld Nat :=
    { tw21 with core := { tw21.core with coreWorld := { dP2.next with controller_up := false },
                                         crashed := true, centerFenced := true, centerVersion := 0,
                                         drainPending := false, routesDropped := false } }
  have hs22 : WStep tw21 tw22 := ConcreteTcbStep.crash tw21 _ hCr hCrash
  -- M23: recover (SQLite + Redis durability restore world & centerVersion = 2)
  have hRecov : Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
      { dP2.next with controller_up := false } .Recover =
      ok (core.result.Result.Ok { event := .ControllerRecover, next := dP2.next }) := by
    unfold Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
      Extracted.SandboxControllerCore.recovery_monitor.handle_controller_recover
    rw [if_neg Bool.false_ne_true, world_clone_eq, bind_tc_ok]
    have hUpT : dP2.next.controller_up = true := hM21.up
    cases hW : dP2.next; simp_all
  let tw23 : ConcreteTcbWorld Nat :=
    { tw22 with core := { tw22.core with coreWorld := dP2.next, crashed := false, centerFenced := false,
                                         centerVersion := 2, drainPending := false, routesDropped := false } }
  have hs23 : WStep tw22 tw23 := ConcreteTcbStep.recover tw22 { dP2.next with controller_up := false } _
    2 true true true .NothingToRecover rfl (fun _ => rfl) hRecov
    (by simp [Extracted.SandproofCenterStore.authority.recover_lifts_fence])
    (by change Extracted.SandboxControllerCore.promote.recover_promote_after_crash tw20.core.promote = ok .NothingToRecover
        rw [hPr]; simp [Extracted.SandboxControllerCore.promote.recover_promote_after_crash, wPromoteIdle])
    (fun _ => hDv.symm) (fun h => by rw [hDv] at h; cases h)
  -- M24: promote (Idle → WinnerPinned → Mode1Applying → Mode1Committed → Settled; ver 2 → 3, sql 2 → 3)
  let promPin : CorePromoteRecord :=
    { state := .WinnerPinned, winner_branch_id := 1#u64, winner_snapshot_id := 101#u64,
      mode1_commit_version := 0#u64, winner_pinned_mode2 := true, mode1_durable := false }
  let promApp : CorePromoteRecord := { promPin with state := .Mode1Applying }
  let promCom : CorePromoteRecord := { promApp with state := .Mode1Committed, mode1_commit_version := 3#u64, mode1_durable := true }
  let promSet : CorePromoteRecord := { promCom with state := .Settled, winner_pinned_mode2 := false }
  let tw24a : ConcreteTcbWorld Nat := { tw23 with core := { tw23.core with promote := promPin } }
  let tw24b : ConcreteTcbWorld Nat := { tw24a with core := { tw24a.core with promote := promApp } }
  let tw24c : ConcreteTcbWorld Nat := { tw24b with core := { tw24b.core with promote := promCom, centerVersion := 3, durableVersion := 3 }, durableSqlWorld := 3 }
  let tw24 : ConcreteTcbWorld Nat := { tw24c with core := { tw24c.core with promote := promSet } }
  have hs24a : WStep tw23 tw24a := ConcreteTcbStep.promotePinWinner tw23 1#u64 101#u64 promPin
    rfl (fun h => by cases h) (fun h => by cases h) (by change tw20.core.promote.state = .Idle; rw [hPr]; rfl)
    (by change Extracted.SandboxControllerCore.promote.begin_promote_pin_winner tw20.core.promote 1#u64 101#u64 = ok (core.result.Result.Ok promPin)
        rw [hPr]; simp [Extracted.SandboxControllerCore.promote.begin_promote_pin_winner,
          Extracted.SandboxControllerCore.promote.promote_record_idle, wPromoteIdle, promPin, bind_tc_ok])
  have hs24b : WStep tw24a tw24b := ConcreteTcbStep.promoteApplyMode1 tw24a promApp
    rfl (fun h => by cases h) (fun h => by cases h) rfl
    (by dsimp only [tw24a]; simp [Extracted.SandboxControllerCore.promote.begin_promote_mode1_apply, promPin, promApp, bind_tc_ok])
  have hs24c : WStep tw24b tw24c := by
    have hStep := ConcreteTcbStep.promoteCommitMode1
      (S := Nat) (W := Nat)
      (captureSnapshot := witnessCaptureSnapshot) (sealedDigestRel := witnessSealedDigest)
      (loadedExecuting := witnessLoadedExec) (stopReceipt := witnessStopReceipt)
      (deleteMaterial := witnessDeleteMaterial) (activated := witnessActivated)
      (cas := witnessCas) (redisCommitted := witnessRedisCommitted) (redisDurable := witnessRedisDurable)
      (holdsLease := witnessHoldsLease) (sqliteCommit := witnessSqliteCommit)
      (sqlitePersisted := witnessSqlitePersisted)
      tw24b 3#u64 promCom 0 0 3 7 3
      rfl (fun h => by cases h) (fun h => by cases h) rfl
      (by simp [Extracted.SandproofCenterStore.store.permits_commit_start])
      (by dsimp only [tw24b, tw24a]; simp [Extracted.SandboxControllerCore.promote.commit_promote_mode1, promApp, promPin, promCom, bind_tc_ok])
      (by change decide (3 = tw24b.core.centerVersion + 1) = true
          have : tw24b.core.centerVersion = 2 := rfl; rw [this]; rfl)
      (by change 3 > 0; decide)
      (by change (7 : Nat) = 7; rfl)
      (by change decide (3 > 0) = true; rfl)
    have hIf : (if (7 : Nat) = tw24b.authorizedWriter then 3 else 0) = 3 := by rw [hAw]; rfl
    rwa [hIf] at hStep
  have hs24d : WStep tw24c tw24 := ConcreteTcbStep.promoteSettle tw24c promSet rfl
    (by dsimp only [tw24c, tw24b, tw24a]; simp [Extracted.SandboxControllerCore.promote.decide_promote_delete_mode2_winner, promCom, promApp, promPin, bind_tc_ok])
    (by dsimp only [tw24c, tw24b, tw24a]; simp [Extracted.SandboxControllerCore.promote.settle_promote_delete_winner, Extracted.SandboxControllerCore.promote.decide_promote_delete_mode2_winner, promCom, promApp, promPin, promSet, bind_tc_ok])
  -- M25: requestKill (op 40, ep 5, gen 2)
  have hD21 : DenyAllView (wv21 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv21]) (by simp [wv21]) (by simp [wv21]) (by simp [wv21])
  rcases eval_req_kill_ok hM21 hD21 (by simp [wv21, SmallView])
      1#u64 40#u64 1#u64 wRecP2 wOpPause2 wOpLedP2 (wIdx2 vSn1 vVm2 vSl2) 5#u64 wAuthRun2
      rfl rfl (fun h => by cases h) rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun _ _ _ h => by cases h)
      (by simp [wv21, listLookup, opKeyEqb, u64Eqb]) (by simp [wv21, listLookup, opKeyEqb, u64Eqb])
      rfl rfl (by simp [denyAllAuth, wRecP2, wRecRun2, wAuthRun2]) (by simp [denyAllAuth, wRecP2, wRecRun2, wAuthRun2])
      (by simp [Extracted.SandboxControllerCore.model.Authority.without_resume, Extracted.SandboxControllerCore.model.Authority.Insts.CoreCloneClone.clone, Extracted.SandboxControllerCore.model.WorkspaceApiAccess.Insts.CoreCloneClone.clone, Extracted.SandboxControllerCore.model.NetworkPolicy.Insts.CoreCloneClone.clone, Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCloneClone.clone, Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCloneClone.clone, Extracted.SandboxControllerCore.ids.FsId.Insts.CoreCloneClone.clone, Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, lift, bind_tc_ok, wRecP2, wRecRun2, wAuthRun2]) rfl (by decide) rfl (by simp [wv21, listLookup, logEffEqb, cmdEqb, u64Eqb]) (by simp [wv21, listLookup, effEqb, logEffEqb, cmdEqb, u64Eqb])
      (fun plans' h => by rw [h]; simp [wv21, listPut, opKeyEqb, u64Eqb])
      (by simp [wv21, listPut, opKeyEqb, u64Eqb, wOpPause2]) (by simp [wv21, listPut, u64Eqb]) (by simp [wv21]) (by simp [wv21]) (by simp [wv21]) (by simp [wv21]) with
    ⟨dKill, hKill, hMKill'⟩
  have hM25 : Matches dKill.next (wv25 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMKill'
  let tw25 : ConcreteTcbWorld Nat :=
    { tw24 with core := { tw24.core with coreWorld := dKill.next, record := wRecKill, handoff := none,
                                         drainPending := false, sessionPhase := .Terminating } }
  have hs25 : WStep tw24 tw25 := ConcreteTcbStep.requestKill tw24
    { actor := .Tenant 1#u64, sandbox := 1#u64, operation := 40#u64 } dKill wRecKill rfl hSb.symm hKill
    (by rw [hSb]; exact sb_get_of_matches hM25 1#u64 wRecKill rfl)
  -- M26: Fence4 (terminal)
  have hD25 : DenyAllView (wv25 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv25]) (by simp [wv25]) (by simp [wv25]) (by simp [wv25])
  rcases eval_dispatch_non_commit_ok hM25 hD25 (by simp [wv25, SmallView])
      (we wcF4) (by simp [denyAllEff, denyAllCmd]) rfl (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) rfl
      (eval_startup_revoked_false hM25 wcF4 (Or.inl ⟨1#u64, 5#u64, rfl⟩))
      (eval_capture_allowed_non_cap (we wcF4) ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩)
      (w_nre_of_check (by simp [wv25])) with ⟨dDF4, hDF4, hMDF4'⟩
  have hM26a : Matches dDF4.next (wv26a vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMDF4'
  let tw26a : ConcreteTcbWorld Nat := { tw25 with core := { tw25.core with coreWorld := dDF4.next, handoff := none } }
  have hs26a : WStep tw25 tw26a := ConcreteTcbStep.effectStep tw25 (.Dispatch (we wcF4)) dDF4 none
    rfl hDF4 (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM26a 1#u64 wRecKill (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_install_fence_rev_ok hM26a (w_deny_of_all (by simp [wv26a]) (by simp [wv26a]) (by simp [wv26a]) (by simp [wv26a]))
      (by simp [wv26a, SmallView]) (w_nre_of_check (by simp [wv26a]))
      1#u64 5#u64 true 0#u64 wRecKill 2#u64 wSl2Act { epoch := 3#u64, terminal := false } (wl 40#u64)
      rfl (Or.inr rfl) rfl rfl rfl (by simp [denyAllAuth, wRecKill, wRecP2, wRecRun2, wAuthRun2]) (by simp [denyAllAuth, wRecKill, wRecP2, wRecRun2, wAuthRun2])
      rfl rfl rfl rfl rfl (by decide) rfl
      ⟨wIdx2 vSn1 vVm2 vSl2, rfl, by simp [wIdx2, hVSl2, listContains, u64Eqb]⟩
      rfl rfl rfl rfl (Or.inl rfl) with ⟨dWF4, hWF4, hMWF4'⟩
  have hM26b : Matches dWF4.next (wv26b vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMWF4'
  let tw26b : ConcreteTcbWorld Nat := { tw26a with core := { tw26a.core with coreWorld := dWF4.next, record := wRecKillCl } }
  have hs26b : WStep tw26a tw26b := ConcreteTcbStep.workerInstallFence tw26a (we wcF4) 5#u64 true dWF4 wRecKillCl
    rfl (by rw [hSb]) hWF4 (by rw [hSb]; exact sb_get_of_matches hM26b 1#u64 wRecKillCl rfl)
  rcases eval_receipt_succeeded_ok hM26b (w_deny_of_all (by simp [wv26b]) (by simp [wv26b]) (by simp [wv26b]) (by simp [wv26b]))
      (by simp [wv26b, SmallView]) (we wcF4) (by simp [denyAllEff, denyAllCmd]) 11#u64 rfl rfl (wl 40#u64) rfl rfl
      (eval_cmd_res_present_fence hM26b 1#u64 5#u64 true { epoch := 5#u64, terminal := true } rfl (by decide) (Or.inr rfl))
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv26b])) with ⟨dRF4, hRF4, hMRF4'⟩
  have hM26 : Matches dRF4.next (wv26 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMRF4'
  let tw26 : ConcreteTcbWorld Nat := { tw26b with core := { tw26b.core with coreWorld := dRF4.next, handoff := none } }
  have hs26c : WStep tw26b tw26 := ConcreteTcbStep.effectStep tw26b (.Receipt (we wcF4) (.Succeeded 11#u64)) dRF4 none
    rfl hRF4 (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM26 1#u64 wRecKillCl (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M27: schedulerStep (StopVm 1, 2, 2)
  have hD26 : DenyAllView (wv26 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv26]) (by simp [wv26]) (by simp [wv26]) (by simp [wv26])
  have hF4Ok : Extracted.SandboxControllerCore.effect.effect_succeeded_check tw26.core.coreWorld wcF4 = ok true :=
    effect_succeeded_eval hM26 hD26 wcF4 (by simp [denyAllCmd]) (wlOk 40#u64 11#u64) rfl 11#u64 rfl
  rcases eval_sched_stop_vm_ok hM26 hD26 (by simp [wv26, SmallView])
      1#u64 2#u64 2#u64 wRecKillCl wOpKill (wPlKill vVm2 vSl2) wVm2Exec
      rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
      (by simp [wPlKill, hVVm2, listContains, u64Eqb])
      rfl hF4Ok rfl ⟨rfl, rfl, rfl⟩ rfl rfl with ⟨dSSt2, hSSt2, hMSSt2'⟩
  have hM27 : Matches dSSt2.next (wv27 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMSSt2'
  let tw27 : ConcreteTcbWorld Nat := { tw26 with core := { tw26.core with coreWorld := dSSt2.next } }
  have hs27 : WStep tw26 tw27 := ConcreteTcbStep.schedulerStep tw26 (.StopVm 1#u64 2#u64 2#u64) dSSt2 rfl hSSt2
  -- M28: Stop2 (exited = true)
  have hD27 : DenyAllView (wv27 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv27]) (by simp [wv27]) (by simp [wv27]) (by simp [wv27])
  rcases eval_dispatch_stop_ok hM27 hD27 (by simp [wv27, SmallView])
      (we wcSt2) (by simp [denyAllEff, denyAllCmd]) rfl 1#u64 5#u64 2#u64 2#u64 rfl rfl with ⟨dDSt2, hDSt2, hMDSt2'⟩
  have hM28a : Matches dDSt2.next (wv28a vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMDSt2'
  let tw28a : ConcreteTcbWorld Nat := { tw27 with core := { tw27.core with coreWorld := dDSt2.next, handoff := none } }
  have hs28a : WStep tw27 tw28a := ConcreteTcbStep.effectStep tw27 (.Dispatch (we wcSt2)) dDSt2 none
    rfl hDSt2 (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM28a 1#u64 wRecKillCl (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  rcases eval_worker_stop_revoking_ok hM28a (w_deny_of_all (by simp [wv28a]) (by simp [wv28a]) (by simp [wv28a]) (by simp [wv28a]))
      (by simp [wv28a, SmallView])
      1#u64 5#u64 2#u64 2#u64 0#u64 wRecKillCl wVm2Exec (wIdx2 vSn1 vVm2 vSl2) (wl 40#u64)
      rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl
      (by simp [wIdx2, hVVm2, listContains, u64Eqb])
      rfl rfl rfl rfl with ⟨dWSt2, hWSt2, hMWSt2'⟩
  have hM28b : Matches dWSt2.next (wv28b vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMWSt2'
  let tw28b : ConcreteTcbWorld Nat := { tw28a with core := { tw28a.core with coreWorld := dWSt2.next } }
  have hs28b : WStep tw28a tw28b := ConcreteTcbStep.workerStopVm tw28a (we wcSt2) 5#u64 2#u64 2#u64 dWSt2 true
    rfl (by rw [hSb]) hWSt2 rfl
  rcases eval_receipt_succeeded_ok hM28b (w_deny_of_all (by simp [wv28b]) (by simp [wv28b]) (by simp [wv28b]) (by simp [wv28b]))
      (by simp [wv28b, SmallView]) (we wcSt2) (by simp [denyAllEff, denyAllCmd]) 12#u64 rfl rfl (wl 40#u64) rfl rfl
      (eval_cmd_res_present_stop hM28b 1#u64 5#u64 2#u64 2#u64 wVm2St rfl rfl rfl rfl)
      (fun _ _ _ _ h => by cases h) (w_nre_of_check (by simp [wv28b])) with ⟨dRSt2, hRSt2, hMRSt2'⟩
  have hM28 : Matches dRSt2.next (wv28 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMRSt2'
  let tw28 : ConcreteTcbWorld Nat := { tw28b with core := { tw28b.core with coreWorld := dRSt2.next, handoff := none } }
  have hs28c : WStep tw28b tw28 := ConcreteTcbStep.effectStep tw28b (.Receipt (we wcSt2) (.Succeeded 12#u64)) dRSt2 none
    rfl hRSt2 (by rw [hSb]; exact eval_current_capture_none_of_not_pause hM28 1#u64 wRecKillCl (fun op h => by cases h; exact Or.inl (fun he => by cases he)))
  -- M29: publishDestroyed
  have hD28 : DenyAllView (wv28 vSn1 vVm2 vSl2 vStop2 vClose2) := w_deny_of_all (by simp [wv28]) (by simp [wv28]) (by simp [wv28]) (by simp [wv28])
  have hStop2 : Extracted.SandboxControllerCore.publication.vm_has_stop_receipt tw28.core.coreWorld 1#u64 2#u64 2#u64 = ok true :=
    pub_vm_has_stop_receipt_ok hM28 hD28 1#u64 2#u64 2#u64 0 (by simp [wv28])
      (fun j hj => absurd hj (Nat.not_lt_zero _))
      (w_stop_cand_true hM28 hD28 1#u64 5#u64 2#u64 2#u64 (wlOk 40#u64 12#u64) 12#u64 rfl rfl rfl)
  have hStop1 : Extracted.SandboxControllerCore.publication.vm_has_stop_receipt tw28.core.coreWorld 1#u64 1#u64 1#u64 = ok true :=
    pub_vm_has_stop_receipt_ok hM28 hD28 1#u64 1#u64 1#u64 9 (by simp [wv28])
      (fun j hj => by
        have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact w_stop_cand_false hM28 1#u64 1#u64 1#u64 _ (by simp [wv28]))
      (w_stop_cand_true hM28 hD28 1#u64 2#u64 1#u64 1#u64 (wlOk 10#u64 5#u64) 5#u64 rfl rfl rfl)
  have hF4Ok2 : Extracted.SandboxControllerCore.effect.effect_succeeded_check tw28.core.coreWorld wcF4 = ok true :=
    effect_succeeded_eval hM28 hD28 wcF4 (by simp [denyAllCmd]) (wlOk 40#u64 11#u64) rfl 11#u64 rfl
  rcases eval_pub_destroyed_ok hM28 hD28 (by simp [wv28, SmallView]) (w_nre_of_check (by simp [wv28]))
      1#u64 wRecKillCl wOpKill wOpLedKill (wIdx2 vSn1 vVm2 vSl2)
      rfl rfl rfl rfl rfl (by simp [denyAllAuth, wRecKillCl]) (by simp [denyAllAuth, wRecKillCl])
      rfl hF4Ok2 rfl
      (fun vi hv => by
        simp [wIdx2, hVVm2] at hv
        rcases hv with rfl | rfl
        · exact ⟨wVm2St, rfl, Or.inl rfl⟩
        · exact ⟨wVm1St, rfl, Or.inl rfl⟩)
      (fun vi hv => by
        simp [wIdx2, hVVm2] at hv
        rcases hv with rfl | rfl
        · exact ⟨wVm2St, rfl, hStop2⟩
        · exact ⟨wVm1St, rfl, hStop1⟩)
      (fun si hs => by
        simp [wIdx2, hVSl2] at hs
        rcases hs with rfl | rfl
        · exact ⟨wSl2Cfg, rfl, rfl⟩
        · exact ⟨wSl1Off, rfl, rfl⟩)
      (fun ei he _ => by
        simp [wv28] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact ⟨.Committed, rfl, Or.inl rfl⟩
          | exact ⟨_, rfl, Or.inr ⟨_, rfl⟩⟩)
      rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ _ h => by cases h) with ⟨dPubD, hPubD, hMPubD'⟩
  have hM29 : Matches dPubD.next (wv29 vSn1 vVm2 vSl2 vStop2 vClose2) := w_mcast hMPubD'
  let tw29 : ConcreteTcbWorld Nat :=
    { tw28 with core := { tw28.core with coreWorld := dPubD.next, record := wRecDest, sessionPhase := .Cleaned } }
  have hs29 : WStep tw28 tw29 := ConcreteTcbStep.publishDestroyed tw28 dPubD wRecDest
    rfl (by rw [hSb]; exact hPubD) (by rw [hSb]; exact sb_get_of_matches hM29 1#u64 wRecDest rfl)
  -- M30: releasePin (1 → 0) → retireSettleMaterial [S-C5!]
  let tw30a : ConcreteTcbWorld Nat := { tw29 with core := { tw29.core with openPins := 0 } }
  have hs30a : WStep tw29 tw30a := ConcreteTcbStep.releasePin tw29 0 rfl hOp
  let twFinal : ConcreteTcbWorld Nat :=
    { tw30a with
      core :=
        { tw30a.core with
          materialPhase := .Settled
          openPins := 0
          retirement := some (.Settled wRetirementPlan wRetirementSettlement)
          materialRelease := wReleaseFacts } }
  have hs30b : WStep tw30a twFinal := ConcreteTcbStep.retireSettleMaterial tw30a
    wReleaseFacts true true wRetirementPlan wRetirementSettlement 101 true rfl
    (by dsimp only [tw30a, tw29]; simp [Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.closure.permits_terminal_retirement,
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.release.complete,
      wReleaseFacts, toSvcRecord, wRecDest, wRecKillCl, wRecKill, wRecP2, wRecRun2, wRecPr, wRecSt, wRecPd, wRecF1, wRecP1, wRec0,
      sandbox_controller_core.model.Phase.Insts.CoreCmpPartialEqPhase.eq,
      toSvcPhase, core.option.Option.is_some,
      read_discriminant, bind_tc_ok]) rfl
  have hStar : WStar tw20 twFinal :=
    w_star_trans (w_step_trans hs21) <|
    w_star_trans (w_step_trans hs22) <|
    w_star_trans (w_step_trans hs23) <|
    w_star_trans (w_step_trans hs24a) <| w_star_trans (w_step_trans hs24b) <|
    w_star_trans (w_step_trans hs24c) <| w_star_trans (w_step_trans hs24d) <|
    w_star_trans (w_step_trans hs25) <|
    w_star_trans (w_step_trans hs26a) <| w_star_trans (w_step_trans hs26b) <| w_star_trans (w_step_trans hs26c) <|
    w_star_trans (w_step_trans hs27) <|
    w_star_trans (w_step_trans hs28a) <| w_star_trans (w_step_trans hs28b) <| w_star_trans (w_step_trans hs28c) <|
    w_star_trans (w_step_trans hs29) <|
    w_star_trans (w_step_trans hs30a) (w_step_trans hs30b)
  exact ⟨twFinal, hStar, hDd, hSd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hUn, rfl, rfl⟩

private theorem w_full_lifecycle_trace :
    ∃ twFinal : ConcreteTcbWorld Nat,
      WInv wInit ∧
      WStar wInit twFinal ∧
      WInv twFinal ∧
      twFinal.core.dataDigest = 42 ∧
      twFinal.core.sealedDigest = some 42 ∧
      twFinal.core.record.phase = .Destroyed ∧
      twFinal.core.record.terminal = true ∧
      twFinal.core.promote.state = .Settled ∧
      twFinal.core.openPins = 0 ∧
      twFinal.core.materialPhase = .Settled ∧
      twFinal.core.centerVersion = 3 ∧
      twFinal.core.durableVersion = 3 ∧
      twFinal.durableSqlWorld = 3 ∧
      twFinal.unreapedPhysicalVms = [] ∧
      twFinal.core.crashed = false ∧
      twFinal.core.centerFenced = false := by
  have hInv0 := wInit_inv
  rcases w_trace_part1 with
    ⟨vSn1, tw11, hVSn1, hM11, hS1, hSb1, hRec1, hHo1, hPr1, hCl1, hDr1, hRd1, hLp1,
     hOp1, hMp1, hSa1, hSp1, hCv1, hCf1, hDv1, hCr1, hEe1, hUe1, hDd1, hSd1, hUn1, hSq1, hAw1⟩
  rcases w_trace_part2 vSn1 hVSn1 tw11 hM11
      hSb1 hRec1 hHo1 hPr1 hCl1 hDr1 hRd1 hLp1 hOp1 hMp1 hSa1 hSp1 hCv1 hCf1 hDv1 hCr1
      hEe1 hUe1 hDd1 hSd1 hUn1 hSq1 hAw1 with
    ⟨vVm2, vSl2, vStop2, vClose2, tw20, hVVm2, hVSl2, hVStop2, hVClose2, hM20, hS2,
     hSb2, hRec2, hHo2, hPr2, hCl2, hDr2, hRd2, hLp2, hOp2, hMp2, hSa2, hSp2, hCv2, hCf2,
     hDv2, hCr2, hEe2, hUe2, hDd2, hSd2, hUn2, hSq2, hAw2⟩
  rcases w_trace_part3 vSn1 hVSn1 vVm2 hVVm2 vSl2 hVSl2 vStop2 hVStop2 vClose2 hVClose2 tw20 hM20
      hSb2 hRec2 hHo2 hPr2 hCl2 hDr2 hRd2 hLp2 hOp2 hMp2 hSa2 hSp2 hCv2 hCf2 hDv2 hCr2
      hEe2 hUe2 hDd2 hSd2 hUn2 hSq2 hAw2 with
    ⟨twFinal, hS3, hDdF, hSdF, hPhF, hTermF, hPromF, hPinsF, hMatF, hCvF, hDvF, hSqF, hUnF, hCrF, hCfF⟩
  have hStar : WStar wInit twFinal := w_star_trans hS1 (w_star_trans hS2 hS3)
  have hInvFinal : WInv twFinal :=
    (v9_end_to_end_with_tcb_boundaries_ok
      (S := Nat) (W := Nat) (B := Nat → Nat)
      (captureSnapshot := witnessCaptureSnapshot) (sealedDigestRel := witnessSealedDigest)
      (loadedExecuting := witnessLoadedExec) (stopReceipt := witnessStopReceipt)
      (deleteMaterial := witnessDeleteMaterial) (activated := witnessActivated)
      (cas := witnessCas) (redisCommitted := witnessRedisCommitted) (redisDurable := witnessRedisDurable)
      (holdsLease := witnessHoldsLease) (sqliteCommit := witnessSqliteCommit)
      (sqlitePersisted := witnessSqlitePersisted)
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch)).2.2.1 wInit twFinal hInv0 hStar |>.1
  exact ⟨twFinal, hInv0, hStar, hInvFinal, hDdF, hSdF, hPhF, hTermF, hPromF, hPinsF, hMatF,
    hCvF, hDvF, hSqF, hUnF, hCrF, hCfF⟩

end ReachabilityWitness

/-- Closed witness showing the combined VeriNest refinement model and all 12 external TCB
boundary contracts are jointly consistent, non-vacuous, and full-lifecycle reachable (for
bounded transition-state convergence out of `Pausing` and `Frozen`, see
`LC_BoundedConvergence` in `LifecycleKernel`). -/
@[qedup.property id := "v9_end_to_end_reachability_witness",
  uses := [
    "prop:system_composition_v9#v9_system_composition_master",
    "prop:cross_service_liveness::cross_service_liveness#cross_service_liveness_master",
    "prop:system_refinement#v9_refinement_abstraction_sound",
    "prop:system_refinement#v9_refinement_core_step_simulates_kernel",
    "unit:center_core::transitions#unload_outcome_lifetime_valid_unloaded_iff",
    "unit:center_core::transitions#permits_resume_admission_guards",
    "unit:center_store::ledger#permits_commit_start_blocks_fenced",
    "unit:center_store::authority#recover_lifts_fence_requires_reaffirm",
    "unit:controller_core::pause_commit#capture_handoff_may_stop_iff",
    "unit:controller_core::promote#begin_promote_pin_winner_spec",
    "unit:controller_core::promote#begin_promote_mode1_apply_spec",
    "unit:controller_core::promote#commit_promote_mode1_spec",
    "unit:controller_core::promote#decide_promote_delete_mode2_winner_iff",
    "unit:controller_core::promote#settle_promote_delete_winner_spec",
    "unit:controller_core::promote#recover_promote_after_crash_exhaustive",
    "unit:controller_core::promote#winner_recoverable_before_or_after_crash",
    "unit:controller_service::data_drain#decide_pre_freeze_drain_iff",
    "unit:controller_service::full_capture#row_ready_for_unloaded_iff",
    "unit:controller_service::restore_claim#permits_resume_claim_iff",
    "unit:controller_service::restore_claim#decide_activation_claim_records_first_activation",
    "unit:controller_service::retirement#permits_terminal_retirement_iff",
    "unit:sandbox_runtime::restore_lineage#load_request_paused_only_iff"
  ],
  stack := "pure_lean"]
def V9EndToEndReachabilityWitness : Prop :=
  V9EndToEndWithTcbBoundaries ∧
  (∃ twFinal : ConcreteTcbWorld Nat,
    WInv wInit ∧
    WStar wInit twFinal ∧
    WInv twFinal ∧
    twFinal.core.dataDigest = 42 ∧
    twFinal.core.sealedDigest = some 42 ∧
    twFinal.core.record.phase = .Destroyed ∧
    twFinal.core.record.terminal = true ∧
    twFinal.core.promote.state = .Settled ∧
    twFinal.core.openPins = 0 ∧
    twFinal.core.materialPhase = .Settled ∧
    twFinal.core.centerVersion = 3 ∧
    twFinal.core.durableVersion = 3 ∧
    twFinal.durableSqlWorld = 3 ∧
    twFinal.unreapedPhysicalVms = [] ∧
    twFinal.core.crashed = false ∧
    twFinal.core.centerFenced = false) ∧
  (∃ (s₀ sEnd : Mode2State (Nat → Nat)),
    s₀.unauthorizedAccessLog = [] ∧
    s₀.symlinkEscapeLog = [] ∧
    Mode2Star
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s₀ sEnd ∧
    Mode2StarPreserving 2
      (canAccessFs := witnessCanAccessFs) (canSignalPid := witnessCanSignalPid)
      (writeBranch := witnessWriteBranch) (readBranch := witnessReadBranch) s₀ sEnd ∧
    sEnd.activeBranches 1 = true ∧
    sEnd.activeBranches 2 = false ∧
    witnessReadBranch sEnd.fsState 1 = 99 ∧
    witnessReadBranch sEnd.fsState 2 = 0 ∧
    sEnd.unauthorizedAccessLog = [] ∧
    sEnd.symlinkEscapeLog = [])

@[qedup.proof of := V9EndToEndReachabilityWitness]
theorem v9_end_to_end_reachability_witness_ok : V9EndToEndReachabilityWitness :=
  ⟨v9_end_to_end_with_tcb_boundaries_ok, w_full_lifecycle_trace, mode2_witness_trace⟩

end Proofs.Properties.EndToEndTcbEnvelope
