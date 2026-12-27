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
`Promote`, Mode 2 isolation (`Proofs.Properties.Mode2Operational`), and stuttering refinement
kernel (`SystemCompositionV9` + `SystemRefinement`, covering all 35 `ConcreteCoreStep`
transitions across all 7 top-level `sandbox_controller_core` dispatchers) to ONLY the **12 pure
external OS/VMM/DB/crypto primitive contracts** (10 Mode 1 + 2 Mode 2, 0 Rust placeholders).

`ConcreteTcbWorld (S W : Type)` tracks only physically observable external state:
- `unreapedPhysicalVms : List Nat` (projected directly into `tcbAbstractState.activeVms`)
- `redisState : S` (passed directly to `RedisCasAtomicContract`'s `cas` and read on `recover`
  with `RedisDurabilityContract`)
- `durableSqlWorld : W` (committed on every `CoreWorld`-mutating step except `crash`, decoded
  via `decodeSql : W → CoreWorld`, and reloaded directly on `recover` with zero circular premise)
- `authorizedWriter : Nat` (gates version commits via `WriterLeaseFlockContract`)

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

/-! ## Ghost-Free TCB-Instrumented Concrete State & Physical VM Projection -/

/-- Ghost-free concrete world extending `ConcreteWorld` only with physically observable external
state: unreaped VM processes, live Redis CAS state, durable SQLite world state, and the
flock-authorized writer ID. -/
structure ConcreteTcbWorld (S W : Type) where
  core : ConcreteWorld
  unreapedPhysicalVms : List Nat
  redisState : S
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
def tcbAbstractState {S W : Type} (loadedExecuting : Nat → Bool) (tw : ConcreteTcbWorld S W) :
    KernelState :=
  { abstractState tw.core with
    activeVms := physicalExecutingVmsFor loadedExecuting tw.core.coreWorld tw.core.sandboxId ++
      tw.unreapedPhysicalVms }

/-- When `Sc3LoadPausedInactiveContract` holds and no physical VM is unreaped,
`tcbAbstractState` agrees identically with `abstractState`. -/
theorem tcbAbstractState_eq_abstractState {S W : Type}
    {loadedExecuting : Nat → Bool} [Sc3LoadPausedInactiveContract loadedExecuting]
    (tw : ConcreteTcbWorld S W) (hClean : tw.unreapedPhysicalVms = []) :
    tcbAbstractState loadedExecuting tw = abstractState tw.core := by
  have hPhys := physicalExecutingVmsFor_eq_executingVmsFor
    (loadedExecuting := loadedExecuting) tw.core.coreWorld tw.core.sandboxId
  dsimp only [tcbAbstractState, abstractState]
  rw [hPhys, hClean, List.append_nil]

/-- Ghost-free TCB-strengthened concrete safety invariant binding `ConcreteInv` to all external
OS/VMM/DB guarantees (`S-C1`, `S-C2`, clean physical VM set, Redis CAS state & durability across
crashes, `flock` lease ownership, and SQLite WAL persistence with exact `decodeSql` agreement). -/
def ConcreteTcbInv {S W : Type}
    (decodeSql : W → CoreWorld)
    (readRedis : S → Nat)
    (sealedDigestRel : Nat → Nat → Prop)
    (redisDurable : Nat → Prop)
    (holdsLease : Nat → Prop)
    (sqlitePersisted : W → Prop)
    (tw : ConcreteTcbWorld S W) : Prop :=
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
  -- Redis CAS state tracks the durable version across crashes
  readRedis tw.redisState = tw.core.durableVersion ∧
  -- Redis durability: every positive durable version survives crash-restart
  (tw.core.durableVersion > 0 → redisDurable tw.core.durableVersion) ∧
  -- WriterLease flock: single authorized writer holds the lock
  holdsLease tw.authorizedWriter ∧
  -- SQLite WAL ACID: local controller world state is durably persisted and matches pre-crash state
  sqlitePersisted tw.durableSqlWorld ∧
  (tw.core.crashed = false → decodeSql tw.durableSqlWorld = tw.core.coreWorld) ∧
  (tw.core.crashed = true →
    { decodeSql tw.durableSqlWorld with controller_up := false } = tw.core.coreWorld)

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
`@[qedup.boundary]` primitive contracts plus Mode 2 `PromoteDiff` admission. -/
inductive ConcreteTcbStep
    {S W B : Type}
    {decodeSql : W → CoreWorld}
    {readRedis : S → Nat}
    {readBranch : B → Nat → Nat}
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
  | writeData (tw : ConcreteTcbWorld S W) (vm : CoreVmId) (newDigest : Nat) :
      tw.core.crashed = false →
      tw.core.record.phase = .Running →
      executingVmsFor tw.core.coreWorld tw.core.sandboxId = [vm.val] →
      ConcreteTcbStep tw { tw with core := { tw.core with dataDigest := newDigest } }

  | requestPause (tw : ConcreteTcbWorld S W) (req : CorePauseRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Pause req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId nextRec = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              routesDropped := false
              sessionPhase := .Unloading }
          durableSqlWorld := sqlAfter }

  | requestCompensatePause (tw : ConcreteTcbWorld S W) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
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
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | requestCompensateNonPause (tw : ConcreteTcbWorld S W) (req : CoreCompensationRequest)
      (op : CoreOperation) (dec : CoreRequestDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      tw.core.record.current_operation = some op →
      op.kind ≠ .Pause →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Compensate req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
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
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              loadPaused := !resumeVm
              sessionPhase := if terminating then .Terminating else .Resuming }
          durableSqlWorld := sqlAfter }

  | requestKill (tw : ConcreteTcbWorld S W) (req : CoreKillRequest) (dec : CoreRequestDecision)
      (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      req.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.request.handle tw.core.coreWorld (.Kill req) =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := none
              sessionPhase := .Terminating }
          durableSqlWorld := sqlAfter }

  | schedulerStep (tw : ConcreteTcbWorld S W) (input : CoreSchedulerInput)
      (dec : CoreRequestDecision) (sqlAfter : W) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.scheduler.handle_scheduler tw.core.coreWorld input =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | effectStep (tw : ConcreteTcbWorld S W) (input : CoreEffectInput) (dec : CoreEffectDecision)
      (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.effect.handle_effect tw.core.coreWorld input =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId tw.core.record = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next, handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | workerInstallFence (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep : Std.U64) (term : Bool)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .InstallFence tw.core.sandboxId ep term →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next, record := nextRec }
          durableSqlWorld := sqlAfter }

  -- S-C3 load-bearing: `physicalExecutingVmsFor loadedExecuting` excludes `VmStatus.Prepared`
  | workerPrepareVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (src : Option CoreRestoreSource)
      (dec : CoreWorkerDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .PrepareVm tw.core.sandboxId ep gen vm slot src →
      (tw.core.record.phase = .Starting → tw.core.claim.activation = none) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next, record := nextRec }
          durableSqlWorld := sqlAfter }

  | workerConfigureNetwork (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (slot : CoreNetSlotId) (policy : CoreNetworkPolicy)
      (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .ConfigureNetwork tw.core.sandboxId ep gen vm slot policy →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerApplyFilePolicy (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (ws : CoreFsId) (policy : CoreFilePolicyRef) (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .ApplyFilePolicy tw.core.sandboxId ep gen ws policy →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerFreezeVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .FreezeVm tw.core.sandboxId ep gen vm →
      (tw.core.record.phase = .Pausing → tw.core.handoff.bind (·.original_continuation) = none) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerSealSnapshot (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (ws : CoreFsId) (snap : CoreSnapshotId) (man : CoreManifestRef)
      (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .SealSnapshot tw.core.sandboxId ep gen vm ws snap man →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | workerCommitSnapshot (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (snap : CoreSnapshotId) (man : CoreManifestRef) (dec : CoreWorkerDecision)
      (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .CommitSnapshot tw.core.sandboxId ep gen snap man →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId tw.core.record = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next, handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  -- S-C2 & S-C6 load-bearing: `restoredDigest` matches `dataDigest` via S-C2;
  -- `vmOther` matches `newVm.val` via S-C6 (otherwise remains in `unreapedPhysicalVms`).
  | workerActivateResumeVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (newVm : CoreVmId) (dec : CoreWorkerDecision)
      (capSrc : CoreRestoreSource) (restoredDigest : Nat) (vmOther : Nat)
      (action : SvcWorkAction) (s : SvcSandboxId) (e g : Std.U64) (sqlAfter : W) :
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
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              claim := { tw.core.claim with activation := some action }
              dataDigest := restoredDigest }
          unreapedPhysicalVms :=
            if vmOther = newVm.val then tw.unreapedPhysicalVms
            else vmOther :: tw.unreapedPhysicalVms
          durableSqlWorld := sqlAfter }

  | workerActivateContinueVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (sqlAfter : W) :
      tw.core.crashed = false →
      tw.core.record.phase = .Pausing →
      id.logical.command = .ActivateVm tw.core.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  -- S-C4 load-bearing: `exited = false` leaves `vm.val` in `unreapedPhysicalVms`.
  | workerStopVm (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (ep gen : Std.U64)
      (vm : CoreVmId) (dec : CoreWorkerDecision) (exited : Bool) (sqlAfter : W) :
      tw.core.crashed = false →
      id.logical.command = .StopVm tw.core.sandboxId ep gen vm →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      stopReceipt vm.val exited →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          unreapedPhysicalVms :=
            if exited then tw.unreapedPhysicalVms else vm.val :: tw.unreapedPhysicalVms
          durableSqlWorld := sqlAfter }

  | workerCleanup (tw : ConcreteTcbWorld S W) (id : CoreEffectId) (dec : CoreWorkerDecision)
      (sqlAfter : W) :
      tw.core.crashed = false →
      ((∃ ep gen vm slot, id.logical.command = .AbortPrepare tw.core.sandboxId ep gen vm slot) ∨
       (∃ gen vm, id.logical.command = .CleanupVm tw.core.sandboxId gen vm) ∨
       (∃ gen slot, id.logical.command = .CleanupSlot tw.core.sandboxId gen slot)) →
      Extracted.SandboxControllerCore.worker.handle_worker tw.core.coreWorld id =
        ok (core.result.Result.Ok dec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with coreWorld := dec.next }
          durableSqlWorld := sqlAfter }

  | prepareOriginalContinue (tw : ConcreteTcbWorld S W) (id : CoreOriginalContinueIdentity)
      (receipt : CoreCaptureWorkEndReceipt) (dec : CoreCaptureDecision)
      (nextRec : CoreSandboxRecord) (nextHandoff : Option CoreCaptureHandoff) (sqlAfter : W) :
      tw.core.crashed = false →
      id.key.sandbox = tw.core.sandboxId →
      Extracted.SandboxControllerCore.capture.continuation.prepare_original_continue
        tw.core.coreWorld id receipt = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      Extracted.SandboxControllerCore.transition.current_capture
        dec.next tw.core.sandboxId nextRec = ok nextHandoff →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff }
          durableSqlWorld := sqlAfter }

  | publishOriginalContinued (tw : ConcreteTcbWorld S W) (id : CoreOriginalContinueIdentity)
      (dec : CoreCaptureDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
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
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              routesDropped := false
              sessionPhase := .Running }
          durableSqlWorld := sqlAfter }

  -- S-C1, S-C2, Redis CAS (on `tw.redisState`), Redis Durability, WriterLease flock, and SQLite ACID load-bearing
  | publishPaused (tw : ConcreteTcbWorld S W) (vm : CoreVmId) (source : CoreRestoreSource)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord)
      (nextHandoff : Option CoreCaptureHandoff)
      (watchesOk branchesOk hostOk ctxOk branchesStillOk : Bool)
      (leaseSc : Option Std.Usize) (opId : SvcOperationId) (svcPlan : SvcOperationPlan)
      (facts : CenterUnloadedFacts) (ps pm psd acc nowMs : Std.U64)
      (redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W) :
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
      cas tw.redisState tw.core.centerVersion nextVer redisAfter = true →
      readRedis redisAfter = nextVer →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              handoff := nextHandoff
              claim := { tw.core.claim with activation := none, material_use := true }
              routesDropped := watchesOk
              materialPhase := .Held
              openPins := tw.core.openPins + 1
              successorAdopted := false
              sessionPhase := .Unloaded
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0
              unloadedEndAtMs := facts.end_at_ms
              sealedDigest := some tw.core.dataDigest }
          redisState := redisAfter
          durableSqlWorld := sqlAfter }

  | publishRunning (tw : ConcreteTcbWorld S W) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Running tw.core.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Running }
          durableSqlWorld := sqlAfter }

  | publishDestroyed (tw : ConcreteTcbWorld S W) (dec : CorePublicationDecision)
      (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Destroyed tw.core.sandboxId) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Cleaned }
          durableSqlWorld := sqlAfter }

  | publishFailure (tw : ConcreteTcbWorld S W) (fk : CoreFailureKind)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord) (sqlAfter : W) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.publication.handle_publication
        tw.core.coreWorld (.Failed tw.core.sandboxId fk) = ok (core.result.Result.Ok dec) →
      Extracted.SandboxControllerCore.store.Store.get
        Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
        dec.next.sandboxes tw.core.sandboxId = ok (some nextRec) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              record := nextRec
              sessionPhase := .Cleaned }
          durableSqlWorld := sqlAfter }

  | adoptSuccessor (tw : ConcreteTcbWorld S W) :
      tw.core.crashed = false →
      tw.core.record.phase = .Running →
      ConcreteTcbStep tw { tw with core := { tw.core with successorAdopted := true } }

  | releasePin (tw : ConcreteTcbWorld S W) (n : Nat) :
      tw.core.crashed = false →
      tw.core.openPins = n + 1 →
      ConcreteTcbStep tw { tw with core := { tw.core with openPins := n } }

  -- S-C5 load-bearing: `cap` is bound directly to `durable_snapshot` and `deleteMaterial`
  -- witnessing `pinsClosed = true` gates `permits_terminal_retirement` (and `openPins = 0`).
  | retireSettleMaterial (tw : ConcreteTcbWorld S W)
      (facts : SvcMaterialReleaseFacts) (restored writerAndCleanupClosed : Bool)
      (pinsClosed : Bool) :
      tw.core.crashed = false →
      (pinsClosed = true →
        Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.closure.permits_terminal_retirement
          facts restored (toSvcRecord tw.core.record) writerAndCleanupClosed
          (decide (tw.core.openPins = 0)) = ok true) →
      deleteMaterial
        (match tw.core.record.durable_snapshot with | some rs => rs.snapshot.val | none => 0)
        pinsClosed →
      ConcreteTcbStep tw
        { tw with
          core := { tw.core with materialPhase := .Settled } }

  -- On crash, `durableSqlWorld` and `redisState` remain intact holding the last committed state.
  | crash (tw : ConcreteTcbWorld S W) (dec : CoreRuntimeDecision) :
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
              routesDropped := false } }

  -- SQLite ACID & Redis Durability load-bearing: reloads `{ decodeSql tw.durableSqlWorld with
  -- controller_up := false }` directly (no circular premise), commits the recovered world via
  -- `sqliteCommit`, and restores `centerVersion` from `readRedis tw.redisState` + `redisDurable`.
  | recover (tw : ConcreteTcbWorld S W) (dec : CoreRuntimeDecision)
      (restoredVer : Nat) (reconnected readOk reaffirmed : Bool)
      (recAction : CorePromoteRecoveryAction) (sqlAfter : W) :
      tw.core.crashed = true →
      Extracted.SandboxControllerCore.recovery_monitor.handle_runtime
        { decodeSql tw.durableSqlWorld with controller_up := false } .Recover =
        ok (core.result.Result.Ok dec) →
      Extracted.SandproofCenterStore.authority.recover_lifts_fence
        reconnected readOk reaffirmed = ok true →
      Extracted.SandboxControllerCore.promote.recover_promote_after_crash tw.core.promote =
        ok recAction →
      (redisDurable tw.core.durableVersion → restoredVer = readRedis tw.redisState) →
      (tw.core.durableVersion = 0 → restoredVer = 0) →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = dec.next →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              coreWorld := dec.next
              crashed := false
              centerFenced := !reaffirmed
              centerVersion := restoredVer
              routesDropped := match tw.core.record.phase with | .Paused => true | _ => false }
          durableSqlWorld := sqlAfter }

  | promotePinWinner (tw : ConcreteTcbWorld S W) (branchId snapId : Std.U64)
      (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      tw.core.record.phase ≠ .Pausing →
      tw.core.record.phase ≠ .Revoking →
      tw.core.record.phase ≠ .Destroyed →
      tw.core.promote.state = .Idle →
      Extracted.SandboxControllerCore.promote.begin_promote_pin_winner
        tw.core.promote branchId snapId = ok (core.result.Result.Ok nextProm) →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

  | promoteApplyMode1 (tw : ConcreteTcbWorld S W) (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      tw.core.record.phase ≠ .Pausing →
      tw.core.record.phase ≠ .Revoking →
      tw.core.record.phase ≠ .Destroyed →
      tw.core.promote.state = .WinnerPinned →
      Extracted.SandboxControllerCore.promote.begin_promote_mode1_apply
        tw.core.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

  -- Redis CAS (on `tw.redisState`), Redis Durability, WriterLease flock, SQLite ACID,
  -- Mode 2 winner digest, and `PromoteDiff` admission load-bearing.
  | promoteCommitMode1 (tw : ConcreteTcbWorld S W) (mode1Ver : Std.U64)
      (nextProm : CorePromoteRecord)
      (redisAfter : S) (nextVer writerId : Nat) (sqlAfter : W)
      (mode2State : Mode2State B)
      (isAbs hasParent isSym isHard isSpec : Bool)
      (entryBytes cumBytes maxBytes entryCount maxEntries : Std.U64) :
      tw.core.crashed = false →
      tw.core.record.phase ≠ .Pausing →
      tw.core.record.phase ≠ .Revoking →
      tw.core.record.phase ≠ .Destroyed →
      tw.core.promote.state = .Mode1Applying →
      Extracted.SandproofCenterStore.store.permits_commit_start tw.core.centerFenced =
        ok (core.result.Result.Ok ()) →
      Extracted.SandboxControllerCore.promote.commit_promote_mode1
        tw.core.promote mode1Ver = ok (core.result.Result.Ok nextProm) →
      cas tw.redisState tw.core.centerVersion nextVer redisAfter = true →
      readRedis redisAfter = nextVer →
      redisCommitted nextVer →
      holdsLease writerId →
      sqliteCommit tw.durableSqlWorld sqlAfter = true →
      decodeSql sqlAfter = tw.core.coreWorld →
      mode2State.unauthorizedAccessLog = [] ∧ mode2State.symlinkEscapeLog = [] →
      Extracted.SandproofProtocol.lifecycle.promote_diff.decide_promote_diff_entry
        isAbs hasParent isSym isHard isSpec
        entryBytes cumBytes maxBytes entryCount maxEntries =
        ok Extracted.SandproofProtocol.lifecycle.promote_diff.PromoteDiffEntryDecision.ApplyRegularOrDir →
      readBranch mode2State.fsState tw.core.promote.winner_branch_id.val = tw.core.dataDigest →
      ConcreteTcbStep tw
        { tw with
          core :=
            { tw.core with
              promote := nextProm
              centerVersion := if writerId = tw.authorizedWriter then nextVer else 0
              durableVersion := if writerId = tw.authorizedWriter then nextVer else 0 }
          redisState := redisAfter
          durableSqlWorld := sqlAfter }

  | promoteSettle (tw : ConcreteTcbWorld S W) (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      Extracted.SandboxControllerCore.promote.decide_promote_delete_mode2_winner
        tw.core.promote.state tw.core.promote.mode1_durable tw.core.promote.winner_pinned_mode2 =
        ok true →
      Extracted.SandboxControllerCore.promote.settle_promote_delete_winner
        tw.core.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

  | promoteAbortUncommitted (tw : ConcreteTcbWorld S W) (nextProm : CorePromoteRecord) :
      tw.core.crashed = false →
      tw.core.record.phase = .Destroyed →
      (tw.core.promote.state = .WinnerPinned ∨ tw.core.promote.state = .Mode1Applying) →
      tw.core.promote.mode1_durable = false →
      Extracted.SandboxControllerCore.promote.promote_record_idle = ok nextProm →
      ConcreteTcbStep tw { tw with core := { tw.core with promote := nextProm } }

/-- Reflexive-transitive multi-step execution closure of `ConcreteTcbStep`. -/
inductive ConcreteTcbStar
    {S W B : Type}
    {decodeSql : W → CoreWorld}
    {readRedis : S → Nat}
    {readBranch : B → Nat → Nat}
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
        (S := S) (W := W) (B := B)
        (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw tw₁ →
      ConcreteTcbStar
        (S := S) (W := W) (B := B)
        (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw₁ tw₂ →
      ConcreteTcbStar tw tw₂

/-- Transitivity of `ConcreteTcbStar`. -/
theorem concreteTcbStar_trans
    {S W B : Type}
    {decodeSql : W → CoreWorld}
    {readRedis : S → Nat}
    {readBranch : B → Nat → Nat}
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
      (S := S) (W := W) (B := B)
      (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₀ tw₁)
    (h2 : ConcreteTcbStar
      (S := S) (W := W) (B := B)
      (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw₁ tw₂) :
    ConcreteTcbStar
      (S := S) (W := W) (B := B)
      (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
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
    {S W B : Type}
    {decodeSql : W → CoreWorld}
    {readRedis : S → Nat}
    {readBranch : B → Nat → Nat}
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
      (S := S) (W := W) (B := B)
      (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
      (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
      (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
      (deleteMaterial := deleteMaterial) (activated := activated)
      (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
      (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
      tw tw') :
    ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw' ∧
    (KernelStep (tcbAbstractState loadedExecuting tw) (tcbAbstractState loadedExecuting tw') ∨
      tcbAbstractState loadedExecuting tw' = tcbAbstractState loadedExecuting tw) := by
  rcases hInv with ⟨hCoreInv, hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩
  have hGetRec := hCoreInv.1
  have hAbsEq : tcbAbstractState loadedExecuting tw = abstractState tw.core :=
    tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) tw hUnreaped
  cases hStep with
  | writeData vm newDigest hNotCrash hPhase hVms =>
    have hCoreStep := ConcreteCoreStep.writeData tw.core vm newDigest hNotCrash hPhase hVms
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    · intro rs hPh _ _
      rw [hPhase] at hPh
      rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestPause req dec nextRec nextHandoff sqlAfter hNotCrash hSb hReq hNextGet hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhPausing] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestCompensatePause req op dec nextRec nextHandoff sqlAfter hNotCrash hSb hCurOp hKind hReq hNextGet hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh hRs hDig; rw [hPhEq] at hPh; rw [hSnapEq] at hRs; exact hSc2 rs hPh hRs hDig
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestCompensateNonPause req op dec nextRec sqlAfter hNotCrash hSb hCurOp hNotPause hReq hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRev] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestResume req dec nextRec capSrc resumeReq targetSnap terminating hasUnloaded nodeReachable
      sampled endAt maxEnd nowMs opCount opsLimit resumeVm clockRt netEmpty sqlAfter
      hNotCrash hSb hSnap hClaim hAdm hLoad hReq hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs _ hRs hDig; rw [hSnapEq] at hRs; exact hSc2 rs (Or.inl hWasPaused) hRs hDig
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | requestKill req dec nextRec sqlAfter hNotCrash hSb hReq hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRev] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | schedulerStep input dec sqlAfter hNotCrash hSch hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.schedulerStep tw.core input dec hNotCrash hSch
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | effectStep input dec nextHandoff sqlAfter hNotCrash hEff hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.effectStep tw.core input dec nextHandoff hNotCrash hEff hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerInstallFence id ep term dec nextRec sqlAfter hNotCrash hCmd hWork hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh hRs hDig; rw [hPhEq] at hPh; rw [hSnapEq] at hRs; exact hSc2 rs hPh hRs hDig
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerPrepareVm id ep gen vm slot src dec nextRec sqlAfter hNotCrash hCmd hActIfSt hWork hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh hRs hDig; rw [hPhEq] at hPh; rw [hSnapEq] at hRs; exact hSc2 rs hPh hRs hDig
    · rw [hAbsEq]
      have hAbsEq' : tcbAbstractState loadedExecuting
          { tw with core := { tw.core with coreWorld := dec.next, record := nextRec }, durableSqlWorld := sqlAfter } =
          abstractState { tw.core with coreWorld := dec.next, record := nextRec } := by
        unfold tcbAbstractState abstractState
        dsimp only
        rw [hPhysEq, hUnreaped, List.append_nil]
      rw [hAbsEq']; exact hSim

  | workerConfigureNetwork id ep gen vm slot policy dec sqlAfter hNotCrash hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerConfigureNetwork tw.core id ep gen vm slot policy dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerApplyFilePolicy id ep gen ws policy dec sqlAfter hNotCrash hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerApplyFilePolicy tw.core id ep gen ws policy dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerFreezeVm id ep gen vm dec sqlAfter hNotCrash hCmd hNoOrig hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerFreezeVm tw.core id ep gen vm dec hNotCrash hCmd hNoOrig hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerSealSnapshot id ep gen vm ws snap man dec sqlAfter hNotCrash hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerSealSnapshot tw.core id ep gen vm ws snap man dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerCommitSnapshot id ep gen snap man dec nextHandoff sqlAfter hNotCrash hCmd hWork hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerCommitSnapshot tw.core id ep gen snap man dec nextHandoff
      hNotCrash hCmd hWork hNextCap
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerActivateResumeVm id ep gen newVm dec capSrc restoredDigest vmOther action s e g sqlAfter
      hNotCrash hPhase hSnap hCmd hActCmd hActDec hWork hReadSeal hActiv hOther hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped', hSc1, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs _ hRs _
      rw [hSnap] at hRs; cases hRs
      exact hReadSeal
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped')]; exact hSim

  | workerActivateContinueVm id ep gen vm dec sqlAfter hNotCrash hPhase hCmd hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerActivateContinueVm tw.core id ep gen vm dec hNotCrash hPhase hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | workerStopVm id ep gen vm dec exited sqlAfter hNotCrash hCmd hWork hStopRec hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hExited : exited = true :=
      Sc4ExactStopContract.stopped_implies_exited vm.val exited hStopRec
    have hCoreStep := ConcreteCoreStep.workerStopVm tw.core id ep gen vm dec hNotCrash hCmd hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hUnreaped' : (if exited then tw.unreapedPhysicalVms else vm.val :: tw.unreapedPhysicalVms) = [] := by
      simp [hExited, hUnreaped]
    refine ⟨⟨hCore', hUnreaped', hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped')]; exact hSim

  | workerCleanup id dec sqlAfter hNotCrash hCmdDisj hWork hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hCoreStep := ConcreteCoreStep.workerCleanup tw.core id dec hNotCrash hCmdDisj hWork
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | prepareOriginalContinue id receipt dec nextRec nextHandoff sqlAfter hNotCrash hSb hPrep hNextGet hNextCap hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhPausing] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishOriginalContinued id dec nextRec sqlAfter hNotCrash hSb hPub hLed hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRun] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishPaused vm source dec nextRec nextHandoff watchesOk branchesOk hostOk ctxOk branchesStillOk
      leaseSc opId svcPlan facts ps pm psd acc nowMs redisAfter nextVer writerId sqlAfter
      hNotCrash hCurVm hCommitStart hDrain hPub hNextGet hNextCap hRow hLife
      hCap hSeal hCas hReadAfter hRedis hLease hSql hDec =>
    have hNextVer : nextVer = tw.core.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard tw.redisState tw.core.centerVersion nextVer redisAfter hCas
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
      ⟨oldRec, _, vmId, _, _, _, _, updated, _, hOldGet, _, _, _, _, _, _, hOldCurVm,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUpdSnap, _, _, _, _, _, hPut⟩
    have hOldEq := env_get_some_unique _ tw.core.coreWorld.sandboxes tw.core.sandboxId oldRec tw.core.record
      hOldGet hGetRec
    have hVmEq : vmId = vm := Option.some.inj (hOldCurVm.symm.trans (hOldEq ▸ hCurVm))
    subst hVmEq
    have hCapPos : source.snapshot.val > 0 :=
      Sc1FreezeCaptureContract.single_quiesced_cut vmId.val source.snapshot.val tw.core.dataDigest hCap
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
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, ?_, ?_, ?_, ?_, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hNextSnap] at hRs; cases hRs; exact hCapPos
    · intro rs _ hRs _; rw [hNextSnap] at hRs; cases hRs; exact hSeal
    · dsimp only; simp only [hWrEq, ↓reduceIte]; exact hReadAfter
    · intro _; dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | publishRunning dec nextRec sqlAfter hNotCrash hPub hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhRun] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishDestroyed dec nextRec sqlAfter hNotCrash hPub hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhDes] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | publishFailure fk dec nextRec sqlAfter hNotCrash hPub hNextGet hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter := SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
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
    refine ⟨⟨hCore', hUnreaped, ?_, ?_, hRedRead, hRedDur, hLeaseAuth, hSqlAfter, fun _ => hDec, fun h => by rw [hNotCrash] at h; cases h⟩, ?_⟩
    · intro rs hRs; rw [hSnapEq] at hRs; exact hSc1 rs hRs
    · intro rs hPh _ _; rw [hPhDes] at hPh; rcases hPh with h1 | h1 <;> cases h1
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | adoptSuccessor hNotCrash hPhase =>
    have hCoreStep := ConcreteCoreStep.adoptSuccessor tw.core hNotCrash hPhase
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | releasePin n hNotCrash hPins =>
    have hCoreStep := ConcreteCoreStep.releasePin tw.core n hNotCrash hPins
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | retireSettleMaterial facts restored writerAndCleanupClosed pinsClosed
      hNotCrash hRetCond hDel =>
    have hPinsClosed : pinsClosed = true :=
      Sc5SafeDeletionContract.no_live_readers_on_delete
        (match tw.core.record.durable_snapshot with | some rs => rs.snapshot.val | none => 0)
        pinsClosed hDel
    have hRet := hRetCond hPinsClosed
    have hCoreStep := ConcreteCoreStep.retireSettleMaterial tw.core facts restored
      writerAndCleanupClosed hNotCrash hRet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | crash dec hNotCrash hRt =>
    rcases (handle_runtime_contract_proof.1 tw.core.coreWorld dec).mp hRt with ⟨_, _, hNextEq⟩
    have hCoreStep := ConcreteCoreStep.crash tw.core dec hNotCrash hRt
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    have hCrashDecode : { decodeSql tw.durableSqlWorld with controller_up := false } = dec.next := by
      rw [hSqlLive hNotCrash, hNextEq]
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers,
      (fun h => by cases h), (fun _ => hCrashDecode)⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | recover dec restoredVer reconnected readOk reaffirmed recAction sqlAfter
      hCrash hRt hRec hPromRec hDurRestore hZero hSql hDec =>
    have hSqlAfter : sqlitePersisted sqlAfter :=
      SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hReloadEq : { decodeSql tw.durableSqlWorld with controller_up := false } =
        tw.core.coreWorld := hSqlCrash hCrash
    rw [hReloadEq] at hRt
    have hVerRestore : restoredVer = tw.core.durableVersion := by
      by_cases hPos : tw.core.durableVersion > 0
      · exact (hDurRestore (hRedDur hPos)).trans hRedRead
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
          routesDropped := match tw.core.record.phase with | .Paused => true | _ => false } =
        { tw.core with
          coreWorld := dec.next
          crashed := false
          centerFenced := !reaffirmed
          centerVersion := tw.core.durableVersion
          routesDropped := match tw.core.record.phase with | .Paused => true | _ => false } := by
      simp [hVerRestore]
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth,
      hSqlAfter, (fun _ => hDec), (fun h => by cases h)⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | promotePinWinner branchId snapId nextProm hNotCrash hNoPausing hNoRev hNoDes hIdle hPin =>
    have hCoreStep := ConcreteCoreStep.promotePinWinner tw.core branchId snapId nextProm
      hNotCrash hNoPausing hNoRev hNoDes hIdle hPin
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | promoteApplyMode1 nextProm hNotCrash hNoPausing hNoRev hNoDes hWp hApp =>
    have hCoreStep := ConcreteCoreStep.promoteApplyMode1 tw.core nextProm
      hNotCrash hNoPausing hNoRev hNoDes hWp hApp
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | promoteCommitMode1 mode1Ver nextProm redisAfter nextVer writerId sqlAfter
      _mode2State _isAbs _hasParent _isSym _isHard _isSpec
      _entryBytes _cumBytes _maxBytes _entryCount _maxEntries
      hNotCrash hNoPausing hNoRev hNoDes hApplying hCommitStart hCom
      hCas hReadAfter hRedis hLease hSql hDec _hLogs _hDiff _hDigest =>
    have hNextVer : nextVer = tw.core.centerVersion + 1 :=
      RedisCasAtomicContract.version_guard tw.redisState tw.core.centerVersion nextVer redisAfter hCas
    have hDurNext : redisDurable nextVer :=
      @RedisDurabilityContract.committed_survives_restart redisCommitted redisDurable _ nextVer hRedis
    have hWrEq : writerId = tw.authorizedWriter :=
      WriterLeaseFlockContract.single_writer writerId tw.authorizedWriter hLease hLeaseAuth
    have hSqlAfter : sqlitePersisted sqlAfter :=
      SqliteWorldTransactionContract.atomic_commit tw.durableSqlWorld sqlAfter hSql
    have hVerEq : tw.core.centerVersion = tw.core.durableVersion :=
      (hCoreInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hNotCrash).2
    have hCoreStep := ConcreteCoreStep.promoteCommitMode1 tw.core mode1Ver nextProm
      hNotCrash hNoPausing hNoRev hNoDes hApplying hCommitStart hCom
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
    refine ⟨⟨by rw [hCoreEq]; exact hCore', hUnreaped, hSc1, hSc2, ?_, ?_, hLeaseAuth,
      hSqlAfter, (fun _ => hDec), (fun h => by rw [hNotCrash] at h; cases h)⟩, ?_⟩
    · dsimp only; simp only [hWrEq, ↓reduceIte]; exact hReadAfter
    · intro _; dsimp only; simp only [hWrEq, ↓reduceIte]; exact hDurNext
    · rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped), hCoreEq]; exact hSim

  | promoteSettle nextProm hNotCrash hDec hSet =>
    have hCoreStep := ConcreteCoreStep.promoteSettle tw.core nextProm hNotCrash hDec hSet
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

  | promoteAbortUncommitted nextProm hNotCrash hDes hUncom hDurF hIdle =>
    have hCoreStep := ConcreteCoreStep.promoteAbortUncommitted tw.core nextProm
      hNotCrash hDes hUncom hDurF hIdle
    rcases v9_refinement_core_step_simulates_kernel_ok tw.core _ hCoreInv hCoreStep with ⟨hCore', hSim⟩
    refine ⟨⟨hCore', hUnreaped, hSc1, hSc2, hRedRead, hRedDur, hLeaseAuth, hSqlPers, hSqlLive, hSqlCrash⟩, ?_⟩
    rw [hAbsEq, tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) _ (by dsimp only; exact hUnreaped)]; exact hSim

/-! ## End-to-End Theorem Parameterized Over All 12 Load-Bearing TCB Boundaries -/

/-- End-to-end Mode 1 + Mode 2 TCB refinement theorem parameterized explicitly over ONLY the 12
pure external OS/VMM/DB/crypto primitive contracts (10 Mode 1 + 2 Mode 2, 0 Rust placeholders,
zero write-only ghost fields). -/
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
    "unit:guest_runtime::branch_path#step_symlink_redirect_guards",
    "unit:protocol::lifecycle#promote_diff_entry_exhaustive",
    "unit:protocol::lifecycle#promote_diff_forbids_symlink_escape",
    "unit:protocol::lifecycle#promote_diff_quota_monotone"
  ],
  stack := "pure_lean"]
def V9EndToEndWithTcbBoundaries : Prop :=
  ∀ {S W B : Type}
    {decodeSql : W → CoreWorld}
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
        (S := S) (W := W) (B := B)
        (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw tw' →
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw' ∧
      (KernelStep (tcbAbstractState loadedExecuting tw) (tcbAbstractState loadedExecuting tw') ∨
        tcbAbstractState loadedExecuting tw' = tcbAbstractState loadedExecuting tw)) ∧
    (∀ (tw₀ tw : ConcreteTcbWorld S W),
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw₀ →
      ConcreteTcbStar
        (S := S) (W := W) (B := B)
        (decodeSql := decodeSql) (readRedis := readRedis) (readBranch := readBranch)
        (captureSnapshot := captureSnapshot) (sealedDigestRel := sealedDigestRel)
        (loadedExecuting := loadedExecuting) (stopReceipt := stopReceipt)
        (deleteMaterial := deleteMaterial) (activated := activated)
        (cas := cas) (redisCommitted := redisCommitted) (redisDurable := redisDurable)
        (holdsLease := holdsLease) (sqliteCommit := sqliteCommit) (sqlitePersisted := sqlitePersisted)
        tw₀ tw →
      ConcreteTcbInv decodeSql readRedis sealedDigestRel redisDurable holdsLease sqlitePersisted tw ∧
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
      rw [tcbAbstractState_eq_abstractState (loadedExecuting := loadedExecuting) tw0 hInv₀.2.1]
      exact v9_refinement_abstraction_sound_ok tw0.core hInv₀.1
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
