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
# V9 Concrete System State & Invariant (`SystemRefinement.State`)

Extracted Rust type aliases, cross-crate record projections, `ConcreteWorld`,
abstraction mapping to `Proofs.Models.LifecycleKernel.KernelState`, and `ConcreteInv`.

Precondition note for `Request.Create`:
`sandbox_controller_core::request::handle_create` is formally specified and proved at the
dispatcher level in `CoreSteps` (`handle_request_create_contract`), producing a freshly inserted
`Phase.Starting` record with `durable_snapshot = none`. Because `LifecycleKernel.KernelPhase`
models the post-create steady/transition lifecycle (`Running`, `Pausing`, `Frozen`, `Paused`,
`Resuming`, `Revoking`, `Terminated`) and `StateContinuityInv` requires `savedCapture.isSome = true`
in `Resuming`, `ConcreteInv` begins post-create with `w.sandboxId` present in `w.coreWorld.sandboxes`,
and `Phase.Starting` under `ConcreteInv` represents resume-from-`durable_snapshot = some _`.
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
abbrev CoreHostSlotId := Extracted.SandboxControllerCore.maintenance.slots.HostSlotId
abbrev CoreHostSlotRecord := Extracted.SandboxControllerCore.maintenance.slots.HostSlotRecord
abbrev CoreHostSlotPhase := Extracted.SandboxControllerCore.maintenance.slots.HostSlotPhase
abbrev CoreSlotInput := Extracted.SandboxControllerCore.maintenance.slots.SlotInput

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
  hostSlot : Option CoreHostSlotRecord
  promote : CorePromoteRecord
  -- Service state (V5 / V8)
  claim : SvcRestoreClaim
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

/-- Predicate matching a VM entry belonging to `sb` whose status is not yet `VmStatus.Reclaimed`. -/
def isUncleanedVmFor (sb : CoreSandboxId)
    (entry : CoreVmId × Extracted.SandboxControllerCore.model.Vm) : Bool :=
  decide (entry.2.sandbox = sb) &&
    match entry.2.status with
    | .Reclaimed => false
    | _ => true

/-- Count of VM entries in `world.vms` for `sb` with status `≠ VmStatus.Reclaimed`. -/
def uncleanedVmsCount (world : CoreWorld) (sb : CoreSandboxId) : Nat :=
  (world.vms.entries.val.filter (isUncleanedVmFor sb)).length

/-- Predicate matching a network slot entry belonging to `sb` not yet marked `reclaimed = true`. -/
def isUncleanedNetSlotFor (sb : CoreSandboxId)
    (entry : CoreNetSlotId × Extracted.SandboxControllerCore.model.NetSlot) : Bool :=
  decide (entry.2.sandbox = sb) && !entry.2.reclaimed

/-- Count of network slot entries in `world.net_slots` for `sb` with `reclaimed = false`. -/
def uncleanedNetSlotsCount (world : CoreWorld) (sb : CoreSandboxId) : Nat :=
  (world.net_slots.entries.val.filter (isUncleanedNetSlotFor sb)).length

/-- Remaining release steps for a host slot (`Occupied => 2`, `Releasing => 1`, `Free | none => 0`). -/
def hostSlotRank : Option CoreHostSlotRecord → Nat
  | some ⟨_, .Occupied⟩ => 2
  | some ⟨_, .Releasing⟩ => 1
  | some ⟨_, .Free⟩ => 0
  | none => 0

/-- Real well-founded background reclaim rank computed directly from `ConcreteWorld`
(zero toy enums, zero ghost fields). -/
def lazyReclaimRank (w : ConcreteWorld) : Nat :=
  uncleanedVmsCount w.coreWorld w.sandboxId +
  uncleanedNetSlotsCount w.coreWorld w.sandboxId +
  hostSlotRank w.hostSlot

/-! ## Cross-Module Concrete Safety Invariant -/

/-- Cross-module concrete invariant binding `w.record`, `w.handoff`, `w.crashed`, and
`executingVmsFor w.coreWorld w.sandboxId` directly to `w.coreWorld`, alongside V1/V2/V5/V6/V8
and cross-layer `Promote` coherence. -/
def ConcreteInv (w : ConcreteWorld) : Prop :=
  Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.SandboxId.Insts.CoreCmpPartialEqSandboxId
    w.coreWorld.sandboxes w.sandboxId = ok (some w.record) ∧
  StoreKeysUnique w.coreWorld.sandboxes ∧
  StoreKeysUnique w.coreWorld.vms ∧
  StoreKeysUnique w.coreWorld.net_slots ∧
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


end Proofs.Properties.SystemRefinement
