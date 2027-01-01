import Proofs.Properties.SystemRefinement.State

/-!
# V9 Concrete Core Transition System (`SystemRefinement.Steps`)

Defines `ConcreteCoreStep` and its reflexive-transitive closure `ConcreteCoreStar` over
`ConcreteWorld`, invoking all 7 extracted top-level `sandbox_controller_core` dispatchers
and cross-crate guards. `Request.Create` is proved at the dispatcher boundary via
`handle_request_create_contract` in `CoreSteps` (`V9RefinementDispatcherContracts`); see
`SystemRefinement.State` for the post-create precondition of `ConcreteInv`.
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
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := w.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := w.centerVersion + 1
          durableVersion := w.durableVersion + 1
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some w.dataDigest }

  | publishPausedFastCommit (w : ConcreteWorld) (source : CoreRestoreSource)
      (dec : CorePublicationDecision) (nextRec : CoreSandboxRecord)
      (nextHandoff : Option CoreCaptureHandoff)
      (watchesOk branchesOk hostOk ctxOk branchesStillOk : Bool)
      (leaseSc : Option Std.Usize) (opId : SvcOperationId) (svcPlan : SvcOperationPlan)
      (captureCompleted hasMaterialBytes stopVmSucceeded lifetimeMatches withinDeadline : Bool)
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
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.full.unloaded.unloaded_fast_commit_ready
        (toSvcRecord nextRec) opId svcPlan
        captureCompleted hasMaterialBytes stopVmSucceeded lifetimeMatches withinDeadline = ok true →
      Extracted.SandproofCenterCore.lifecycle.unloaded.unload_outcome_lifetime_valid
        (.Unloaded facts) ps w.expectedEndAtMs pm psd acc nowMs = ok true →
      ConcreteCoreStep w
        { w with
          coreWorld := dec.next
          record := nextRec
          handoff := nextHandoff
          claim := { w.claim with activation := none, material_use := true }
          routesDropped := watchesOk
          materialPhase := .Held
          openPins := w.openPins + 1
          successorAdopted := false
          sessionPhase := .Unloaded
          centerVersion := w.centerVersion + 1
          durableVersion := w.durableVersion + 1
          unloadedEndAtMs := facts.end_at_ms
          sealedDigest := some w.dataDigest }

  | reclaimPausedCleanupVm (w : ConcreteWorld) (id : CoreEffectId) (gen : Std.U64)
      (vm : CoreVmId) (stored : Extracted.SandboxControllerCore.model.Vm)
      (dec : CoreWorkerDecision) :
      w.crashed = false →
      w.record.phase = .Paused →
      id.logical.command = .CleanupVm w.sandboxId gen vm →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
        w.coreWorld.vms vm = ok (some stored) →
      stored.sandbox = w.sandboxId →
      stored.status ≠ .Reclaimed →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | reclaimPausedCleanupSlot (w : ConcreteWorld) (id : CoreEffectId) (gen : Std.U64)
      (slot : CoreNetSlotId) (stored : Extracted.SandboxControllerCore.model.NetSlot)
      (dec : CoreWorkerDecision) :
      w.crashed = false →
      w.record.phase = .Paused →
      id.logical.command = .CleanupSlot w.sandboxId gen slot →
      Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
        w.coreWorld.net_slots slot = ok (some stored) →
      stored.sandbox = w.sandboxId →
      stored.reclaimed = false →
      Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
        ok (core.result.Result.Ok dec) →
      ConcreteCoreStep w { w with coreWorld := dec.next }

  | reclaimPausedBeginHostSlotRelease (w : ConcreteWorld) (pos : CoreHostSlotId)
      (prior nextSlot : CoreHostSlotRecord) :
      w.crashed = false →
      w.record.phase = .Paused →
      w.hostSlot = some prior →
      prior.phase = .Occupied →
      Extracted.SandboxControllerCore.maintenance.slots.reduce_slot
        (some prior) (.BeginRelease pos prior.binding) = ok (core.result.Result.Ok nextSlot) →
      ConcreteCoreStep w { w with hostSlot := some nextSlot }

  | reclaimPausedConfirmHostSlotRelease (w : ConcreteWorld) (pos : CoreHostSlotId)
      (prior nextSlot : CoreHostSlotRecord) :
      w.crashed = false →
      w.record.phase = .Paused →
      w.hostSlot = some prior →
      prior.phase = .Releasing →
      Extracted.SandboxControllerCore.maintenance.slots.reduce_slot
        (some prior) (.ConfirmRelease pos prior.binding) = ok (core.result.Result.Ok nextSlot) →
      ConcreteCoreStep w { w with hostSlot := some nextSlot }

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
      (facts : SvcMaterialReleaseFacts) (restored writerAndCleanupClosed : Bool) :
      w.crashed = false →
      Extracted.SandproofControllerService.controller.lifecycle_inbox.source_work.retirement.closure.permits_terminal_retirement
        facts restored (toSvcRecord w.record) writerAndCleanupClosed (decide (w.openPins = 0)) =
        ok true →
      ConcreteCoreStep w { w with materialPhase := .Settled }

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
          promote :=
            match recAction with
            | .NothingToRecover => { w.promote with state := .Idle }
            | .ResumeMode1Apply => w.promote
            | .ResumeDeleteMode2Winner => { w.promote with state := .Mode1Committed, mode1_durable := true }
            | .AlreadySettled => { w.promote with state := .Settled }
          crashed := false
          centerFenced := !reaffirmed
          centerVersion := w.durableVersion
          routesDropped := match w.record.phase with | .Paused => true | _ => false }

  | promotePinWinner (w : ConcreteWorld) (branchId snapId : Std.U64)
      (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase ≠ .Pausing →
      w.record.phase ≠ .Revoking →
      w.record.phase ≠ .Destroyed →
      w.promote.state = .Idle →
      Extracted.SandboxControllerCore.promote.begin_promote_pin_winner
        w.promote branchId snapId = ok (core.result.Result.Ok nextProm) →
      ConcreteCoreStep w { w with promote := nextProm }

  | promoteApplyMode1 (w : ConcreteWorld) (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase ≠ .Pausing →
      w.record.phase ≠ .Revoking →
      w.record.phase ≠ .Destroyed →
      w.promote.state = .WinnerPinned →
      Extracted.SandboxControllerCore.promote.begin_promote_mode1_apply
        w.promote = ok (core.result.Result.Ok nextProm) →
      ConcreteCoreStep w { w with promote := nextProm }

  | promoteCommitMode1 (w : ConcreteWorld) (mode1Ver : Std.U64)
      (nextProm : CorePromoteRecord) :
      w.crashed = false →
      w.record.phase ≠ .Pausing →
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

/-- Predicate isolating the 4 real post-commit background reclaim steps on a `Phase.Paused`
sandbox. -/
def IsLazyReclaimStep (w w' : ConcreteWorld) : Prop :=
  (∃ (id : CoreEffectId) (gen : Std.U64) (vm : CoreVmId)
     (stored : Extracted.SandboxControllerCore.model.Vm) (dec : CoreWorkerDecision),
     w.crashed = false ∧
     w.record.phase = .Paused ∧
     id.logical.command = .CleanupVm w.sandboxId gen vm ∧
     Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.VmId.Insts.CoreCmpPartialEqVmId
       w.coreWorld.vms vm = ok (some stored) ∧
     stored.sandbox = w.sandboxId ∧
     stored.status ≠ .Reclaimed ∧
     Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
       ok (core.result.Result.Ok dec) ∧
     w' = { w with coreWorld := dec.next }) ∨
  (∃ (id : CoreEffectId) (gen : Std.U64) (slot : CoreNetSlotId)
     (stored : Extracted.SandboxControllerCore.model.NetSlot) (dec : CoreWorkerDecision),
     w.crashed = false ∧
     w.record.phase = .Paused ∧
     id.logical.command = .CleanupSlot w.sandboxId gen slot ∧
     Extracted.SandboxControllerCore.store.Store.get Extracted.SandboxControllerCore.ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId
       w.coreWorld.net_slots slot = ok (some stored) ∧
     stored.sandbox = w.sandboxId ∧
     stored.reclaimed = false ∧
     Extracted.SandboxControllerCore.worker.handle_worker w.coreWorld id =
       ok (core.result.Result.Ok dec) ∧
     w' = { w with coreWorld := dec.next }) ∨
  (∃ (pos : CoreHostSlotId) (prior nextSlot : CoreHostSlotRecord),
     w.crashed = false ∧
     w.record.phase = .Paused ∧
     w.hostSlot = some prior ∧
     prior.phase = .Occupied ∧
     Extracted.SandboxControllerCore.maintenance.slots.reduce_slot
       (some prior) (.BeginRelease pos prior.binding) = ok (core.result.Result.Ok nextSlot) ∧
     w' = { w with hostSlot := some nextSlot }) ∨
  (∃ (pos : CoreHostSlotId) (prior nextSlot : CoreHostSlotRecord),
     w.crashed = false ∧
     w.record.phase = .Paused ∧
     w.hostSlot = some prior ∧
     prior.phase = .Releasing ∧
     Extracted.SandboxControllerCore.maintenance.slots.reduce_slot
       (some prior) (.ConfirmRelease pos prior.binding) = ok (core.result.Result.Ok nextSlot) ∧
     w' = { w with hostSlot := some nextSlot })


end Proofs.Properties.SystemRefinement
