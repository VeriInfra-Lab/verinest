import Qedup
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs

/-!
# Top-Level `sandbox_controller_core` Dispatcher Contracts (`CoreSteps.Contract`)

Specifies exact Aeneas-level behavioral contracts for all 7 real top-level
`sandbox_controller_core` dispatchers used in Route B Phase 2 true refinement:

1. `sandbox_controller_core::request::handle` (`Pause`, `Resume`, `Kill`, `Compensate`)
2. `sandbox_controller_core::scheduler::handle_scheduler`
3. `sandbox_controller_core::effect::handle_effect`
4. `sandbox_controller_core::worker::handle_worker` (`InstallFence`, `PrepareVm`,
   `ConfigureNetwork`, `ApplyFilePolicy`, `ActivateVm`, `FreezeVm`, `SealSnapshot`,
   `CommitSnapshot`, `StopVm`, `AbortPrepare` / `CleanupVm` / `CleanupSlot`)
5. `sandbox_controller_core::publication::handle_publication`
6. `sandbox_controller_core::capture::continuation::{prepare_original_continue, publish_original_continued}`
7. `sandbox_controller_core::recovery_monitor::handle_runtime`

Pure `Store` and VM-index helper lemmas live in `CoreSteps/StoreLemmas.lean`.
Note: only `publication::handle_publish_*`, `request::handle_{resume,kill}`,
`effect::handle_effect_{dispatch,timeout}`, `scheduler::handle_schedule_abort_prepare`,
and `worker::pause_stop::{commit_snapshot,stop_vm}` are extracted in `Funs.lean`
prior to `qedup sync`; the 7 top-level dispatcher roots (and `worker::indexed_no_executing_vm`,
`capture::continuation::continuation_activation_pending`,
`capture::continuation::Capture{Event,Reject,Decision}`,
`recovery_monitor::Runtime{Event,Reject,Decision}`) require `qedup sync`.
-/

namespace Proofs.Units.ControllerCore.CoreSteps

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.ids
open Extracted.SandboxControllerCore.model

/-! ## 1. `sandbox_controller_core::request::handle` -/

/-- `request::handle` on `Request.Create` (delegating to `request::handle_create`) rejects when
`controller_up = false`, and on acceptance verifies the sandbox and workspace keys are absent,
leaves `vms` unchanged, keeps `controller_up = true`, writes a fresh `Starting` record with
`terminal = false`, `epoch = 1`, `generation = 1`, `current_vm = none`, `net_slot = none`,
`durable_snapshot = none`, `restore_from = none`, closed authorities, `current_capture = none`,
and emits `Event.AcceptCreate`. -/
@[qedup.spec id := "handle_request_create_contract", root := "sandbox_controller_core::request::handle_create"]
def HandleRequestCreateContract : Prop :=
  (∀ (world : World) (req : request.CreateRequest),
    world.controller_up = false →
    request.handle world (request.Request.Create req) =
      ok (core.result.Result.Err request.Reject.ControllerDown)) ∧
  (∀ (world : World) (req : request.CreateRequest) (dec : request.Decision),
    request.handle world (request.Request.Create req) =
      ok (core.result.Result.Ok dec) →
    ∃ next1 created np,
      world.controller_up = true ∧
      store.Store.contains_key SandboxId.Insts.CoreCmpPartialEqSandboxId
        world.sandboxes req.sandbox = ok false ∧
      store.Store.contains_key FsId.Insts.CoreCmpPartialEqFsId
        world.filesystems req.workspace = ok false ∧
      maintenance.record_identity world req.sandbox req.workspace = ok next1 ∧
      model.NetworkPolicy.Insts.CoreCloneClone.clone req.policy = ok np ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId next1.sandboxes
        req.sandbox created = ok dec.next.sandboxes ∧
      created.owner = req.owner ∧
      created.phase = Phase.Starting ∧
      created.terminal = false ∧
      created.epoch = 1#u64 ∧
      created.generation = 1#u64 ∧
      created.current_vm = none ∧
      created.workspace = req.workspace ∧
      created.file_policy = req.file_policy ∧
      created.durable_snapshot = none ∧
      created.restore_from = none ∧
      created.net_slot = none ∧
      created.policy = np ∧
      created.desired = Authority.Closed ∧
      created.effective = Authority.Closed ∧
      transition.current_capture dec.next req.sandbox created = ok none ∧
      dec.event = Event.AcceptCreate req.actor req.owner req.sandbox req.workspace
        req.file_policy np req.operation)

/-- `request::handle` on `Request.Pause` rejects when `controller_up = false`, and on
acceptance leaves `vms` unchanged, keeps `controller_up = true`, writes an updated `Pausing`
record preserving `terminal = false`, `current_vm`, and `durable_snapshot`, and installs a
freshly accepted `CaptureHandoff` at `current_capture`. -/
@[qedup.spec id := "handle_request_pause_contract", root := "sandbox_controller_core::request::handle"]
def HandleRequestPauseContract : Prop :=
  (∀ (world : World) (req : request.PauseRequest),
    world.controller_up = false →
    request.handle world (request.Request.Pause req) =
      ok (core.result.Result.Err request.Reject.ControllerDown)) ∧
  (∀ (world : World) (req : request.PauseRequest) (dec : request.Decision),
    request.handle world (request.Request.Pause req) =
      ok (core.result.Result.Ok dec) →
    ∃ oldRec updated hAcc,
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox =
        ok (some oldRec) ∧
      oldRec.phase = Phase.Running ∧
      oldRec.terminal = false ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox updated =
        ok dec.next.sandboxes ∧
      updated.phase = Phase.Pausing ∧
      updated.terminal = false ∧
      updated.current_vm = oldRec.current_vm ∧
      updated.durable_snapshot = oldRec.durable_snapshot ∧
      updated.desired = Authority.Closed ∧
      updated.epoch.val = oldRec.epoch.val + 1 ∧
      capture.CaptureHandoff.accepted = ok hAcc ∧
      transition.current_capture dec.next req.sandbox updated = ok (some hAcc) ∧
      dec.event = Event.AcceptPause req.actor req.sandbox req.operation)

/-- `request::handle` on `Request.Resume` rejects when `controller_up = false`, and on
acceptance leaves `vms` unchanged, keeps `controller_up = true`, writes an updated `Starting`
record with `terminal = false`, `current_vm = none`, `net_slot = none`, preserved
`durable_snapshot = some src`, `restore_from = some src`, closed authorities, incremented
`generation`, and `current_capture = none`. -/
@[qedup.spec id := "handle_request_resume_contract", root := "sandbox_controller_core::request::handle"]
def HandleRequestResumeContract : Prop :=
  (∀ (world : World) (req : request.ResumeRequest),
    world.controller_up = false →
    request.handle world (request.Request.Resume req) =
      ok (core.result.Result.Err request.Reject.ControllerDown)) ∧
  (∀ (world : World) (req : request.ResumeRequest) (dec : request.Decision),
    request.handle world (request.Request.Resume req) =
      ok (core.result.Result.Ok dec) →
    ∃ oldRec src updated,
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox =
        ok (some oldRec) ∧
      oldRec.phase = Phase.Paused ∧
      oldRec.terminal = false ∧
      oldRec.durable_snapshot = some src ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox updated =
        ok dec.next.sandboxes ∧
      updated.phase = Phase.Starting ∧
      updated.terminal = false ∧
      updated.current_vm = none ∧
      updated.net_slot = none ∧
      updated.durable_snapshot = some src ∧
      updated.restore_from = some src ∧
      updated.desired = Authority.Closed ∧
      updated.effective = Authority.Closed ∧
      updated.generation.val = oldRec.generation.val + 1 ∧
      transition.current_capture dec.next req.sandbox updated = ok none ∧
      dec.event = Event.AcceptResume req.actor req.sandbox req.operation)

/-- `request::handle` on `Request.Kill` rejects when `controller_up = false` or when the
sandbox is already `Destroyed` or `terminal`, and on acceptance leaves `vms` unchanged,
keeps `controller_up = true`, writes a `Revoking` / `terminal = true` record preserving
`durable_snapshot`, closes `desired`, and clears `current_capture` to `none`. -/
@[qedup.spec id := "handle_request_kill_contract", root := "sandbox_controller_core::request::handle"]
def HandleRequestKillContract : Prop :=
  (∀ (world : World) (req : request.KillRequest),
    world.controller_up = false →
    request.handle world (request.Request.Kill req) =
      ok (core.result.Result.Err request.Reject.ControllerDown)) ∧
  (∀ (world : World) (req : request.KillRequest) (oldRec : SandboxRecord),
    world.controller_up = true →
    store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox =
      ok (some oldRec) →
    (oldRec.phase = Phase.Destroyed ∨ oldRec.terminal = true) →
    request.handle world (request.Request.Kill req) =
      ok (core.result.Result.Err request.Reject.Terminal)) ∧
  (∀ (world : World) (req : request.KillRequest) (dec : request.Decision),
    request.handle world (request.Request.Kill req) =
      ok (core.result.Result.Ok dec) →
    ∃ oldRec updated,
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox =
        ok (some oldRec) ∧
      oldRec.phase ≠ Phase.Destroyed ∧
      oldRec.terminal = false ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox updated =
        ok dec.next.sandboxes ∧
      updated.phase = Phase.Revoking ∧
      updated.terminal = true ∧
      updated.durable_snapshot = oldRec.durable_snapshot ∧
      updated.desired = Authority.Closed ∧
      transition.current_capture dec.next req.sandbox updated = ok none ∧
      dec.event = Event.AcceptKill req.actor req.sandbox req.operation)

/-- `request::handle` on `Request.Compensate` rejects when `controller_up = false`, and on
acceptance preserves `vms`, `controller_up = true`, and `durable_snapshot`, closes `desired`,
marks `current_operation` as `Compensating req.failure`, and splits cleanly between:
- `Pause`: preserves `phase`, `terminal = false`, `current_vm`, and `effective`, updates
  `current_capture` via `ordinary_failure` (revoking eligibility and blocking `may_stop_original`
  when not yet `Registered`, leaving it unchanged once `Registered`).
- non-`Pause`: transitions to `Revoking` with `terminal = true`, `effective = Closed`, and
  `current_capture = none`. -/
@[qedup.spec id := "handle_request_compensate_contract", root := "sandbox_controller_core::request::handle"]
def HandleRequestCompensateContract : Prop :=
  (∀ (world : World) (req : request.CompensationRequest),
    world.controller_up = false →
    request.handle world (request.Request.Compensate req) =
      ok (core.result.Result.Err request.Reject.ControllerDown)) ∧
  (∀ (world : World) (req : request.CompensationRequest) (dec : request.Decision),
    request.handle world (request.Request.Compensate req) =
      ok (core.result.Result.Ok dec) →
    ∃ oldRec op updated,
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox =
        ok (some oldRec) ∧
      oldRec.terminal = false ∧
      oldRec.current_operation = some op ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes req.sandbox updated =
        ok dec.next.sandboxes ∧
      updated.durable_snapshot = oldRec.durable_snapshot ∧
      updated.desired = Authority.Closed ∧
      updated.current_operation =
        some { op with status := OperationStatus.Compensating req.failure } ∧
      ((op.kind = OperationKind.Pause ∧
        updated.phase = oldRec.phase ∧
        updated.terminal = false ∧
        updated.current_vm = oldRec.current_vm ∧
        updated.effective = oldRec.effective ∧
        ∃ h h',
          transition.current_capture world req.sandbox oldRec = ok (some h) ∧
          capture.CaptureHandoff.ordinary_failure h = ok h' ∧
          transition.current_capture dec.next req.sandbox updated = ok (some h') ∧
          (h.commit ≠ capture.CaptureCommit.Registered →
            h'.eligibility = capture.RestoreEligibility.Revoked ∧
            capture.CaptureHandoff.may_stop_original h' = ok false) ∧
          (h.commit = capture.CaptureCommit.Registered → h' = h)) ∨
       (op.kind ≠ OperationKind.Pause ∧
        updated.phase = Phase.Revoking ∧
        updated.terminal = true ∧
        updated.effective = Authority.Closed ∧
        transition.current_capture dec.next req.sandbox updated = ok none)) ∧
      dec.event = Event.BeginCompensation req.sandbox req.failure)

/-! ## 2. `sandbox_controller_core::scheduler::handle_scheduler` -/

/-- `scheduler::handle_scheduler` rejects `controller_up = false` with `ControllerDown`, and
on acceptance preserves `sandboxes`, `vms`, `controller_up = true`, and `current_capture` for
every existing `(sb, rec)` in `world.sandboxes`. -/
@[qedup.spec id := "handle_scheduler_preserves_sandbox_and_vms", root := "sandbox_controller_core::scheduler::handle_scheduler"]
def HandleSchedulerPreservesSandboxAndVms : Prop :=
  (∀ (world : World) (input : scheduler.SchedulerInput),
    world.controller_up = false →
    scheduler.handle_scheduler world input =
      ok (core.result.Result.Err scheduler.SchedulerReject.ControllerDown)) ∧
  (∀ (world : World) (input : scheduler.SchedulerInput) (dec : request.Decision),
    scheduler.handle_scheduler world input =
      ok (core.result.Result.Ok dec) →
    world.controller_up = true ∧
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.controller_up = true ∧
    ∀ (sb : SandboxId) (rec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some rec) →
      transition.current_capture dec.next sb rec = transition.current_capture world sb rec)

/-! ## 3. `sandbox_controller_core::effect::handle_effect` -/

/-- `effect::handle_effect` always preserves `sandboxes`, `vms`, and `controller_up`, leaves
`current_capture` unchanged for all non-`CommitSnapshot`-dispatch inputs, and on
`EffectInput.Dispatch` of a matching `CommitSnapshot` updates `current_capture` via
`CaptureHandoff.registration_dispatched` (or leaves it unchanged if dispatch guards do not
match). -/
@[qedup.spec id := "handle_effect_preserves_sandbox_and_vms", root := "sandbox_controller_core::effect::handle_effect"]
def HandleEffectPreservesSandboxAndVms : Prop :=
  ∀ (world : World) (input : effect.EffectInput) (dec : effect.EffectDecision),
    effect.handle_effect world input = ok (core.result.Result.Ok dec) →
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.controller_up = world.controller_up ∧
    ∀ (sb : SandboxId) (rec : SandboxRecord),
      match input with
      | effect.EffectInput.Dispatch id =>
        match id.logical.command with
        | Command.CommitSnapshot cmdSb cmdEp cmdGen cmdSnap cmdMan =>
          if sb = cmdSb ∧ rec.epoch = cmdEp ∧ rec.generation = cmdGen then
            (∃ op stored h h',
              rec.current_operation = some op ∧
              store.Store.get OperationKey.Insts.CoreCmpPartialEqOperationKey
                world.operation_plans { sandbox := sb, operation := op.id } =
                ok (some stored) ∧
              stored.target_snapshot = some { snapshot := cmdSnap, manifest := cmdMan } ∧
              transition.current_capture world sb rec = ok (some h) ∧
              capture.CaptureHandoff.registration_dispatched h = ok h' ∧
              transition.current_capture dec.next sb rec = ok (some h')) ∨
            transition.current_capture dec.next sb rec = transition.current_capture world sb rec
          else
            transition.current_capture dec.next sb rec = transition.current_capture world sb rec
        | _ =>
          transition.current_capture dec.next sb rec = transition.current_capture world sb rec
      | _ =>
        transition.current_capture dec.next sb rec = transition.current_capture world sb rec

/-! ## 4. `sandbox_controller_core::worker::handle_worker` -/

/-- `worker::handle_worker` on `Command.InstallFence` preserves `vms`, `controller_up`, and
`current_capture`, and either leaves `sandboxes` unchanged (`Starting` or late-startup) or
sets only `effective := Authority.Closed` on `sb` (revocation phase). -/
@[qedup.spec id := "handle_worker_install_fence_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerInstallFenceContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep : Std.U64) (term : Bool)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.InstallFence sb ep term →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    dec.next.vms = world.vms ∧
    dec.next.controller_up = world.controller_up ∧
    (dec.next.sandboxes = world.sandboxes ∨
      ∃ oldRec,
        store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
          ok (some oldRec) ∧
        store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb
          { oldRec with effective := Authority.Closed } = ok dec.next.sandboxes) ∧
    (∀ s r, transition.current_capture dec.next s r = transition.current_capture world s r) ∧
    dec.event = worker.WorkerEvent.InstallFence sb

/-- `worker::handle_worker` on `Command.PrepareVm` inserts a `Prepared` VM via `worker.put_vm`,
sets only `current_vm := some vm` and `net_slot := some slot` on `sb`, preserves
`controller_up` and `current_capture`, and covers both normal `Starting` (`terminal = false`)
and late-startup `Revoking` (`terminal = true`). -/
@[qedup.spec id := "handle_worker_prepare_vm_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerPrepareVmContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64)
    (vm : VmId) (slot : NetSlotId) (src : Option RestoreSource)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.PrepareVm sb ep gen vm slot src →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ oldRec w1 updated,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) ∧
      dec.next.controller_up = world.controller_up ∧
      worker.put_vm world vm {
        owner := oldRec.owner,
        sandbox := sb,
        generation := oldRec.generation,
        status := VmStatus.Prepared
      } = ok w1 ∧
      dec.next.vms = w1.vms ∧
      updated = { oldRec with current_vm := some vm, net_slot := some slot } ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb updated =
        ok dec.next.sandboxes ∧
      ((oldRec.phase = Phase.Starting ∧ oldRec.terminal = false ∧
        dec.next.operation_plans = world.operation_plans) ∨
       (oldRec.phase = Phase.Revoking ∧ oldRec.terminal = true)) ∧
      (∀ s r, transition.current_capture dec.next s r = transition.current_capture world s r) ∧
      dec.event = worker.WorkerEvent.PrepareVm sb vm slot src

/-- `worker::handle_worker` on `Command.ConfigureNetwork` leaves `sandboxes`, `vms`,
`operation_plans` (hence `current_capture`), and `controller_up` unchanged. -/
@[qedup.spec id := "handle_worker_configure_network_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerConfigureNetworkContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64)
    (vm : VmId) (slot : NetSlotId) (policy : NetworkPolicy)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.ConfigureNetwork sb ep gen vm slot policy →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = world.controller_up ∧
    dec.event = worker.WorkerEvent.ConfigureNetwork sb slot

/-- `worker::handle_worker` on `Command.ApplyFilePolicy` leaves `sandboxes`, `vms`,
`operation_plans` (hence `current_capture`), and `controller_up` unchanged. -/
@[qedup.spec id := "handle_worker_apply_file_policy_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerApplyFilePolicyContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64)
    (ws : FsId) (policy : FilePolicyRef)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.ApplyFilePolicy sb ep gen ws policy →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = world.controller_up ∧
    ∃ g, dec.event = worker.WorkerEvent.ApplyFilePolicy sb g

/-- `worker::handle_worker` on `Command.ActivateVm` leaves `sandboxes`, `operation_plans`
(hence `current_capture`), and `controller_up` unchanged, and sets only `vm`'s status to
`Executing`:
- non-terminal via `worker.put_vm`: either normal `Starting` (`Prepared` and
  `indexed_no_executing_vm = true`) or continuing `Pausing`
  (`continuation_activation_pending = true` and `Frozen ∨ Executing`);
- late-startup (`Revoking`, `terminal = true`) via `store.Store.put` on `world.vms`
  (matching `terminal::record_late_startup`). -/
@[qedup.spec id := "handle_worker_activate_vm_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerActivateVmContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64) (vm : VmId)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.ActivateVm sb ep gen vm →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ oldRec stored,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) ∧
      store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
      stored.sandbox = sb ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.operation_plans = world.operation_plans ∧
      dec.next.controller_up = world.controller_up ∧
      dec.event = worker.WorkerEvent.ActivateVm sb vm ∧
      ((oldRec.terminal = false ∧
        (∃ w1,
          worker.put_vm world vm { stored with status := VmStatus.Executing } = ok w1 ∧
          dec.next.vms = w1.vms) ∧
        ((oldRec.phase = Phase.Starting ∧
          stored.status = VmStatus.Prepared ∧
          worker.indexed_no_executing_vm world sb = ok true) ∨
         (capture.continuation.continuation_activation_pending world id.logical.command =
            ok true ∧
          (stored.status = VmStatus.Frozen ∨ stored.status = VmStatus.Executing)))) ∨
       (oldRec.terminal = true ∧
        oldRec.phase = Phase.Revoking ∧
        store.Store.put VmId.Insts.CoreCmpPartialEqVmId world.vms vm
          { stored with status := VmStatus.Executing } = ok dec.next.vms))

/-- `worker::handle_worker` on `Command.FreezeVm` requires `stored.status = Executing` and
either `Pausing` (normal) or `Revoking ∧ terminal = true` (late-capture), sets only `vm`'s
status to `Frozen` via `worker.put_vm`, and leaves `sandboxes`, `operation_plans`, and
`controller_up` unchanged. -/
@[qedup.spec id := "handle_worker_freeze_vm_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerFreezeVmContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64) (vm : VmId)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.FreezeVm sb ep gen vm →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ oldRec stored w1,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) ∧
      store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
      stored.sandbox = sb ∧
      stored.status = VmStatus.Executing ∧
      (oldRec.phase = Phase.Pausing ∨ (oldRec.phase = Phase.Revoking ∧ oldRec.terminal = true)) ∧
      worker.put_vm world vm { stored with status := VmStatus.Frozen } = ok w1 ∧
      dec.next.vms = w1.vms ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.operation_plans = world.operation_plans ∧
      dec.next.controller_up = world.controller_up ∧
      dec.event = worker.WorkerEvent.FreezeVm sb vm

/-- `worker::handle_worker` on `Command.SealSnapshot` leaves `sandboxes`, `vms`,
`operation_plans` (hence `current_capture`), and `controller_up` unchanged. -/
@[qedup.spec id := "handle_worker_seal_snapshot_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerSealSnapshotContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64)
    (vm : VmId) (ws : FsId) (snap : SnapshotId) (man : SnapshotManifestRef)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.SealSnapshot sb ep gen vm ws snap man →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = world.controller_up ∧
    dec.event = worker.WorkerEvent.SealSnapshot sb snap man

/-- `worker::handle_worker` on `Command.CommitSnapshot` leaves `sandboxes`, `vms`, and
`controller_up` unchanged, promotes `snap` from `LocalSealed` to `Durable` with
`immutable = true`, calls `CaptureHandoff.observe_bundle` producing `commit = Registered`,
and updates `current_capture` in `Pausing` (or preserves `current_capture` on the current
operation during late-capture accounting in `Revoking ∧ terminal = true`). -/
@[qedup.spec id := "handle_worker_commit_snapshot_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerCommitSnapshotContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64)
    (snap : SnapshotId) (man : SnapshotManifestRef)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.CommitSnapshot sb ep gen snap man →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ oldRec storedSnap h h',
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) ∧
      store.Store.get SnapshotId.Insts.CoreCmpPartialEqSnapshotId world.snapshots snap =
        ok (some storedSnap) ∧
      storedSnap.stage = SnapshotStage.LocalSealed ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = world.controller_up ∧
      store.Store.get SnapshotId.Insts.CoreCmpPartialEqSnapshotId dec.next.snapshots snap =
        ok (some { storedSnap with stage := SnapshotStage.Durable, immutable := true }) ∧
      capture.CaptureHandoff.observe_bundle h = ok (some h') ∧
      h'.commit = capture.CaptureCommit.Registered ∧
      ((oldRec.phase = Phase.Pausing ∧
        transition.current_capture world sb oldRec = ok (some h) ∧
        transition.current_capture dec.next sb oldRec = ok (some h')) ∨
       (oldRec.phase = Phase.Revoking ∧
        oldRec.terminal = true ∧
        transition.current_capture dec.next sb oldRec = transition.current_capture world sb oldRec)) ∧
      dec.event = worker.WorkerEvent.CommitSnapshot snap

/-- `worker::handle_worker` on `Command.StopVm` leaves `sandboxes`, `operation_plans`, and
`controller_up` unchanged, requires either `(Pausing, !terminal, Frozen, may_stop_original = true)`
or `(Revoking, terminal = true)`, and sets only `vm`'s status to `Stopped` via `worker.put_vm`. -/
@[qedup.spec id := "handle_worker_stop_vm_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerStopVmContract : Prop :=
  ∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64) (vm : VmId)
    (dec : worker.WorkerDecision),
    id.logical.command = Command.StopVm sb ep gen vm →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ oldRec stored w1,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) ∧
      store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
      stored.sandbox = sb ∧
      ((oldRec.phase = Phase.Pausing ∧
        oldRec.terminal = false ∧
        stored.status = VmStatus.Frozen ∧
        ∃ h,
          transition.current_capture world sb oldRec = ok (some h) ∧
          capture.CaptureHandoff.may_stop_original h = ok true) ∨
       (oldRec.phase = Phase.Revoking ∧ oldRec.terminal = true)) ∧
      worker.put_vm world vm { stored with status := VmStatus.Stopped } = ok w1 ∧
      dec.next.vms = w1.vms ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.operation_plans = world.operation_plans ∧
      dec.next.controller_up = world.controller_up ∧
      dec.event = worker.WorkerEvent.StopVm sb vm

/-- `worker::handle_worker` on cleanup commands (`AbortPrepare`, `CleanupVm`, `CleanupSlot`)
leaves `sandboxes`, `operation_plans` (hence `current_capture`), and `controller_up` unchanged;
`AbortPrepare` and `CleanupVm` only mark `vm` as `VmStatus.Reclaimed` via `worker.put_vm`, and
`CleanupSlot` leaves `vms` unchanged. -/
@[qedup.spec id := "handle_worker_cleanup_contract", root := "sandbox_controller_core::worker::handle_worker"]
def HandleWorkerCleanupContract : Prop :=
  (∀ (world : World) (id : EffectId) (sb : SandboxId) (ep gen : Std.U64)
    (vm : VmId) (slot : NetSlotId) (dec : worker.WorkerDecision),
    id.logical.command = Command.AbortPrepare sb ep gen vm slot →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ oldRec w1,
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) ∧
      worker.put_vm world vm {
        owner := oldRec.owner,
        sandbox := sb,
        generation := gen,
        status := VmStatus.Reclaimed
      } = ok w1 ∧
      dec.next.vms = w1.vms ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.operation_plans = world.operation_plans ∧
      dec.next.controller_up = world.controller_up ∧
      dec.event = worker.WorkerEvent.AbortPrepare sb vm slot) ∧
  (∀ (world : World) (id : EffectId) (sb : SandboxId) (gen : Std.U64)
    (vm : VmId) (dec : worker.WorkerDecision),
    id.logical.command = Command.CleanupVm sb gen vm →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    ∃ stored w1,
      store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms vm = ok (some stored) ∧
      stored.sandbox = sb ∧
      worker.put_vm world vm { stored with status := VmStatus.Reclaimed } = ok w1 ∧
      dec.next.vms = w1.vms ∧
      dec.next.sandboxes = world.sandboxes ∧
      dec.next.operation_plans = world.operation_plans ∧
      dec.next.controller_up = world.controller_up ∧
      dec.event = worker.WorkerEvent.CleanupVm sb gen vm) ∧
  (∀ (world : World) (id : EffectId) (sb : SandboxId) (gen : Std.U64)
    (slot : NetSlotId) (dec : worker.WorkerDecision),
    id.logical.command = Command.CleanupSlot sb gen slot →
    worker.handle_worker world id = ok (core.result.Result.Ok dec) →
    dec.next.sandboxes = world.sandboxes ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = world.controller_up ∧
    dec.event = worker.WorkerEvent.CleanupSlot sb gen slot)

/-! ## 5. `sandbox_controller_core::publication::handle_publication` -/

/-- `publication::handle_publication` delegates identically to `handle_publish_{running,paused,
destroyed,failure}`, and on acceptance keeps `controller_up = true` and preserves `vms`,
`operation_plans`, and `current_capture` across all sandboxes. -/
@[qedup.spec id := "handle_publication_contract", root := "sandbox_controller_core::publication::handle_publication"]
def HandlePublicationContract : Prop :=
  (∀ (world : World) (sb : SandboxId),
    publication.handle_publication world (publication.PublicationInput.Running sb) =
      publication.handle_publish_running world sb) ∧
  (∀ (world : World) (sb : SandboxId) (src : RestoreSource),
    publication.handle_publication world (publication.PublicationInput.Paused sb src) =
      publication.handle_publish_paused world sb src) ∧
  (∀ (world : World) (sb : SandboxId),
    publication.handle_publication world (publication.PublicationInput.Destroyed sb) =
      publication.handle_publish_destroyed world sb) ∧
  (∀ (world : World) (sb : SandboxId) (fk : FailureKind),
    publication.handle_publication world (publication.PublicationInput.Failed sb fk) =
      publication.handle_publish_failure world sb fk) ∧
  (∀ (world : World) (input : publication.PublicationInput)
    (dec : publication.PublicationDecision),
    publication.handle_publication world input = ok (core.result.Result.Ok dec) →
    world.controller_up = true ∧
    dec.next.vms = world.vms ∧
    dec.next.operation_plans = world.operation_plans ∧
    dec.next.controller_up = true ∧
    ∀ (sb : SandboxId) (oldRec newRec : SandboxRecord),
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes sb =
        ok (some oldRec) →
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId dec.next.sandboxes sb =
        ok (some newRec) →
      transition.current_capture dec.next sb newRec = transition.current_capture world sb oldRec)

/-! ## 6. `sandbox_controller_core::capture::continuation` -/

/-- `prepare_original_continue` preserves `vms`, `controller_up = true`, `phase = Pausing`,
`terminal = false`, `current_vm = some id.vm`, and `durable_snapshot`, and sets
`current_capture` to `some h'` recording `original_continuation = some { vm := id.vm,
end_receipt := receipt }` with either:
1. `may_reactivate_original h' = ok true` (fresh preparation);
2. an idempotent return matching an already-prepared revoked unregistered continuation; or
3. the unreachable-in-Rust private-field case where `Pending`/`OutcomeUnknown` Pause had
   `capture_work = true`, `eligibility = Capturing`, and pre-existing `original_continuation =
   some { vm := id.vm, end_receipt := receipt }`, so compensation revokes eligibility and
   `prepare_revoked` returns the compensated state unchanged. -/
@[qedup.spec id := "prepare_original_continue_contract", root := "sandbox_controller_core::capture::continuation::prepare_original_continue"]
def PrepareOriginalContinueContract : Prop :=
  ∀ (world : World) (id : capture.continuation.OriginalContinueIdentity)
    (receipt : capture.continuation.CaptureWorkEndReceipt)
    (dec : capture.continuation.CaptureDecision),
    capture.continuation.prepare_original_continue world id receipt =
      ok (core.result.Result.Ok dec) →
    ∃ oldRec updated h h',
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes id.key.sandbox =
        ok (some oldRec) ∧
      oldRec.phase = Phase.Pausing ∧
      oldRec.terminal = false ∧
      oldRec.current_vm = some id.vm ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes
        id.key.sandbox updated = ok dec.next.sandboxes ∧
      updated.phase = Phase.Pausing ∧
      updated.terminal = false ∧
      updated.current_vm = some id.vm ∧
      updated.durable_snapshot = oldRec.durable_snapshot ∧
      transition.current_capture world id.key.sandbox oldRec = ok (some h) ∧
      transition.current_capture dec.next id.key.sandbox updated = ok (some h') ∧
      h'.original_continuation = some { vm := id.vm, end_receipt := receipt } ∧
      (capture.CaptureHandoff.may_reactivate_original h' = ok true ∨
       (dec.next = world ∧
        h' = h ∧
        h.commit = capture.CaptureCommit.NotRegistered ∧
        h.eligibility = capture.RestoreEligibility.Revoked ∧
        h.unload_source = false) ∨
       (h.commit = capture.CaptureCommit.NotRegistered ∧
        h.eligibility = capture.RestoreEligibility.Capturing ∧
        h.capture_work = true ∧
        h.unload_source = false ∧
        h.original_continuation = some { vm := id.vm, end_receipt := receipt } ∧
        h'.commit = capture.CaptureCommit.NotRegistered ∧
        h'.eligibility = capture.RestoreEligibility.Revoked ∧
        h'.unload_source = false ∧
        h'.capture_work = h.capture_work ∧
        h'.terminal_drain = h.terminal_drain ∧
        (∃ oldOp, oldRec.current_operation = some oldOp ∧
          (oldOp.status = OperationStatus.Pending ∨ oldOp.status = OperationStatus.OutcomeUnknown) ∧
          updated.current_operation =
            some { oldOp with status := OperationStatus.Compensating FailureKind.Cancelled }))) ∧
      dec.event = capture.continuation.CaptureEvent.PrepareOriginalContinue id

/-- `publish_original_continued` requires either an idempotent already-`Running` state with
`Failed _` operation or `Pausing` with `vm.status = Executing`, preserves `vms`,
`controller_up = true`, `terminal = false`, `current_vm = some id.vm`, and
`durable_snapshot`, and publishes `phase = Running` with `current_operation.status = Failed _`. -/
@[qedup.spec id := "publish_original_continued_contract", root := "sandbox_controller_core::capture::continuation::publish_original_continued"]
def PublishOriginalContinuedContract : Prop :=
  ∀ (world : World) (id : capture.continuation.OriginalContinueIdentity)
    (dec : capture.continuation.CaptureDecision),
    capture.continuation.publish_original_continued world id =
      ok (core.result.Result.Ok dec) →
    ∃ oldRec updated fk,
      world.controller_up = true ∧
      store.Store.get SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes id.key.sandbox =
        ok (some oldRec) ∧
      oldRec.terminal = false ∧
      oldRec.current_vm = some id.vm ∧
      dec.next.vms = world.vms ∧
      dec.next.controller_up = true ∧
      store.Store.put SandboxId.Insts.CoreCmpPartialEqSandboxId world.sandboxes
        id.key.sandbox updated = ok dec.next.sandboxes ∧
      updated.phase = Phase.Running ∧
      updated.terminal = false ∧
      updated.current_vm = some id.vm ∧
      updated.durable_snapshot = oldRec.durable_snapshot ∧
      (∃ op, updated.current_operation = some op ∧ op.status = OperationStatus.Failed fk) ∧
      ((oldRec.phase = Phase.Running ∧ dec.next = world) ∨
       (oldRec.phase = Phase.Pausing ∧
        ∃ vm,
          store.Store.get VmId.Insts.CoreCmpPartialEqVmId world.vms id.vm = ok (some vm) ∧
          vm.status = VmStatus.Executing)) ∧
      dec.event = capture.continuation.CaptureEvent.PublishOriginalContinued id

/-! ## 7. `sandbox_controller_core::recovery_monitor::handle_runtime` -/

/-- Exact iff characterization of `recovery_monitor::handle_runtime` for `Crash`, `Recover`,
and `DuplicateOrLateDelivery`. -/
@[qedup.spec id := "handle_runtime_contract", root := "sandbox_controller_core::recovery_monitor::handle_runtime"]
def HandleRuntimeContract : Prop :=
  (∀ (world : World) (dec : recovery_monitor.RuntimeDecision),
    recovery_monitor.handle_runtime world recovery_monitor.RuntimeInput.Crash =
      ok (core.result.Result.Ok dec) ↔
    world.controller_up = true ∧
    dec.event = recovery_monitor.RuntimeEvent.ControllerCrash ∧
    dec.next = { world with controller_up := false }) ∧
  (∀ (world : World) (dec : recovery_monitor.RuntimeDecision),
    recovery_monitor.handle_runtime world recovery_monitor.RuntimeInput.Recover =
      ok (core.result.Result.Ok dec) ↔
    world.controller_up = false ∧
    dec.event = recovery_monitor.RuntimeEvent.ControllerRecover ∧
    dec.next = { world with controller_up := true }) ∧
  (∀ (world : World) (eff : EffectId) (dec : recovery_monitor.RuntimeDecision),
    recovery_monitor.handle_runtime world
        (recovery_monitor.RuntimeInput.DuplicateOrLateDelivery eff) =
      ok (core.result.Result.Ok dec) ↔
    store.Store.contains_key EffectId.Insts.CoreCmpPartialEqEffectId world.effects eff = ok true ∧
    dec.event = recovery_monitor.RuntimeEvent.DuplicateOrLateDelivery eff ∧
    dec.next = world)

end Proofs.Units.ControllerCore.CoreSteps
