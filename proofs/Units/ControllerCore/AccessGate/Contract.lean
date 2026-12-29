import Qedup
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs

namespace Proofs.Units.ControllerCore.AccessGate

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.auxiliary
open Extracted.SandboxControllerCore.model

/-- V4 write admission gate: `handle_file_write` strictly rejects any write when the sandbox
is in `Phase.Pausing`, `Phase.Paused`, or any non-`Running` phase, preventing new concurrent
writes after `Unload` enters `Pausing`. -/
@[qedup.spec id := "handle_file_write_rejects_non_running", root := "sandbox_controller_core::auxiliary::handle_file_write"]
def HandleFileWriteRejectsNonRunning : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase ≠ Phase.Running →
    handle_file_write w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)

/-- V4 write admission gate: `handle_file_write` strictly rejects any write whose generation
differs from the sandbox's current generation (when non-terminal and `Running`), preventing
stale pre-pause writers from mutating a restored generation. -/
@[qedup.spec id := "handle_file_write_rejects_wrong_generation", root := "sandbox_controller_core::auxiliary::handle_file_write"]
def HandleFileWriteRejectsWrongGeneration : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    gen ≠ rec.generation →
    handle_file_write w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.WrongGeneration)

/-- V4 read admission gate: `handle_file_read` strictly rejects any sandbox whose phase is not
`Phase.Running` or whose `terminal` flag is `true` with `WrongPhase`, even if stale effective
authority remains present. -/
@[qedup.spec id := "handle_file_read_rejects_non_running_or_terminal", root := "sandbox_controller_core::auxiliary::handle_file_read"]
def HandleFileReadRejectsNonRunningOrTerminal : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    (rec.phase ≠ Phase.Running ∨ rec.terminal = true) →
    handle_file_read w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)

/-- V4 write admission gate: `handle_file_write` strictly rejects any sandbox whose phase is not
`Phase.Running` or whose `terminal` flag is `true` with `WrongPhase`, even if stale effective
authority remains present. -/
@[qedup.spec id := "handle_file_write_rejects_non_running_or_terminal", root := "sandbox_controller_core::auxiliary::handle_file_write"]
def HandleFileWriteRejectsNonRunningOrTerminal : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    (rec.phase ≠ Phase.Running ∨ rec.terminal = true) →
    handle_file_write w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)

/-- V4 execution admission gate: `handle_exec` strictly rejects any sandbox whose phase is not
`Phase.Running` or whose `terminal` flag is `true` with `WrongPhase`, even if stale effective
authority remains present. -/
@[qedup.spec id := "handle_exec_rejects_non_running_or_terminal", root := "sandbox_controller_core::auxiliary::handle_exec"]
def HandleExecRejectsNonRunningOrTerminal : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (vm : ids.VmId) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    (rec.phase ≠ Phase.Running ∨ rec.terminal = true) →
    handle_exec w actor sid vm = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)

/-- V4 ingress admission gate: `handle_ingress` strictly rejects any sandbox whose phase is not
`Phase.Running` or whose `terminal` flag is `true` with `WrongPhase`, even if stale effective
authority remains present. -/
@[qedup.spec id := "handle_ingress_rejects_non_running_or_terminal", root := "sandbox_controller_core::auxiliary::handle_ingress"]
def HandleIngressRejectsNonRunningOrTerminal : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (vm : ids.VmId)
    (slot : ids.NetSlotId) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    (rec.phase ≠ Phase.Running ∨ rec.terminal = true) →
    handle_ingress w actor sid vm slot = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)

/-- V4 egress admission gate: `egress_admission_gate` (called at entry to `handle_egress`)
strictly rejects any sandbox whose phase is not `Phase.Running` or whose `terminal` flag is
`true` with `WrongPhase`, even if stale effective authority remains present. -/
@[qedup.spec id := "handle_egress_rejects_non_running_or_terminal", root := "sandbox_controller_core::auxiliary::egress_admission_gate"]
def HandleEgressRejectsNonRunningOrTerminal : Prop :=
  ∀ (w : World) (sid : ids.SandboxId) (vm : ids.VmId) (slot : ids.NetSlotId)
    (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    (rec.phase ≠ Phase.Running ∨ rec.terminal = true) →
    egress_admission_gate w sid vm slot = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)

/-! ## M4 (#1351 S1): Multi-Tenant Access Non-Interference & Capability Guards -/

-- Canonical `authorized_iff` spec lives in `Proofs.Units.ControllerCore.StateMachine.AuthorizedIff`
-- to avoid duplicating the same `sandbox_controller_core::transition::authorized` obligation.

/-- Multi-tenant non-interference for `handle_exec`: a `Running`, non-terminal sandbox strictly
rejects any foreign tenant `t ≠ rec.owner` with `AuxiliaryReject.Unauthorized`. -/
@[qedup.spec id := "handle_exec_rejects_foreign_tenant", root := "sandbox_controller_core::auxiliary::handle_exec"]
def HandleExecRejectsForeignTenant : Prop :=
  ∀ (w : World) (t : ids.TenantId) (sid : ids.SandboxId) (vm : ids.VmId) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    t ≠ rec.owner →
    handle_exec w (Actor.Tenant t) sid vm = ok (core.result.Result.Err AuxiliaryReject.Unauthorized)

/-- Exact admission guards for `handle_file_read`: rejects non-`Running`/terminal (`WrongPhase`),
generation mismatch (`WrongGeneration`), and foreign tenant (`Unauthorized`) in model order. -/
@[qedup.spec id := "handle_file_read_guards", root := "sandbox_controller_core::auxiliary::handle_file_read"]
def HandleFileReadGuards : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    ((rec.phase ≠ Phase.Running ∨ rec.terminal = true) →
      handle_file_read w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.WrongPhase)) ∧
    (rec.phase = Phase.Running → rec.terminal = false → gen ≠ rec.generation →
      handle_file_read w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.WrongGeneration)) ∧
    (rec.phase = Phase.Running → rec.terminal = false → gen = rec.generation →
      actor ≠ Actor.Tenant rec.owner → actor ≠ Actor.SystemController →
      handle_file_read w actor sid gen = ok (core.result.Result.Err AuxiliaryReject.Unauthorized))

/-- Multi-tenant non-interference for `handle_file_write`: a `Running`, non-terminal sandbox at
the matching generation strictly rejects any foreign tenant `t ≠ rec.owner` with `Unauthorized`. -/
@[qedup.spec id := "handle_file_write_rejects_foreign_tenant", root := "sandbox_controller_core::auxiliary::handle_file_write"]
def HandleFileWriteRejectsForeignTenant : Prop :=
  ∀ (w : World) (t : ids.TenantId) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    gen = rec.generation →
    t ≠ rec.owner →
    handle_file_write w (Actor.Tenant t) sid gen =
      ok (core.result.Result.Err AuxiliaryReject.Unauthorized)

/-- Multi-tenant non-interference for `handle_ingress`: a `Running`, non-terminal sandbox strictly
rejects any foreign tenant `t ≠ rec.owner` with `AuxiliaryReject.Unauthorized`. -/
@[qedup.spec id := "handle_ingress_rejects_foreign_tenant", root := "sandbox_controller_core::auxiliary::handle_ingress"]
def HandleIngressRejectsForeignTenant : Prop :=
  ∀ (w : World) (t : ids.TenantId) (sid : ids.SandboxId) (vm : ids.VmId)
    (slot : ids.NetSlotId) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    t ≠ rec.owner →
    handle_ingress w (Actor.Tenant t) sid vm slot =
      ok (core.result.Result.Err AuxiliaryReject.Unauthorized)

/-- Exact capability characterization for `handle_exec`: for a `Running`, non-terminal sandbox and
authorized actor, `handle_exec` succeeds iff `rec.effective` is `Authority.Running` bound to the
exact `(sid, rec.generation, vm)` tuple (rejecting `Closed`, `Paused`, and mismatched authority). -/
@[qedup.spec id := "handle_exec_capability_iff", root := "sandbox_controller_core::auxiliary::handle_exec"]
def HandleExecCapabilityIff : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (vm : ids.VmId) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    (actor = Actor.Tenant rec.owner ∨ actor = Actor.SystemController) →
    ((∃ dec, handle_exec w actor sid vm = ok (core.result.Result.Ok dec)) ↔
      ∃ (ws : ids.FsId) (acc : WorkspaceApiAccess) (slot : ids.NetSlotId) (pol : NetworkPolicy),
        rec.effective = Authority.Running sid rec.generation vm ws acc slot pol)

/-- Exact capability characterization for `handle_ingress`: for a `Running`, non-terminal sandbox
and authorized actor, `handle_ingress` succeeds iff `rec.effective` is `Authority.Running` bound
to the exact `(sid, rec.generation, vm, slot, rec.policy)` tuple. -/
@[qedup.spec id := "handle_ingress_capability_iff", root := "sandbox_controller_core::auxiliary::handle_ingress"]
def HandleIngressCapabilityIff : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (vm : ids.VmId)
    (slot : ids.NetSlotId) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    (actor = Actor.Tenant rec.owner ∨ actor = Actor.SystemController) →
    ((∃ dec, handle_ingress w actor sid vm slot = ok (core.result.Result.Ok dec)) ↔
      ∃ (ws : ids.FsId) (acc : WorkspaceApiAccess),
        rec.effective = Authority.Running sid rec.generation vm ws acc slot rec.policy)

/-- Exact capability characterization for `handle_file_read`: for a `Running`, non-terminal
sandbox at matching generation with an authorized actor, `handle_file_read` succeeds iff
`rec.effective` is `Authority.Running` bound to `(sid, rec.generation, _, rec.workspace,
rec.workspace_access, _, _)`. -/
@[qedup.spec id := "handle_file_read_capability_iff", root := "sandbox_controller_core::auxiliary::handle_file_read"]
def HandleFileReadCapabilityIff : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    gen = rec.generation →
    (actor = Actor.Tenant rec.owner ∨ actor = Actor.SystemController) →
    ((∃ dec, handle_file_read w actor sid gen = ok (core.result.Result.Ok dec)) ↔
      ∃ (vm : ids.VmId) (slot : ids.NetSlotId) (pol : NetworkPolicy),
        rec.effective =
          Authority.Running sid rec.generation vm rec.workspace rec.workspace_access slot pol)

/-- Exact capability characterization for `handle_file_write`: for a `Running`, non-terminal
sandbox at matching generation with an authorized actor, `handle_file_write` succeeds iff
`rec.effective` is `Authority.Running` bound to `(sid, rec.generation, _, rec.workspace,
rec.workspace_access, _, _)`. -/
@[qedup.spec id := "handle_file_write_capability_iff", root := "sandbox_controller_core::auxiliary::handle_file_write"]
def HandleFileWriteCapabilityIff : Prop :=
  ∀ (w : World) (actor : Actor) (sid : ids.SandboxId) (gen : Std.U64) (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    rec.phase = Phase.Running →
    rec.terminal = false →
    gen = rec.generation →
    (actor = Actor.Tenant rec.owner ∨ actor = Actor.SystemController) →
    ((∃ dec, handle_file_write w actor sid gen = ok (core.result.Result.Ok dec)) ↔
      ∃ (vm : ids.VmId) (slot : ids.NetSlotId) (pol : NetworkPolicy),
        rec.effective =
          Authority.Running sid rec.generation vm rec.workspace rec.workspace_access slot pol)

/-- Exact egress admission gate characterization: `egress_admission_gate` admits iff the sandbox
is non-terminal `Running` and `rec.effective` is `Authority.Running` bound to the exact
`(sid, rec.generation, vm, slot, rec.policy)` tuple. -/
@[qedup.spec id := "egress_admission_gate_iff", root := "sandbox_controller_core::auxiliary::egress_admission_gate"]
def EgressAdmissionGateIff : Prop :=
  ∀ (w : World) (sid : ids.SandboxId) (vm : ids.VmId) (slot : ids.NetSlotId)
    (rec : SandboxRecord),
    store.Store.get ids.SandboxId.Insts.CoreCmpPartialEqSandboxId w.sandboxes sid = ok (some rec) →
    (egress_admission_gate w sid vm slot = ok (core.result.Result.Ok ()) ↔
      (rec.phase = Phase.Running ∧
       rec.terminal = false ∧
       ∃ (ws : ids.FsId) (acc : WorkspaceApiAccess),
         rec.effective = Authority.Running sid rec.generation vm ws acc slot rec.policy))

end Proofs.Units.ControllerCore.AccessGate
