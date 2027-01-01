import Qedup
import Aeneas
import Extracted.SandboxControllerCore.Types
import Extracted.SandboxControllerCore.Funs

namespace Proofs.Units.ControllerCore.Maintenance

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.maintenance.slots

/-- Binding a previously unused (`none`) host slot with `expected_previous = none`
occupies the slot with the requested binding. -/
@[qedup.spec id := "slots_bind_fresh_occupies", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsBindFreshOccupies : Prop :=
  ∀ (pos : HostSlotId) (binding : HostBinding),
    reduce_slot none (SlotInput.Bind pos none binding) =
      ok (core.result.Result.Ok { binding := binding, phase := HostSlotPhase.Occupied })

/-- Rebinding a `Free` host slot with a strictly greater `VmId` occupies the slot with the new binding. -/
@[qedup.spec id := "slots_bind_rebind_strictly_newer_occupies", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsBindRebindStrictlyNewerOccupies : Prop :=
  ∀ (pos : HostSlotId) (prior : HostSlotRecord) (binding : HostBinding),
    prior.phase = HostSlotPhase.Free →
    prior.binding.vm.val < binding.vm.val →
    reduce_slot (some prior) (SlotInput.Bind pos (some prior.binding.vm) binding) =
      ok (core.result.Result.Ok { binding := binding, phase := HostSlotPhase.Occupied })

/-- Beginning release on an already `Free` slot rejects with `SlotReject.NotOccupied`. -/
@[qedup.spec id := "slots_begin_release_rejects_free", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsBeginReleaseRejectsFree : Prop :=
  ∀ (pos : HostSlotId) (prior : HostSlotRecord),
    prior.phase = HostSlotPhase.Free →
    reduce_slot (some prior) (SlotInput.BeginRelease pos prior.binding) =
      ok (core.result.Result.Err SlotReject.NotOccupied)

/-- Beginning release on a matching `Occupied` slot transitions cleanly to `HostSlotPhase.Releasing`. -/
@[qedup.spec id := "slots_begin_release_transitions_to_releasing", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsBeginReleaseTransitionsToReleasing : Prop :=
  ∀ (pos : HostSlotId) (prior : HostSlotRecord),
    prior.phase = HostSlotPhase.Occupied →
    reduce_slot (some prior) (SlotInput.BeginRelease pos prior.binding) =
      ok (core.result.Result.Ok { binding := prior.binding, phase := HostSlotPhase.Releasing })

/-- Confirming release on a matching `Releasing` slot transitions cleanly to `HostSlotPhase.Free`. -/
@[qedup.spec id := "slots_confirm_release_transitions_to_free", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsConfirmReleaseTransitionsToFree : Prop :=
  ∀ (pos : HostSlotId) (prior : HostSlotRecord),
    prior.phase = HostSlotPhase.Releasing →
    reduce_slot (some prior) (SlotInput.ConfirmRelease pos prior.binding) =
      ok (core.result.Result.Ok { binding := prior.binding, phase := HostSlotPhase.Free })

/-- Exact bidirectional `Ok` characterization for `SlotInput.Bind`:
succeeds with `next` iff `next = { binding, phase := Occupied }` and either
`(previous = none ∧ expected_previous = none)` OR
`(∃ prior, previous = some prior ∧ expected_previous = some prior.binding.vm ∧
  prior.phase = Free ∧ prior.binding.vm.val < binding.vm.val)`. -/
@[qedup.spec id := "slots_bind_ok_iff", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsBindOkIff : Prop :=
  ∀ (previous : Option HostSlotRecord) (pos : HostSlotId)
    (expected_previous : Option ids.VmId) (binding : HostBinding) (next : HostSlotRecord),
    reduce_slot previous (SlotInput.Bind pos expected_previous binding) =
      ok (core.result.Result.Ok next) ↔
      (next = { binding := binding, phase := HostSlotPhase.Occupied } ∧
       ((previous = none ∧ expected_previous = none) ∨
        (∃ prior, previous = some prior ∧
          expected_previous = some prior.binding.vm ∧
          prior.phase = HostSlotPhase.Free ∧
          prior.binding.vm.val < binding.vm.val)))

/-- Exact bidirectional `Ok` characterization for `SlotInput.BeginRelease`:
succeeds with `next` iff `previous = some prior`, `prior.binding = binding`,
`prior.phase ≠ Free`, and `next = { binding, phase := Releasing }`. -/
@[qedup.spec id := "slots_begin_release_ok_iff", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsBeginReleaseOkIff : Prop :=
  ∀ (previous : Option HostSlotRecord) (pos : HostSlotId)
    (binding : HostBinding) (next : HostSlotRecord),
    reduce_slot previous (SlotInput.BeginRelease pos binding) =
      ok (core.result.Result.Ok next) ↔
      (next = { binding := binding, phase := HostSlotPhase.Releasing } ∧
       ∃ prior, previous = some prior ∧
         prior.binding = binding ∧
         prior.phase ≠ HostSlotPhase.Free)

/-- Exact bidirectional `Ok` characterization for `SlotInput.ConfirmRelease`:
succeeds with `next` iff `previous = some prior`, `prior.binding = binding`,
`prior.phase ≠ Occupied`, and `next = { binding, phase := Free }`. -/
@[qedup.spec id := "slots_confirm_release_ok_iff", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsConfirmReleaseOkIff : Prop :=
  ∀ (previous : Option HostSlotRecord) (pos : HostSlotId)
    (binding : HostBinding) (next : HostSlotRecord),
    reduce_slot previous (SlotInput.ConfirmRelease pos binding) =
      ok (core.result.Result.Ok next) ↔
      (next = { binding := binding, phase := HostSlotPhase.Free } ∧
       ∃ prior, previous = some prior ∧
         prior.binding = binding ∧
         prior.phase ≠ HostSlotPhase.Occupied)

/-- Exact bidirectional `Ok` characterization for `SlotInput.CheckOccupied`:
succeeds with `next` iff `previous = some prior`, `prior.binding = binding`,
`prior.phase = Occupied`, and `next = prior`. -/
@[qedup.spec id := "slots_check_occupied_ok_iff", root := "sandbox_controller_core::maintenance::slots::reduce_slot"]
def SlotsCheckOccupiedOkIff : Prop :=
  ∀ (previous : Option HostSlotRecord) (pos : HostSlotId)
    (binding : HostBinding) (next : HostSlotRecord),
    reduce_slot previous (SlotInput.CheckOccupied pos binding) =
      ok (core.result.Result.Ok next) ↔
      (previous = some next ∧
       next.binding = binding ∧
       next.phase = HostSlotPhase.Occupied)

end Proofs.Units.ControllerCore.Maintenance
