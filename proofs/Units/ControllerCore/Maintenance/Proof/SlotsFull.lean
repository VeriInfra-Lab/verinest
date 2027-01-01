import Qedup
import Proofs.Units.ControllerCore.Maintenance.Contract

namespace Proofs.Units.ControllerCore.Maintenance

open Aeneas Aeneas.Std Result
open Extracted.SandboxControllerCore
open Extracted.SandboxControllerCore.maintenance.slots

@[qedup.proof of := SlotsBindFreshOccupies]
theorem slots_bind_fresh_occupies_ok : SlotsBindFreshOccupies := by
  intro pos binding
  simp [reduce_slot]

@[qedup.proof of := SlotsBindRebindStrictlyNewerOccupies]
theorem slots_bind_rebind_strictly_newer_occupies_ok : SlotsBindRebindStrictlyNewerOccupies := by
  intro pos prior binding hFree hLt
  cases prior with
  | mk old phase =>
    subst hFree
    simp [reduce_slot,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
      HostSlotPhase.read_discriminant,
      Nat.not_le_of_lt hLt]

@[qedup.proof of := SlotsBeginReleaseRejectsFree]
theorem slots_begin_release_rejects_free_ok : SlotsBeginReleaseRejectsFree := by
  intro pos prior hFree
  cases prior with
  | mk old phase =>
    subst hFree
    simp [reduce_slot,
      core.result.Result.Insts.CoreOpsTry.branch,
      HostBinding.Insts.CoreCmpPartialEqHostBinding.eq,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
      HostSlotPhase.read_discriminant,
      ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq]

@[qedup.proof of := SlotsBeginReleaseTransitionsToReleasing]
theorem slots_begin_release_transitions_to_releasing_ok : SlotsBeginReleaseTransitionsToReleasing := by
  intro pos prior hOcc
  cases prior with
  | mk old phase =>
    subst hOcc
    simp [reduce_slot,
      core.result.Result.Insts.CoreOpsTry.branch,
      HostBinding.Insts.CoreCmpPartialEqHostBinding.eq,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
      HostSlotPhase.read_discriminant,
      ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq]

@[qedup.proof of := SlotsConfirmReleaseTransitionsToFree]
theorem slots_confirm_release_transitions_to_free_ok : SlotsConfirmReleaseTransitionsToFree := by
  intro pos prior hRel
  cases prior with
  | mk old phase =>
    subst hRel
    simp [reduce_slot,
      core.result.Result.Insts.CoreOpsTry.branch,
      HostBinding.Insts.CoreCmpPartialEqHostBinding.eq,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
      HostSlotPhase.read_discriminant,
      ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
      ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
      ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
      ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq]

private theorem host_binding_eq_iff (a b : HostBinding) :
    ∃ r : Bool, HostBinding.Insts.CoreCmpPartialEqHostBinding.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  cases a with
  | mk o1 s1 g1 v1 n1 =>
    cases b with
    | mk o2 s2 g2 v2 n2 =>
      unfold HostBinding.Insts.CoreCmpPartialEqHostBinding.eq
      simp only [ids.TenantId.Insts.CoreCmpPartialEqTenantId.eq,
        ids.SandboxId.Insts.CoreCmpPartialEqSandboxId.eq,
        ids.VmId.Insts.CoreCmpPartialEqVmId.eq,
        ids.NetSlotId.Insts.CoreCmpPartialEqNetSlotId.eq,
        bind_tc_ok]
      by_cases h1 : o1 = o2 <;> by_cases h2 : s1 = s2 <;> by_cases h3 : g1 = g2 <;>
        by_cases h4 : v1 = v2 <;> by_cases h5 : n1 = n2 <;>
        simp [h1, h2, h3, h4, h5]

@[qedup.proof of := SlotsBindOkIff]
theorem slots_bind_ok_iff_ok : SlotsBindOkIff := by
  intro previous pos expected_previous binding next
  unfold reduce_slot
  cases previous with
  | none =>
    cases expected_previous with
    | none =>
      simp [eq_comm]
    | some exp =>
      simp
  | some prior =>
    cases prior with
    | mk old phase =>
      cases expected_previous with
      | none =>
        simp
      | some exp =>
        simp only [ids.VmId.Insts.CoreCmpPartialEqVmId.eq, bind_tc_ok]
        by_cases hExp : old.vm = exp
        · subst hExp
          cases phase
          · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
              HostSlotPhase.read_discriminant, bind_tc_ok]
          · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
              HostSlotPhase.read_discriminant, bind_tc_ok]
          · by_cases hLe : binding.vm.val ≤ old.vm.val
            · have hNotLt : ¬(old.vm.val < binding.vm.val) := by omega
              simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
                HostSlotPhase.read_discriminant, bind_tc_ok, hLe, hNotLt]
            · have hLt : old.vm.val < binding.vm.val := by omega
              simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
                HostSlotPhase.read_discriminant, bind_tc_ok, hLe, hLt]
              exact eq_comm
        · simp [hExp]
          intro _ heq _
          exact absurd heq.symm hExp

@[qedup.proof of := SlotsBeginReleaseOkIff]
theorem slots_begin_release_ok_iff_ok : SlotsBeginReleaseOkIff := by
  intro previous pos binding next
  unfold reduce_slot
  cases previous with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | some prior =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_ok]
    rcases host_binding_eq_iff prior.binding binding with ⟨b, hb, hbIff⟩
    rw [hb, bind_tc_ok]
    cases b
    · simp only [Bool.false_eq_true, not_false_eq_true, decide_true,
        bind_tc_ok, ↓reduceIte, ok.injEq, reduceCtorEq, false_iff, not_and, not_exists]
      rintro _ p hp heq _
      cases hp
      exact absurd (hbIff.mpr heq) (by decide)
    · have hEq : prior.binding = binding := hbIff.mp rfl
      cases hPh : prior.phase <;>
        simp [HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
          HostSlotPhase.read_discriminant, hEq, hPh, eq_comm]

@[qedup.proof of := SlotsConfirmReleaseOkIff]
theorem slots_confirm_release_ok_iff_ok : SlotsConfirmReleaseOkIff := by
  intro previous pos binding next
  unfold reduce_slot
  cases previous with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | some prior =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_ok]
    rcases host_binding_eq_iff prior.binding binding with ⟨b, hb, hbIff⟩
    rw [hb, bind_tc_ok]
    cases b
    · simp only [Bool.false_eq_true, not_false_eq_true, decide_true,
        bind_tc_ok, ↓reduceIte, ok.injEq, reduceCtorEq, false_iff, not_and, not_exists]
      rintro _ p hp heq _
      cases hp
      exact absurd (hbIff.mpr heq) (by decide)
    · have hEq : prior.binding = binding := hbIff.mp rfl
      cases hPh : prior.phase <;>
        simp [HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
          HostSlotPhase.read_discriminant, hEq, hPh, eq_comm]

@[qedup.proof of := SlotsCheckOccupiedOkIff]
theorem slots_check_occupied_ok_iff_ok : SlotsCheckOccupiedOkIff := by
  intro previous pos binding next
  unfold reduce_slot
  cases previous with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | some prior =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_ok]
    rcases host_binding_eq_iff prior.binding binding with ⟨b, hb, hbIff⟩
    rw [hb, bind_tc_ok]
    cases b
    · simp only [Bool.false_eq_true, not_false_eq_true, decide_true,
        bind_tc_ok, ↓reduceIte, ok.injEq, reduceCtorEq, false_iff, not_and]
      intro hp heq _
      cases hp
      exact absurd (hbIff.mpr heq) (by decide)
    · have hEq : prior.binding = binding := hbIff.mp rfl
      cases hPh : prior.phase <;>
        simp [HostSlotPhase.Insts.CoreCmpPartialEqHostSlotPhase.eq,
          HostSlotPhase.read_discriminant]
      · rintro rfl; exact ⟨hEq, hPh⟩
      · rintro rfl _; rw [hPh]; simp
      · rintro rfl _; rw [hPh]; simp

end Proofs.Units.ControllerCore.Maintenance
