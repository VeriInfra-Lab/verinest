import Qedup
import Aeneas
import Proofs.Units.HostService.IdlePolicy.Contract

namespace Proofs.Units.HostService.IdlePolicy

open Aeneas Aeneas.Std Result
open Extracted.SandproofHostService
open Extracted.SandproofHostService.data_gateway.activity

@[qedup.proof of := DecideIdleActionExhaustive]
theorem decide_idle_action_exhaustive_ok : DecideIdleActionExhaustive := by
  intro phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms on_timeout
  unfold decide_idle_action
  by_cases hReg : now_ms < last_activity_ms
  · simp only [hReg, ↓reduceIte, ok.injEq, reduceCtorEq, true_iff, false_iff]
    refine ⟨by scalar_tac, ?_, ?_, ?_⟩
    · intro h; rcases h with ⟨hGe, _⟩; scalar_tac
    · intro h; rcases h with ⟨hGe, _⟩; scalar_tac
    · intro h; rcases h with ⟨hGe, _⟩; scalar_tac
  · rw [if_neg hReg]
    have hGe : last_activity_ms.val ≤ now_ms.val := by scalar_tac
    have hSub : ∃ diff : Std.U64, now_ms - last_activity_ms = ok diff ∧
        diff.val = now_ms.val - last_activity_ms.val := by
      obtain ⟨diff, hDiff, hDiffVal⟩ := Aeneas.Std.WP.spec_imp_exists
        (U64.sub_spec (x := now_ms) (y := last_activity_ms) (by scalar_tac))
      exact ⟨diff, hDiff, by scalar_tac⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ok.injEq, reduceCtorEq, false_iff]
      cases phase_is_running <;> try simp
      · by_cases hL : active_user_leases > 0#u64
        · simp [hL]; scalar_tac
        · by_cases hP : has_pending_intent
          · simp [hL, hP]; scalar_tac
          · by_cases hT : idle_timeout_ms = 0#u64
            · simp [hL, hP, hT]; scalar_tac
            · by_cases hA : last_activity_ms = 0#u64
              · simp [hL, hP, hT, hA]; scalar_tac
              · rcases hSub with ⟨diff, hDiff, _⟩
                rw [if_neg hL, if_neg hP, if_neg hT, if_neg hA, hDiff]
                simp only [bind_tc_ok]
                by_cases hLt : diff < idle_timeout_ms
                · simp [hLt]; scalar_tac
                · rw [if_neg hLt]
                  cases on_timeout <;> (simp; scalar_tac)
    · cases phase_is_running
      · simp [hGe]
      · by_cases hL : active_user_leases > 0#u64
        · simp [hL, hGe, show 0 < active_user_leases.val by scalar_tac]
        · have hL0 : active_user_leases.val = 0 := by scalar_tac
          cases has_pending_intent
          · by_cases hT : idle_timeout_ms = 0#u64
            · simp [hL, hT, hGe, show idle_timeout_ms.val = 0 by scalar_tac]
            · by_cases hA : last_activity_ms = 0#u64
              · simp [hL, hT, hA, hGe, show last_activity_ms.val = 0 by scalar_tac]
              · rcases hSub with ⟨diff, hDiff, hDiffVal⟩
                simp only [↓reduceIte, hL, hT, hA, Bool.false_eq_true, hDiff, bind_tc_ok]
                by_cases hLt : diff < idle_timeout_ms
                · have hLtNat : diff.val < idle_timeout_ms.val := by scalar_tac
                  simp [hLt, hGe, show now_ms.val - last_activity_ms.val < idle_timeout_ms.val by omega]
                · rw [if_neg hLt]
                  have hGeT : idle_timeout_ms.val ≤ now_ms.val - last_activity_ms.val := by
                    have : ¬(diff.val < idle_timeout_ms.val) := by
                      intro h; exact hLt (by scalar_tac)
                    omega
                  have hTPos : 0 < idle_timeout_ms.val := by scalar_tac
                  have hAPos : 0 < last_activity_ms.val := by scalar_tac
                  cases on_timeout <;>
                    simp only [ok.injEq, reduceCtorEq, false_iff, not_and, not_or]
                  · intro _; exact ⟨by simp, by omega, by simp, by omega, by omega, by omega⟩
                  · intro _; exact ⟨by simp, by omega, by simp, by omega, by omega, by omega⟩
          · simp [hL, hGe]
    · cases phase_is_running
      · simp
      · by_cases hL : active_user_leases > 0#u64
        · simp [hL, show ¬(active_user_leases.val = 0) by scalar_tac]
        · have hL0 : active_user_leases.val = 0 := by scalar_tac
          cases has_pending_intent
          · by_cases hT : idle_timeout_ms = 0#u64
            · simp [hL, hT, show ¬(0 < idle_timeout_ms.val) by scalar_tac]
            · by_cases hA : last_activity_ms = 0#u64
              · simp [hL, hT, hA, show ¬(0 < last_activity_ms.val) by scalar_tac]
              · have hTPos : 0 < idle_timeout_ms.val := by scalar_tac
                have hAPos : 0 < last_activity_ms.val := by scalar_tac
                rcases hSub with ⟨diff, hDiff, hDiffVal⟩
                simp only [↓reduceIte, hL, hT, hA, Bool.false_eq_true, hDiff, bind_tc_ok]
                by_cases hLt : diff < idle_timeout_ms
                · have hLtNat : diff.val < idle_timeout_ms.val := by scalar_tac
                  simp [hLt, hGe, hL0, hTPos, hAPos]
                  intro hGeT
                  omega
                · have hGeT : idle_timeout_ms.val ≤ now_ms.val - last_activity_ms.val := by
                    have : ¬(diff.val < idle_timeout_ms.val) := by
                      intro h; exact hLt (by scalar_tac)
                    omega
                  rw [if_neg hLt]
                  cases on_timeout <;> simp [hGe, hL0, hTPos, hAPos, hGeT]
          · simp [hL]
    · cases phase_is_running
      · simp
      · by_cases hL : active_user_leases > 0#u64
        · simp [hL, show ¬(active_user_leases.val = 0) by scalar_tac]
        · have hL0 : active_user_leases.val = 0 := by scalar_tac
          cases has_pending_intent
          · by_cases hT : idle_timeout_ms = 0#u64
            · simp [hL, hT, show ¬(0 < idle_timeout_ms.val) by scalar_tac]
            · by_cases hA : last_activity_ms = 0#u64
              · simp [hL, hT, hA, show ¬(0 < last_activity_ms.val) by scalar_tac]
              · have hTPos : 0 < idle_timeout_ms.val := by scalar_tac
                have hAPos : 0 < last_activity_ms.val := by scalar_tac
                rcases hSub with ⟨diff, hDiff, hDiffVal⟩
                simp only [↓reduceIte, hL, hT, hA, Bool.false_eq_true, hDiff, bind_tc_ok]
                by_cases hLt : diff < idle_timeout_ms
                · have hLtNat : diff.val < idle_timeout_ms.val := by scalar_tac
                  simp [hLt, hGe, hL0, hTPos, hAPos]
                  intro hGeT
                  omega
                · have hGeT : idle_timeout_ms.val ≤ now_ms.val - last_activity_ms.val := by
                    have : ¬(diff.val < idle_timeout_ms.val) := by
                      intro h; exact hLt (by scalar_tac)
                    omega
                  rw [if_neg hLt]
                  cases on_timeout <;> simp [hGe, hL0, hTPos, hAPos, hGeT]
          · simp [hL]

@[qedup.proof of := ActiveLeaseForbidsIdleUnload]
theorem active_lease_forbids_idle_unload_ok : ActiveLeaseForbidsIdleUnload := by
  intro phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms on_timeout hPos
  rcases decide_idle_action_exhaustive_ok phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms on_timeout with ⟨_, hKeep, hUnload, hDestroy⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases hUnload.mp h with ⟨_, _, h0, _⟩
    omega
  · intro h
    rcases hDestroy.mp h with ⟨_, _, h0, _⟩
    omega
  · intro hGe
    exact hKeep.mpr ⟨hGe, Or.inr (Or.inl hPos)⟩

@[qedup.proof of := ClockRegressionFailsClosed]
theorem clock_regression_fails_closed_ok : ClockRegressionFailsClosed := by
  intro phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms on_timeout
  exact (decide_idle_action_exhaustive_ok phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms on_timeout).1.symm

@[qedup.proof of := DefaultTimeoutNeverDestroys]
theorem default_timeout_never_destroys_ok : DefaultTimeoutNeverDestroys := by
  intro phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms h
  rcases (decide_idle_action_exhaustive_ok phase_is_running active_user_leases has_pending_intent
    now_ms last_activity_ms idle_timeout_ms
    sandproof_protocol.lifecycle.idle.TimeoutAction.Pause).2.2.2.mp h with
    ⟨_, _, _, _, _, _, _, hEq⟩
  cases hEq

@[qedup.proof of := UninitializedActivityStaysRunning]
theorem uninitialized_activity_stays_running_ok : UninitializedActivityStaysRunning := by
  intro phase_is_running active_user_leases has_pending_intent
    now_ms idle_timeout_ms on_timeout
  exact (decide_idle_action_exhaustive_ok phase_is_running active_user_leases has_pending_intent
    now_ms 0#u64 idle_timeout_ms on_timeout).2.1.mpr
    ⟨by scalar_tac, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

end Proofs.Units.HostService.IdlePolicy
