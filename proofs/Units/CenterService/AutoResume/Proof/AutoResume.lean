import Qedup
import Aeneas
import Proofs.Units.CenterService.AutoResume.Contract

namespace Proofs.Units.CenterService.AutoResume

open Aeneas Aeneas.Std Result
open Extracted.SandproofCenterService
open Extracted.SandproofCenterService.auto_resume

@[qedup.proof of := DecideAutoResumeGateExhaustive]
theorem decide_auto_resume_gate_exhaustive_ok : DecideAutoResumeGateExhaustive := by
  intro session_phase auto_resume_enabled inflight_wake_exists
    is_user_data_request terminal_or_destroyed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    cases session_phase <;>
    cases auto_resume_enabled <;>
    cases inflight_wake_exists <;>
    cases is_user_data_request <;>
    cases terminal_or_destroyed <;>
    simp [decide_auto_resume_gate]

@[qedup.proof of := SingleflightPreventsDuplicateResume]
theorem singleflight_prevents_duplicate_resume_ok : SingleflightPreventsDuplicateResume := by
  intro session_phase auto_resume_enabled is_user_data_request terminal_or_destroyed h
  rcases (decide_auto_resume_gate_exhaustive_ok session_phase auto_resume_enabled true
    is_user_data_request terminal_or_destroyed).2.2.2.2.2.mp h with ⟨_, _, _, _, hFalse⟩
  cases hFalse

@[qedup.proof of := TerminalSessionNeverAutoResumed]
theorem terminal_session_never_auto_resumed_ok : TerminalSessionNeverAutoResumed := by
  intro session_phase auto_resume_enabled inflight_wake_exists
    is_user_data_request terminal_or_destroyed
  exact (decide_auto_resume_gate_exhaustive_ok session_phase auto_resume_enabled
    inflight_wake_exists is_user_data_request terminal_or_destroyed).1.symm

@[qedup.proof of := UnloadingWaitsBeforeResume]
theorem unloading_waits_before_resume_ok : UnloadingWaitsBeforeResume := by
  intro session_phase auto_resume_enabled inflight_wake_exists
    is_user_data_request terminal_or_destroyed
  constructor
  · rintro ⟨hP, hA, hD, hT⟩
    exact (decide_auto_resume_gate_exhaustive_ok session_phase auto_resume_enabled
      inflight_wake_exists is_user_data_request terminal_or_destroyed).2.2.2.1.mpr
      ⟨hT, hP, hD, hA⟩
  · intro h
    rcases (decide_auto_resume_gate_exhaustive_ok session_phase auto_resume_enabled
      inflight_wake_exists is_user_data_request terminal_or_destroyed).2.2.2.1.mp h with
      ⟨hT, hP, hD, hA⟩
    exact ⟨hP, hA, hD, hT⟩

@[qedup.proof of := SessionPhaseToAutoResumeKindExhaustive]
theorem session_phase_to_auto_resume_kind_exhaustive_ok :
    SessionPhaseToAutoResumeKindExhaustive := by
  unfold SessionPhaseToAutoResumeKindExhaustive
  simp [session_phase_to_auto_resume_kind]

end Proofs.Units.CenterService.AutoResume
