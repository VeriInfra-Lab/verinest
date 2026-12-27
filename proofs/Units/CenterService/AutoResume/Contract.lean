import Qedup
import Aeneas
import Extracted.SandproofCenterService.Types
import Extracted.SandproofCenterService.Funs

namespace Proofs.Units.CenterService.AutoResume

open Aeneas Aeneas.Std Result
open Extracted.SandproofCenterService
open Extracted.SandproofCenterService.auto_resume

/-- Exact 6-branch `↔` classification of `decide_auto_resume_gate`. -/
@[qedup.spec id := "decide_auto_resume_gate_exhaustive", root := "sandproof_center_service::auto_resume::decide_auto_resume_gate"]
def DecideAutoResumeGateExhaustive : Prop :=
  ∀ (session_phase : AutoResumePhaseKind)
    (auto_resume_enabled inflight_wake_exists is_user_data_request terminal_or_destroyed : Bool),
    (decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.RejectTerminal ↔
      (terminal_or_destroyed = true ∨ session_phase = AutoResumePhaseKind.Terminal)) ∧
    (decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.ForwardToRunning ↔
      (terminal_or_destroyed = false ∧ session_phase = AutoResumePhaseKind.Running)) ∧
    (decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.RejectAutoResumeDisabled ↔
      (terminal_or_destroyed = false ∧
       session_phase ≠ AutoResumePhaseKind.Terminal ∧
       session_phase ≠ AutoResumePhaseKind.Running ∧
       (is_user_data_request = false ∨ auto_resume_enabled = false))) ∧
    (decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.WaitForUnloadingThenResume ↔
      (terminal_or_destroyed = false ∧
       session_phase = AutoResumePhaseKind.Unloading ∧
       is_user_data_request = true ∧
       auto_resume_enabled = true)) ∧
    (decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.JoinInflightResume ↔
      (terminal_or_destroyed = false ∧
       is_user_data_request = true ∧
       auto_resume_enabled = true ∧
       (session_phase = AutoResumePhaseKind.Resuming ∨
        session_phase = AutoResumePhaseKind.Creating ∨
        (session_phase = AutoResumePhaseKind.Unloaded ∧ inflight_wake_exists = true)))) ∧
    (decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.StartSingleflightResume ↔
      (terminal_or_destroyed = false ∧
       session_phase = AutoResumePhaseKind.Unloaded ∧
       is_user_data_request = true ∧
       auto_resume_enabled = true ∧
       inflight_wake_exists = false))

/-- When an in-flight wake already exists (`inflight_wake_exists = true`), no second leader
can start a duplicate `Resume`. -/
@[qedup.spec id := "singleflight_prevents_duplicate_resume", root := "sandproof_center_service::auto_resume::decide_auto_resume_gate"]
def SingleflightPreventsDuplicateResume : Prop :=
  ∀ (session_phase : AutoResumePhaseKind)
    (auto_resume_enabled is_user_data_request terminal_or_destroyed : Bool),
    decide_auto_resume_gate session_phase auto_resume_enabled true
      is_user_data_request terminal_or_destroyed ≠
      ok AutoResumeGateDecision.StartSingleflightResume

/-- Terminal or destroyed sessions always fail closed with `RejectTerminal`. -/
@[qedup.spec id := "terminal_session_never_auto_resumed", root := "sandproof_center_service::auto_resume::decide_auto_resume_gate"]
def TerminalSessionNeverAutoResumed : Prop :=
  ∀ (session_phase : AutoResumePhaseKind)
    (auto_resume_enabled inflight_wake_exists is_user_data_request terminal_or_destroyed : Bool),
    (terminal_or_destroyed = true ∨ session_phase = AutoResumePhaseKind.Terminal) ↔
      decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.RejectTerminal

/-- Unloading sessions wait before initiating a resume whenever auto-resume is enabled for a
non-terminal user data request. -/
@[qedup.spec id := "unloading_waits_before_resume", root := "sandproof_center_service::auto_resume::decide_auto_resume_gate"]
def UnloadingWaitsBeforeResume : Prop :=
  ∀ (session_phase : AutoResumePhaseKind)
    (auto_resume_enabled inflight_wake_exists is_user_data_request terminal_or_destroyed : Bool),
    (session_phase = AutoResumePhaseKind.Unloading ∧
     auto_resume_enabled = true ∧
     is_user_data_request = true ∧
     terminal_or_destroyed = false) ↔
      decide_auto_resume_gate session_phase auto_resume_enabled inflight_wake_exists
        is_user_data_request terminal_or_destroyed =
        ok AutoResumeGateDecision.WaitForUnloadingThenResume

/-- Exhaustive exact classification of all 9 `SessionPhase` variants under
`session_phase_to_auto_resume_kind`. -/
@[qedup.spec id := "session_phase_to_auto_resume_kind_exhaustive", root := "sandproof_center_service::auto_resume::session_phase_to_auto_resume_kind"]
def SessionPhaseToAutoResumeKindExhaustive : Prop :=
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Running =
    ok AutoResumePhaseKind.Running ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Renewing =
    ok AutoResumePhaseKind.Running ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Unloading =
    ok AutoResumePhaseKind.Unloading ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Unloaded =
    ok AutoResumePhaseKind.Unloaded ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Resuming =
    ok AutoResumePhaseKind.Resuming ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Creating =
    ok AutoResumePhaseKind.Creating ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.StateLost =
    ok AutoResumePhaseKind.Terminal ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Terminating =
    ok AutoResumePhaseKind.Terminal ∧
  session_phase_to_auto_resume_kind sandproof_center_core.lifecycle.SessionPhase.Cleaned =
    ok AutoResumePhaseKind.Terminal

end Proofs.Units.CenterService.AutoResume
