import Qedup
import Aeneas
import Extracted.SandproofHostService.Types
import Extracted.SandproofHostService.Funs

namespace Proofs.Units.HostService.IdlePolicy

open Aeneas Aeneas.Std Result
open Extracted.SandproofHostService
open Extracted.SandproofHostService.data_gateway.activity

/-- Exact 4-branch `↔` classification of `decide_idle_action`:
- `RejectClockRegression` iff `now_ms < last_activity_ms`;
- `KeepRunning` iff `last_activity_ms ≤ now_ms` and either not running, active user leases `> 0`,
  pending intent, `idle_timeout_ms = 0`, `last_activity_ms = 0`, or elapsed `< idle_timeout_ms`;
- `TriggerSafeUnload` iff running, zero active leases, no pending intent, nonzero timeout and
  activity timestamp, elapsed `≥ idle_timeout_ms`, and `on_timeout = TimeoutAction.Pause`;
- `TriggerDestroy` iff the same idle trigger conditions hold with `on_timeout = TimeoutAction.Destroy`. -/
@[qedup.spec id := "decide_idle_action_exhaustive", root := "sandproof_host_service::data_gateway::activity::decide_idle_action"]
def DecideIdleActionExhaustive : Prop :=
  ∀ (phase_is_running : Bool) (active_user_leases : Std.U64) (has_pending_intent : Bool)
    (now_ms last_activity_ms idle_timeout_ms : Std.U64)
    (on_timeout : sandproof_protocol.lifecycle.idle.TimeoutAction),
    (decide_idle_action phase_is_running active_user_leases has_pending_intent
        now_ms last_activity_ms idle_timeout_ms on_timeout =
        ok IdleTransitionDecision.RejectClockRegression ↔
      now_ms.val < last_activity_ms.val) ∧
    (decide_idle_action phase_is_running active_user_leases has_pending_intent
        now_ms last_activity_ms idle_timeout_ms on_timeout =
        ok IdleTransitionDecision.KeepRunning ↔
      (last_activity_ms.val ≤ now_ms.val ∧
       (phase_is_running = false ∨
        0 < active_user_leases.val ∨
        has_pending_intent = true ∨
        idle_timeout_ms.val = 0 ∨
        last_activity_ms.val = 0 ∨
        now_ms.val - last_activity_ms.val < idle_timeout_ms.val))) ∧
    (decide_idle_action phase_is_running active_user_leases has_pending_intent
        now_ms last_activity_ms idle_timeout_ms on_timeout =
        ok IdleTransitionDecision.TriggerSafeUnload ↔
      (last_activity_ms.val ≤ now_ms.val ∧
       phase_is_running = true ∧
       active_user_leases.val = 0 ∧
       has_pending_intent = false ∧
       0 < idle_timeout_ms.val ∧
       0 < last_activity_ms.val ∧
       idle_timeout_ms.val ≤ now_ms.val - last_activity_ms.val ∧
       on_timeout = sandproof_protocol.lifecycle.idle.TimeoutAction.Pause)) ∧
    (decide_idle_action phase_is_running active_user_leases has_pending_intent
        now_ms last_activity_ms idle_timeout_ms on_timeout =
        ok IdleTransitionDecision.TriggerDestroy ↔
      (last_activity_ms.val ≤ now_ms.val ∧
       phase_is_running = true ∧
       active_user_leases.val = 0 ∧
       has_pending_intent = false ∧
       0 < idle_timeout_ms.val ∧
       0 < last_activity_ms.val ∧
       idle_timeout_ms.val ≤ now_ms.val - last_activity_ms.val ∧
       on_timeout = sandproof_protocol.lifecycle.idle.TimeoutAction.Destroy))

/-- Any active user data lease (`active_user_leases > 0`) forbids idle unload or destruction,
and returns `KeepRunning` whenever the clock has not regressed (`last_activity_ms ≤ now_ms`). -/
@[qedup.spec id := "active_lease_forbids_idle_unload", root := "sandproof_host_service::data_gateway::activity::decide_idle_action"]
def ActiveLeaseForbidsIdleUnload : Prop :=
  ∀ (phase_is_running : Bool) (active_user_leases : Std.U64) (has_pending_intent : Bool)
    (now_ms last_activity_ms idle_timeout_ms : Std.U64)
    (on_timeout : sandproof_protocol.lifecycle.idle.TimeoutAction),
    0 < active_user_leases.val →
    decide_idle_action phase_is_running active_user_leases has_pending_intent
      now_ms last_activity_ms idle_timeout_ms on_timeout ≠
      ok IdleTransitionDecision.TriggerSafeUnload ∧
    decide_idle_action phase_is_running active_user_leases has_pending_intent
      now_ms last_activity_ms idle_timeout_ms on_timeout ≠
      ok IdleTransitionDecision.TriggerDestroy ∧
    (last_activity_ms.val ≤ now_ms.val →
      decide_idle_action phase_is_running active_user_leases has_pending_intent
        now_ms last_activity_ms idle_timeout_ms on_timeout =
        ok IdleTransitionDecision.KeepRunning)

/-- Clock regression (`now_ms < last_activity_ms`) fails closed with `RejectClockRegression`. -/
@[qedup.spec id := "clock_regression_fails_closed", root := "sandproof_host_service::data_gateway::activity::decide_idle_action"]
def ClockRegressionFailsClosed : Prop :=
  ∀ (phase_is_running : Bool) (active_user_leases : Std.U64) (has_pending_intent : Bool)
    (now_ms last_activity_ms idle_timeout_ms : Std.U64)
    (on_timeout : sandproof_protocol.lifecycle.idle.TimeoutAction),
    now_ms.val < last_activity_ms.val ↔
      decide_idle_action phase_is_running active_user_leases has_pending_intent
        now_ms last_activity_ms idle_timeout_ms on_timeout =
        ok IdleTransitionDecision.RejectClockRegression

/-- Default pause timeout action (`on_timeout = TimeoutAction.Pause`) never triggers destruction. -/
@[qedup.spec id := "default_timeout_never_destroys", root := "sandproof_host_service::data_gateway::activity::decide_idle_action"]
def DefaultTimeoutNeverDestroys : Prop :=
  ∀ (phase_is_running : Bool) (active_user_leases : Std.U64) (has_pending_intent : Bool)
    (now_ms last_activity_ms idle_timeout_ms : Std.U64),
    decide_idle_action phase_is_running active_user_leases has_pending_intent
      now_ms last_activity_ms idle_timeout_ms
      sandproof_protocol.lifecycle.idle.TimeoutAction.Pause ≠
      ok IdleTransitionDecision.TriggerDestroy

/-- Uninitialized activity (`last_activity_ms = 0`) fails safe by keeping the sandbox running. -/
@[qedup.spec id := "uninitialized_activity_stays_running", root := "sandproof_host_service::data_gateway::activity::decide_idle_action"]
def UninitializedActivityStaysRunning : Prop :=
  ∀ (phase_is_running : Bool) (active_user_leases : Std.U64) (has_pending_intent : Bool)
    (now_ms idle_timeout_ms : Std.U64)
    (on_timeout : sandproof_protocol.lifecycle.idle.TimeoutAction),
    decide_idle_action phase_is_running active_user_leases has_pending_intent
      now_ms 0#u64 idle_timeout_ms on_timeout =
      ok IdleTransitionDecision.KeepRunning

end Proofs.Units.HostService.IdlePolicy
