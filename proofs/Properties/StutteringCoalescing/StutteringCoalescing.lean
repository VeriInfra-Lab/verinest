import Qedup
import Aeneas
import Proofs.Units.ControllerService.CoordinatorFlow.Proof.CoordinatorFlow
import Proofs.Units.ControllerService.CrashDispatch.Proof.CrashDispatch

/-!
# PR-7 Transaction Fusion & Stuttering-Equivalence Coalescing

Composes the 3 PR-7 `stuttering.rs` coordinator barrier/batching contracts with `CrashDispatch`
to establish:
1. **`StutteringBarrierPreservation`**: over the real Aeneas-extracted `classify_command_barrier`
   and `decide_stutter_batch_flush`, all 3 linearization barriers (`ActivateVm`, `CommitSnapshot`,
   `StopVm`) plus `PrepareVm`, `ConfigureNetwork(Ipv4)`, `SealSnapshot`, and `AbortPrepare`
   (as well as unsupported `ConfigureNetwork(StaticAllowlist)`) never yield
   `CoalesceStutteringStep` and always force `FlushAndCommitBarrier`; `has_branch_freeze = true`,
   `is_publication_or_end = true`, budget exhaustion (`pending + cost > max_tx_inputs`), and
   `U64` overflow always force `FlushAndCommitBarrier`; `should_poll_capture_ends` polls iff
   non-terminal `Pausing`.
2. **`StutteringCrashRecoveryAlignment`**: every command classified as `CoalesceStutteringStep`
   lies in a valid `CrashDispatch.isValidLifecyclePhase`, maps to a non-`RejectInvalid` crash
   recovery route (in particular `ObserveOnly` when `obs = true`, always `ObserveOnly` for
   `DenyAll`/`ApplyFilePolicy`/`FreezeVm` even when `obs = false`, and genuine progress via
   `all12_commands_crash_progress_ok` on every actionable crash state), never coalesces
   `StaticAllowlist` or out-of-phase commands, and preserves launch-option recovery during
   coalesced `CleanupSlot` crash windows (`host_slot_requires_launch_options`).

The real PR-7 stuttering refinement against the extracted Rust state machine lives in
`Proofs.Properties.EndToEndTcbEnvelope` (`accumulateStutterStep` and `flushAndCommitBarrier`
gated by `classify_command_barrier` and `decide_stutter_batch_flush`).

Note (Stage 2 integration): P1 is updating `ClassifyCommandBarrierExhaustive` and
`OpenFenceCrashRouteExhaustive` for `InstallFence(false)` in `Phase.Pausing`; this module
remains compatible because it consumes both theorems strictly through their public `↔` interfaces.

All theorems are pure `L3:KernelProved`, zero `sorry`/`admit`/`native_decide`, zero custom axioms.
-/

namespace Proofs.Properties.StutteringCoalescing

open Aeneas Aeneas.Std Result
open Proofs.Units.ControllerService.CoordinatorFlow
open Proofs.Units.ControllerService.CrashDispatch
open Extracted.SandproofControllerService
open Extracted.SandproofControllerService.sandbox_controller_core.model
open Extracted.SandproofControllerService.sandbox_controller_core.capture
open Extracted.SandproofControllerService.sandbox_controller_core.maintenance.slots
open Extracted.SandproofControllerService.application.coordinator.crash_dispatch
open Extracted.SandproofControllerService.application.coordinator.stuttering

/-! ## 1. Barrier Preservation & Flush Discipline -/

/-- The 7 command forms that MUST commit before executing: the 3 linearization barriers
(`ActivateVm`, `CommitSnapshot`, `StopVm`) plus `PrepareVm`, `ConfigureNetwork(Ipv4)`,
`SealSnapshot`, and `AbortPrepare`. -/
def isBarrierCommand (cmd : Command) : Prop :=
  (∃ s e g v, cmd = Command.ActivateVm s e g v) ∨
  (∃ s e g snap m, cmd = Command.CommitSnapshot s e g snap m) ∨
  (∃ s e g v, cmd = Command.StopVm s e g v) ∨
  (∃ s e g v sl src, cmd = Command.PrepareVm s e g v sl src) ∨
  (∃ s e g v sl ia ao do_,
    cmd = Command.ConfigureNetwork s e g v sl (NetworkPolicy.Ipv4 ia ao do_)) ∨
  (∃ s e g v ws snap m, cmd = Command.SealSnapshot s e g v ws snap m) ∨
  (∃ s e g v sl, cmd = Command.AbortPrepare s e g v sl)

/-- **Stuttering Barrier Preservation**:
1. All 3 linearization barriers (`ActivateVm`, `CommitSnapshot`, `StopVm`) plus `PrepareVm`,
   `ConfigureNetwork(Ipv4)`, `SealSnapshot`, and `AbortPrepare` NEVER classify as
   `CoalesceStutteringStep`, and their barrier class ALWAYS forces `FlushAndCommitBarrier`.
2. Unsupported `ConfigureNetwork(StaticAllowlist)` ALWAYS classifies as `RejectInvalid` and
   forces `FlushAndCommitBarrier`.
3. `is_publication_or_end = true` and `has_branch_freeze = true` ALWAYS force
   `FlushAndCommitBarrier` regardless of barrier class or remaining transaction budget.
4. Budget exhaustion (`pending_inputs.val + next_input_cost.val > max_transaction_inputs.val`)
   and `U64` overflow (`pending_inputs.val + next_input_cost.val > Std.U64.max`) ALWAYS force
   `FlushAndCommitBarrier`.
5. `should_poll_capture_ends` polls strictly when `sandbox_terminal = false ∧ phase = Pausing`. -/
@[qedup.property id := "stuttering_barrier_preservation",
  uses := [
    "unit:controller_service::coordinator_flow#classify_command_barrier_exhaustive",
    "unit:controller_service::coordinator_flow#decide_stutter_batch_flush_iff",
    "unit:controller_service::coordinator_flow#should_poll_capture_ends_iff"
  ],
  stack := "pure_lean"]
def StutteringBarrierPreservation : Prop :=
  -- (1) Linearization and required-commit commands never coalesce and always flush
  (∀ (cmd : Command) (phase : Phase) (sandbox_terminal : Bool)
    (capture_commit : Option CaptureCommit)
    (b : CommandBarrierClass) (is_pub has_freeze : Bool)
    (pending cost max_tx : Std.U64),
    isBarrierCommand cmd →
    classify_command_barrier cmd phase sandbox_terminal capture_commit = ok b →
    b ≠ CommandBarrierClass.CoalesceStutteringStep ∧
    decide_stutter_batch_flush b is_pub has_freeze pending cost max_tx =
      ok StutterBatchFlushDecision.FlushAndCommitBarrier) ∧
  -- (2) StaticAllowlist is always RejectInvalid and always forces flush
  (∀ s e g v sl eps (phase : Phase) (sandbox_terminal : Bool)
    (capture_commit : Option CaptureCommit)
    (is_pub has_freeze : Bool) (pending cost max_tx : Std.U64),
    classify_command_barrier (Command.ConfigureNetwork s e g v sl (NetworkPolicy.StaticAllowlist eps))
      phase sandbox_terminal capture_commit = ok CommandBarrierClass.RejectInvalid ∧
    decide_stutter_batch_flush CommandBarrierClass.RejectInvalid is_pub has_freeze
      pending cost max_tx = ok StutterBatchFlushDecision.FlushAndCommitBarrier) ∧
  -- (3) Publication/end and branch-freeze boundaries always force flush
  (∀ (b : CommandBarrierClass) (is_pub has_freeze : Bool) (pending cost max_tx : Std.U64),
    (is_pub = true ∨ has_freeze = true) →
    decide_stutter_batch_flush b is_pub has_freeze pending cost max_tx =
      ok StutterBatchFlushDecision.FlushAndCommitBarrier) ∧
  -- (4) Budget exhaustion and U64 overflow always force flush
  (∀ (b : CommandBarrierClass) (is_pub has_freeze : Bool) (pending cost max_tx : Std.U64),
    (pending.val + cost.val > max_tx.val ∨ pending.val + cost.val > Std.U64.max) →
    decide_stutter_batch_flush b is_pub has_freeze pending cost max_tx =
      ok StutterBatchFlushDecision.FlushAndCommitBarrier) ∧
  -- (5) Capture-end polling is strictly limited to non-terminal Pausing
  (∀ (phase : Phase) (sandbox_terminal : Bool),
    should_poll_capture_ends phase sandbox_terminal = ok true ↔
      (sandbox_terminal = false ∧ phase = Phase.Pausing))

@[qedup.proof of := StutteringBarrierPreservation]
theorem stuttering_barrier_preservation_ok : StutteringBarrierPreservation := by
  refine ⟨?_, ?_, ?_, ?_, should_poll_capture_ends_iff_ok⟩
  · intro cmd phase sandbox_terminal capture_commit b is_pub has_freeze pending cost max_tx
      hBar hEq
    have hNe : b ≠ CommandBarrierClass.CoalesceStutteringStep := by
      intro hCoalesce
      rw [hCoalesce] at hEq
      have hCoal := (classify_command_barrier_exhaustive_ok cmd phase sandbox_terminal
        capture_commit).2.1.mp hEq
      rcases hBar with
        ⟨s, e, g, v, rfl⟩ |
        ⟨s, e, g, snap, m, rfl⟩ |
        ⟨s, e, g, v, rfl⟩ |
        ⟨s, e, g, v, sl, src, rfl⟩ |
        ⟨s, e, g, v, sl, ia, ao, do_, rfl⟩ |
        ⟨s, e, g, v, ws, snap, m, rfl⟩ |
        ⟨s, e, g, v, sl, rfl⟩ <;>
        exact False.elim hCoal
    refine ⟨hNe, ?_⟩
    exact (decide_stutter_batch_flush_iff_ok b is_pub has_freeze pending cost max_tx).2.mpr
      (fun hAcc => hNe hAcc.1)
  · intro s e g v sl eps phase sandbox_terminal capture_commit is_pub has_freeze pending cost max_tx
    refine ⟨?_, ?_⟩
    · exact (classify_command_barrier_exhaustive_ok
        (Command.ConfigureNetwork s e g v sl (NetworkPolicy.StaticAllowlist eps))
        phase sandbox_terminal capture_commit).2.2.mpr ⟨id, id⟩
    · exact (decide_stutter_batch_flush_iff_ok CommandBarrierClass.RejectInvalid
        is_pub has_freeze pending cost max_tx).2.mpr (by intro h; cases h.1)
  · intro b is_pub has_freeze pending cost max_tx hForce
    exact (decide_stutter_batch_flush_iff_ok b is_pub has_freeze pending cost max_tx).2.mpr
      (by
        intro hAcc
        rcases hForce with h | h
        · rw [h] at hAcc; cases hAcc.2.1
        · rw [h] at hAcc; cases hAcc.2.2.1)
  · intro b is_pub has_freeze pending cost max_tx hExceed
    exact (decide_stutter_batch_flush_iff_ok b is_pub has_freeze pending cost max_tx).2.mpr
      (by
        intro hAcc
        have hLe := hAcc.2.2.2
        rcases hExceed with hGt | hOv
        · omega
        · scalar_tac)

/-! ## 2. Alignment with `CrashDispatch` & `StartupInventory` -/

/-- **Stuttering Crash-Recovery Alignment**:
1. Every `CoalesceStutteringStep` command strictly satisfies `CrashDispatch.isValidLifecyclePhase`
   (never coalesces an out-of-phase command or `ConfigureNetwork(StaticAllowlist)`).
2. Under any uncertain effect status (`Dispatched` / `OutcomeUnknown`) with physical observation
   available (`obs = true`), every `CoalesceStutteringStep` command routes to
   `CrashDispatchRoute.ObserveOnly` (never `CrashDispatchRoute.RejectInvalid`).
3. For `ConfigureNetwork(DenyAll)`, `ApplyFilePolicy`, and `FreezeVm`, coalesced crash recovery
   unconditionally routes to `CrashDispatchRoute.ObserveOnly` even when `obs = false`, and never
   triggers `SafeResumeAction`.
4. Across every actionable crash state (`isActionableCrashState`), every `CoalesceStutteringStep`
   command makes genuine progress (`isProgressRoute obs`) and never returns
   `CrashDispatchRoute.RejectInvalid`.
5. During a coalesced `CleanupSlot` crash window where the durable host slot is `Occupied` or
   `Releasing` while the observed physical slot is still `Occupied`, startup inventory always
   recovers launch options (`host_slot_requires_launch_options = ok true`). -/
@[qedup.property id := "stuttering_crash_recovery_alignment",
  uses := [
    "unit:controller_service::coordinator_flow#classify_command_barrier_exhaustive",
    "unit:controller_service::coordinator_flow#host_slot_requires_launch_options_iff",
    "unit:controller_service::crash_dispatch#open_fence_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#terminal_fence_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#configure_network_deny_all_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#apply_file_policy_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#freeze_vm_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#cleanup_vm_and_slot_crash_route_exhaustive",
    "unit:controller_service::crash_dispatch#all12_commands_crash_progress"
  ],
  stack := "pure_lean"]
def StutteringCrashRecoveryAlignment : Prop :=
  -- (1) Coalesced commands satisfy CrashDispatch's owning lifecycle phase relation
  --     and never coalesce StaticAllowlist or out-of-phase commands
  (∀ (cmd : Command) (phase : Phase) (sandbox_terminal : Bool)
    (capture_commit : Option CaptureCommit),
    classify_command_barrier cmd phase sandbox_terminal capture_commit =
      ok CommandBarrierClass.CoalesceStutteringStep →
    isValidLifecyclePhase cmd phase sandbox_terminal) ∧
  -- (2) Observed uncertain crash of any coalesced command routes to ObserveOnly (≠ RejectInvalid)
  (∀ (cmd : Command) (status : Option EffectStatus) (phase : Phase) (sandbox_terminal : Bool)
    (capture_commit : Option CaptureCommit) (jb : Option Bool)
    (hce cam tcm huap acm : Bool),
    classify_command_barrier cmd phase sandbox_terminal capture_commit =
      ok CommandBarrierClass.CoalesceStutteringStep →
    isUncertainStatus status →
    classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit true
        jb hce cam tcm huap acm = ok CrashDispatchRoute.ObserveOnly ∧
    classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit true
        jb hce cam tcm huap acm ≠ ok CrashDispatchRoute.RejectInvalid) ∧
  -- (3) DenyAll / ApplyFilePolicy / FreezeVm always route to ObserveOnly even when obs = false
  (∀ (cmd : Command) (status : Option EffectStatus) (phase : Phase) (sandbox_terminal : Bool)
    (capture_commit : Option CaptureCommit) (obs : Bool) (jb : Option Bool)
    (hce cam tcm huap acm : Bool),
    classify_command_barrier cmd phase sandbox_terminal capture_commit =
      ok CommandBarrierClass.CoalesceStutteringStep →
    ((∃ s e g v sl, cmd = Command.ConfigureNetwork s e g v sl NetworkPolicy.DenyAll) ∨
     (∃ s e g ws fp, cmd = Command.ApplyFilePolicy s e g ws fp) ∨
     (∃ s e g v, cmd = Command.FreezeVm s e g v)) →
    isUncertainStatus status →
    classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit obs
        jb hce cam tcm huap acm = ok CrashDispatchRoute.ObserveOnly ∧
    classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit obs
        jb hce cam tcm huap acm ≠ ok CrashDispatchRoute.SafeResumeAction) ∧
  -- (4) Actionable crash states of coalesced commands satisfy valid phase and make genuine
  --     non-Reject progress
  (∀ (cmd : Command) (status : Option EffectStatus) (phase : Phase) (sandbox_terminal : Bool)
    (capture_commit : Option CaptureCommit) (obs : Bool) (jb : Option Bool)
    (hce cam tcm huap acm : Bool),
    classify_command_barrier cmd phase sandbox_terminal capture_commit =
      ok CommandBarrierClass.CoalesceStutteringStep →
    isActionableCrashState cmd status phase sandbox_terminal capture_commit obs
        jb hce cam tcm huap acm →
    isValidLifecyclePhase cmd phase sandbox_terminal ∧
    isProgressRoute obs
      (classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit obs
        jb hce cam tcm huap acm) ∧
    classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit obs
        jb hce cam tcm huap acm ≠ ok CrashDispatchRoute.RejectInvalid) ∧
  -- (5) Startup inventory recovers launch options for occupied/releasing slots across crash
  (∀ (durable_phase : HostSlotPhase),
    (durable_phase = HostSlotPhase.Occupied ∨ durable_phase = HostSlotPhase.Releasing) →
    startup_inventory.host_slot_requires_launch_options
      durable_phase (some HostSlotPhase.Occupied) = ok true)

@[qedup.proof of := StutteringCrashRecoveryAlignment]
theorem stuttering_crash_recovery_alignment_ok : StutteringCrashRecoveryAlignment := by
  have hValidOfCoal :
      ∀ (cmd : Command) (phase : Phase) (sandbox_terminal : Bool)
        (capture_commit : Option CaptureCommit),
        classify_command_barrier cmd phase sandbox_terminal capture_commit =
          ok CommandBarrierClass.CoalesceStutteringStep →
        isValidLifecyclePhase cmd phase sandbox_terminal := by
    intro cmd phase sandbox_terminal capture_commit hCoal
    have hCond := (classify_command_barrier_exhaustive_ok cmd phase sandbox_terminal
      capture_commit).2.1.mp hCoal
    cases cmd with
    | InstallFence s e term =>
      cases term
      · exact Or.inl hCond
      · exact hCond
    | ConfigureNetwork s e g v sl np =>
      cases np
      · exact Or.inl hCond
      · exact False.elim hCond
      · exact False.elim hCond
    | ApplyFilePolicy s e g ws fp => exact Or.inl hCond
    | FreezeVm s e g v => exact Or.inl ⟨hCond.1, hCond.2.1⟩
    | CleanupVm s g v =>
      rcases hCond with ⟨ht, hp, _⟩ | hTerm
      · exact Or.inr ⟨ht, hp⟩
      · exact Or.inl hTerm
    | CleanupSlot s g sl =>
      rcases hCond with ⟨ht, hp, _⟩ | hTerm
      · exact Or.inr ⟨ht, hp⟩
      · exact Or.inl hTerm
    | _ => exact False.elim hCond
  refine ⟨hValidOfCoal, ?_, ?_, ?_, ?_⟩
  · intro cmd status phase sandbox_terminal capture_commit jb hce cam tcm huap acm hCoal hUnc
    have hCond := (classify_command_barrier_exhaustive_ok cmd phase sandbox_terminal
      capture_commit).2.1.mp hCoal
    have hObs :
        classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit true
          jb hce cam tcm huap acm = ok CrashDispatchRoute.ObserveOnly := by
      cases cmd with
      | InstallFence s e term =>
        cases term
        · exact (open_fence_crash_route_exhaustive_ok s e status phase sandbox_terminal
            capture_commit true jb hce cam tcm huap acm).1.mpr
            ⟨hUnc, Or.inl ⟨hCond.1, hCond.2, rfl⟩⟩
        · exact (terminal_fence_crash_route_exhaustive_ok s e status phase sandbox_terminal
            capture_commit true jb hce cam tcm huap acm).1.mpr
            ⟨hUnc, hCond.1, hCond.2, rfl⟩
      | ConfigureNetwork s e g v sl np =>
        cases np
        · exact (configure_network_deny_all_crash_route_exhaustive_ok s e g v sl status phase
            sandbox_terminal capture_commit true jb hce cam tcm huap acm).1.mpr
            ⟨hUnc, Or.inl hCond⟩
        · exact False.elim hCond
        · exact False.elim hCond
      | ApplyFilePolicy s e g ws fp =>
        exact (apply_file_policy_crash_route_exhaustive_ok s e g ws fp status phase
          sandbox_terminal capture_commit true jb hce cam tcm huap acm).1.mpr
          ⟨hUnc, Or.inl hCond⟩
      | FreezeVm s e g v =>
        exact (freeze_vm_crash_route_exhaustive_ok s e g v status phase sandbox_terminal
          capture_commit true jb hce cam tcm huap acm).1.mpr
          ⟨hUnc, Or.inl ⟨hCond.1, hCond.2.1⟩⟩
      | CleanupVm s g v =>
        have hCl :
            (sandbox_terminal = true ∧ (phase = Phase.Revoking ∨ phase = Phase.Destroyed)) ∨
            (sandbox_terminal = false ∧ phase = Phase.Paused) := by
          rcases hCond with ⟨ht, hp, _⟩ | hTerm
          · exact Or.inr ⟨ht, hp⟩
          · exact Or.inl hTerm
        exact (cleanup_vm_and_slot_crash_route_exhaustive_ok (Command.CleanupVm s g v) status
          phase sandbox_terminal capture_commit true jb hce cam tcm huap acm
          (Or.inl ⟨s, g, v, rfl⟩)).1.mpr ⟨hUnc, hCl, rfl⟩
      | CleanupSlot s g sl =>
        have hCl :
            (sandbox_terminal = true ∧ (phase = Phase.Revoking ∨ phase = Phase.Destroyed)) ∨
            (sandbox_terminal = false ∧ phase = Phase.Paused) := by
          rcases hCond with ⟨ht, hp, _⟩ | hTerm
          · exact Or.inr ⟨ht, hp⟩
          · exact Or.inl hTerm
        exact (cleanup_vm_and_slot_crash_route_exhaustive_ok (Command.CleanupSlot s g sl) status
          phase sandbox_terminal capture_commit true jb hce cam tcm huap acm
          (Or.inr ⟨s, g, sl, rfl⟩)).1.mpr ⟨hUnc, hCl, rfl⟩
      | _ => exact False.elim hCond
    exact ⟨hObs, by rw [hObs]; simp⟩
  · intro cmd status phase sandbox_terminal capture_commit obs jb hce cam tcm huap acm
      hCoal hKind hUnc
    have hCond := (classify_command_barrier_exhaustive_ok cmd phase sandbox_terminal
      capture_commit).2.1.mp hCoal
    have hObs :
        classify_crash_dispatch_route cmd status phase sandbox_terminal capture_commit obs
          jb hce cam tcm huap acm = ok CrashDispatchRoute.ObserveOnly := by
      rcases hKind with ⟨s, e, g, v, sl, rfl⟩ | ⟨s, e, g, ws, fp, rfl⟩ | ⟨s, e, g, v, rfl⟩
      · exact (configure_network_deny_all_crash_route_exhaustive_ok s e g v sl status phase
          sandbox_terminal capture_commit obs jb hce cam tcm huap acm).1.mpr
          ⟨hUnc, Or.inl hCond⟩
      · exact (apply_file_policy_crash_route_exhaustive_ok s e g ws fp status phase
          sandbox_terminal capture_commit obs jb hce cam tcm huap acm).1.mpr
          ⟨hUnc, Or.inl hCond⟩
      · exact (freeze_vm_crash_route_exhaustive_ok s e g v status phase sandbox_terminal
          capture_commit obs jb hce cam tcm huap acm).1.mpr
          ⟨hUnc, Or.inl ⟨hCond.1, hCond.2.1⟩⟩
    exact ⟨hObs, by rw [hObs]; simp⟩
  · intro cmd status phase sandbox_terminal capture_commit obs jb hce cam tcm huap acm
      hCoal hAct
    have hValid := hValidOfCoal cmd phase sandbox_terminal capture_commit hCoal
    have hProg := all12_commands_crash_progress_ok cmd status phase sandbox_terminal
      capture_commit obs jb hce cam tcm huap acm hAct
    refine ⟨hValid, hProg, ?_⟩
    rcases hProg with ⟨_, h⟩ | h | h | h <;> (rw [h]; simp)
  · intro durable_phase hDur
    exact (host_slot_requires_launch_options_iff_ok durable_phase
      (some HostSlotPhase.Occupied)).mpr ⟨hDur, rfl⟩

/-! ## 3. Combined Master Property -/

/-- Master PR-7 property bundling barrier preservation and `CrashDispatch`/`StartupInventory`
alignment. Real PR-7 in-batch stuttering refinement lives in
`Proofs.Properties.EndToEndTcbEnvelope` (`accumulateStutterStep`, `flushAndCommitBarrier`). -/
@[qedup.property id := "stuttering_coalescing_master",
  uses := [
    "prop:stuttering_coalescing::stuttering_coalescing#stuttering_barrier_preservation",
    "prop:stuttering_coalescing::stuttering_coalescing#stuttering_crash_recovery_alignment"
  ],
  stack := "pure_lean"]
def StutteringCoalescingMaster : Prop :=
  StutteringBarrierPreservation ∧
  StutteringCrashRecoveryAlignment

@[qedup.proof of := StutteringCoalescingMaster]
theorem stuttering_coalescing_master_ok : StutteringCoalescingMaster :=
  ⟨stuttering_barrier_preservation_ok,
   stuttering_crash_recovery_alignment_ok⟩

end Proofs.Properties.StutteringCoalescing
