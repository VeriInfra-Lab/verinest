import Qedup
import Aeneas
import Proofs.Models.LifecycleKernel
import Proofs.Units.ControllerService.CoordinatorFlow.Proof.CoordinatorFlow
import Proofs.Units.ControllerService.CrashDispatch.Proof.CrashDispatch

/-!
# PR-7 Transaction Fusion & Stuttering-Equivalence Coalescing

Composes the 3 PR-7 `stuttering.rs` coordinator barrier/batching contracts with `CrashDispatch`
and `LifecycleKernel` to establish:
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
3. **`StutteringRefinementToLifecycleKernel`**: defines `CoalescedDriverStep` /
   `CoalescedDriverStar` over `Proofs.Models.LifecycleKernel.KernelState` (gated by extracted
   `classify_command_barrier` and `decide_stutter_batch_flush`), mapping coalesced stuttering
   prefixes and mid-batch crash rollbacks to abstract stutter `s → s` and barrier commits to
   `KernelStep`; proves single-step stuttering simulation, multi-step trace refinement
   `CoalescedDriverStar s s' → KernelStar s s'`, and full safety/monotonicity preservation
   (`LC-G1..G4`).

All theorems are pure `L3:KernelProved`, zero `sorry`/`admit`/`native_decide`, zero custom axioms.
-/

namespace Proofs.Properties.StutteringCoalescing

open Aeneas Aeneas.Std Result
open Proofs.Models.LifecycleKernel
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

/-! ## 3. Stuttering Refinement to `LifecycleKernel` -/

/-- Reflexive-transitive closure of `Proofs.Models.LifecycleKernel.KernelStep`. -/
inductive KernelStar : KernelState → KernelState → Prop where
  | refl (s : KernelState) : KernelStar s s
  | step {s s1 s2 : KernelState} :
      KernelStep s s1 → KernelStar s1 s2 → KernelStar s s2

/-- Canonical safe initial `KernelState` (running single VM `0`, not crashed, idle promote). -/
def initialKernelState : KernelState :=
  { phase := .Running
    activeVms := [0]
    dataDigest := 0
    savedCapture := none
    savedDigest := none
    captureBarrier := .NeverActivated
    materialPhase := .Held
    openPins := 0
    successorAdopted := false
    centerVersion := 0
    durableVersion := 0
    crashed := false
    promotePhase := .Idle
    winnerPinnedMode2 := false
    mode1PromoteDurable := false }

theorem initialKernelState_safe : KernelSafe initialKernelState := by
  simp [KernelSafe, StateContinuityInv, UniqueExecutionInv, SafeMaterialRetentionInv,
    DurableCoherenceInv, initialKernelState]

/-- Single step of the PR-7 transaction-coalescing driver over `KernelState`, gated directly
by the Aeneas-extracted `classify_command_barrier` and `decide_stutter_batch_flush`:
- `accumulateStutter`: a `CoalesceStutteringStep` command passing `AccumulateInBatch` stays in
  the uncommitted WAL transaction and stutters on the abstract kernel state (`s → s`).
- `midBatchCrashRollback`: a crash with a non-empty uncommitted batch rolls back the WAL
  transaction cleanly to its pre-batch durable state (`s → s`).
- `commitStutterBatch`: flushing an open stuttering batch without a lifecycle transition
  commits durably as a pure abstract stutter (`s → s`).
- `commitBarrier`: a `MustCommitBeforeExecute` command forces `FlushAndCommitBarrier` before
  applying the abstract `KernelStep s s'`.
- `crashOrRecover`: an asynchronous crash or durable recovery step (`s.crashed ≠ s'.crashed`)
  executes the corresponding `KernelStep s s'`. -/
inductive CoalescedDriverStep : KernelState → KernelState → Prop where
  | accumulateStutter (s : KernelState)
      (cmd : Command) (phase : Phase) (sandbox_terminal : Bool)
      (capture_commit : Option CaptureCommit)
      (pending_inputs next_input_cost max_tx_inputs : Std.U64) :
      classify_command_barrier cmd phase sandbox_terminal capture_commit =
        ok CommandBarrierClass.CoalesceStutteringStep →
      decide_stutter_batch_flush CommandBarrierClass.CoalesceStutteringStep
        false false pending_inputs next_input_cost max_tx_inputs =
        ok StutterBatchFlushDecision.AccumulateInBatch →
      CoalescedDriverStep s s
  | midBatchCrashRollback (s : KernelState) (pending_inputs : Std.U64) :
      0 < pending_inputs.val →
      CoalescedDriverStep s s
  | commitStutterBatch (s : KernelState)
      (barrier : CommandBarrierClass) (is_pub_or_end has_branch_freeze : Bool)
      (pending_inputs next_input_cost max_tx_inputs : Std.U64) :
      decide_stutter_batch_flush barrier is_pub_or_end has_branch_freeze
        pending_inputs next_input_cost max_tx_inputs =
        ok StutterBatchFlushDecision.FlushAndCommitBarrier →
      CoalescedDriverStep s s
  | commitBarrier (s s' : KernelState)
      (cmd : Command) (phase : Phase) (sandbox_terminal : Bool)
      (capture_commit : Option CaptureCommit)
      (is_pub_or_end has_branch_freeze : Bool)
      (pending_inputs next_input_cost max_tx_inputs : Std.U64) :
      classify_command_barrier cmd phase sandbox_terminal capture_commit =
        ok CommandBarrierClass.MustCommitBeforeExecute →
      decide_stutter_batch_flush CommandBarrierClass.MustCommitBeforeExecute
        is_pub_or_end has_branch_freeze pending_inputs next_input_cost max_tx_inputs =
        ok StutterBatchFlushDecision.FlushAndCommitBarrier →
      KernelStep s s' →
      CoalescedDriverStep s s'
  | crashOrRecover (s s' : KernelState) :
      s.crashed ≠ s'.crashed →
      KernelStep s s' →
      CoalescedDriverStep s s'

/-- Reflexive-transitive closure of `CoalescedDriverStep`. -/
inductive CoalescedDriverStar : KernelState → KernelState → Prop where
  | refl (s : KernelState) : CoalescedDriverStar s s
  | step {s s1 s2 : KernelState} :
      CoalescedDriverStep s s1 → CoalescedDriverStar s1 s2 → CoalescedDriverStar s s2

private theorem coalesced_driver_step_refines_kernel
    {s s' : KernelState} (h : CoalescedDriverStep s s') :
    s' = s ∨ KernelStep s s' := by
  cases h with
  | accumulateStutter _ _ _ _ _ _ _ _ _ => exact Or.inl rfl
  | midBatchCrashRollback _ _ => exact Or.inl rfl
  | commitStutterBatch _ _ _ _ _ _ _ => exact Or.inl rfl
  | commitBarrier _ _ _ _ _ _ _ _ _ _ _ _ hStep => exact Or.inr hStep
  | crashOrRecover _ _ hStep => exact Or.inr hStep

private theorem coalesced_driver_star_refines_kernel
    {s s' : KernelState} (h : CoalescedDriverStar s s') :
    KernelStar s s' := by
  induction h with
  | refl s => exact KernelStar.refl s
  | step hStep _ ih =>
    rcases coalesced_driver_step_refines_kernel hStep with rfl | hKStep
    · exact ih
    · exact KernelStar.step hKStep ih

private theorem kernel_star_preserves_safe_and_lc_g4
    {s₀ s : KernelState} (hSafe : KernelSafe s₀) (hStar : KernelStar s₀ s) :
    KernelSafe s ∧
    (s₀.phase = .Terminated → s.phase = .Terminated) ∧
    s₀.durableVersion ≤ s.durableVersion := by
  induction hStar with
  | refl s => exact ⟨hSafe, id, Nat.le_refl _⟩
  | step hStep _ ih =>
    have h1 := lc_g1_state_continuity_ok _ _ hSafe hStep
    have h2 := lc_g2_unique_execution_ok _ _ hSafe hStep
    have h3 := lc_g3_safe_material_retention_ok _ _ hSafe hStep
    have h4 := lc_g4_destroy_absorbing_and_monotone_ok _ _ hSafe hStep
    rcases ih ⟨h1, h2, h3, h4.1⟩ with ⟨hSafeEnd, hTermEnd, hVerEnd⟩
    exact ⟨hSafeEnd, fun hT => hTermEnd (h4.2.1 hT), Nat.le_trans h4.2.2 hVerEnd⟩

/-- **Stuttering Refinement to `LifecycleKernel`**:
1. Every `CoalescedDriverStep` either stutters (`s' = s`) or performs a valid `KernelStep`.
2. Every multi-step `CoalescedDriverStar` trace refines to a `KernelStar` trace.
3. Every reachable state from any `KernelSafe` initial state preserves `KernelSafe`
   (`LC-G1 ∧ LC-G2 ∧ LC-G3 ∧ LC-G4`), keeps `Terminated` permanently absorbing, and preserves
   non-decreasing `durableVersion`.
4. Instantiation at `initialKernelState` witnesses non-vacuity and safety of all reachable states. -/
@[qedup.property id := "stuttering_refinement_to_lifecycle_kernel",
  uses := [
    "unit:controller_service::coordinator_flow#classify_command_barrier_exhaustive",
    "unit:controller_service::coordinator_flow#decide_stutter_batch_flush_iff",
    "model:lifecycle_kernel#lc_g1_state_continuity",
    "model:lifecycle_kernel#lc_g2_unique_execution",
    "model:lifecycle_kernel#lc_g3_safe_material_retention",
    "model:lifecycle_kernel#lc_g4_destroy_absorbing_and_monotone"
  ],
  stack := "pure_lean"]
def StutteringRefinementToLifecycleKernel : Prop :=
  (∀ s s', CoalescedDriverStep s s' → s' = s ∨ KernelStep s s') ∧
  (∀ s s', CoalescedDriverStar s s' → KernelStar s s') ∧
  (∀ s₀ s, KernelSafe s₀ → CoalescedDriverStar s₀ s →
    KernelSafe s ∧
    (s₀.phase = .Terminated → s.phase = .Terminated) ∧
    s₀.durableVersion ≤ s.durableVersion) ∧
  (KernelSafe initialKernelState ∧
    ∀ s, CoalescedDriverStar initialKernelState s → KernelSafe s)

@[qedup.proof of := StutteringRefinementToLifecycleKernel]
theorem stuttering_refinement_to_lifecycle_kernel_ok : StutteringRefinementToLifecycleKernel := by
  refine ⟨?_, ?_, ?_, initialKernelState_safe, ?_⟩
  · intro _ _ hStep
    exact coalesced_driver_step_refines_kernel hStep
  · intro _ _ hStar
    exact coalesced_driver_star_refines_kernel hStar
  · intro _ _ hSafe hStar
    exact kernel_star_preserves_safe_and_lc_g4 hSafe (coalesced_driver_star_refines_kernel hStar)
  · intro _ hStar
    exact (kernel_star_preserves_safe_and_lc_g4 initialKernelState_safe
      (coalesced_driver_star_refines_kernel hStar)).1

/-! ## 4. Combined Master Property -/

/-- Master PR-7 property bundling barrier preservation, `CrashDispatch`/`StartupInventory`
alignment, and stuttering refinement to `LifecycleKernel` (`LC-G1..G4`). -/
@[qedup.property id := "stuttering_coalescing_master",
  uses := [
    "prop:stuttering_coalescing::stuttering_coalescing#stuttering_barrier_preservation",
    "prop:stuttering_coalescing::stuttering_coalescing#stuttering_crash_recovery_alignment",
    "prop:stuttering_coalescing::stuttering_coalescing#stuttering_refinement_to_lifecycle_kernel"
  ],
  stack := "pure_lean"]
def StutteringCoalescingMaster : Prop :=
  StutteringBarrierPreservation ∧
  StutteringCrashRecoveryAlignment ∧
  StutteringRefinementToLifecycleKernel

@[qedup.proof of := StutteringCoalescingMaster]
theorem stuttering_coalescing_master_ok : StutteringCoalescingMaster :=
  ⟨stuttering_barrier_preservation_ok,
   stuttering_crash_recovery_alignment_ok,
   stuttering_refinement_to_lifecycle_kernel_ok⟩

end Proofs.Properties.StutteringCoalescing
