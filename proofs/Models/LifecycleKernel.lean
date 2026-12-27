import Qedup

namespace Proofs.Models.LifecycleKernel

/-!
# Abstract Lifecycle Kernel (`LifecycleKernel`)

Minimal abstract transition kernel for CertiBox crash-resilient pause/unload → restart → restore,
cross-layer Mode 2 → Mode 1 winner promotion, terminal destroy/cancel, and bounded liveness:
- **Multi-VM execution set (`activeVms : List Nat`)**: genuinely encodes mutual exclusion
  (`activeVms.length ≤ 1`) rather than making single-VM execution vacuous via `Option Nat`.
- **Abstract data & version continuity (`dataDigest`, `savedDigest`, `centerVersion`,
  `durableVersion`, `crashed`)**: models volatile memory loss on `crash` and durable recovery on
  `recover`, guaranteeing resumed executions recover the exact pre-pause `dataDigest`.
- **Safe material retention (`materialPhase`, `openPins`, `successorAdopted`)**: closes the
  `settleMaterial`/`resumeActivated` loophole — physically deleted (`Settled`) material can never
  occur while `Paused` and can never be resumed.
- **Cross-layer `Promote` zero-loss (`promotePhase`, `winnerPinnedMode2`, `mode1PromoteDurable`)**:
  guarantees Mode 2 winner material stays pinned until Mode 1 commit is durable.
- **Explicit `Destroy`/`Cancel` (`LC-G4`)** and **bounded 1-step liveness** out of `Pausing` and
  `Paused`.
-/

/-- Abstract lifecycle phase for the verified pause/unload → restart → restore + destroy kernel. -/
inductive KernelPhase where
  | Running
  | Pausing
  | Frozen
  | Paused
  | Resuming
  | Revoking
  | Terminated
  deriving Repr, BEq, DecidableEq

/-- Monotonic activation barrier for a captured snapshot material. -/
inductive ActivationBarrier where
  | NeverActivated
  | MayHaveExecuted
  deriving Repr, BEq, DecidableEq

/-- Monotonic retention lifecycle for a captured snapshot bundle. -/
inductive MaterialPhase where
  | Held
  | Retiring
  | Settled
  deriving Repr, BEq, DecidableEq

/-- Cross-layer Mode 2 → Mode 1 winner promotion phase. -/
inductive PromotePhase where
  | Idle
  | WinnerPinned
  | Mode1Applying
  | Mode1Committed
  | Settled
  deriving Repr, BEq, DecidableEq

/-- Abstract projection of the CertiBox system state across control plane, runtime, and promote. -/
structure KernelState where
  phase : KernelPhase
  activeVms : List Nat
  dataDigest : Nat
  savedCapture : Option Nat
  savedDigest : Option Nat
  captureBarrier : ActivationBarrier
  materialPhase : MaterialPhase
  openPins : Nat
  successorAdopted : Bool
  centerVersion : Nat
  durableVersion : Nat
  crashed : Bool
  promotePhase : PromotePhase
  winnerPinnedMode2 : Bool
  mode1PromoteDurable : Bool
  deriving Repr, BEq, DecidableEq

/-- **LC-G1 (State & Data Continuity + Promote Zero-Loss)**:
1. `Running` / `Pausing` maintains exactly one live executing VM (`activeVms.length = 1`).
2. `Frozen` has no live executing VM (`activeVms = []`).
3. `Paused` owns a durable saved capture carrying the exact `dataDigest`, has no live VM, and
   has NOT physically deleted (`Settled`) that snapshot material.
4. `Resuming` owns the durable saved capture carrying `dataDigest` and has not deleted it.
5. Once cross-layer `Promote` leaves `Idle`, either the Mode 2 winner remains pinned OR the
   Mode 1 commit is already durable (zero-loss across crashes). -/
def StateContinuityInv (s : KernelState) : Prop :=
  ((s.phase = .Running ∨ s.phase = .Pausing) → s.activeVms.length = 1) ∧
  (s.phase = .Frozen → s.activeVms = []) ∧
  (s.phase = .Paused →
    s.savedCapture.isSome = true ∧
    s.savedDigest = some s.dataDigest ∧
    s.activeVms = [] ∧
    s.materialPhase ≠ .Settled) ∧
  (s.phase = .Resuming →
    s.savedCapture.isSome = true ∧
    s.savedDigest = some s.dataDigest ∧
    s.activeVms = [] ∧
    s.materialPhase ≠ .Settled) ∧
  (s.promotePhase ≠ .Idle →
    s.winnerPinnedMode2 = true ∨ s.mode1PromoteDurable = true)

/-- **LC-G2 (Unique Execution & Single-Activation Barrier)**:
1. At most one VM executes at any point (`activeVms.length ≤ 1` — genuinely non-vacuous on `List`).
2. A paused or resuming sandbox has `captureBarrier = .NeverActivated` (cannot reload an
   already-activated snapshot without a fresh capture).
3. A terminated sandbox has zero live executing VMs (`activeVms = []`). -/
def UniqueExecutionInv (s : KernelState) : Prop :=
  s.activeVms.length ≤ 1 ∧
  (s.phase = .Paused → s.captureBarrier = .NeverActivated) ∧
  (s.phase = .Resuming → s.captureBarrier = .NeverActivated) ∧
  (s.phase = .Terminated → s.activeVms = [])

/-- **LC-G3 (Safe Material Retention)**:
Physical deletion (`Settled`) can only occur when `openPins = 0`, the sandbox is not `Paused` or
`Resuming`, and either a successor has adopted continuity or the sandbox is `Terminated`. -/
def SafeMaterialRetentionInv (s : KernelState) : Prop :=
  s.materialPhase = .Settled →
    s.openPins = 0 ∧
    s.phase ≠ .Paused ∧
    s.phase ≠ .Resuming ∧
    (s.successorAdopted = true ∨ s.phase = .Terminated)

/-- **LC-G4 (Durable Version Monotonicity & Crash-Recovery Coherence)**:
When not crashed, the live control-plane version matches the durable ledger version
(`centerVersion = durableVersion`); when crashed, durable state remains intact so recovery
restores `durableVersion`. Promote phases track durability and Mode 2 winner pinning so both
uncommitted abort (after termination) and final settle remain coherent. -/
def DurableCoherenceInv (s : KernelState) : Prop :=
  (s.crashed = false → s.centerVersion = s.durableVersion) ∧
  (s.promotePhase = .Mode1Committed ∨ s.promotePhase = .Settled → s.mode1PromoteDurable = true) ∧
  (s.promotePhase = .WinnerPinned ∨ s.promotePhase = .Mode1Applying → s.winnerPinnedMode2 = true) ∧
  (s.promotePhase = .WinnerPinned ∨ s.promotePhase = .Mode1Applying → s.mode1PromoteDurable = false) ∧
  (s.promotePhase = .Mode1Committed → s.winnerPinnedMode2 = true)

/-- Combined abstract kernel invariant (`LC-G1 ∧ LC-G2 ∧ LC-G3 ∧ LC-G4`). -/
def KernelSafe (s : KernelState) : Prop :=
  StateContinuityInv s ∧ UniqueExecutionInv s ∧ SafeMaterialRetentionInv s ∧ DurableCoherenceInv s

/-- Allowed abstract lifecycle kernel transitions, including explicit `Destroy`/`Cancel`,
volatile-wiping `crash`, durable `recover`, and 4-phase cross-layer `Promote`. -/
inductive KernelStep : KernelState → KernelState → Prop where
  | beginPause (s : KernelState) (vm : Nat) :
      s.crashed = false →
      s.phase = .Running →
      s.activeVms = [vm] →
      KernelStep s { s with phase := .Pausing }
  | pauseFailedContinue (s : KernelState) (vm : Nat) :
      s.crashed = false →
      s.phase = .Pausing →
      s.activeVms = [vm] →
      KernelStep s { s with phase := .Running }
  | pauseCommitted (s : KernelState) (vm cap : Nat) :
      s.crashed = false →
      s.phase = .Pausing →
      s.activeVms = [vm] →
      KernelStep s
        { s with
          phase := .Paused
          activeVms := []
          savedCapture := some cap
          savedDigest := some s.dataDigest
          captureBarrier := .NeverActivated
          materialPhase := .Held
          openPins := s.openPins + 1
          successorAdopted := false
          centerVersion := s.centerVersion + 1
          durableVersion := s.durableVersion + 1 }
  | beginResume (s : KernelState) (cap d : Nat) :
      s.crashed = false →
      s.phase = .Paused →
      s.savedCapture = some cap →
      s.savedDigest = some d →
      s.materialPhase ≠ .Settled →
      s.captureBarrier = .NeverActivated →
      KernelStep s { s with phase := .Resuming }
  | resumeActivated (s : KernelState) (cap d newVm : Nat) :
      s.crashed = false →
      (s.phase = .Paused ∨ s.phase = .Resuming) →
      s.savedCapture = some cap →
      s.savedDigest = some d →
      s.materialPhase ≠ .Settled →
      s.captureBarrier = .NeverActivated →
      KernelStep s
        { s with
          phase := .Running
          activeVms := [newVm]
          dataDigest := d
          captureBarrier := .MayHaveExecuted }
  | adoptSuccessor (s : KernelState) :
      s.crashed = false →
      s.phase = .Running →
      KernelStep s { s with successorAdopted := true }
  | releasePin (s : KernelState) (n : Nat) :
      s.crashed = false →
      s.openPins = n + 1 →
      KernelStep s { s with openPins := n }
  | settleMaterial (s : KernelState) :
      s.crashed = false →
      s.openPins = 0 →
      s.phase ≠ .Paused →
      s.phase ≠ .Resuming →
      (s.successorAdopted = true ∨ s.phase = .Terminated) →
      KernelStep s { s with materialPhase := .Settled }
  | crash (s : KernelState) :
      s.crashed = false →
      KernelStep s
        { s with
          crashed := true
          centerVersion := 0 }
  | recover (s : KernelState) :
      s.crashed = true →
      KernelStep s
        { s with
          crashed := false
          centerVersion := s.durableVersion }
  | promotePinWinner (s : KernelState) :
      s.crashed = false →
      s.phase ≠ .Terminated →
      s.phase ≠ .Pausing →
      s.promotePhase = .Idle →
      KernelStep s
        { s with
          promotePhase := .WinnerPinned
          winnerPinnedMode2 := true
          mode1PromoteDurable := false }
  | promoteApplyMode1 (s : KernelState) :
      s.crashed = false →
      s.phase ≠ .Terminated →
      s.phase ≠ .Pausing →
      s.promotePhase = .WinnerPinned →
      s.winnerPinnedMode2 = true →
      KernelStep s { s with promotePhase := .Mode1Applying }
  | promoteCommitMode1 (s : KernelState) :
      s.crashed = false →
      s.phase ≠ .Terminated →
      s.phase ≠ .Pausing →
      s.promotePhase = .Mode1Applying →
      s.winnerPinnedMode2 = true →
      KernelStep s
        { s with
          promotePhase := .Mode1Committed
          mode1PromoteDurable := true
          centerVersion := s.centerVersion + 1
          durableVersion := s.durableVersion + 1 }
  | promoteSettle (s : KernelState) :
      s.crashed = false →
      s.promotePhase = .Mode1Committed →
      s.mode1PromoteDurable = true →
      s.winnerPinnedMode2 = true →
      KernelStep s
        { s with
          promotePhase := .Settled
          winnerPinnedMode2 := false }
  | cancelPausing (s : KernelState) :
      s.crashed = false →
      s.phase = .Pausing →
      KernelStep s
        { s with
          phase := .Terminated
          activeVms := [] }
  | destroySandbox (s : KernelState) :
      s.crashed = false →
      (s.phase = .Running ∨ s.phase = .Paused ∨ s.phase = .Resuming) →
      KernelStep s
        { s with
          phase := .Terminated
          activeVms := [] }
  | writeData (s : KernelState) (vm newDigest : Nat) :
      s.crashed = false →
      s.phase = .Running →
      s.activeVms = [vm] →
      KernelStep s { s with dataDigest := newDigest }
  | freezeVm (s : KernelState) (vm : Nat) :
      s.crashed = false →
      s.phase = .Pausing →
      s.activeVms = [vm] →
      KernelStep s
        { s with
          phase := .Frozen
          activeVms := [] }
  | unfreezeContinue (s : KernelState) (vm : Nat) :
      s.crashed = false →
      s.phase = .Frozen →
      s.activeVms = [] →
      KernelStep s
        { s with
          phase := .Running
          activeVms := [vm] }
  | pauseCommittedFromFrozen (s : KernelState) (cap : Nat) :
      s.crashed = false →
      s.phase = .Frozen →
      s.activeVms = [] →
      KernelStep s
        { s with
          phase := .Paused
          activeVms := []
          savedCapture := some cap
          savedDigest := some s.dataDigest
          captureBarrier := .NeverActivated
          materialPhase := .Held
          openPins := s.openPins + 1
          successorAdopted := false
          centerVersion := s.centerVersion + 1
          durableVersion := s.durableVersion + 1 }
  | cancelFrozen (s : KernelState) :
      s.crashed = false →
      s.phase = .Frozen →
      KernelStep s
        { s with
          phase := .Terminated
          activeVms := [] }
  | resumeFailed (s : KernelState) :
      s.crashed = false →
      s.phase = .Resuming →
      KernelStep s { s with phase := .Revoking }
  | beginRevoke (s : KernelState) :
      s.crashed = false →
      (s.phase = .Running ∨ s.phase = .Pausing ∨ s.phase = .Frozen ∨
        s.phase = .Paused ∨ s.phase = .Resuming) →
      KernelStep s { s with phase := .Revoking }
  | revokeStopVm (s : KernelState) (vm : Nat) :
      s.crashed = false →
      s.phase = .Revoking →
      s.activeVms = [vm] →
      KernelStep s { s with activeVms := [] }
  | completeDestroy (s : KernelState) :
      s.crashed = false →
      s.phase = .Revoking →
      s.activeVms = [] →
      KernelStep s
        { s with
          phase := .Terminated
          activeVms := [] }
  | promoteAbortUncommitted (s : KernelState) :
      s.crashed = false →
      s.phase = .Terminated →
      (s.promotePhase = .WinnerPinned ∨ s.promotePhase = .Mode1Applying) →
      s.mode1PromoteDurable = false →
      KernelStep s
        { s with
          promotePhase := .Idle
          winnerPinnedMode2 := false }

@[qedup.spec id := "lc_g1_state_continuity", stack := "pure_lean"]
def LC_G1_StateContinuity : Prop :=
  ∀ s s', KernelSafe s → KernelStep s s' → StateContinuityInv s'

@[qedup.spec id := "lc_g2_unique_execution", stack := "pure_lean"]
def LC_G2_UniqueExecution : Prop :=
  ∀ s s', KernelSafe s → KernelStep s s' → UniqueExecutionInv s'

@[qedup.spec id := "lc_g3_safe_material_retention", stack := "pure_lean"]
def LC_G3_SafeMaterialRetention : Prop :=
  ∀ s s', KernelSafe s → KernelStep s s' → SafeMaterialRetentionInv s'

/-- **LC-G4**: Terminated sandboxes are permanently absorbing (`phase = .Terminated` never reverts),
`durableVersion` is strictly non-decreasing across every step (including `crash`/`recover`), and
`DurableCoherenceInv` is preserved inductively. -/
@[qedup.spec id := "lc_g4_destroy_absorbing_and_monotone", stack := "pure_lean"]
def LC_G4_DestroyAbsorbingAndMonotone : Prop :=
  ∀ s s', KernelSafe s → KernelStep s s' →
    DurableCoherenceInv s' ∧
    (s.phase = .Terminated → s'.phase = .Terminated) ∧
    s.durableVersion ≤ s'.durableVersion

/-- **Bounded Liveness 1 (Pausing exits in 1 step)**: From any non-crashed safe `Pausing` state,
all three resolutions — continuing to `Running`, committing to `Paused`, or cancelling to
`Terminated` — are reachable in a single `KernelStep`. -/
@[qedup.spec id := "lc_liveness_pausing_exits_in_one_step", stack := "pure_lean"]
def LC_Liveness_PausingExitsInOneStep : Prop :=
  ∀ (s : KernelState) (cap : Nat),
    KernelSafe s →
    s.phase = .Pausing →
    s.crashed = false →
    (∃ s1, KernelStep s s1 ∧ s1.phase = .Running ∧ s1.dataDigest = s.dataDigest) ∧
    (∃ s2, KernelStep s s2 ∧ s2.phase = .Paused ∧
      s2.savedCapture = some cap ∧ s2.savedDigest = some s.dataDigest) ∧
    (∃ s3, KernelStep s s3 ∧ s3.phase = .Terminated ∧ s3.activeVms = [])

/-- **Bounded Liveness 2 (Paused can resume in 1 step preserving exact data)**: From any
non-crashed safe `Paused` state and any fresh VM ID, there exists a 1-step `KernelStep` back to
`Running` executing `[newVm]` with identical `dataDigest`. -/
@[qedup.spec id := "lc_liveness_paused_can_resume", stack := "pure_lean"]
def LC_Liveness_PausedCanResume : Prop :=
  ∀ (s : KernelState) (newVm : Nat),
    KernelSafe s →
    s.phase = .Paused →
    s.crashed = false →
    ∃ s', KernelStep s s' ∧
      s'.phase = .Running ∧
      s'.activeVms = [newVm] ∧
      s'.dataDigest = s.dataDigest

/-- Quiescent kernel state: not crashed, in a stable lifecycle phase (`Running`, `Paused`, or
`Terminated`), and with no in-flight cross-layer promotion (`Idle` or `Settled`). -/
def KernelQuiescent (s : KernelState) : Prop :=
  s.crashed = false ∧
  (s.phase = .Running ∨ s.phase = .Paused ∨ s.phase = .Terminated) ∧
  (s.promotePhase = .Idle ∨ s.promotePhase = .Settled)

/-- Rank component for crash recovery (`1` while crashed, `0` otherwise). -/
def crashRank (s : KernelState) : Nat :=
  if s.crashed then 1 else 0

/-- Rank component for transient lifecycle phases (`0` in stable phases). -/
def phaseRank (s : KernelState) : Nat :=
  match s.phase with
  | .Running => 0
  | .Paused => 0
  | .Terminated => 0
  | .Pausing => 3
  | .Frozen => 2
  | .Resuming => 1
  | .Revoking => if s.activeVms.isEmpty then 1 else 2

/-- Rank component for in-flight cross-layer promotion (`0` in `Idle` or `Settled`). -/
def promoteRank (s : KernelState) : Nat :=
  match s.promotePhase with
  | .Idle => 0
  | .Settled => 0
  | .Mode1Committed => 1
  | .Mode1Applying => 2
  | .WinnerPinned => 3

/-- Combined bounded convergence measure. -/
def convergenceRank (s : KernelState) : Nat :=
  crashRank s + phaseRank s + promoteRank s

/-- Bounded multi-step reachability in at most `n` abstract kernel steps. -/
inductive KernelStepBounded : KernelState → KernelState → Nat → Prop where
  | refl (s : KernelState) (n : Nat) : KernelStepBounded s s n
  | step {s s1 s2 : KernelState} {n : Nat} :
      KernelStep s s1 → KernelStepBounded s1 s2 n → KernelStepBounded s s2 (n + 1)

theorem convergenceRank_eq_zero_iff (s : KernelState) :
    convergenceRank s = 0 ↔ KernelQuiescent s := by
  unfold convergenceRank crashRank phaseRank promoteRank KernelQuiescent
  cases s.crashed <;> cases s.phase <;> cases s.promotePhase <;>
    simp <;> split <;> simp

/-- **Bounded Convergence Step**: Every safe non-quiescent state admits a valid `KernelStep`
that strictly decreases `convergenceRank`. -/
@[qedup.spec id := "lc_bounded_convergence_step", stack := "pure_lean"]
def LC_BoundedConvergenceStep : Prop :=
  ∀ s : KernelState,
    KernelSafe s →
    ¬ KernelQuiescent s →
    ∃ s', KernelStep s s' ∧ convergenceRank s' < convergenceRank s

/-- **Bounded Convergence**: Every safe state reaches a quiescent state within at most
`convergenceRank s` abstract kernel steps. -/
@[qedup.spec id := "lc_bounded_convergence", stack := "pure_lean"]
def LC_BoundedConvergence : Prop :=
  ∀ s : KernelState,
    KernelSafe s →
    ∃ s', KernelStepBounded s s' (convergenceRank s) ∧ KernelQuiescent s'

@[qedup.proof of := LC_G1_StateContinuity]
theorem lc_g1_state_continuity_ok : LC_G1_StateContinuity := by
  intro s s' hSafe hStep
  rcases hSafe with ⟨⟨hRun, hFrozen, hPaused, hResuming, hProm⟩, _, _, _⟩
  cases hStep with
  | beginPause vm _ _ hVm =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro _; simp [hVm]
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | pauseFailedContinue vm _ _ hVm =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro _; simp [hVm]
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | pauseCommitted vm cap _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro _; refine ⟨rfl, rfl, rfl, by simp⟩
    · intro h; cases h
  | beginResume cap d _ hPh _ _ _ _ =>
    have hP := hPaused hPh
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro _; exact hP
  | resumeActivated cap d newVm _ _ _ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro _; simp
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | adoptSuccessor _ _ => exact ⟨hRun, hFrozen, hPaused, hResuming, hProm⟩
  | releasePin n _ _ => exact ⟨hRun, hFrozen, hPaused, hResuming, hProm⟩
  | settleMaterial _ _ hNotPaused hNotResuming _ =>
    refine ⟨hRun, hFrozen, ?_, ?_, hProm⟩
    · intro hP; exact False.elim (hNotPaused hP)
    · intro hR; exact False.elim (hNotResuming hR)
  | crash _ => exact ⟨hRun, hFrozen, hPaused, hResuming, hProm⟩
  | recover _ => exact ⟨hRun, hFrozen, hPaused, hResuming, hProm⟩
  | promotePinWinner _ _ _ _ =>
    exact ⟨hRun, hFrozen, hPaused, hResuming, fun _ => Or.inl rfl⟩
  | promoteApplyMode1 _ _ _ _ hPin =>
    exact ⟨hRun, hFrozen, hPaused, hResuming, fun _ => Or.inl hPin⟩
  | promoteCommitMode1 _ _ _ _ _ =>
    exact ⟨hRun, hFrozen, hPaused, hResuming, fun _ => Or.inr rfl⟩
  | promoteSettle _ _ hDur _ =>
    exact ⟨hRun, hFrozen, hPaused, hResuming, fun _ => Or.inr hDur⟩
  | cancelPausing _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | destroySandbox _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | writeData _ _ _ hPhase _ =>
    refine ⟨hRun, hFrozen, ?_, ?_, hProm⟩
    · intro h; rw [hPhase] at h; cases h
    · intro h; rw [hPhase] at h; cases h
  | freezeVm _ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro _; rfl
    · intro h; cases h
    · intro h; cases h
  | unfreezeContinue _ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro _; simp
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | pauseCommittedFromFrozen _ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro _; refine ⟨rfl, rfl, rfl, by simp⟩
    · intro h; cases h
  | cancelFrozen _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | resumeFailed _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | beginRevoke _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | revokeStopVm _ _ hPhase _ =>
    refine ⟨?_, (fun _ => rfl), ?_, ?_, hProm⟩
    · intro h; rw [hPhase] at h; rcases h with h | h <;> cases h
    · intro h; rw [hPhase] at h; cases h
    · intro h; rw [hPhase] at h; cases h
  | completeDestroy _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, hProm⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | promoteAbortUncommitted _ _ _ _ =>
    exact ⟨hRun, hFrozen, hPaused, hResuming, fun h => False.elim (h rfl)⟩

@[qedup.proof of := LC_G2_UniqueExecution]
theorem lc_g2_unique_execution_ok : LC_G2_UniqueExecution := by
  intro s s' hSafe hStep
  rcases hSafe with ⟨_, ⟨hLen, hPBar, hRBar, hTerm⟩, _, _⟩
  cases hStep with
  | beginPause _ _ _ _ =>
    exact ⟨hLen, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | pauseFailedContinue _ _ _ _ =>
    exact ⟨hLen, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | pauseCommitted _ _ _ _ _ =>
    exact ⟨Nat.zero_le 1, (by intro _; rfl), (by intro h; cases h), (by intro h; cases h)⟩
  | beginResume _ _ _ _ _ _ _ hBarGuard =>
    exact ⟨hLen, (by intro h; cases h), (fun _ => hBarGuard), (by intro h; cases h)⟩
  | resumeActivated _ _ _ _ _ _ _ _ _ =>
    exact ⟨Nat.le_refl 1, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | adoptSuccessor _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | releasePin _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | settleMaterial _ _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | crash _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | recover _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | promotePinWinner _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | promoteApplyMode1 _ _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | promoteCommitMode1 _ _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | promoteSettle _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | cancelPausing _ _ =>
    exact ⟨Nat.zero_le 1, (by intro h; cases h), (by intro h; cases h), (by intro _; rfl)⟩
  | destroySandbox _ _ =>
    exact ⟨Nat.zero_le 1, (by intro h; cases h), (by intro h; cases h), (by intro _; rfl)⟩
  | writeData _ _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩
  | freezeVm _ _ _ _ =>
    exact ⟨Nat.zero_le 1, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | unfreezeContinue _ _ _ _ =>
    exact ⟨Nat.le_refl 1, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | pauseCommittedFromFrozen _ _ _ _ =>
    exact ⟨Nat.zero_le 1, (by intro _; rfl), (by intro h; cases h), (by intro h; cases h)⟩
  | cancelFrozen _ _ =>
    exact ⟨Nat.zero_le 1, (by intro h; cases h), (by intro h; cases h), (by intro _; rfl)⟩
  | resumeFailed _ _ =>
    exact ⟨hLen, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | beginRevoke _ _ =>
    exact ⟨hLen, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | revokeStopVm _ _ hPhase _ =>
    exact ⟨Nat.zero_le 1,
      (by intro h; rw [hPhase] at h; cases h),
      (by intro h; rw [hPhase] at h; cases h),
      (fun _ => rfl)⟩
  | completeDestroy _ _ _ =>
    exact ⟨Nat.zero_le 1, (by intro h; cases h), (by intro h; cases h), (by intro _; rfl)⟩
  | promoteAbortUncommitted _ _ _ _ => exact ⟨hLen, hPBar, hRBar, hTerm⟩

@[qedup.proof of := LC_G3_SafeMaterialRetention]
theorem lc_g3_safe_material_retention_ok : LC_G3_SafeMaterialRetention := by
  intro s s' hSafe hStep
  rcases hSafe with ⟨_, _, hMat, _⟩
  cases hStep with
  | beginPause _ _ hPhase _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, hAdopt | hTerm⟩
    · exact ⟨hPins, by simp, by simp, Or.inl hAdopt⟩
    · rw [hPhase] at hTerm; cases hTerm
  | pauseFailedContinue _ _ hPhase _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, hAdopt | hTerm⟩
    · exact ⟨hPins, by simp, by simp, Or.inl hAdopt⟩
    · rw [hPhase] at hTerm; cases hTerm
  | pauseCommitted _ _ _ _ _ =>
    intro hSettled; cases hSettled
  | beginResume _ _ _ _ _ _ hNotSet _ =>
    intro hSettled; exact False.elim (hNotSet hSettled)
  | resumeActivated _ _ _ _ _ _ _ hNotSet _ =>
    intro hSettled; exact False.elim (hNotSet hSettled)
  | adoptSuccessor _ hPhase =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, hNP, hNR, _⟩
    exact ⟨hPins, hNP, hNR, Or.inl rfl⟩
  | releasePin n _ hPinsEq =>
    intro hSettled
    rcases hMat hSettled with ⟨hPinsZero, _, _, _⟩
    rw [hPinsEq] at hPinsZero
    exact Nat.noConfusion hPinsZero
  | settleMaterial _ hPins hNP hNR hReason =>
    intro _
    exact ⟨hPins, hNP, hNR, hReason⟩
  | crash _ => exact hMat
  | recover _ => exact hMat
  | promotePinWinner _ _ _ _ => exact hMat
  | promoteApplyMode1 _ _ _ _ _ => exact hMat
  | promoteCommitMode1 _ _ _ _ _ => exact hMat
  | promoteSettle _ _ _ _ => exact hMat
  | cancelPausing _ _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, _⟩
    exact ⟨hPins, by simp, by simp, Or.inr rfl⟩
  | destroySandbox _ _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, _⟩
    exact ⟨hPins, by simp, by simp, Or.inr rfl⟩
  | writeData _ _ _ _ _ => exact hMat
  | freezeVm _ _ hPhase _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, hAdopt | hTerm⟩
    · exact ⟨hPins, by simp, by simp, Or.inl hAdopt⟩
    · rw [hPhase] at hTerm; cases hTerm
  | unfreezeContinue _ _ hPhase _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, hAdopt | hTerm⟩
    · exact ⟨hPins, by simp, by simp, Or.inl hAdopt⟩
    · rw [hPhase] at hTerm; cases hTerm
  | pauseCommittedFromFrozen _ _ _ _ =>
    intro hSettled; cases hSettled
  | cancelFrozen _ _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, _⟩
    exact ⟨hPins, by simp, by simp, Or.inr rfl⟩
  | resumeFailed _ hPhase =>
    intro hSettled
    rcases hMat hSettled with ⟨_, _, hNR, _⟩
    exact False.elim (hNR hPhase)
  | beginRevoke _ hPhase =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, hAdopt | hTerm⟩
    · exact ⟨hPins, by simp, by simp, Or.inl hAdopt⟩
    · rcases hPhase with h | h | h | h | h <;> (rw [h] at hTerm; cases hTerm)
  | revokeStopVm _ _ _ _ => exact hMat
  | completeDestroy _ _ _ =>
    intro hSettled
    rcases hMat hSettled with ⟨hPins, _, _, _⟩
    exact ⟨hPins, by simp, by simp, Or.inr rfl⟩
  | promoteAbortUncommitted _ _ _ _ => exact hMat

@[qedup.proof of := LC_G4_DestroyAbsorbingAndMonotone]
theorem lc_g4_destroy_absorbing_and_monotone_ok : LC_G4_DestroyAbsorbingAndMonotone := by
  intro s s' hSafe hStep
  rcases hSafe with ⟨_, _, _, ⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩⟩
  cases hStep with
  | beginPause _ _ hPhase _ =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | pauseFailedContinue _ _ hPhase _ =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | pauseCommitted _ _ hNotCrash hPhase _ =>
    refine ⟨⟨?_, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_succ _⟩
    · intro _; rw [hVer hNotCrash]
    · intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | beginResume _ _ _ hPhase _ _ _ _ =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | resumeActivated _ _ _ _ hPhase _ _ _ _ =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rcases hPhase with hP | hR
    · rw [hP] at hTerm; cases hTerm
    · rw [hR] at hTerm; cases hTerm
  | adoptSuccessor _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | releasePin _ _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | settleMaterial _ _ _ _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | crash _ =>
    exact ⟨⟨(by intro h; cases h), hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | recover _ =>
    exact ⟨⟨fun _ => rfl, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | promotePinWinner _ _ _ _ =>
    refine ⟨⟨hVer, ?_, ?_, ?_, ?_⟩, id, Nat.le_refl _⟩
    · intro h; rcases h with h | h <;> cases h
    · intro _; rfl
    · intro _; rfl
    · intro h; cases h
  | promoteApplyMode1 _ _ _ hPromEq hPin =>
    refine ⟨⟨hVer, ?_, ?_, ?_, ?_⟩, id, Nat.le_refl _⟩
    · intro h; rcases h with h | h <;> cases h
    · intro _; exact hPin
    · intro _; exact hPromUncom (Or.inl hPromEq)
    · intro h; cases h
  | promoteCommitMode1 hNotCrash _ _ _ hPin =>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, id, Nat.le_succ _⟩
    · intro _; rw [hVer hNotCrash]
    · intro _; rfl
    · intro h; rcases h with h | h <;> cases h
    · intro h; rcases h with h | h <;> cases h
    · intro _; exact hPin
  | promoteSettle _ _ hDur _ =>
    refine ⟨⟨hVer, ?_, ?_, ?_, ?_⟩, id, Nat.le_refl _⟩
    · intro _; exact hDur
    · intro h; rcases h with h | h <;> cases h
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h
  | cancelPausing _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, fun _ => rfl, Nat.le_refl _⟩
  | destroySandbox _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, fun _ => rfl, Nat.le_refl _⟩
  | writeData _ _ _ _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | freezeVm _ _ hPhase _ =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | unfreezeContinue _ _ hPhase _ =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | pauseCommittedFromFrozen _ hNotCrash hPhase _ =>
    refine ⟨⟨?_, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_succ _⟩
    · intro _; rw [hVer hNotCrash]
    · intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | cancelFrozen _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, fun _ => rfl, Nat.le_refl _⟩
  | resumeFailed _ hPhase =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rw [hPhase] at hTerm; cases hTerm
  | beginRevoke _ hPhase =>
    refine ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, ?_, Nat.le_refl _⟩
    intro hTerm; rcases hPhase with h | h | h | h | h <;> (rw [h] at hTerm; cases hTerm)
  | revokeStopVm _ _ _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, id, Nat.le_refl _⟩
  | completeDestroy _ _ _ =>
    exact ⟨⟨hVer, hPromDur, hPromPin, hPromUncom, hPromComPin⟩, fun _ => rfl, Nat.le_refl _⟩
  | promoteAbortUncommitted _ _ _ _ =>
    refine ⟨⟨hVer, ?_, ?_, ?_, ?_⟩, id, Nat.le_refl _⟩
    · intro h; rcases h with h | h <;> cases h
    · intro h; rcases h with h | h <;> cases h
    · intro h; rcases h with h | h <;> cases h
    · intro h; cases h

theorem kernel_step_preserves_safe :
    ∀ s s', KernelSafe s → KernelStep s s' → KernelSafe s' := by
  intro s s' hSafe hStep
  exact ⟨lc_g1_state_continuity_ok s s' hSafe hStep,
         lc_g2_unique_execution_ok s s' hSafe hStep,
         lc_g3_safe_material_retention_ok s s' hSafe hStep,
         (lc_g4_destroy_absorbing_and_monotone_ok s s' hSafe hStep).1⟩

@[qedup.proof of := LC_Liveness_PausingExitsInOneStep]
theorem lc_liveness_pausing_exits_in_one_step_ok : LC_Liveness_PausingExitsInOneStep := by
  intro s cap hSafe hPhase hNotCrash
  rcases hSafe with ⟨⟨hRun, _, _, _, _⟩, _, _, _⟩
  have hLen1 : s.activeVms.length = 1 := hRun (Or.inr hPhase)
  cases hVms : s.activeVms with
  | nil => simp [hVms] at hLen1
  | cons vm rest =>
    cases rest with
    | cons _ _ => simp [hVms] at hLen1
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨{ s with phase := .Running },
          KernelStep.pauseFailedContinue s vm hNotCrash hPhase hVms, rfl, rfl⟩
      · exact ⟨{ s with
            phase := .Paused
            activeVms := []
            savedCapture := some cap
            savedDigest := some s.dataDigest
            captureBarrier := .NeverActivated
            materialPhase := .Held
            openPins := s.openPins + 1
            successorAdopted := false
            centerVersion := s.centerVersion + 1
            durableVersion := s.durableVersion + 1 },
          KernelStep.pauseCommitted s vm cap hNotCrash hPhase hVms, rfl, rfl, rfl⟩
      · exact ⟨{ s with phase := .Terminated, activeVms := [] },
          KernelStep.cancelPausing s hNotCrash hPhase, rfl, rfl⟩

@[qedup.proof of := LC_Liveness_PausedCanResume]
theorem lc_liveness_paused_can_resume_ok : LC_Liveness_PausedCanResume := by
  intro s newVm hSafe hPhase hNotCrash
  rcases hSafe with ⟨⟨_, _, hPaused, _, _⟩, ⟨_, hBar, _, _⟩, _, _⟩
  rcases hPaused hPhase with ⟨hCapSome, hDig, _, hNotSet⟩
  cases hCap : s.savedCapture with
  | none => simp [hCap] at hCapSome
  | some cap =>
    exact ⟨{ s with
        phase := .Running
        activeVms := [newVm]
        dataDigest := s.dataDigest
        captureBarrier := .MayHaveExecuted },
      KernelStep.resumeActivated s cap s.dataDigest newVm hNotCrash (Or.inl hPhase) hCap hDig hNotSet (hBar hPhase),
      rfl, rfl, rfl⟩

@[qedup.proof of := LC_BoundedConvergenceStep]
theorem lc_bounded_convergence_step_ok : LC_BoundedConvergenceStep := by
  intro s hSafe hNotQ
  rcases hSafe with ⟨⟨hRun, hFrozen, _, hResuming, _⟩, ⟨hLen, _, hRBar, _⟩, _, ⟨_, hPromDur, hPromPin, hPromUncom, hPromComPin⟩⟩
  cases hCrash : s.crashed with
  | true =>
    exact ⟨{ s with crashed := false, centerVersion := s.durableVersion },
      KernelStep.recover s hCrash,
      by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash]⟩
  | false =>
    cases hPhase : s.phase with
    | Pausing =>
      have hLen1 : s.activeVms.length = 1 := hRun (Or.inr hPhase)
      cases hVms : s.activeVms with
      | nil => simp [hVms] at hLen1
      | cons vm rest =>
        cases rest with
        | cons _ _ => simp [hVms] at hLen1
        | nil =>
          exact ⟨{ s with phase := .Running },
            KernelStep.pauseFailedContinue s vm hCrash hPhase hVms,
            by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase]⟩
    | Frozen =>
      exact ⟨{ s with phase := .Running, activeVms := [0] },
        KernelStep.unfreezeContinue s 0 hCrash hPhase (hFrozen hPhase),
        by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase]⟩
    | Resuming =>
      rcases hResuming hPhase with ⟨hCapSome, hDig, _, hNotSet⟩
      cases hCap : s.savedCapture with
      | none => simp [hCap] at hCapSome
      | some cap =>
        exact ⟨{ s with
            phase := .Running
            activeVms := [0]
            dataDigest := s.dataDigest
            captureBarrier := .MayHaveExecuted },
          KernelStep.resumeActivated s cap s.dataDigest 0 hCrash (Or.inr hPhase)
            hCap hDig hNotSet (hRBar hPhase),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase]⟩
    | Revoking =>
      cases hVms : s.activeVms with
      | nil =>
        exact ⟨{ s with phase := .Terminated, activeVms := [] },
          KernelStep.completeDestroy s hCrash hPhase hVms,
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hVms]⟩
      | cons vm rest =>
        cases rest with
        | cons _ _ => simp [hVms] at hLen
        | nil =>
          exact ⟨{ s with activeVms := [] },
            KernelStep.revokeStopVm s vm hCrash hPhase hVms,
            by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hVms]⟩
    | Running =>
      cases hProm : s.promotePhase with
      | Idle => exact False.elim (hNotQ ⟨hCrash, Or.inl hPhase, Or.inl hProm⟩)
      | Settled => exact False.elim (hNotQ ⟨hCrash, Or.inl hPhase, Or.inr hProm⟩)
      | WinnerPinned =>
        exact ⟨{ s with promotePhase := .Mode1Applying },
          KernelStep.promoteApplyMode1 s hCrash (by simp [hPhase]) (by simp [hPhase]) hProm (hPromPin (Or.inl hProm)),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
      | Mode1Applying =>
        exact ⟨{ s with
            promotePhase := .Mode1Committed
            mode1PromoteDurable := true
            centerVersion := s.centerVersion + 1
            durableVersion := s.durableVersion + 1 },
          KernelStep.promoteCommitMode1 s hCrash (by simp [hPhase]) (by simp [hPhase]) hProm (hPromPin (Or.inr hProm)),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
      | Mode1Committed =>
        exact ⟨{ s with promotePhase := .Settled, winnerPinnedMode2 := false },
          KernelStep.promoteSettle s hCrash hProm (hPromDur (Or.inl hProm)) (hPromComPin hProm),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
    | Paused =>
      cases hProm : s.promotePhase with
      | Idle => exact False.elim (hNotQ ⟨hCrash, Or.inr (Or.inl hPhase), Or.inl hProm⟩)
      | Settled => exact False.elim (hNotQ ⟨hCrash, Or.inr (Or.inl hPhase), Or.inr hProm⟩)
      | WinnerPinned =>
        exact ⟨{ s with promotePhase := .Mode1Applying },
          KernelStep.promoteApplyMode1 s hCrash (by simp [hPhase]) (by simp [hPhase]) hProm (hPromPin (Or.inl hProm)),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
      | Mode1Applying =>
        exact ⟨{ s with
            promotePhase := .Mode1Committed
            mode1PromoteDurable := true
            centerVersion := s.centerVersion + 1
            durableVersion := s.durableVersion + 1 },
          KernelStep.promoteCommitMode1 s hCrash (by simp [hPhase]) (by simp [hPhase]) hProm (hPromPin (Or.inr hProm)),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
      | Mode1Committed =>
        exact ⟨{ s with promotePhase := .Settled, winnerPinnedMode2 := false },
          KernelStep.promoteSettle s hCrash hProm (hPromDur (Or.inl hProm)) (hPromComPin hProm),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
    | Terminated =>
      cases hProm : s.promotePhase with
      | Idle => exact False.elim (hNotQ ⟨hCrash, Or.inr (Or.inr hPhase), Or.inl hProm⟩)
      | Settled => exact False.elim (hNotQ ⟨hCrash, Or.inr (Or.inr hPhase), Or.inr hProm⟩)
      | WinnerPinned =>
        exact ⟨{ s with promotePhase := .Idle, winnerPinnedMode2 := false },
          KernelStep.promoteAbortUncommitted s hCrash hPhase (Or.inl hProm) (hPromUncom (Or.inl hProm)),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
      | Mode1Applying =>
        exact ⟨{ s with promotePhase := .Idle, winnerPinnedMode2 := false },
          KernelStep.promoteAbortUncommitted s hCrash hPhase (Or.inr hProm) (hPromUncom (Or.inr hProm)),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩
      | Mode1Committed =>
        exact ⟨{ s with promotePhase := .Settled, winnerPinnedMode2 := false },
          KernelStep.promoteSettle s hCrash hProm (hPromDur (Or.inl hProm)) (hPromComPin hProm),
          by simp [convergenceRank, crashRank, phaseRank, promoteRank, hCrash, hPhase, hProm]⟩

private theorem lc_bounded_convergence_aux :
    ∀ (k : Nat) (s : KernelState),
      convergenceRank s ≤ k →
      KernelSafe s →
      ∃ s', KernelStepBounded s s' k ∧ KernelQuiescent s'
  | 0, s, hLe, _ =>
    ⟨s, KernelStepBounded.refl s 0,
      (convergenceRank_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero hLe)⟩
  | k + 1, s, hLe, hSafe => by
    by_cases hQ : KernelQuiescent s
    · exact ⟨s, KernelStepBounded.refl s (k + 1), hQ⟩
    · rcases lc_bounded_convergence_step_ok s hSafe hQ with ⟨s1, hStep, hLt⟩
      have hSafe1 := kernel_step_preserves_safe s s1 hSafe hStep
      have hLe1 : convergenceRank s1 ≤ k := by omega
      rcases lc_bounded_convergence_aux k s1 hLe1 hSafe1 with ⟨s', hRest, hQ'⟩
      exact ⟨s', KernelStepBounded.step hStep hRest, hQ'⟩

@[qedup.proof of := LC_BoundedConvergence]
theorem lc_bounded_convergence_ok : LC_BoundedConvergence := by
  intro s hSafe
  exact lc_bounded_convergence_aux (convergenceRank s) s (Nat.le_refl _) hSafe

end Proofs.Models.LifecycleKernel
