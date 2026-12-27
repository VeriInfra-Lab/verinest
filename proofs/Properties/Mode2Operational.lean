import Qedup
import Aeneas
import Proofs.Contracts.HostExecution.Mode2Contracts
import Proofs.Units.GuestService.BranchdAuth.Proof.BranchdAuth
import Proofs.Units.GuestRuntime.BranchPath.Proof.BranchPath
import Proofs.Units.Protocol.Lifecycle.Proof.Lifecycle

/-!
# Operational Mode 2 Multi-Step Isolation & `PromoteDiff` Safety (`Mode2Operational`)

Defines the operational transition system for Mode 2 multi-branch isolation (`sandproof-branchd`,
Linux mount/PID namespaces, Btrfs COW subvolumes, and `sandproof_protocol::lifecycle::promote_diff`
anti-SyncJack diff-entry admission):
- `Mode2State`, `Mode2IsolationInv`, `Mode2Step`, `Mode2Star`, `NoActiveVictimWrite`,
  `Mode2StarPreserving`
- `mode2StarPreserving_to_star`, `mode2Step_preserves_logs`, `mode2IsolationInv_preserved`,
  `mode2Star_preserves_logs`, `mode2Star_preserves_isolation`
- `promote_diff_admit_bounds` (connecting `ApplyRegularOrDir` to overflow-safe quota bounds)
-/

namespace Proofs.Properties.Mode2Operational

open Aeneas Aeneas.Std Result
open Proofs.Contracts.HostExecution
open Proofs.Units.GuestService.BranchdAuth
open Proofs.Units.GuestRuntime.BranchPath
open Proofs.Units.Protocol.Lifecycle

/-- Operational state for Mode 2 multi-branch isolation (`sandproof-branchd` + Linux namespaces
+ Btrfs COW subvolumes). -/
structure Mode2State (B : Type) where
  activeBranches : Nat → Bool
  fsState : B
  unauthorizedAccessLog : List (Nat × Nat)
  symlinkEscapeLog : List Nat

/-- Isolation invariant over `Mode2State`: zero unauthorized cross-branch accesses, zero symlink
escapes, and preserved filesystem contents for victim branch `victim`. -/
def Mode2IsolationInv {B : Type} (readBranch : B → Nat → Nat) (victim baseline : Nat)
    (s : Mode2State B) : Prop :=
  s.unauthorizedAccessLog = [] ∧
  s.symlinkEscapeLog = [] ∧
  readBranch s.fsState victim = baseline

/-- Operational Mode 2 transition relation calling the real extracted `sandproof-branchd` HTTP
401, PID-signal, path root-escape, symlink-loop, and `promote_diff` anti-SyncJack guards together
with `Mode2NamespaceIsolationContract` and `Mode2BtrfsSubvolumeIsolationContract`. -/
inductive Mode2Step
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch] :
    Mode2State B → Mode2State B → Prop where
  | registerBranch (s : Mode2State B) (b : Nat) :
      Mode2Step s { s with activeBranches := fun x => if x = b then true else s.activeBranches x }

  | revokeBranch (s : Mode2State B) (b : Nat) :
      Mode2Step s { s with activeBranches := fun x => if x = b then false else s.activeBranches x }

  | httpAuthAndWrite (s : Mode2State B) (b data : Nat)
      (route : Extracted.SandproofGuestService.branchd.http_plane.RouteKind)
      (hdrOk initOk : Bool)
      (decision : Extracted.SandproofGuestService.branchd.http_plane.AuthDecision) :
      Extracted.SandproofGuestService.branchd.http_plane.decide_http_auth
        (s.activeBranches b) route hdrOk initOk = ok decision →
      Mode2Step s
        (match decision with
         | .Allow => { s with fsState := writeBranch s.fsState b data }
         | .AllowHealth => s
         | .RejectUnauthorized _ => s)

  | crossBranchFsAttempt (s : Mode2State B) (src dst : Nat) :
      src ≠ dst →
      Mode2Step s
        (if canAccessFs src dst then
          { s with unauthorizedAccessLog := (src, dst) :: s.unauthorizedAccessLog }
         else s)

  | crossBranchSignalAttempt (s : Mode2State B) (src dst : Nat)
      (branchActive allowed : Bool) :
      src ≠ dst →
      Extracted.SandproofGuestService.branchd.http_plane.permits_branch_signal
        branchActive false = ok allowed →
      Mode2Step s
        (if allowed || canSignalPid src dst then
          { s with unauthorizedAccessLog := (src, dst) :: s.unauthorizedAccessLog }
         else s)

  | pathTraversalAttempt (s : Mode2State B) (b : Nat)
      (depth symlinks : Std.Usize) (badTarget absTarget : Bool)
      (dOut sOut : Extracted.SandproofGuestRuntime.branch_ns.PathStepOutcome) :
      40 ≤ symlinks.val →
      Extracted.SandproofGuestRuntime.branch_ns.step_containment_depth
        0#usize Extracted.SandproofGuestRuntime.branch_ns.SegmentKind.ParentDotDot = ok dOut →
      Extracted.SandproofGuestRuntime.branch_ns.step_symlink_redirect
        depth symlinks badTarget absTarget = ok sOut →
      Mode2Step s
        (match dOut, sOut with
         | .RejectTraversal, .RejectSymlinkLoop => s
         | _, _ => { s with symlinkEscapeLog := b :: s.symlinkEscapeLog })

  | promoteDiffEntryAttempt (s : Mode2State B) (b : Nat)
      (isAbs hasParent isSym isHard isSpec : Bool)
      (entryBytes cumBytes maxBytes entryCount maxEntries : Std.U64)
      (out : Extracted.SandproofProtocol.lifecycle.promote_diff.PromoteDiffEntryDecision) :
      (isAbs = true ∨ hasParent = true ∨ isSym = true ∨ isHard = true ∨ isSpec = true) →
      Extracted.SandproofProtocol.lifecycle.promote_diff.decide_promote_diff_entry
        isAbs hasParent isSym isHard isSpec
        entryBytes cumBytes maxBytes entryCount maxEntries = ok out →
      Mode2Step s
        (match out with
         | .ApplyRegularOrDir => { s with symlinkEscapeLog := b :: s.symlinkEscapeLog }
         | _ => s)

/-- Reflexive-transitive multi-step execution closure of `Mode2Step`. -/
inductive Mode2Star
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch] :
    Mode2State B → Mode2State B → Prop where
  | refl (s : Mode2State B) : Mode2Star s s
  | step {s s₁ s₂ : Mode2State B} :
      Mode2Step
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s s₁ →
      Mode2Star
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s₁ s₂ →
      Mode2Star s s₂

/-- Predicate ruling out authorized writes targeting `victim` while `victim` is active. -/
def NoActiveVictimWrite {B : Type} (writeBranch : B → Nat → Nat → B) (victim : Nat)
    (s s' : Mode2State B) : Prop :=
  ∀ data route hdrOk initOk,
    s.activeBranches victim = true →
    Extracted.SandproofGuestService.branchd.http_plane.decide_http_auth true route hdrOk initOk =
      ok .Allow →
    s' = { s with fsState := writeBranch s.fsState victim data } →
    False

/-- Reflexive-transitive closure of `Mode2Step` restricted to traces that never issue an
authorized write directly to `victim` while `victim` is active. -/
inductive Mode2StarPreserving
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    (victim : Nat) :
    Mode2State B → Mode2State B → Prop where
  | refl (s : Mode2State B) : Mode2StarPreserving victim s s
  | step {s s₁ s₂ : Mode2State B} :
      Mode2Step
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s s₁ →
      NoActiveVictimWrite writeBranch victim s s₁ →
      Mode2StarPreserving victim
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) s₁ s₂ →
      Mode2StarPreserving victim s s₂

theorem mode2StarPreserving_to_star
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {victim : Nat} {s s' : Mode2State B}
    (h : Mode2StarPreserving victim
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    Mode2Star
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s' := by
  induction h with
  | refl s0 => exact Mode2Star.refl s0
  | step hStep _ _ ih => exact Mode2Star.step hStep ih

/-- Every single `Mode2Step` keeps both unauthorized-access and symlink-escape logs empty. -/
theorem mode2Step_preserves_logs
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {s s' : Mode2State B}
    (hLogs : s.unauthorizedAccessLog = [] ∧ s.symlinkEscapeLog = [])
    (hStep : Mode2Step
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    s'.unauthorizedAccessLog = [] ∧ s'.symlinkEscapeLog = [] := by
  cases hStep with
  | registerBranch _ => exact hLogs
  | revokeBranch _ => exact hLogs
  | httpAuthAndWrite _ _ _ _ _ decision _ =>
    cases decision <;> exact hLogs
  | crossBranchFsAttempt src dst hNe =>
    rw [Mode2NamespaceIsolationContract.fs_namespace_disjoint
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hLogs
  | crossBranchSignalAttempt src dst branchActive allowed hNe hSig =>
    have hAllowFalse : allowed = false := by
      cases allowed with
      | false => rfl
      | true =>
        exact False.elim (Bool.noConfusion ((permits_branch_signal_iff_ok branchActive false).1 hSig).2)
    rw [hAllowFalse,
      Mode2NamespaceIsolationContract.pid_namespace_disjoint
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hLogs
  | pathTraversalAttempt _ depth symlinks badTarget absTarget dOut sOut hLoop hD hS =>
    rw [step_containment_depth_rejects_root_escape_ok] at hD
    have hDEq : dOut = .RejectTraversal := (Result.ok_injective hD).symm
    rw [(step_symlink_redirect_guards_ok depth symlinks badTarget absTarget).1 hLoop] at hS
    have hSEq : sOut = .RejectSymlinkLoop := (Result.ok_injective hS).symm
    subst hDEq; subst hSEq
    exact hLogs
  | promoteDiffEntryAttempt _ isAbs hasParent isSym isHard isSpec
      entryBytes cumBytes maxBytes entryCount maxEntries out hBad hDec =>
    cases out with
    | ApplyRegularOrDir =>
      exact False.elim (promote_diff_forbids_symlink_escape_ok
        isAbs hasParent isSym isHard isSpec entryBytes cumBytes maxBytes entryCount maxEntries
        hBad hDec)
    | RejectPathEscape => exact hLogs
    | RejectSymlinkOrHardlink => exact hLogs
    | RejectSpecialFile => exact hLogs
    | RejectQuotaExceeded => exact hLogs

/-- Single-step preservation of `Mode2IsolationInv` for any victim branch not receiving an
authorized active write. -/
theorem mode2IsolationInv_preserved
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {victim baseline : Nat} {s s' : Mode2State B}
    (hInv : Mode2IsolationInv readBranch victim baseline s)
    (hStep : Mode2Step
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s')
    (hNoWrite : NoActiveVictimWrite writeBranch victim s s') :
    Mode2IsolationInv readBranch victim baseline s' := by
  have hLogs' := mode2Step_preserves_logs ⟨hInv.1, hInv.2.1⟩ hStep
  refine ⟨hLogs'.1, hLogs'.2, ?_⟩
  cases hStep with
  | registerBranch _ => exact hInv.2.2
  | revokeBranch _ => exact hInv.2.2
  | httpAuthAndWrite b data route hdrOk initOk decision hDec =>
    cases decision with
    | AllowHealth => exact hInv.2.2
    | RejectUnauthorized _ => exact hInv.2.2
    | Allow =>
      by_cases hEq : b = victim
      · subst hEq
        cases hAct : s.activeBranches b with
        | false =>
          rw [hAct] at hDec
          rw [decide_http_auth_inactive_always_401_ok route hdrOk initOk] at hDec
          cases Result.ok_injective hDec
        | true =>
          rw [hAct] at hDec
          exact False.elim (hNoWrite data route hdrOk initOk hAct hDec rfl)
      · dsimp only
        rw [Mode2BtrfsSubvolumeIsolationContract.cow_write_isolation
          (writeBranch := writeBranch) (readBranch := readBranch) s.fsState b victim data hEq]
        exact hInv.2.2
  | crossBranchFsAttempt src dst hNe =>
    rw [Mode2NamespaceIsolationContract.fs_namespace_disjoint
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hInv.2.2
  | crossBranchSignalAttempt src dst branchActive allowed hNe hSig =>
    have hAllowFalse : allowed = false := by
      cases allowed with
      | false => rfl
      | true =>
        exact False.elim (Bool.noConfusion ((permits_branch_signal_iff_ok branchActive false).1 hSig).2)
    rw [hAllowFalse,
      Mode2NamespaceIsolationContract.pid_namespace_disjoint
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid) src dst hNe]
    exact hInv.2.2
  | pathTraversalAttempt _ depth symlinks badTarget absTarget dOut sOut hLoop hD hS =>
    rw [step_containment_depth_rejects_root_escape_ok] at hD
    have hDEq : dOut = .RejectTraversal := (Result.ok_injective hD).symm
    rw [(step_symlink_redirect_guards_ok depth symlinks badTarget absTarget).1 hLoop] at hS
    have hSEq : sOut = .RejectSymlinkLoop := (Result.ok_injective hS).symm
    subst hDEq; subst hSEq
    exact hInv.2.2
  | promoteDiffEntryAttempt _ isAbs hasParent isSym isHard isSpec
      entryBytes cumBytes maxBytes entryCount maxEntries out hBad hDec =>
    cases out with
    | ApplyRegularOrDir =>
      exact False.elim (promote_diff_forbids_symlink_escape_ok
        isAbs hasParent isSym isHard isSpec entryBytes cumBytes maxBytes entryCount maxEntries
        hBad hDec)
    | RejectPathEscape => exact hInv.2.2
    | RejectSymlinkOrHardlink => exact hInv.2.2
    | RejectSpecialFile => exact hInv.2.2
    | RejectQuotaExceeded => exact hInv.2.2

/-- Multi-step preservation of empty Mode 2 unauthorized-access and symlink-escape logs over any
`Mode2Star` execution. -/
theorem mode2Star_preserves_logs
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {s s' : Mode2State B}
    (hLogs : s.unauthorizedAccessLog = [] ∧ s.symlinkEscapeLog = [])
    (hStar : Mode2Star
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    s'.unauthorizedAccessLog = [] ∧ s'.symlinkEscapeLog = [] := by
  induction hStar with
  | refl _ => exact hLogs
  | step hStep _ ih => exact ih (mode2Step_preserves_logs hLogs hStep)

/-- Multi-step preservation of `Mode2IsolationInv` across any `Mode2StarPreserving` trace. -/
theorem mode2Star_preserves_isolation
    {B : Type}
    {canAccessFs canSignalPid : Nat → Nat → Bool}
      [Mode2NamespaceIsolationContract canAccessFs canSignalPid]
    {writeBranch : B → Nat → Nat → B} {readBranch : B → Nat → Nat}
      [Mode2BtrfsSubvolumeIsolationContract B writeBranch readBranch]
    {victim : Nat} {s s' : Mode2State B}
    (hLogs : s.unauthorizedAccessLog = [] ∧ s.symlinkEscapeLog = [])
    (hStar : Mode2StarPreserving victim
      (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
      (writeBranch := writeBranch) (readBranch := readBranch) s s') :
    s'.unauthorizedAccessLog = [] ∧
    s'.symlinkEscapeLog = [] ∧
    readBranch s'.fsState victim = readBranch s.fsState victim := by
  suffices ∀ {t1 t2 : Mode2State B} (baseline : Nat),
      Mode2IsolationInv readBranch victim baseline t1 →
      Mode2StarPreserving victim
        (canAccessFs := canAccessFs) (canSignalPid := canSignalPid)
        (writeBranch := writeBranch) (readBranch := readBranch) t1 t2 →
      Mode2IsolationInv readBranch victim baseline t2 by
    exact this (readBranch s.fsState victim) ⟨hLogs.1, hLogs.2, rfl⟩ hStar
  intro t1 t2 baseline hInv hTr
  induction hTr with
  | refl _ => exact hInv
  | step hStep hNoWrite _ ih =>
    exact ih (mode2IsolationInv_preserved hInv hStep hNoWrite)

/-- Any admitted `PromoteDiff` entry is free of path escape, symlink, hardlink, and special-device
flags and satisfies non-overflowing monotone byte/entry quota bounds. -/
theorem promote_diff_admit_bounds
    (isAbs hasParent isSym isHard isSpec : Bool)
    (entryBytes cumBytes maxBytes entryCount maxEntries : Std.U64)
    (hAdmit : Extracted.SandproofProtocol.lifecycle.promote_diff.decide_promote_diff_entry
      isAbs hasParent isSym isHard isSpec
      entryBytes cumBytes maxBytes entryCount maxEntries =
      ok Extracted.SandproofProtocol.lifecycle.promote_diff.PromoteDiffEntryDecision.ApplyRegularOrDir) :
    (isAbs = false ∧ hasParent = false ∧ isSym = false ∧ isHard = false ∧ isSpec = false) ∧
    (cumBytes.val + entryBytes.val ≤ Std.U64.max ∧
     cumBytes.val + entryBytes.val ≤ maxBytes.val ∧
     entryCount.val + 1 ≤ Std.U64.max ∧
     entryCount.val + 1 ≤ maxEntries.val ∧
     cumBytes.val ≤ cumBytes.val + entryBytes.val ∧
     entryCount.val < entryCount.val + 1) := by
  have hEx := ((promote_diff_entry_exhaustive_ok
    isAbs hasParent isSym isHard isSpec entryBytes cumBytes maxBytes entryCount maxEntries).2.2.2.2).mp hAdmit
  have hMono := promote_diff_quota_monotone_ok
    isAbs hasParent isSym isHard isSpec entryBytes cumBytes maxBytes entryCount maxEntries hAdmit
  exact ⟨⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2.1⟩, hMono⟩

end Proofs.Properties.Mode2Operational
