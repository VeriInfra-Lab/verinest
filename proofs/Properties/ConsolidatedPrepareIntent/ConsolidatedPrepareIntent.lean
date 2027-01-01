import Qedup
import Aeneas
import Proofs.Units.SandboxRuntime.RetirementPlan.Proof.RetirementPlan
import Proofs.Units.SandboxRuntime.TemplateRestore.Proof.TemplateRestore

/-!
# PR-8 Consolidated Atomic `prepare-intent.json` Cleanup Completeness

Composes the 4 PR-8 `sandbox_runtime::linux::prepare_intent` specs with `TemplateRestore`
and `RetirementPlan` to establish end-to-end crash-cleanup and claim-deletion safety:
- **(a)** `record.json` is always deleted first (`DeleteRecordFirst`, even if
  `is_prepare_intent = true`), other claim files are deleted second (`DeleteOtherSecond`),
  and `prepare-intent.json` is deleted last (`DeletePrepareIntentLast`); any mid-deletion
  crash while `prepare-intent.json` remains valid preserves non-empty crash-recovery intent
  (`CleanUnlaunchedPreparedResources`), deleting `prepare-intent.json` prematurely while
  `record.json` or physical resources exist fails closed (`RejectInvalidOrLoaded`), and
  physical resource creation requires an existing valid `prepare-intent.json`.
- **(b)** No crash state with `any_physical_resource_present = true` ever silently returns
  `CleanAbsentClaim` or `CleanUnlaunchedClaimOnly`.
- **(c)** No post-load, terminal, or unknown-file state ever resets; it unconditionally
  returns `RejectInvalidOrLoaded`.
- **(d)** `TemplateRestore` activation still strictly requires `LoadedPersisted` (with
  `want_resume = true`), `RetirementObservation` still strictly requires
  `manifest_valid = true ∧ physical_clear = true ∧ claim_present = false ∧ conntrack_absent = true`,
  and fast O(1) retirement probing still requires all cgroup/UID/helper/netns preconditions.

All theorems are pure `L3:KernelProved`, zero `sorry`/`admit`/`native_decide`, zero custom axioms.
-/

namespace Proofs.Properties.ConsolidatedPrepareIntent

open Aeneas Aeneas.Std Result
open Proofs.Units.SandboxRuntime.RetirementPlan
open Proofs.Units.SandboxRuntime.TemplateRestore
open Extracted.SandboxRuntime.linux.prepare_intent
open Extracted.SandboxRuntime.linux.retirement
open Extracted.SandboxRuntime.linux.snapshot_restore.template_create

/-- **Consolidated Atomic `prepare-intent.json` Cleanup Completeness**:
unites `prepare_intent` crash classification and claim-file deletion phasing with
`TemplateRestore` activation ordering and `RetirementPlan` observation / fast-probe gates. -/
@[qedup.property id := "consolidated_prepare_intent_cleanup_completeness",
  uses := [
    "unit:sandbox_runtime::retirement_plan#classify_prepare_crash_cleanup_exhaustive",
    "unit:sandbox_runtime::retirement_plan#prepare_crash_cleanup_never_orphans_physical",
    "unit:sandbox_runtime::retirement_plan#prepare_crash_cleanup_forbids_reset_after_loaded",
    "unit:sandbox_runtime::retirement_plan#decide_claim_file_deletion_phase_exhaustive",
    "unit:sandbox_runtime::template_restore#template_restore_forbids_activate_before_loaded_persisted",
    "unit:sandbox_runtime::template_restore#permits_template_activate_iff",
    "unit:sandbox_runtime::retirement_plan#retirement_observation_ok_iff",
    "unit:sandbox_runtime::retirement_plan#decide_retirement_probe_mode_fast_iff"
  ],
  stack := "pure_lean"]
def ConsolidatedPrepareIntentCleanupCompleteness : Prop :=
  -- (a) Atomic prepare-intent.json precedes physical resource creation and is deleted last,
  --     while record.json is deleted first so any mid-deletion crash preserves recovery intent.
  ((∀ is_prepare_intent : Bool,
      decide_claim_file_deletion_phase true is_prepare_intent =
        ok ClaimDeletionPhase.DeleteRecordFirst) ∧
   decide_claim_file_deletion_phase false false =
     ok ClaimDeletionPhase.DeleteOtherSecond ∧
   decide_claim_file_deletion_phase false true =
     ok ClaimDeletionPhase.DeletePrepareIntentLast ∧
   (∀ any_physical_resource_present : Bool,
      classify_prepare_crash_cleanup
        true true true false false false false any_physical_resource_present =
        ok PrepareCrashCleanupAction.CleanUnlaunchedPreparedResources ∧
      classify_prepare_crash_cleanup
        true true true false false false false any_physical_resource_present ≠
        ok PrepareCrashCleanupAction.CleanAbsentClaim ∧
      classify_prepare_crash_cleanup
        true true true false false false false any_physical_resource_present ≠
        ok PrepareCrashCleanupAction.CleanUnlaunchedClaimOnly) ∧
   (∀ (intent_valid has_record any_physical_resource_present : Bool),
      (has_record = true ∨ any_physical_resource_present = true) →
      classify_prepare_crash_cleanup
        true false intent_valid has_record false false false any_physical_resource_present =
        ok PrepareCrashCleanupAction.RejectInvalidOrLoaded) ∧
   (∀ (has_claim_dir has_prepare_intent intent_valid has_record
       has_restore_loaded has_terminal_marker has_unknown_file : Bool),
      classify_prepare_crash_cleanup
        has_claim_dir has_prepare_intent intent_valid has_record
        has_restore_loaded has_terminal_marker has_unknown_file true ≠
        ok PrepareCrashCleanupAction.RejectInvalidOrLoaded →
      (has_claim_dir = true ∧
       has_prepare_intent = true ∧
       intent_valid = true ∧
       has_restore_loaded = false ∧
       has_terminal_marker = false ∧
       has_unknown_file = false))) ∧
  -- (b) No crash state with physical resources ever silently returns CleanAbsentClaim
  --     or CleanUnlaunchedClaimOnly.
  (∀ (has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file : Bool),
    classify_prepare_crash_cleanup
      has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file true ≠
      ok PrepareCrashCleanupAction.CleanAbsentClaim ∧
    classify_prepare_crash_cleanup
      has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file true ≠
      ok PrepareCrashCleanupAction.CleanUnlaunchedClaimOnly) ∧
  -- (c) No post-load, terminal, or unknown-file state ever resets.
  (∀ (has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file
      any_physical_resource_present : Bool),
    (has_restore_loaded = true ∨ has_terminal_marker = true ∨ has_unknown_file = true) →
    classify_prepare_crash_cleanup
      has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file
      any_physical_resource_present =
      ok PrepareCrashCleanupAction.RejectInvalidOrLoaded) ∧
  -- (d) TemplateRestore activation still requires LoadedPersisted, and RetirementObservation
  --     still requires claim_present = false ∧ physical_clear = true (with fast O(1) probe
  --     mode gated on all cgroup/UID/helper/netns preconditions).
  ((∀ phase : TemplateRestorePhase,
      phase ≠ TemplateRestorePhase.LoadedPersisted →
      advance_template_restore phase TemplateRestoreEvent.Activate = ok none) ∧
   advance_template_restore TemplateRestorePhase.LoadedPersisted TemplateRestoreEvent.Activate =
     ok (some TemplateRestorePhase.Activated) ∧
   (∀ (phase : TemplateRestorePhase) (want_resume : Bool),
      permits_template_activate phase want_resume = ok true ↔
        (phase = TemplateRestorePhase.LoadedPersisted ∧ want_resume = true)) ∧
   (∀ (manifest_valid physical_clear claim_present conntrack_absent : Bool),
      retirement_observation_ok manifest_valid physical_clear claim_present conntrack_absent =
        ok true ↔
        (manifest_valid = true ∧
         physical_clear = true ∧
         claim_present = false ∧
         conntrack_absent = true)) ∧
   (∀ (has_cgroup_v2_leaf cgroup_populated_zero_and_removed
       has_exclusive_vm_uid tracked_helpers_reaped_and_closed
       has_private_netns named_netns_removed : Bool),
      decide_retirement_probe_mode
        has_cgroup_v2_leaf cgroup_populated_zero_and_removed
        has_exclusive_vm_uid tracked_helpers_reaped_and_closed
        has_private_netns named_netns_removed =
        ok RetirementProbeMode.FastCgroupAndTrackedHelpers ↔
        (has_cgroup_v2_leaf = true ∧
         cgroup_populated_zero_and_removed = true ∧
         has_exclusive_vm_uid = true ∧
         tracked_helpers_reaped_and_closed = true ∧
         (has_private_netns = true → named_netns_removed = true))))

@[qedup.proof of := ConsolidatedPrepareIntentCleanupCompleteness]
theorem consolidated_prepare_intent_cleanup_completeness_ok :
    ConsolidatedPrepareIntentCleanupCompleteness := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro is_prepare_intent
    exact (decide_claim_file_deletion_phase_exhaustive_ok true is_prepare_intent).1.mpr rfl
  · exact (decide_claim_file_deletion_phase_exhaustive_ok false false).2.1.mpr ⟨rfl, rfl⟩
  · exact (decide_claim_file_deletion_phase_exhaustive_ok false true).2.2.mpr ⟨rfl, rfl⟩
  · intro any_physical_resource_present
    have hClean :
        classify_prepare_crash_cleanup
          true true true false false false false any_physical_resource_present =
          ok PrepareCrashCleanupAction.CleanUnlaunchedPreparedResources :=
      (classify_prepare_crash_cleanup_exhaustive_ok
        true true true false false false false any_physical_resource_present).2.2.1.mpr
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hClean, by rw [hClean]; simp, by rw [hClean]; simp⟩
  · intro intent_valid has_record any_physical_resource_present hOr
    exact (classify_prepare_crash_cleanup_exhaustive_ok
      true false intent_valid has_record false false false any_physical_resource_present).2.2.2.2.mpr
      (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hOr⟩)))⟩)
  · intro has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file hNotReject
    rcases (prepare_crash_cleanup_never_orphans_physical_ok
      has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file true rfl).1 with
      ⟨_, hc, hp, hi, _, hl, ht, hu⟩ |
      ⟨_, hc, hp, hi, _, hl, ht, hu⟩ |
      hReject
    · exact ⟨hc, hp, hi, hl, ht, hu⟩
    · exact ⟨hc, hp, hi, hl, ht, hu⟩
    · exact absurd hReject hNotReject
  · intro has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file
    exact (prepare_crash_cleanup_never_orphans_physical_ok
      has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file true rfl).2
  · intro has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file
      any_physical_resource_present hBlocked
    exact (prepare_crash_cleanup_forbids_reset_after_loaded_ok
      has_claim_dir has_prepare_intent intent_valid has_record
      has_restore_loaded has_terminal_marker has_unknown_file
      any_physical_resource_present hBlocked).1
  · exact ⟨template_restore_forbids_activate_before_loaded_persisted_ok.1,
      template_restore_forbids_activate_before_loaded_persisted_ok.2,
      permits_template_activate_iff_ok,
      retirement_observation_ok_iff_ok,
      decide_retirement_probe_mode_fast_iff_ok⟩

end Proofs.Properties.ConsolidatedPrepareIntent
