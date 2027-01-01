import Qedup
import Proofs.Units.SandboxRuntime.BundleIntegrity.Proof.BundleIntegrity
import Proofs.Units.SandboxRuntime.RestoreLineage.Proof.RestoreLineage
import Proofs.Units.SandboxRuntime.RetirementPlan.Proof.RetirementPlan
import Proofs.Units.SandboxRuntime.StopIdentity.Proof.StopIdentity

/-!
# V9 Host Runtime Safety Composition (`HostRuntimeSafety`)

Discharges the Rust decision-layer obligations of V6 (`sandbox-runtime`) at pure `L3:KernelProved`
with zero custom axioms:
1. **Bundle integrity & Merkle4M/LinearSha256 policy gate** (`BundleIntegrity`, 13 theorems):
   rejects any symlink/hardlink/owner/mode/length/manifest/handoff/TOCTOU/cache-epoch violation,
   proves 4 MiB sparse Merkle chunk spans stay strictly in-bounds without `u64` overflow, and
   characterizes incremental FIEMAP `Merkle4M` chunk leaf reuse (`ReuseParentLeaf` vs `RehashFromDisk`).
2. **Restore intent, diff-parent lineage & single-activation gate** (`RestoreLineage`, 9 theorems):
   rejects mismatched restore intent, foreign `diff_parent` / backing memory, auto-resume load
   flags, or cross-mode `Diff`/`Full` capture reinterpretation.
3. **Anti-PID-reuse exact stop identity gate** (`StopIdentity`, 6 theorems):
   rejects invalid `(pid, start_time_ticks, boot_id)`, host reboot, reused PID, zombie/dead
   tasks, or `--id` command-line mismatch before signaling.
4. **Consolidated atomic `prepare-intent.json` crash cleanup & claim deletion ordering**
   (`RetirementPlan` / `prepare_intent`, 4 theorems): exhaustive 5-way crash cleanup
   classification, no orphaned physical resources, fail-closed post-load/terminal/unknown
   rejection, and strict `record.json` first / `prepare-intent.json` last deletion order.
-/

namespace Proofs.Properties.HostRuntimeSafety

open Proofs.Units.SandboxRuntime.BundleIntegrity
open Proofs.Units.SandboxRuntime.RestoreLineage
open Proofs.Units.SandboxRuntime.RetirementPlan
open Proofs.Units.SandboxRuntime.StopIdentity

/-- V6 (`sandbox-runtime`) persistence, restore-lineage, and atomic `prepare-intent.json`
crash-cleanup safety (17 specs: 4 publish/handoff/cache-epoch + 9 `RestoreLineage` +
4 `prepare_intent`; routed to Class 1 `V9CrashSafeLifecyclePersistence`). -/
@[qedup.property id := "v9_host_runtime_persistence_safety",
  uses := [
    "unit:sandbox_runtime::bundle_integrity#accepts_publish_requirements_iff",
    "unit:sandbox_runtime::bundle_integrity#accepts_stamped_measurement_iff",
    "unit:sandbox_runtime::bundle_integrity#accepts_live_handoff_header_iff",
    "unit:sandbox_runtime::bundle_integrity#cache_epoch_permits_install_blocks_stale",
    "unit:sandbox_runtime::restore_lineage#restore_intent_valid_iff",
    "unit:sandbox_runtime::restore_lineage#restore_boot_plan_valid_iff",
    "unit:sandbox_runtime::restore_lineage#loaded_record_matches_iff",
    "unit:sandbox_runtime::restore_lineage#restore_timeout_valid_bounds",
    "unit:sandbox_runtime::restore_lineage#decide_activation_step_guards",
    "unit:sandbox_runtime::restore_lineage#accepts_activation_outcome_iff",
    "unit:sandbox_runtime::restore_lineage#load_request_paused_only_iff",
    "unit:sandbox_runtime::restore_lineage#accepts_backing_memory_facts_iff",
    "unit:sandbox_runtime::restore_lineage#permits_capture_request_kind_guards",
    "unit:sandbox_runtime::retirement_plan#classify_prepare_crash_cleanup_exhaustive",
    "unit:sandbox_runtime::retirement_plan#prepare_crash_cleanup_never_orphans_physical",
    "unit:sandbox_runtime::retirement_plan#prepare_crash_cleanup_forbids_reset_after_loaded",
    "unit:sandbox_runtime::retirement_plan#decide_claim_file_deletion_phase_exhaustive"
  ],
  stack := "pure_lean"]
def V9HostRuntimePersistenceSafety : Prop :=
  -- V6-a (persistence subset): publish, stamped measurement, handoff header, cache-epoch
  (AcceptsPublishRequirementsIff ∧
   AcceptsStampedMeasurementIff ∧
   AcceptsLiveHandoffHeaderIff ∧
   CacheEpochPermitsInstallBlocksStale) ∧
  -- V6-b: Restore intent, diff-parent lineage, paused-only load & single-activation guards
  (RestoreIntentValidIff ∧
   RestoreBootPlanValidIff ∧
   LoadedRecordMatchesIff ∧
   RestoreTimeoutValidBounds ∧
   DecideActivationStepGuards ∧
   AcceptsActivationOutcomeIff ∧
   LoadRequestPausedOnlyIff ∧
   AcceptsBackingMemoryFactsIff ∧
   PermitsCaptureRequestKindGuards) ∧
  -- V6-d: Consolidated atomic prepare-intent.json crash cleanup & claim deletion ordering
  (ClassifyPrepareCrashCleanupExhaustive ∧
   PrepareCrashCleanupNeverOrphansPhysical ∧
   PrepareCrashCleanupForbidsResetAfterLoaded ∧
   DecideClaimFileDeletionPhaseExhaustive)

@[qedup.proof of := V9HostRuntimePersistenceSafety]
theorem v9_host_runtime_persistence_safety_ok : V9HostRuntimePersistenceSafety :=
  ⟨⟨accepts_publish_requirements_iff_ok,
    accepts_stamped_measurement_iff_ok,
    accepts_live_handoff_header_iff_ok,
    cache_epoch_permits_install_blocks_stale_ok⟩,
   ⟨restore_intent_valid_iff_ok,
    restore_boot_plan_valid_iff_ok,
    loaded_record_matches_iff_ok,
    restore_timeout_valid_bounds_ok,
    decide_activation_step_guards_ok,
    accepts_activation_outcome_iff_ok,
    load_request_paused_only_iff_ok,
    accepts_backing_memory_facts_iff_ok,
    permits_capture_request_kind_guards_ok⟩,
   ⟨classify_prepare_crash_cleanup_exhaustive_ok,
    prepare_crash_cleanup_never_orphans_physical_ok,
    prepare_crash_cleanup_forbids_reset_after_loaded_ok,
    decide_claim_file_deletion_phase_exhaustive_ok⟩⟩

/-- V6 (`sandbox-runtime`) tamper/Merkle-integrity and anti-PID-reuse stop identity safety
(15 specs: 9 tamper/Merkle-integrity + 6 `StopIdentity`; routed to Class 2
`V9IsolationAndAccessContainment`). -/
@[qedup.property id := "v9_host_runtime_isolation_safety",
  uses := [
    "unit:sandbox_runtime::bundle_integrity#accepts_iff",
    "unit:sandbox_runtime::bundle_integrity#accepts_sealed_file_iff",
    "unit:sandbox_runtime::bundle_integrity#accepts_trusted_directory_guards",
    "unit:sandbox_runtime::bundle_integrity#accepts_sealed_bundle_dir_iff",
    "unit:sandbox_runtime::bundle_integrity#merkle_chunk_span_in_bounds",
    "unit:sandbox_runtime::bundle_integrity#decide_fiemap_chunk_reuse_iff",
    "unit:sandbox_runtime::bundle_integrity#decide_fiemap_chunk_rehash_iff",
    "unit:sandbox_runtime::bundle_integrity#decide_fiemap_chunk_requires_synced_and_verified_iff",
    "unit:sandbox_runtime::bundle_integrity#decide_fiemap_chunk_requires_immutable_0o400_and_bounds_iff",
    "unit:sandbox_runtime::stop_identity#valid_process_identity_fields_iff",
    "unit:sandbox_runtime::stop_identity#valid_boot_id_byte_spec",
    "unit:sandbox_runtime::stop_identity#valid_boot_id_bytes_iff",
    "unit:sandbox_runtime::stop_identity#accepts_stop_source_identity_iff",
    "unit:sandbox_runtime::stop_identity#classify_verified_process_no_pid_reuse_kill",
    "unit:sandbox_runtime::stop_identity#classify_verified_process_signal_iff"
  ],
  stack := "pure_lean"]
def V9HostRuntimeIsolationSafety : Prop :=
  -- V6-a (tamper/Merkle subset): file/dir ownership/mode/link guards & Merkle4M integrity
  (AcceptsIff ∧
   AcceptsSealedFileIff ∧
   AcceptsTrustedDirectoryGuards ∧
   AcceptsSealedBundleDirIff ∧
   MerkleChunkSpanInBounds ∧
   DecideFiemapChunkReuseIff ∧
   DecideFiemapChunkRehashIff ∧
   DecideFiemapChunkRequiresSyncedAndVerifiedIff ∧
   DecideFiemapChunkRequiresImmutable0o400AndBoundsIff) ∧
  -- V6-c: Anti-PID-reuse (pid, start_time_ticks, boot_id) stop identity guards
  (ValidProcessIdentityFieldsIff ∧
   ValidBootIdByteSpec ∧
   ValidBootIdBytesIff ∧
   AcceptsStopSourceIdentityIff ∧
   ClassifyVerifiedProcessNoPidReuseKill ∧
   ClassifyVerifiedProcessSignalIff)

@[qedup.proof of := V9HostRuntimeIsolationSafety]
theorem v9_host_runtime_isolation_safety_ok : V9HostRuntimeIsolationSafety :=
  ⟨⟨accepts_iff_ok,
    accepts_sealed_file_iff_ok,
    accepts_trusted_directory_guards_ok,
    accepts_sealed_bundle_dir_iff_ok,
    merkle_chunk_span_in_bounds_ok,
    decide_fiemap_chunk_reuse_iff_ok,
    decide_fiemap_chunk_rehash_iff_ok,
    decide_fiemap_chunk_requires_synced_and_verified_iff_ok,
    decide_fiemap_chunk_requires_immutable_0o400_and_bounds_iff_ok⟩,
   ⟨valid_process_identity_fields_iff_ok,
    valid_boot_id_byte_spec_ok,
    valid_boot_id_bytes_iff_ok,
    accepts_stop_source_identity_iff_ok,
    classify_verified_process_no_pid_reuse_kill_ok,
    classify_verified_process_signal_iff_ok⟩⟩

end Proofs.Properties.HostRuntimeSafety
