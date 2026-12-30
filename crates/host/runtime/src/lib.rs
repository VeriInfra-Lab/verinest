#![forbid(unsafe_code)]

//! Host-only Firecracker/jailer operations. This crate does not publish a
//! sandbox lifecycle state or grant a user permission to execute in the VM.

pub mod egress;

#[cfg(target_os = "linux")]
mod child_process;
#[cfg(target_os = "linux")]
pub use child_process::{HelperLimits, OwnedChild};

#[cfg(target_os = "linux")]
mod uplink;

#[cfg(target_os = "linux")]
pub use uplink::{
    MAX_UPLINK_VM_NUMBER, RootForwardRule, UPLINK_POOL_START, UplinkState,
    compile_root_forward_rules, eval_root_forward_guard, eval_root_forward_rules,
    uplink_subnet_base,
};

#[cfg(any(target_os = "linux", all(unix, test)))]
mod hot_fanout_wire;
#[cfg(target_os = "linux")]
pub use hot_fanout_wire::HotFanoutMaterialStream;

#[cfg(target_os = "linux")]
mod linux;

#[cfg(target_os = "linux")]
pub use linux::{
    CLAIM_RECORD_NAMES, CapturedFullSnapshot, ConsolePolicy, DEFAULT_MIN_HELPERS,
    DEFAULT_RESTORE_PREFETCH_DISK_BYTES, DEFAULT_RESTORE_PREFETCH_MEMORY_BYTES, FileStamp,
    FullCaptureApiContext, FullCaptureLimits, FullCaptureRequestEnd, FullCaptureRequestOutcome,
    FullMaterialRetirement, HOST_TAP_MAC, HostResources, JailObservation, JailerLaunchDecision,
    LoadedSnapshotObservation, LoadedSnapshotState, MAX_CLAIM_RECORD_BYTES,
    MAX_HELPER_MARKER_BYTES, MAX_HOST_SLOT_INDEX, MIN_VM_MEMORY_MIB, MmdsAuthConfigDecision,
    Observation, OriginalConfigurationObservation, OriginalPauseObservation, PausedOriginalVm,
    PreparedTrackedChild, PrewarmedNetworkHandoff, PublishedFullCapture, RetirementManifest,
    Runtime, RuntimeConfig, RuntimeError, RuntimeHelperGate, RuntimeHelperGuard, RuntimeHostSlot,
    RuntimeObservationConfig, RuntimePhysicalObserver, RuntimeProcessIdentity,
    RuntimeRouteSnapshot, RuntimeRouteState, SnapshotLayout, SnapshotRestoreOptions,
    SourceConfigurationLimits, TEMPLATE_BUNDLE_CACHE_CAPACITY, TEMPLATE_MANIFEST_FILE,
    TEMPLATE_SEAL_INSTANCE_ID, TEMPLATE_SEAL_ZERO_HASH, TemplateBundleDigestCache,
    TemplateBundleInspection, TemplateSnapshotManifest, UnloadedRestoreCleanup,
    VerifiedTemplateBundle, VmState, WORKCHECKPOINT_LEGACY_KERNEL_BYTES,
    WORKCHECKPOINT_LEGACY_KERNEL_SHA256, WorkcheckpointKernel, accepts_jail_witness_record,
    check_trusted_path, check_trusted_path_for_owner, clear_in_process_drained_cgroups_for_test,
    configure_bundle_cache_capacity_for_retention, configure_reaper_capacity_for_slots,
    configure_restore_prefetch_bytes, decide_jailer_launch_limits, decide_mmds_auth_config,
    derive_bundle_cache_capacity, derive_max_helpers, inspect_template_snapshot_bundle,
    open_and_inspect_template_snapshot_bundle, open_and_inspect_template_snapshot_bundle_cached,
    read_unlaunched_prepare_intent_prewarm_shell_id, resolve_template_snapshot_dir,
    restore_prefetch_bytes, template_snapshot_cache_key, timing_log_enabled,
};
#[cfg(all(target_os = "linux", feature = "experimental-uffd-balloon"))]
pub use linux::{balloon, uffd};
#[cfg(target_os = "linux")]
pub use snapshot_store::material_retirement::allow_artifact_retirement;

#[cfg(target_os = "linux")]
pub mod snapshot_store;

#[cfg(target_os = "linux")]
mod snapshot_policy;

#[cfg(target_os = "linux")]
mod material_project;
#[cfg(target_os = "linux")]
pub use material_project::{MaterialProjectSettings, ProjectTool};

#[cfg(target_os = "linux")]
pub mod promote_diff;
