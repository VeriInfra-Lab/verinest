use rustix::event::{PollFd, PollFlags, Timespec, poll};
use rustix::fd::AsFd;
use rustix::fs::{AtFlags, Dir, Mode, OFlags, open, openat, statat};
use rustix::io::Errno;
use rustix::process::{Gid, Pid, PidfdFlags, Signal, Uid, pidfd_open, pidfd_send_signal};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::json;
use std::error::Error;
use std::ffi::{CStr, OsStr};
use std::fmt::{self, Display};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

#[path = "api_response.rs"]
mod api_response;
#[path = "boot_plan.rs"]
mod boot_plan;
#[path = "cgroup.rs"]
mod cgroup;
pub use cgroup::clear_in_process_drained_cgroups_for_test;
#[path = "cpu_domain.rs"]
mod cpu_domain;
use crate::child_process;
use crate::snapshot_store::{clone_template_file, matches_entry, require_same_xfs_mount};
#[path = "helper_gate.rs"]
pub(crate) mod helper_gate;
#[path = "jail.rs"]
mod jail;
#[path = "netns_retire.rs"]
mod netns_retire;
#[path = "observation.rs"]
mod observation;
#[path = "original_stop.rs"]
mod original_stop;
#[path = "prepare_intent.rs"]
pub(crate) mod prepare_intent;
#[path = "retirement.rs"]
mod retirement;
#[path = "save_backing.rs"]
mod save_backing;
#[path = "snapshot.rs"]
mod snapshot;
#[path = "snapshot_restore.rs"]
mod snapshot_restore;
pub use crate::child_process::{
    DEFAULT_MIN_HELPERS, configure_reaper_capacity_for_slots, derive_max_helpers,
};
pub use crate::snapshot_store::{
    FileStamp, configure_bundle_cache_capacity_for_retention,
    configure_merkle_leaf_queue_capacity_for_slots, derive_bundle_cache_capacity,
    derive_merkle_leaf_queue_capacity,
};
pub use snapshot_restore::template_create::{
    TEMPLATE_BUNDLE_CACHE_CAPACITY, TEMPLATE_MANIFEST_FILE, TEMPLATE_SEAL_INSTANCE_ID,
    TEMPLATE_SEAL_ZERO_HASH, TemplateBundleDigestCache, TemplateBundleInspection,
    TemplateSnapshotManifest, VerifiedTemplateBundle, inspect_template_snapshot_bundle,
    open_and_inspect_template_snapshot_bundle, open_and_inspect_template_snapshot_bundle_cached,
    resolve_template_snapshot_dir, template_snapshot_cache_key,
};
pub use snapshot_restore::{
    DEFAULT_RESTORE_PREFETCH_DISK_BYTES, DEFAULT_RESTORE_PREFETCH_MEMORY_BYTES,
    LoadedSnapshotObservation, LoadedSnapshotState, SnapshotRestoreOptions, UnloadedRestoreCleanup,
    configure_restore_prefetch_bytes, restore_prefetch_bytes,
};
#[path = "snapshot_layout.rs"]
mod snapshot_layout;
pub use snapshot_layout::{FullMaterialRetirement, SnapshotLayout};
#[path = "checkpoint_socket.rs"]
mod checkpoint_socket;
#[path = "staging.rs"]
mod staging;
#[path = "uid_retirement.rs"]
mod uid_retirement;
pub use cgroup::HostResources;
pub use helper_gate::MAX_HELPER_MARKER_BYTES;
pub use helper_gate::{
    PreparedTrackedChild, RuntimeHelperGate, RuntimeHelperGuard, RuntimeProcessIdentity,
    RuntimeRouteSnapshot, RuntimeRouteState,
};
pub use jail::{JailObservation, accepts_jail_witness_record};
pub use observation::{RuntimeObservationConfig, RuntimePhysicalObserver};
pub use prepare_intent::read_unlaunched_prepare_intent_prewarm_shell_id;
pub use retirement::RetirementManifest;
pub use snapshot::{
    CapturedFullSnapshot, FullCaptureApiContext, FullCaptureLimits, FullCaptureRequestEnd,
    FullCaptureRequestOutcome, OriginalConfigurationObservation, OriginalPauseObservation,
    PausedOriginalVm, PublishedFullCapture, SourceConfigurationLimits,
};
pub use staging::{CLAIM_RECORD_NAMES, MAX_CLAIM_RECORD_BYTES};

#[cfg(test)]
// Fork temporarily inherits other threads' open file descriptions, even when
// CLOEXEC will close them at exec. Keep process-spawning fixtures out of tests
// asserting immediate last-owner flock release; production stays fail-closed.
pub(crate) static PROCESS_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

const HOT_FANOUT_VSOCK: &str = "fanout.vsock";
const API_SOCKET: &str = "api.socket";
/// Fixed host-side TAP MAC address mirroring guest `eth0` (`06:00:ac:10:00:02`).
/// Safe because every VM runs inside its own private network namespace.
pub const HOST_TAP_MAC: &str = "06:00:ac:10:00:01";
const START_TIMEOUT: Duration = Duration::from_secs(10);
const STOP_TIMEOUT: Duration = Duration::from_secs(5);
const LAUNCH_GATE_SCRIPT: &str =
    "IFS= read -r release || exit 1; [ \"$release\" = release ] || exit 1; exec \"$@\"";

#[derive(Debug)]
pub enum RuntimeError {
    Io(io::Error),
    KvmUnavailable(io::Error),
    Json(serde_json::Error),
    InvalidConfiguration(&'static str),
    HelperGateBusy,
    InvalidId,
    AlreadyClaimed,
    MissingRecord,
    IdentityMismatch(&'static str),
    TimedOut(&'static str),
    HostCommand {
        operation: &'static str,
        stderr: String,
    },
    Api {
        status: u16,
        body: String,
    },
    Protocol(&'static str),
}

impl Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "host I/O: {error}"),
            Self::KvmUnavailable(error) => write!(f, "Linux/KVM is unavailable: {error}"),
            Self::Json(error) => write!(f, "record/response JSON: {error}"),
            Self::InvalidConfiguration(reason) => {
                write!(f, "invalid runtime configuration: {reason}")
            }
            Self::HelperGateBusy => f.write_str("the host helper gate is busy"),
            Self::InvalidId => f.write_str("invalid jailer resource ID"),
            Self::AlreadyClaimed => {
                f.write_str("resource ID is already claimed; observe before retrying")
            }
            Self::MissingRecord => {
                f.write_str("resource claim has no process record; reconcile manually")
            }
            Self::IdentityMismatch(reason) => write!(
                f,
                "observed process differs from recorded resource ({reason}); no signal sent"
            ),
            Self::TimedOut(action) => write!(f, "timed out waiting for {action}"),
            Self::HostCommand { operation, stderr } => {
                write!(f, "host network {operation} failed: {stderr}")
            }
            Self::Api { status, body } => write!(f, "Firecracker API returned {status}: {body}"),
            Self::Protocol(reason) => write!(f, "invalid Firecracker/proc response: {reason}"),
        }
    }
}

impl Error for RuntimeError {}

impl From<io::Error> for RuntimeError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl From<serde_json::Error> for RuntimeError {
    fn from(error: serde_json::Error) -> Self {
        Self::Json(error)
    }
}

/// A reusable physical position bound to one never-reused VM identity.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimeHostSlot {
    pub position: u64,
    /// Globally allocated IPv4 /30 index (deployment base plus position).
    pub uplink_index: u64,
    pub vm: u64,
    pub helper_gate: RuntimeHelperGate,
}

fn console_output(
    claim: &Path,
    policy: Option<ConsolePolicy>,
) -> Result<(Stdio, Stdio), RuntimeError> {
    if policy == Some(ConsolePolicy::Discard) {
        return Ok((Stdio::null(), Stdio::null()));
    }
    let output = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(claim.join("console.log"))?;
    let stderr = output.try_clone()?;
    Ok((Stdio::from(output), Stdio::from(stderr)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConsolePolicy {
    Discard,
}

/// Maximum physical host slot index fitting inside the `100.64.0.0/10` `/30` pool.
pub const MAX_HOST_SLOT_INDEX: u64 = 1_048_575;
/// Minimum admitted guest VM memory size in MiB.
pub const MIN_VM_MEMORY_MIB: u32 = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JailerLaunchDecision {
    Admit,
    RejectWorkcheckpointLegacyMmio,
    RejectSlotOutOfRange,
    RejectRootOrInvalidMachine,
}

/// Pure validation of jailer launch limits, host slot bounds, and legacy MMIO pairing.
#[allow(
    clippy::too_many_arguments,
    clippy::fn_params_excessive_bools,
    clippy::similar_names
)]
#[must_use]
pub fn decide_jailer_launch_limits(
    vm_uid: u32,
    vm_gid: u32,
    vcpu_count: u8,
    memory_mib: u32,
    has_host_slot: bool,
    slot_position: u64,
    slot_uplink_index: u64,
    has_workcheckpoint_kernel: bool,
    workcheckpoint_legacy_mmio: bool,
) -> JailerLaunchDecision {
    if has_workcheckpoint_kernel && !workcheckpoint_legacy_mmio {
        return JailerLaunchDecision::RejectWorkcheckpointLegacyMmio;
    }
    if has_host_slot
        && (slot_position > MAX_HOST_SLOT_INDEX || slot_uplink_index > MAX_HOST_SLOT_INDEX)
    {
        return JailerLaunchDecision::RejectSlotOutOfRange;
    }
    if vm_uid == 0 || vm_gid == 0 || vcpu_count == 0 || memory_mib < MIN_VM_MEMORY_MIB {
        return JailerLaunchDecision::RejectRootOrInvalidMachine;
    }
    JailerLaunchDecision::Admit
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MmdsAuthConfigDecision {
    Admit,
    RejectInvalidNetnsParent,
    RejectMissingOrInvalidTokenHash,
    RejectOrphanTokenHash,
}

#[allow(clippy::manual_is_ascii_check)]
fn is_ascii_hex_byte(b: u8) -> bool {
    matches!(b, b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F')
}

fn all_ascii_hex_bytes(bytes: &[u8]) -> bool {
    let mut i = 0;
    let mut ok = true;
    while i < bytes.len() && ok {
        if !is_ascii_hex_byte(bytes[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Pure validation of private-netns parent placement and SHA-512 hex MMDS token hash pairing.
#[must_use]
pub fn decide_mmds_auth_config(
    has_private_netns: bool,
    netns_under_run_netns: bool,
    has_token_hash: bool,
    token_hash_bytes: &[u8],
) -> MmdsAuthConfigDecision {
    if has_private_netns {
        if !netns_under_run_netns {
            return MmdsAuthConfigDecision::RejectInvalidNetnsParent;
        }
        if !has_token_hash || token_hash_bytes.len() != 128 {
            return MmdsAuthConfigDecision::RejectMissingOrInvalidTokenHash;
        }
        if !all_ascii_hex_bytes(token_hash_bytes) {
            return MmdsAuthConfigDecision::RejectMissingOrInvalidTokenHash;
        }
        MmdsAuthConfigDecision::Admit
    } else if has_token_hash {
        MmdsAuthConfigDecision::RejectOrphanTokenHash
    } else {
        MmdsAuthConfigDecision::Admit
    }
}

/// Kernel admitted for the protected workcheckpoint legacy MMIO boot mode.
pub const WORKCHECKPOINT_LEGACY_KERNEL_SHA256: &str =
    "0ba5e9ee744bcb2bac3391e967cf36cfeb10fd3add067055321cb136cd5004c0";
pub const WORKCHECKPOINT_LEGACY_KERNEL_BYTES: u64 = 45_348_080;

/// Additional kernels for exact protected workcheckpoint revisions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WorkcheckpointKernel {
    MemcgStableV1,
}

impl WorkcheckpointKernel {
    /// SHA-256 and length of the exact admitted ELF.
    #[must_use]
    pub const fn identity(self) -> (&'static str, u64) {
        match self {
            Self::MemcgStableV1 => (
                "389fe460c1fafe67ad8af33be30e96ef23c5e85cd6462049f28c85ddb833499e",
                45_435_440,
            ),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimeConfig {
    /// Stable logical guest identity, preserved across physical VM incarnations.
    pub guest_instance_id: String,
    /// Protected launch choice derived from the admitted workcheckpoint template.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub workcheckpoint_legacy_mmio: bool,
    /// Absent for the original workcheckpoint profile and for ordinary launches.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub workcheckpoint_kernel: Option<WorkcheckpointKernel>,
    /// Explicit discard is required by the full bounded deployment policy.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub console_policy: Option<ConsolePolicy>,
    /// Explicit bounded physical position; absent preserves legacy identity mapping.
    #[serde(default)]
    pub host_slot: Option<RuntimeHostSlot>,
    pub jailer: PathBuf,
    pub firecracker: PathBuf,
    pub chroot_base: PathBuf,
    pub kernel: PathBuf,
    pub rootfs: PathBuf,
    /// A dedicated, non-root uid/gid. The deployment owner must allocate
    /// distinct IDs for mutually untrusted VMs.
    pub vm_uid: u32,
    pub vm_gid: u32,
    pub vcpu_count: u8,
    pub memory_mib: u32,
    pub host_resources: Option<HostResources>,
    /// Per-VM namespace handle at `/run/netns/<resource-id>`. The runtime
    /// creates its private TAP and link when launching and removes it after
    /// the exact VM process has stopped.
    pub private_netns: Option<PathBuf>,
    /// SHA-512 hex digest of the envd access token. Only used with a private
    /// namespace; the raw token must never enter Firecracker metadata.
    pub access_token_hash: Option<String>,
}

impl RuntimeConfig {
    /// Kernel bytes selected by the protected workcheckpoint launch profile.
    #[must_use]
    pub fn workcheckpoint_kernel_identity(&self) -> Option<(&'static str, u64)> {
        self.workcheckpoint_legacy_mmio.then(|| {
            self.workcheckpoint_kernel.map_or(
                (
                    WORKCHECKPOINT_LEGACY_KERNEL_SHA256,
                    WORKCHECKPOINT_LEGACY_KERNEL_BYTES,
                ),
                WorkcheckpointKernel::identity,
            )
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VmState {
    Starting,
    /// Firecracker reports Running; guest-service readiness is separate.
    VmmRunning,
    /// The process exists, but its management API cannot be observed.
    ApiUnavailable,
    Stopped,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Observation {
    pub resource_id: String,
    pub pid: u32,
    pub start_time_ticks: u64,
    pub state: VmState,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ProcessRecord {
    resource_id: String,
    pid: u32,
    start_time_ticks: u64,
    boot_id: String,
    launch_cpu_domain: Vec<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    jail: Option<jail::JailRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cgroup: Option<cgroup::Record>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    network: Option<NetworkRecord>,
}

pub(in crate::linux) struct PreparedResources {
    pub(in crate::linux) jail: jail::JailRecord,
    pub(in crate::linux) cgroup: Option<cgroup::Record>,
    pub(in crate::linux) network: Option<NetworkRecord>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::linux) struct AbortedRecord {
    pub(in crate::linux) resource_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(in crate::linux) jail: Option<jail::JailRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(in crate::linux) unlaunched_jail: Option<jail::UnlaunchedJailRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(in crate::linux) cgroup: Option<cgroup::Record>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(in crate::linux) network: Option<NetworkRecord>,
}

impl ProcessRecord {
    fn source_identity(&self) -> Result<RuntimeProcessIdentity, RuntimeError> {
        let identity = RuntimeProcessIdentity {
            pid: self.pid,
            start_time_ticks: self.start_time_ticks,
            boot_id: self.boot_id.clone(),
        };
        identity.validate_fields()?;
        cpu_domain::validate(&self.launch_cpu_domain)?;
        Ok(identity)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrewarmedNetworkHandoff {
    pub source_netns: String,
    pub expected_inode: u64,
    pub expected_device: u64,
}

impl PrewarmedNetworkHandoff {
    pub(crate) fn validate(&self) -> Result<(), RuntimeError> {
        if !self.source_netns.starts_with("sp-prewarm-")
            || self.source_netns.len() <= "sp-prewarm-".len()
            || self.source_netns.len() > 255
            || !self
                .source_netns
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-')
            || self.expected_inode == 0
        {
            return Err(RuntimeError::InvalidConfiguration(
                "invalid prewarmed network handoff",
            ));
        }
        Ok(())
    }
}

/// Whether structured timing logs (`SANDPROOF_TIMING_LOG=1`) are enabled.
#[must_use]
pub fn timing_log_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("SANDPROOF_TIMING_LOG").ok().as_deref() == Some("1"))
}

pub(crate) fn log_timing(phase: &str, id: &str, elapsed: Duration) {
    if timing_log_enabled() {
        eprintln!(
            "sandproof_timing phase={phase} id={id} elapsed_ms={:.3}",
            elapsed.as_secs_f64() * 1000.0
        );
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct NetworkRecord {
    pub(super) resource_id: String,
    pub(super) namespace_inode: u64,
    #[serde(default)]
    pub(super) namespace_device: Option<u64>,
}

pub struct Runtime {
    pub(crate) config: RuntimeConfig,
}

impl Runtime {
    /// Construct an executor using operator-selected, root-owned inputs.
    ///
    /// # Errors
    /// Rejects missing or untrusted filesystem paths and invalid limits.
    pub fn new(config: RuntimeConfig) -> Result<Self, RuntimeError> {
        Self::validate_images(&config)?;
        Self::for_existing(config)
    }

    /// Observe/stop/reclaim an exact recorded VM without depending on its
    /// original source images. Launch still rechecks those inputs.
    /// # Errors
    /// Rejects untrusted executor paths, machine limits and host resources.
    pub fn for_existing(config: RuntimeConfig) -> Result<Self, RuntimeError> {
        Self::validate_existing_physical(&config)?;
        Self::validate_access_token_config(&config)?;
        Ok(Self { config })
    }

    fn validate_existing_physical(config: &RuntimeConfig) -> Result<(), RuntimeError> {
        if rustix::process::geteuid().as_raw() != 0 {
            return Err(RuntimeError::InvalidConfiguration(
                "jailer controller must run as root",
            ));
        }
        check_kvm(Path::new("/dev/kvm"))?;
        Self::validate_physical_values(config)?;
        for path in [&config.jailer, &config.firecracker, &config.chroot_base] {
            check_trusted_path(path)?;
        }
        if let Some(settings) = &config.host_resources {
            settings.validate(config.memory_mib)?;
        }
        Self::validate_namespace_config(config)?;
        if config.private_netns.is_some() {
            check_trusted_path(Path::new("/run"))?;
            check_trusted_path(Path::new("/usr/bin/ip"))?;
            check_trusted_path(Path::new("/usr/sbin/nft"))?;
        }
        if !config.jailer.is_file() || !config.firecracker.is_file() || !config.chroot_base.is_dir()
        {
            return Err(RuntimeError::InvalidConfiguration(
                "expected binaries/images and chroot directory",
            ));
        }
        if config
            .firecracker
            .file_name()
            .and_then(std::ffi::OsStr::to_str)
            .is_none()
        {
            return Err(RuntimeError::InvalidConfiguration(
                "Firecracker executable name must be UTF-8",
            ));
        }
        Ok(())
    }

    fn validate_physical_values(config: &RuntimeConfig) -> Result<(), RuntimeError> {
        validate_id(&config.guest_instance_id)?;
        let (has_host_slot, slot_position, slot_uplink_index) = match &config.host_slot {
            Some(slot) => (true, slot.position, slot.uplink_index),
            None => (false, 0, 0),
        };
        match decide_jailer_launch_limits(
            config.vm_uid,
            config.vm_gid,
            config.vcpu_count,
            config.memory_mib,
            has_host_slot,
            slot_position,
            slot_uplink_index,
            config.workcheckpoint_kernel.is_some(),
            config.workcheckpoint_legacy_mmio,
        ) {
            JailerLaunchDecision::Admit => Ok(()),
            JailerLaunchDecision::RejectWorkcheckpointLegacyMmio => {
                Err(RuntimeError::InvalidConfiguration(
                    "workcheckpoint kernel profile requires protected legacy MMIO",
                ))
            }
            JailerLaunchDecision::RejectSlotOutOfRange => Err(RuntimeError::InvalidConfiguration(
                "physical host slot exceeds IPv4 pool",
            )),
            JailerLaunchDecision::RejectRootOrInvalidMachine => Err(
                RuntimeError::InvalidConfiguration("invalid guest uid/gid or machine size"),
            ),
        }
    }

    fn mmds_auth_decision(config: &RuntimeConfig) -> MmdsAuthConfigDecision {
        let has_private_netns = config.private_netns.is_some();
        let netns_under_run_netns = config
            .private_netns
            .as_ref()
            .is_some_and(|namespace| namespace.parent() == Some(Path::new("/run/netns")));
        let has_token_hash = config.access_token_hash.is_some();
        let token_hash_bytes = config
            .access_token_hash
            .as_deref()
            .map_or(&[][..], str::as_bytes);
        decide_mmds_auth_config(
            has_private_netns,
            netns_under_run_netns,
            has_token_hash,
            token_hash_bytes,
        )
    }

    fn validate_namespace_config(config: &RuntimeConfig) -> Result<(), RuntimeError> {
        match Self::mmds_auth_decision(config) {
            MmdsAuthConfigDecision::RejectInvalidNetnsParent => {
                Err(RuntimeError::InvalidConfiguration(
                    "private network namespace must live under /run/netns",
                ))
            }
            MmdsAuthConfigDecision::Admit
            | MmdsAuthConfigDecision::RejectMissingOrInvalidTokenHash
            | MmdsAuthConfigDecision::RejectOrphanTokenHash => Ok(()),
        }
    }

    fn validate_access_token_config(config: &RuntimeConfig) -> Result<(), RuntimeError> {
        match Self::mmds_auth_decision(config) {
            MmdsAuthConfigDecision::Admit => Ok(()),
            MmdsAuthConfigDecision::RejectInvalidNetnsParent => {
                Err(RuntimeError::InvalidConfiguration(
                    "private network namespace must live under /run/netns",
                ))
            }
            MmdsAuthConfigDecision::RejectMissingOrInvalidTokenHash => {
                let message = if config.access_token_hash.is_none() {
                    "MMDS access token hash is required"
                } else {
                    "MMDS access token hash must be SHA-512 hex"
                };
                Err(RuntimeError::InvalidConfiguration(message))
            }
            MmdsAuthConfigDecision::RejectOrphanTokenHash => Err(
                RuntimeError::InvalidConfiguration("MMDS token hash requires a private network"),
            ),
        }
    }

    pub(crate) fn validate_images(config: &RuntimeConfig) -> Result<(), RuntimeError> {
        for path in [&config.kernel, &config.rootfs] {
            check_trusted_path(path)?;
            if !path.is_file() {
                return Err(RuntimeError::InvalidConfiguration(
                    "expected template image files",
                ));
            }
        }
        Ok(())
    }

    /// Claim a fresh resource ID, launch jailer, stage a private disk and boot.
    /// A failed/unknown launch leaves its claim for explicit reconciliation.
    ///
    /// # Errors
    /// Preserves partial resources when a launch phase fails.
    pub fn launch(&self, id: &str) -> Result<Observation, RuntimeError> {
        self.launch_verified(id, |_| Ok(()))
    }

    /// Launch using the same open rootfs descriptor supplied to the registered
    /// template check, before creating any runtime claim.
    /// # Errors
    /// A failed template check has no runtime claim. Later launch errors retain
    /// partial resources under the original claim.
    pub fn launch_verified(
        &self,
        id: &str,
        verify_template: impl FnOnce(&File) -> Result<(), RuntimeError>,
    ) -> Result<Observation, RuntimeError> {
        if self.config.workcheckpoint_legacy_mmio {
            return Err(RuntimeError::InvalidConfiguration(
                "workcheckpoint requires the protected hot fan-out launch",
            ));
        }
        self.launch_profiled(
            id,
            verify_template,
            &boot_plan::BootPlan::for_runtime(&self.config),
        )
    }

    /// Launch an operator-selected, registered immutable fan-out template.
    ///
    /// The caller must verify the capability and digest of the exact opened
    /// template image in its protected registry. No public route supplies this
    /// profile and ordinary restore continues to require the ordinary device set.
    /// # Errors
    /// Rejects unavailable template verification, missing private networking,
    /// mismatched device configuration or a failed launch.
    pub fn launch_hot_fanout_verified(
        &self,
        id: &str,
        verify_template: impl FnOnce(&File) -> Result<(), RuntimeError>,
    ) -> Result<Observation, RuntimeError> {
        if self.config.private_netns.is_none() {
            return Err(RuntimeError::InvalidConfiguration(
                "hot fan-out requires an original private VM network",
            ));
        }
        validate_id(id)?;
        validate_socket_path(&self.root_path(id).join(HOT_FANOUT_VSOCK))?;
        self.launch_profiled(
            id,
            verify_template,
            &boot_plan::BootPlan::for_hot_fanout(&self.config),
        )
    }

    fn launch_profiled(
        &self,
        id: &str,
        verify_template: impl FnOnce(&File) -> Result<(), RuntimeError>,
        plan: &boot_plan::BootPlan,
    ) -> Result<Observation, RuntimeError> {
        Self::validate_images(&self.config)?;
        let disk = File::from(
            open(
                &self.config.rootfs,
                OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK,
                Mode::empty(),
            )
            .map_err(errno_to_io)?,
        );
        let source = disk.metadata()?;
        if !source.is_file()
            || source.uid() != 0
            || source.mode() & 0o022 != 0
            || source.nlink() != 1
            || source.len() == 0
        {
            return Err(RuntimeError::InvalidConfiguration(
                "cold template must be an original protected root-owned file",
            ));
        }
        let chroot = File::from(
            open(
                &self.config.chroot_base,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
                Mode::empty(),
            )
            .map_err(errno_to_io)?,
        );
        require_same_xfs_mount(&disk, &chroot)?;
        verify_template(&disk)?;
        let source_stamp = FileStamp::from_metadata(&source);
        let record = self.claim_and_spawn(id)?;
        self.stage_and_boot(id, record.pid, &disk, &source_stamp, plan)?;
        let observation = self.observe(id)?;
        if observation.state != VmState::VmmRunning {
            return Err(RuntimeError::Protocol("VM did not enter Running"));
        }
        Ok(observation)
    }

    pub(in crate::linux) fn build_prepare_intent(
        &self,
        id: &str,
        owner: u32,
        prewarm_shell_id: Option<String>,
        restore: Option<snapshot_restore::RestoreIntent>,
    ) -> Result<prepare_intent::PrepareIntent, RuntimeError> {
        let jail = self.build_jail_intent(id, owner)?;
        let cgroup = if let Some(settings) = &self.config.host_resources {
            settings.validate(self.config.memory_mib)?;
            Some(self.cgroup_intent(id, settings)?)
        } else {
            None
        };
        let intent = prepare_intent::PrepareIntent {
            version: prepare_intent::PREPARE_INTENT_VERSION,
            resource_id: id.to_owned(),
            host_slot: self.jail_slot(),
            jail,
            cgroup,
            private_netns: self.config.private_netns.is_some(),
            prewarm_shell_id,
            restore,
        };
        intent.validate_for_claim(id, self.jail_slot(), self.config.private_netns.is_some())?;
        Ok(intent)
    }

    pub(crate) fn claim_and_spawn(&self, id: &str) -> Result<ProcessRecord, RuntimeError> {
        validate_id(id)?;
        self.validate_network_id(id)?;
        // Linux sockaddr_un.sun_path has 108 bytes including its trailing NUL.
        // Reject before creating a claim or starting jailer: an overlong path
        // otherwise leaves a live VM whose API cannot be observed or booted.
        validate_socket_path(&self.socket_path(id))?;
        let claim = self.claim_resource(id)?;
        let prepare_intent = self.build_prepare_intent(id, 0, None, None)?;
        self.write_new_record(
            &claim.join(prepare_intent::PREPARE_INTENT_FILE),
            &prepare_intent,
        )?;
        let jail = self.reserve_jail(id, 0, &prepare_intent.jail)?;
        let cgroup = self.prepare_cgroup(id, prepare_intent.cgroup.as_ref())?;
        let network = if self.config.private_netns.is_some() {
            Some(self.prepare_private_network(id, &claim)?)
        } else {
            None
        };
        let record = self.spawn_jailer(
            id,
            &claim,
            PreparedResources {
                jail,
                cgroup,
                network,
            },
        )?;
        Ok(record)
    }

    fn claim_resource(&self, id: &str) -> Result<PathBuf, RuntimeError> {
        let claims = self.config.chroot_base.join(".claims");
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claims)?;
        if fs::symlink_metadata(&claims)?.uid() != 0 {
            return Err(RuntimeError::InvalidConfiguration(
                "claim directory must be root-owned",
            ));
        }
        fs::set_permissions(&claims, fs::Permissions::from_mode(0o700))?;
        let claim = claims.join(id);
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&claim)
            .map_err(|error| {
                if error.kind() == io::ErrorKind::AlreadyExists {
                    RuntimeError::AlreadyClaimed
                } else {
                    RuntimeError::Io(error)
                }
            })?;
        #[cfg(debug_assertions)]
        if std::env::var("SANDPROOF_TEST_EXIT_AFTER_VM_CLAIM")
            .ok()
            .as_deref()
            == Some(id)
        {
            // Deterministic service-crash window: the durable PrepareVm was
            // dispatched, but no jailer, process record or VM exists yet.
            std::process::exit(88);
        }
        Ok(claim)
    }

    fn spawn_jailer(
        &self,
        id: &str,
        claim: &Path,
        prepared: PreparedResources,
    ) -> Result<ProcessRecord, RuntimeError> {
        self.clear_in_process_cgroup_drained_witness_for_slot();
        let (output, stderr) = console_output(claim, self.config.console_policy)?;
        // The shell cannot exec jailer until the exact process identity has
        // been durably recorded. If this process dies before releasing stdin,
        // the gate sees EOF and exits without ever starting Firecracker.
        // `exec` retains the recorded PID and start time for the jailer/VMM.
        let mut command = Command::new("/bin/sh");
        command
            .arg("-c")
            .arg(LAUNCH_GATE_SCRIPT)
            .arg("sandproof-launch-gate")
            .arg(&self.config.jailer)
            .arg("--id")
            .arg(id)
            .arg("--exec-file")
            .arg(&self.config.firecracker)
            .arg("--uid")
            .arg(self.config.vm_uid.to_string())
            .arg("--gid")
            .arg(self.config.vm_gid.to_string())
            .arg("--chroot-base-dir")
            .arg(&self.config.chroot_base)
            .arg("--cgroup-version")
            .arg("2");
        if let Some(cgroup) = self.jailer_cgroup(id)? {
            command.arg("--parent-cgroup").arg(cgroup);
        }
        if let Some(namespace) = &self.config.private_netns {
            command.arg("--netns").arg(namespace);
        }
        let mut child = command
            .arg("--")
            .arg("--api-sock")
            .arg(format!("/{API_SOCKET}"))
            .stdin(Stdio::piped())
            .stdout(output)
            .stderr(stderr)
            .spawn()?;
        let result = (|| {
            let pid = child.id();
            let identity = RuntimeProcessIdentity::capture(pid)?;
            let start_time_ticks = identity.start_time_ticks;
            let launch_cpu_domain = cpu_domain::launch_domain(&identity)?;
            let record = ProcessRecord {
                resource_id: id.to_owned(),
                pid,
                start_time_ticks,
                boot_id: identity.boot_id,
                launch_cpu_domain,
                jail: Some(prepared.jail),
                cgroup: prepared.cgroup,
                network: prepared.network,
            };
            self.write_new_record(&claim.join("record.json"), &record)?;
            // Directory authority must already be durable and still match
            // before this same PID can exec the jailer/VMM.
            self.require_launch_jail(id, 0)?;
            child
                .stdin
                .take()
                .ok_or(RuntimeError::Protocol("launch gate pipe missing"))?
                .write_all(b"release\n")?;
            Ok(record)
        })();
        if result.is_err() {
            drop(child.stdin.take());
            let _ = child.wait();
        } else {
            // A running service must reap its non-daemonized VMM after stop.
            // On service crash the kernel reparents it; the durable record
            // remains available for exact observation and termination.
            thread::spawn(move || {
                let _ = child.wait();
            });
        }
        result
    }

    fn stage_and_boot(
        &self,
        id: &str,
        pid: u32,
        disk: &File,
        source_stamp: &FileStamp,
        plan: &boot_plan::BootPlan,
    ) -> Result<(), RuntimeError> {
        self.stage_and_boot_inner(id, pid, disk, source_stamp, plan, true)
    }

    pub(crate) fn stage_and_boot_inner(
        &self,
        id: &str,
        pid: u32,
        disk: &File,
        source_stamp: &FileStamp,
        plan: &boot_plan::BootPlan,
        configure_mmds: bool,
    ) -> Result<(), RuntimeError> {
        self.require_launch_jail(id, 0)?;
        self.wait_api_socket(id, pid)?;
        self.stage_cold_images(id, disk)?;
        if &FileStamp::from_metadata(&disk.metadata()?) != source_stamp {
            return Err(RuntimeError::IdentityMismatch(
                "original cold template changed",
            ));
        }
        plan.configure(|path, body| self.put(id, path, body))?;
        if plan.has_checkpoint_device() {
            plan.check_full_configuration(&self.api(id, "GET", "/vm/config", None)?, false)?;
        }
        if configure_mmds {
            self.configure_access_metadata(id)?;
        }
        self.put(id, "/actions", &json!({ "action_type": "InstanceStart" }))?;
        Ok(())
    }

    fn wait_api_socket(&self, id: &str, pid: u32) -> Result<(), RuntimeError> {
        let socket = self.socket_path(id);
        let deadline = Instant::now() + START_TIMEOUT;
        let mut iter = 0_u32;
        while !socket.exists() {
            if read_proc(pid)?.is_none() {
                return Err(RuntimeError::Protocol(
                    "Firecracker exited before API socket",
                ));
            }
            if Instant::now() >= deadline {
                return Err(RuntimeError::TimedOut("Firecracker API socket"));
            }
            let sleep_ms = if iter < 50 { 2 } else { 10 };
            iter = iter.saturating_add(1);
            thread::sleep(Duration::from_millis(sleep_ms));
        }
        Ok(())
    }

    fn stage_cold_images(&self, id: &str, disk: &File) -> Result<(), RuntimeError> {
        let directory = self.launch_jail_root(id, 0)?;
        let mut kernel = copy_private_kernel(
            &self.config.kernel,
            &self.root_path(id).join("vmlinux"),
            self.config.vm_uid,
            self.config.vm_gid,
        )?;
        if let Some((sha256, bytes)) = self.config.workcheckpoint_kernel_identity() {
            verify_workcheckpoint_legacy_kernel(&mut kernel, sha256, bytes)?;
            crate::snapshot_store::matches_entry(&directory, OsStr::new("vmlinux"), &kernel)?;
        }
        clone_private_disk(
            disk,
            &directory,
            Uid::from_raw(self.config.vm_uid),
            Gid::from_raw(self.config.vm_gid),
        )
    }

    /// Configure the VM's MMDS access metadata before resuming.
    ///
    /// # Errors
    /// Returns an error if the Firecracker MMDS request fails.
    pub fn configure_access_metadata(&self, id: &str) -> Result<(), RuntimeError> {
        if let Some(hash) = &self.config.access_token_hash {
            self.put(
                id,
                "/mmds",
                &json!({ "instanceID": self.config.guest_instance_id, "envID": "sandproof-base", "accessTokenHash": hash }),
            )?;
        }
        Ok(())
    }

    /// Read the boot identity already persisted before this original launch.
    /// The current format requires it; absent/invalid fields are rejected,
    /// never filled from a current observation.
    /// # Errors
    /// Missing/changed original process, jail or cgroup remains unknown.
    pub fn source_process_identity(
        &self,
        id: &str,
    ) -> Result<RuntimeProcessIdentity, RuntimeError> {
        validate_id(id)?;
        let record = self.read_record(id)?;
        let identity = record.source_identity()?;
        if !identity.is_alive()? || verified_process(&record)?.is_none() {
            return Err(RuntimeError::IdentityMismatch(
                "original source process unavailable",
            ));
        }
        self.require_launch_jail(id, 0)?;
        self.verify_cgroup(id, Some(record.pid))?;
        Ok(identity)
    }

    /// Observe only the process bound to this resource claim.
    ///
    /// # Errors
    /// Rejects a reused PID or corrupted record instead of guessing.
    pub fn observe(&self, id: &str) -> Result<Observation, RuntimeError> {
        validate_id(id)?;
        let record = self.read_record(id)?;
        let state = if let Some(_pidfd) = verified_process(&record)? {
            self.require_launch_jail(id, 0)?;
            match self.verify_cgroup(id, Some(record.pid)) {
                Ok(()) => match self.api(id, "GET", "/", None) {
                    Ok(body) => {
                        let status: serde_json::Value = serde_json::from_slice(&body)?;
                        if status.get("state").and_then(serde_json::Value::as_str)
                            == Some("Running")
                        {
                            VmState::VmmRunning
                        } else {
                            VmState::Starting
                        }
                    }
                    Err(_) => VmState::ApiUnavailable,
                },
                Err(RuntimeError::Io(io_err))
                    if io_err.kind() == io::ErrorKind::NotFound
                        || io_err.raw_os_error()
                            == Some(rustix::io::Errno::SRCH.raw_os_error()) =>
                {
                    if verified_process(&record)?.is_none() {
                        VmState::Stopped
                    } else {
                        return Err(RuntimeError::Io(io_err));
                    }
                }
                Err(error) => return Err(error),
            }
        } else {
            VmState::Stopped
        };
        Ok(Observation {
            resource_id: id.to_owned(),
            pid: record.pid,
            start_time_ticks: record.start_time_ticks,
            state,
        })
    }

    /// Stop precisely the recorded process using a pidfd; never signal a PID
    /// after its recorded start time or jailer ID has changed.
    ///
    /// # Errors
    /// Returns an identity error or timeout without claiming destruction.
    pub fn stop(&self, id: &str) -> Result<Observation, RuntimeError> {
        validate_id(id)?;
        let record = self.read_record(id)?;
        original_stop::stop_record(&record)
    }

    /// Remove only this stopped VM's jail and private disk. Keep its claim and
    /// process record as a tombstone, so the resource ID cannot be reused.
    ///
    /// # Errors
    /// Refuses to remove a live or unverified process's backing resources.
    pub fn cleanup(&self, id: &str) -> Result<(), RuntimeError> {
        self.cleanup_for_owner(id, 0)
    }

    /// Reuse the original already-held exclusive slot gate for Unload cleanup.
    /// This grants no SQL permission and never changes the saved material store.
    /// # Errors
    /// Refuses a shared/foreign/busy guard, live source or unknown cleanup.
    pub fn cleanup_under_gate(
        &self,
        id: &str,
        gate: &RuntimeHelperGuard,
    ) -> Result<(), RuntimeError> {
        let context = self
            .config
            .host_slot
            .as_ref()
            .ok_or(RuntimeError::IdentityMismatch(
                "missing original cleanup slot",
            ))?;
        gate.require_exclusive_context(context)?;
        self.cleanup_for_owner_with_gate(id, 0, Some(gate))
    }

    /// Whether this runtime configuration manages a private network namespace.
    #[must_use]
    pub const fn has_private_netns(&self) -> bool {
        self.config.private_netns.is_some()
    }

    fn cleanup_for_owner(&self, id: &str, owner: u32) -> Result<(), RuntimeError> {
        self.cleanup_for_owner_with_gate(id, owner, None)
    }

    fn cleanup_for_owner_with_gate(
        &self,
        id: &str,
        owner: u32,
        gate: Option<&RuntimeHelperGuard>,
    ) -> Result<(), RuntimeError> {
        validate_id(id)?;
        self.validate_network_id(id)?;
        let record = self.read_record(id)?;
        if verified_process(&record)?.is_some() {
            return Err(RuntimeError::InvalidConfiguration("cannot clean a live VM"));
        }
        // A foreign jail must not authorize other cleanup, and the original
        // group must be verified empty before deleting any backing disk.
        self.observe_cleanup_jail(id, owner)?;
        let cgroup_witness = self.kill_and_cleanup_cgroup(id, STOP_TIMEOUT)?;
        let backing = self.open_tracked_save_backing(id, owner);
        self.cleanup_jail(id, owner, false)?;
        if self.config.private_netns.is_some() {
            self.cleanup_private_network_with_gate(id, gate, cgroup_witness.as_ref())?;
        }
        if let Some(backing) = backing {
            self.record_save_backing_removed(id, backing)?;
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn adopt_prewarmed_network(
        &self,
        id: &str,
        claim: &Path,
        handoff: &PrewarmedNetworkHandoff,
    ) -> Result<NetworkRecord, RuntimeError> {
        let namespace =
            self.config
                .private_netns
                .as_ref()
                .ok_or(RuntimeError::InvalidConfiguration(
                    "private network not configured",
                ))?;
        check_trusted_path(Path::new("/run/netns"))?;
        check_trusted_path(Path::new("/usr/bin/mount"))?;
        check_trusted_path(Path::new("/usr/bin/umount"))?;
        self.adopt_prewarmed_network_with(
            Path::new("/run/netns"),
            namespace,
            id,
            claim,
            handoff,
            0,
            check_trusted_path,
            run_mount_bind,
            run_umount,
        )
    }

    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    fn adopt_prewarmed_network_with(
        &self,
        netns_root: &Path,
        namespace: &Path,
        id: &str,
        claim: &Path,
        handoff: &PrewarmedNetworkHandoff,
        expected_uid: u32,
        check_path: fn(&Path) -> Result<(), RuntimeError>,
        mount_bind: fn(&Path, &Path) -> Result<(), RuntimeError>,
        umount: fn(&Path) -> Result<(), RuntimeError>,
    ) -> Result<NetworkRecord, RuntimeError> {
        validate_id(id)?;
        handoff.validate()?;
        self.validate_network_id(id)?;
        match fs::symlink_metadata(namespace) {
            Ok(_) => return Err(RuntimeError::AlreadyClaimed),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        if !path_present(&claim.join(prepare_intent::PREPARE_INTENT_FILE))? {
            return Err(RuntimeError::IdentityMismatch(
                "network adoption requires durable prepare-intent.json",
            ));
        }
        self.adopt_prewarmed_network_after_intent_with(
            netns_root,
            namespace,
            id,
            handoff,
            expected_uid,
            check_path,
            mount_bind,
            umount,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn adopt_prewarmed_network_after_intent_with(
        &self,
        netns_root: &Path,
        namespace: &Path,
        id: &str,
        handoff: &PrewarmedNetworkHandoff,
        expected_uid: u32,
        check_path: fn(&Path) -> Result<(), RuntimeError>,
        mount_bind: fn(&Path, &Path) -> Result<(), RuntimeError>,
        umount: fn(&Path) -> Result<(), RuntimeError>,
    ) -> Result<NetworkRecord, RuntimeError> {
        let timing_start = timing_log_enabled().then(Instant::now);
        let source_path = netns_root.join(&handoff.source_netns);
        check_path(&source_path)?;
        verify_netns_handle(
            &source_path,
            expected_uid,
            handoff.expected_inode,
            handoff.expected_device,
            "prewarmed network namespace handle",
        )?;

        let target_fd = open(
            namespace,
            OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_raw_mode(0o444),
        )
        .map_err(errno_to_io)?;
        drop(target_fd);

        if let Err(err) = mount_bind(&source_path, namespace) {
            let _ = fs::remove_file(namespace);
            return Err(err);
        }

        if let Err(err) = verify_netns_handle(
            namespace,
            expected_uid,
            handoff.expected_inode,
            handoff.expected_device,
            "bound prewarmed network namespace mismatch",
        ) {
            rollback_adopted_netns(namespace, umount);
            return Err(err);
        }

        if let Err(err) = (|| -> Result<(), RuntimeError> {
            check_path(&source_path)?;
            verify_netns_handle(
                &source_path,
                expected_uid,
                handoff.expected_inode,
                handoff.expected_device,
                "prewarmed source network namespace changed before umount",
            )?;
            umount(&source_path)?;
            fs::remove_file(&source_path)?;
            Ok(())
        })() {
            rollback_adopted_netns(namespace, umount);
            return Err(err);
        }

        // Remove the .prewarm/<shell_id> marker immediately once the source
        // netns handle is unmounted/unlinked, BEFORE returning NetworkRecord
        // to embed in record.json, minimizing the Claimed marker window.
        let prewarm_root = self.config.chroot_base.join(".prewarm");
        let prewarm_dir = prewarm_root.join(&handoff.source_netns);
        if let Ok(meta) = fs::symlink_metadata(&prewarm_dir)
            && meta.is_dir()
            && !meta.file_type().is_symlink()
            && meta.uid() == expected_uid
            && meta.mode().trailing_zeros() >= 6
        {
            match fs::remove_dir_all(&prewarm_dir) {
                Ok(()) => {
                    File::open(&prewarm_root)?.sync_all()?;
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                Err(err) => return Err(err.into()),
            }
        }

        let final_meta = verify_netns_handle(
            namespace,
            expected_uid,
            handoff.expected_inode,
            handoff.expected_device,
            "adopted prewarmed network namespace changed",
        )?;

        let network = NetworkRecord {
            resource_id: id.to_owned(),
            namespace_inode: final_meta.ino(),
            namespace_device: Some(final_meta.dev()),
        };
        if let Some(start) = timing_start {
            log_timing("netns_adopt", id, start.elapsed());
        }
        Ok(network)
    }

    pub(crate) fn prepare_network_with_lazy_handoff_released(
        &self,
        id: &str,
        claim: &Path,
        claim_prewarm: impl FnOnce() -> Option<PrewarmedNetworkHandoff>,
        release_prewarm: impl FnOnce(),
    ) -> Result<Option<NetworkRecord>, RuntimeError> {
        let Some(namespace) = self.config.private_netns.as_ref() else {
            return Ok(None);
        };
        validate_id(id)?;
        self.validate_network_id(id)?;
        match fs::symlink_metadata(namespace) {
            Ok(_) => return Err(RuntimeError::AlreadyClaimed),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        // `prepare-intent.json` (with `private_netns: true`) must already be
        // durable before claiming a prewarmed shell.
        if !path_present(&claim.join(prepare_intent::PREPARE_INTENT_FILE))? {
            return Err(RuntimeError::IdentityMismatch(
                "private network preparation requires durable prepare-intent.json",
            ));
        }
        if let Some(handoff) = claim_prewarm() {
            let adopt_result = (|| -> Result<NetworkRecord, RuntimeError> {
                handoff.validate()?;
                check_trusted_path(Path::new("/run/netns"))?;
                check_trusted_path(Path::new("/usr/bin/mount"))?;
                check_trusted_path(Path::new("/usr/bin/umount"))?;
                self.adopt_prewarmed_network_after_intent_with(
                    Path::new("/run/netns"),
                    namespace,
                    id,
                    &handoff,
                    0,
                    check_trusted_path,
                    run_mount_bind,
                    run_umount,
                )
            })();
            // Drop ClaimedPrewarmShellGuard immediately after bind+umount+unlink
            // and .prewarm/<shell_id> cleanup — NEVER hold it across spawn_jailer
            // or /snapshot/load.
            release_prewarm();
            adopt_or_fallback_private_network(
                adopt_result,
                || path_present(namespace),
                || self.prepare_private_network_after_intent(id, namespace),
            )
            .map(Some)
        } else {
            release_prewarm();
            self.prepare_private_network_after_intent(id, namespace)
                .map(Some)
        }
    }

    fn prepare_private_network(
        &self,
        id: &str,
        claim: &Path,
    ) -> Result<NetworkRecord, RuntimeError> {
        let namespace =
            self.config
                .private_netns
                .as_ref()
                .ok_or(RuntimeError::InvalidConfiguration(
                    "private network not configured",
                ))?;
        match fs::symlink_metadata(namespace) {
            Ok(_) => return Err(RuntimeError::AlreadyClaimed),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        if !path_present(&claim.join(prepare_intent::PREPARE_INTENT_FILE))? {
            return Err(RuntimeError::IdentityMismatch(
                "private network preparation requires durable prepare-intent.json",
            ));
        }
        self.prepare_private_network_after_intent(id, namespace)
    }

    fn prepare_private_network_after_intent(
        &self,
        id: &str,
        namespace: &Path,
    ) -> Result<NetworkRecord, RuntimeError> {
        self.run_ip("create namespace", &["netns", "add", id])?;
        check_trusted_path(namespace)?;
        let metadata = fs::symlink_metadata(namespace)?;
        if !metadata.is_file() {
            return Err(RuntimeError::IdentityMismatch(
                "network namespace handle type",
            ));
        }
        let network = NetworkRecord {
            resource_id: id.to_owned(),
            namespace_inode: metadata.ino(),
            namespace_device: Some(metadata.dev()),
        };

        // Install an atomic, default-deny guard before creating the TAP or
        // starting the VM. Host-initiated envd replies remain established;
        // guest-initiated DNS, IPv4, IPv6 and other L3 traffic are dropped.
        let guest_guard = crate::egress::EgressPolicy::DenyAll
            .guest_guard_script(&[])
            .expect("fixed deny policy must render");
        self.run_nft_in_namespace(id, "install guest guard", &["-f", "-"], Some(&guest_guard))?;

        // The same private IPv4 range is safe because each VM has its own
        // network namespace. No default route or external bridge is added.
        self.run_ip(
            "create TAP",
            &[
                "netns",
                "exec",
                id,
                "/usr/bin/ip",
                "tuntap",
                "add",
                "dev",
                "tap0",
                "mode",
                "tap",
            ],
        )?;
        self.run_ip(
            "assign host address",
            &[
                "netns",
                "exec",
                id,
                "/usr/bin/ip",
                "addr",
                "add",
                "172.16.0.1/30",
                "dev",
                "tap0",
            ],
        )?;
        self.run_ip("raise TAP", &raise_tap_args(id))?;
        Ok(network)
    }

    fn cleanup_private_network_with_gate(
        &self,
        id: &str,
        gate: Option<&RuntimeHelperGuard>,
        cgroup_witness: Option<&cgroup::CgroupDrainedWitness>,
    ) -> Result<(), RuntimeError> {
        let namespace =
            self.config
                .private_netns
                .as_ref()
                .ok_or(RuntimeError::InvalidConfiguration(
                    "private network not configured",
                ))?;
        let record = self.read_record(id)?;
        let network = record.network.ok_or(RuntimeError::IdentityMismatch(
            "network record missing from record.json",
        ))?;
        if network.resource_id != id || network.namespace_inode == 0 {
            return Err(RuntimeError::IdentityMismatch("network record fields"));
        }
        let metadata = match fs::symlink_metadata(namespace) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                return self.cleanup_uplink_after_namespace_with_gate(id, gate);
            }
            Err(error) => return Err(error.into()),
        };
        if !metadata.is_file()
            || metadata.uid() != 0
            || metadata.ino() != network.namespace_inode
            || network
                .namespace_device
                .is_some_and(|device| metadata.dev() != device)
        {
            return Err(RuntimeError::IdentityMismatch("network namespace handle"));
        }
        self.require_netns_empty(id, &metadata, gate, cgroup_witness)?;
        if let Some(held) = gate {
            helper_gate::helper_output(
                Some(held),
                self.config.host_slot.as_ref(),
                "delete namespace",
                "/usr/bin/ip",
                &["netns", "delete", id],
                None,
            )?;
        } else {
            self.run_ip("delete namespace", &["netns", "delete", id])?;
        }
        self.cleanup_uplink_after_namespace_with_gate(id, gate)
    }

    fn netns_empty_via_o1_cgroup_guard(
        &self,
        id: &str,
        gate: Option<&RuntimeHelperGuard>,
        cgroup_witness: Option<&cgroup::CgroupDrainedWitness>,
    ) -> Result<bool, RuntimeError> {
        let has_exclusive_vm_uid = self.config.host_slot.is_some();
        let exclusive_helper_gate_held = matches!(
            (gate, self.config.host_slot.as_ref()),
            (Some(held), Some(slot)) if held.require_exclusive_context(slot).is_ok()
        );
        let cgroup_parent = self
            .config
            .host_resources
            .as_ref()
            .map(|settings| settings.cgroup_parent.as_path());
        let has_cgroup_v2_leaf = uid_retirement::supports_o1_uid_retirement_probe(
            cgroup_parent,
            has_exclusive_vm_uid,
            self.config.vm_uid,
        );
        let cgroup_drained_witness = if has_cgroup_v2_leaf {
            self.cgroup_leaf_proven_empty_and_removed(id, cgroup_witness)?
        } else {
            false
        };
        let all_tracked_helpers_reaped = match self.config.host_slot.as_ref() {
            Some(slot) if exclusive_helper_gate_held => {
                slot.helper_gate
                    .tracked_children_reaped_and_closed(slot)?
                    .all_tracked_reaped_and_closed
            }
            _ => false,
        };
        match retirement::decide_pre_delete_netns_probe_mode(
            has_cgroup_v2_leaf,
            cgroup_drained_witness,
            has_exclusive_vm_uid,
            all_tracked_helpers_reaped,
            exclusive_helper_gate_held,
        ) {
            retirement::RetirementProbeMode::FastCgroupAndTrackedHelpers => Ok(true),
            retirement::RetirementProbeMode::LegacyProcScan => Ok(false),
        }
    }

    fn require_netns_empty(
        &self,
        id: &str,
        namespace_metadata: &fs::Metadata,
        gate: Option<&RuntimeHelperGuard>,
        cgroup_witness: Option<&cgroup::CgroupDrainedWitness>,
    ) -> Result<(), RuntimeError> {
        if self.netns_empty_via_o1_cgroup_guard(id, gate, cgroup_witness)? {
            return Ok(());
        }
        if let Some(has_processes) =
            netns_has_processes_via_proc(namespace_metadata.dev(), namespace_metadata.ino())
        {
            if has_processes {
                return Err(RuntimeError::InvalidConfiguration(
                    "namespace still contains a process or cannot be checked",
                ));
            }
            return Ok(());
        }
        let pids = if let Some(held) = gate {
            helper_gate::helper_output(
                Some(held),
                self.config.host_slot.as_ref(),
                "list namespace processes",
                "/usr/bin/ip",
                &["netns", "pids", id],
                None,
            )?
        } else {
            self.read_host_helper(
                "list namespace processes",
                "/usr/bin/ip",
                &["netns", "pids", id],
            )?
        };
        if !pids.is_empty() {
            return Err(RuntimeError::InvalidConfiguration(
                "namespace still contains a process or cannot be checked",
            ));
        }
        Ok(())
    }

    /// Read-only check of the exact namespace handle and its guest-facing
    /// default-deny firewall. The caller checks the intended route policy.
    /// # Errors
    /// Rejects a changed namespace inode or any changed/missing guard rule.
    pub fn observe_private_network(&self, id: &str) -> Result<u64, RuntimeError> {
        validate_id(id)?;
        self.validate_network_id(id)?;
        let namespace =
            self.config
                .private_netns
                .as_ref()
                .ok_or(RuntimeError::InvalidConfiguration(
                    "private network not configured",
                ))?;
        check_trusted_path(namespace)?;
        let metadata = fs::symlink_metadata(namespace)?;
        let record = self
            .read_record(id)?
            .network
            .ok_or(RuntimeError::IdentityMismatch(
                "network record missing from record.json",
            ))?;
        if !metadata.is_file()
            || metadata.uid() != 0
            || record.resource_id != id
            || record.namespace_inode == 0
            || record.namespace_inode != metadata.ino()
            || record
                .namespace_device
                .is_some_and(|device| metadata.dev() != device)
        {
            return Err(RuntimeError::IdentityMismatch("private network record"));
        }
        let output = self.run_nft_in_namespace(
            id,
            "observe guest guard",
            &[
                "-j",
                "list",
                "chain",
                "inet",
                "sandproof_guard",
                "guest_out",
            ],
            None,
        )?;
        let rules: serde_json::Value = serde_json::from_slice(&output)?;
        let entries = rules
            .get("nftables")
            .and_then(serde_json::Value::as_array)
            .ok_or(RuntimeError::Protocol("nft JSON structure"))?;
        let chain = &entries
            .get(1)
            .ok_or(RuntimeError::Protocol("nft guard chain"))?["chain"];
        let expected_first = json!([
            {"match":{"op":"==","left":{"meta":{"key":"iifname"}},"right":"tap0"}},
            {"match":{"op":"in","left":{"ct":{"key":"state"}},"right":["established","related"]}},
            {"accept":null}
        ]);
        let expected_last = json!([
            {"match":{"op":"==","left":{"meta":{"key":"iifname"}},"right":"tap0"}},
            {"drop":null}
        ]);
        if entries.len() != 4
            || chain["family"] != "inet"
            || chain["table"] != "sandproof_guard"
            || chain["name"] != "guest_out"
            || chain["type"] != "filter"
            || chain["hook"] != "prerouting"
            || chain["prio"] != -10
            || chain["policy"] != "accept"
            || entries[2]["rule"]["expr"] != expected_first
            || entries[3]["rule"]["expr"] != expected_last
        {
            return Err(RuntimeError::IdentityMismatch("guest guard rules"));
        }
        Ok(metadata.ino())
    }

    /// Reclaim a launch that cannot have released its gate: no process record
    /// was ever committed, so the jailer/VMM was never allowed to start.
    /// Keep the claim as a non-reusable tombstone and publish an abort marker
    /// only after exact network cleanup has completed.
    ///
    /// # Errors
    /// Refuses a process record, an unexpected jail, a foreign namespace, or
    /// a namespace still holding processes.
    pub fn reclaim_unlaunched(&self, id: &str) -> Result<(), RuntimeError> {
        validate_id(id)?;
        self.validate_network_id(id)?;
        let claims = self.config.chroot_base.join(".claims");
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&claims)
            .or_else(|error| {
                if error.kind() == io::ErrorKind::AlreadyExists {
                    Ok(())
                } else {
                    Err(error)
                }
            })?;
        check_trusted_path(&claims)?;
        let claim = claims.join(id);
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&claim)
            .or_else(|error| {
                if error.kind() == io::ErrorKind::AlreadyExists {
                    Ok(())
                } else {
                    Err(error)
                }
            })?;
        check_trusted_path(&claim)?;
        let claim_metadata = fs::symlink_metadata(&claim)?;
        if !claim_metadata.is_dir() || claim_metadata.mode() & 0o077 != 0 {
            return Err(RuntimeError::IdentityMismatch(
                "claim directory permissions",
            ));
        }
        // Only `record.json` authorizes LAUNCH_GATE_SCRIPT to exec jailer;
        // `.staging-record.json` alone means the launch gate was never released.
        if path_present(&claim.join("record.json"))? {
            return Err(RuntimeError::InvalidConfiguration(
                "launch has a process record; use exact process reconciliation",
            ));
        }
        let marker = claim.join("aborted.json");
        if path_present(&marker)? {
            let stored: AbortedRecord = read_trusted_record(&marker)?;
            if stored.resource_id != id {
                return Err(RuntimeError::IdentityMismatch("abort marker resource ID"));
            }
        } else {
            let (jail, unlaunched_jail) = self.capture_unlaunched_jail(id, 0)?;
            let network = self.capture_unlaunched_network(id, &claim)?;
            let cgroup = self.capture_unlaunched_cgroup(id)?;
            self.write_new_record(
                &marker,
                &AbortedRecord {
                    resource_id: id.to_owned(),
                    jail,
                    unlaunched_jail,
                    cgroup,
                    network,
                },
            )?;
        }
        self.cleanup_jail(id, 0, true)?;
        self.reclaim_unlaunched_network(id, &claim)?;
        self.cleanup_cgroup(id, true)?;
        // Idempotently remove any stale `.staging-record.json` left by a crash
        // before `record.json` rename/gate-release.
        let staging_record = claim.join(".staging-record.json");
        match fs::symlink_metadata(&staging_record) {
            Ok(meta) if meta.is_file() => match fs::remove_file(&staging_record) {
                Ok(()) => {}
                Err(err) if err.kind() == io::ErrorKind::NotFound => {}
                Err(err) => return Err(err.into()),
            },
            Ok(_) => {
                return Err(RuntimeError::IdentityMismatch(
                    "staging record is not a regular file",
                ));
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(err) => return Err(err.into()),
        }
        Ok(())
    }

    fn capture_unlaunched_network(
        &self,
        id: &str,
        claim: &Path,
    ) -> Result<Option<NetworkRecord>, RuntimeError> {
        let Some(namespace) = &self.config.private_netns else {
            return Ok(None);
        };
        let has_intent = read_prepare_intent_private_netns(id, claim)?;
        if !path_present(namespace)? {
            return Ok(None);
        }
        if !has_intent {
            return Err(RuntimeError::IdentityMismatch(
                "namespace exists without durable network intent",
            ));
        }
        check_trusted_path(namespace)?;
        let metadata = fs::symlink_metadata(namespace)?;
        if !metadata.is_file() || metadata.uid() != 0 {
            return Err(RuntimeError::IdentityMismatch("namespace handle type"));
        }
        self.require_netns_empty(id, &metadata, None, None)?;
        Ok(Some(NetworkRecord {
            resource_id: id.to_owned(),
            namespace_inode: metadata.ino(),
            namespace_device: Some(metadata.dev()),
        }))
    }

    fn reclaim_unlaunched_network(&self, id: &str, claim: &Path) -> Result<(), RuntimeError> {
        let Some(namespace) = &self.config.private_netns else {
            return Ok(());
        };
        let has_intent = read_prepare_intent_private_netns(id, claim)?;
        let aborted_path = claim.join("aborted.json");
        let aborted_network = if path_present(&aborted_path)? {
            let aborted: AbortedRecord = read_trusted_record(&aborted_path)?;
            if aborted.resource_id != id {
                return Err(RuntimeError::IdentityMismatch("abort marker resource ID"));
            }
            (true, aborted.network)
        } else {
            (false, None)
        };
        if !path_present(namespace)? {
            return self.cleanup_uplink_after_namespace(id);
        }
        if !has_intent {
            return Err(RuntimeError::IdentityMismatch(
                "namespace exists without durable network intent",
            ));
        }
        check_trusted_path(namespace)?;
        let metadata = fs::symlink_metadata(namespace)?;
        if !metadata.is_file() || metadata.uid() != 0 {
            return Err(RuntimeError::IdentityMismatch("namespace handle type"));
        }
        if let Some(record) = aborted_network.1 {
            if record.resource_id != id
                || record.namespace_inode != metadata.ino()
                || record
                    .namespace_device
                    .is_some_and(|device| device != metadata.dev())
            {
                return Err(RuntimeError::IdentityMismatch("namespace inode record"));
            }
        } else if aborted_network.0 {
            return Err(RuntimeError::IdentityMismatch(
                "namespace exists but was not recorded in aborted.json",
            ));
        }
        self.require_netns_empty(id, &metadata, None, None)?;
        self.run_ip("delete aborted namespace", &["netns", "delete", id])?;
        self.cleanup_uplink_after_namespace(id)
    }

    /// A read-only terminal observation for a never-launched resource.
    /// # Errors
    /// Rejects a marker whose identity does not match the requested VM.
    pub fn was_reclaimed_unlaunched(&self, id: &str) -> Result<bool, RuntimeError> {
        validate_id(id)?;
        let path = self
            .config
            .chroot_base
            .join(".claims")
            .join(id)
            .join("aborted.json");
        if !path_present(&path)? {
            return Ok(false);
        }
        let marker: AbortedRecord = read_trusted_record(&path)?;
        if marker.resource_id != id {
            return Err(RuntimeError::IdentityMismatch("abort marker resource ID"));
        }
        self.require_cgroup_absent(id)?;
        let claim = self.config.chroot_base.join(".claims").join(id);
        let network_present = match &self.config.private_netns {
            Some(namespace) => path_present(namespace)?,
            None => false,
        };
        if path_present(&claim.join("record.json"))?
            || path_present(
                &self
                    .config
                    .chroot_base
                    .join(self.firecracker_name())
                    .join(id),
            )?
            || network_present
            || !self.uplink_resources_absent(id)?
        {
            return Err(RuntimeError::IdentityMismatch(
                "aborted launch still has a physical resource",
            ));
        }
        Ok(true)
    }

    /// Complete a `PrepareVm` whose exact recorded VMM is already stopped.
    /// The caller must first match the operation and generation. Even if a
    /// successful start reply was lost, a stopped VMM cannot be published as
    /// a usable sandbox. The claim and process record remain as tombstones.
    /// # Errors
    /// Refuses a live or identity-mismatched process and incomplete cleanup.
    pub fn reclaim_stopped_prepare(&self, id: &str) -> Result<(), RuntimeError> {
        validate_id(id)?;
        let record = self.read_record(id)?;
        if verified_process(&record)?.is_some() {
            return Err(RuntimeError::InvalidConfiguration("VM is not stopped"));
        }
        self.cleanup(id)?;
        let marker = self
            .config
            .chroot_base
            .join(".claims")
            .join(id)
            .join("failed-prepare.json");
        if path_present(&marker)? {
            let stored: ProcessRecord = read_trusted_record(&marker)?;
            if stored.resource_id != id
                || stored.pid != record.pid
                || stored.start_time_ticks != record.start_time_ticks
                || stored.boot_id != record.boot_id
            {
                return Err(RuntimeError::IdentityMismatch("failed prepare identity"));
            }
        } else {
            self.write_new_record(&marker, &record)?;
        }
        Ok(())
    }

    /// Read-only proof that a recorded, stopped `PrepareVm` was fully reclaimed.
    /// # Errors
    /// Rejects a live VMM, mismatched marker or surviving jail/namespace.
    pub fn was_reclaimed_stopped_prepare(&self, id: &str) -> Result<bool, RuntimeError> {
        validate_id(id)?;
        let marker = self
            .config
            .chroot_base
            .join(".claims")
            .join(id)
            .join("failed-prepare.json");
        if !path_present(&marker)? {
            return Ok(false);
        }
        let stored: ProcessRecord = read_trusted_record(&marker)?;
        self.require_cgroup_absent(id)?;
        let record = self.read_record(id)?;
        if stored.resource_id != id
            || stored.pid != record.pid
            || stored.start_time_ticks != record.start_time_ticks
            || stored.boot_id != record.boot_id
            || verified_process(&record)?.is_some()
            || path_present(
                &self
                    .config
                    .chroot_base
                    .join(self.firecracker_name())
                    .join(id),
            )?
            || match &self.config.private_netns {
                Some(namespace) => path_present(namespace)?,
                None => false,
            }
            || !self.uplink_resources_absent(id)?
        {
            return Err(RuntimeError::IdentityMismatch(
                "failed prepare still has resources",
            ));
        }
        Ok(true)
    }

    pub(crate) fn validate_network_id(&self, id: &str) -> Result<(), RuntimeError> {
        validate_id(id)?;
        if self.config.host_slot.is_some() {
            self.uplink_plan(id)?;
        }
        if let Some(namespace) = &self.config.private_netns {
            validate_namespace_id(namespace, id)?;
        }
        Ok(())
    }

    fn read_record(&self, id: &str) -> Result<ProcessRecord, RuntimeError> {
        self.validate_network_id(id)?;
        let path = self
            .config
            .chroot_base
            .join(".claims")
            .join(id)
            .join("record.json");
        let record: ProcessRecord =
            if cfg!(not(test)) || rustix::process::geteuid().as_raw() == 0 {
                read_trusted_record(&path)
            } else {
                read_bounded_record_fd(&path, Some(rustix::process::geteuid().as_raw()))
            }
            .map_err(|error| match error {
                RuntimeError::Io(io_error) if io_error.kind() == io::ErrorKind::NotFound => {
                    RuntimeError::MissingRecord
                }
                other => other,
            })?;
        if record.resource_id != id || record.pid == 0 || record.start_time_ticks == 0 {
            return Err(RuntimeError::IdentityMismatch("record fields"));
        }
        record.source_identity()?;
        Ok(record)
    }

    pub(crate) fn root_path(&self, id: &str) -> PathBuf {
        self.config
            .chroot_base
            .join(self.firecracker_name())
            .join(id)
            .join("root")
    }

    fn firecracker_name(&self) -> &str {
        self.config
            .firecracker
            .file_name()
            .expect("validated binary path")
            .to_str()
            .expect("operator-provided executable name must be UTF-8")
    }

    pub(crate) fn socket_path(&self, id: &str) -> PathBuf {
        self.root_path(id).join(API_SOCKET)
    }

    fn put(&self, id: &str, path: &str, body: &serde_json::Value) -> Result<(), RuntimeError> {
        let data = serde_json::to_vec(body)?;
        self.api(id, "PUT", path, Some(&data))?;
        Ok(())
    }

    pub(crate) fn api(
        &self,
        id: &str,
        method: &str,
        path: &str,
        body: Option<&[u8]>,
    ) -> Result<Vec<u8>, RuntimeError> {
        self.api_with_timeout(id, method, path, body, Duration::from_secs(2))
    }

    /// Exchange one bounded guest request on the original control connection.
    /// The caller supplies accepted work and its serialized request, and
    /// checks the reply with the original operation identity. Unknown
    /// outcomes require an observation of that operation.
    /// # Errors
    /// Rejects malformed or oversized frames, expired deadlines, and any
    /// original VM identity or connection mismatch.
    pub fn exchange_hot_fanout_control(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        request: &[u8],
        timeout: Duration,
    ) -> Result<Vec<u8>, RuntimeError> {
        self.exchange_hot_fanout_control_with_send(id, expected, request, timeout, || {})
    }

    /// Observe successful frame writes before reading a reply under the same deadline.
    ///
    /// # Errors
    /// Uses the original validation, connection and bounded exchange.
    pub fn exchange_hot_fanout_control_with_send(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        request: &[u8],
        timeout: Duration,
        on_sent: impl FnOnce(),
    ) -> Result<Vec<u8>, RuntimeError> {
        crate::hot_fanout_wire::request_length(request)?;
        let deadline =
            Instant::now()
                .checked_add(timeout)
                .ok_or(RuntimeError::InvalidConfiguration(
                    "hot fan-out deadline overflow",
                ))?;
        let (original, socket, mut stream) =
            self.connect_hot_fanout_before(id, expected, deadline)?;
        let reply = crate::hot_fanout_wire::exchange(&mut stream, request, deadline, on_sent)?;
        self.verify_original_source(&original, false)?;
        socket.require_current()?;
        Ok(reply)
    }

    /// Observe the existing checkpoint listener without dispatching branch work.
    /// # Errors
    /// Returns uncertainty if the shared slot gate, endpoint or bounded probe
    /// cannot be verified on the supplied VMM identity.
    pub fn observe_checkpoint_control(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
    ) -> Result<Vec<u8>, RuntimeError> {
        self.query_checkpoint_control(id, expected, br#"{"operation":"probe"}"#)
    }

    /// Read the current management listener under this runtime's shared gate.
    /// # Errors
    /// Gate contention, a changed VMM/socket or an unknown exchange refuses.
    pub fn query_checkpoint_control(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        request: &[u8],
    ) -> Result<Vec<u8>, RuntimeError> {
        let _gate = self
            .config
            .host_slot
            .as_ref()
            .map(|slot| slot.helper_gate.try_acquire_shared(Some(slot)))
            .transpose()?;
        self.exchange_hot_fanout_control(id, expected, request, Duration::from_secs(2))
    }

    /// Initialize a new management identity under the original exclusive gate.
    /// The caller checks its durable Restore activation permit and exact work.
    /// # Errors
    /// An unknown exchange supplies no readiness evidence.
    pub fn bind_checkpoint_control(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        request: &[u8],
    ) -> Result<Vec<u8>, RuntimeError> {
        let _gate = self.acquire_helper_gate()?;
        self.exchange_hot_fanout_control(id, expected, request, Duration::from_secs(2))
    }

    /// Start a raw checkpoint exchange on the original verified VMM socket.
    /// The caller holds its original host gate and validates the guest reply.
    ///
    /// # Errors
    /// Unknown identity, deadline expiry or invalid framing refuses the exchange.
    pub fn open_hot_fanout_material(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        request: &[u8],
        timeout: Duration,
    ) -> Result<crate::HotFanoutMaterialStream, RuntimeError> {
        crate::hot_fanout_wire::request_length(request)?;
        let deadline =
            Instant::now()
                .checked_add(timeout)
                .ok_or(RuntimeError::InvalidConfiguration(
                    "hot fan-out deadline overflow",
                ))?;
        let (_, _, stream) = self.connect_hot_fanout_before(id, expected, deadline)?;
        Ok(crate::HotFanoutMaterialStream::start(
            stream, request, deadline,
        )?)
    }

    fn connect_hot_fanout_before(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        deadline: Instant,
    ) -> Result<
        (
            snapshot::OriginalVmSource,
            checkpoint_socket::CheckpointSocket,
            UnixStream,
        ),
        RuntimeError,
    > {
        crate::hot_fanout_wire::time_left(deadline)?;
        let original = self.open_original_source(id, expected)?;
        let configuration = self.api_with_timeout(
            id,
            "GET",
            "/vm/config",
            None,
            crate::hot_fanout_wire::time_left(deadline)?.min(Duration::from_secs(2)),
        )?;
        boot_plan::BootPlan::for_hot_fanout(&self.config)
            .check_full_configuration(&configuration, self.tracked_restore(id)?.is_some())?;
        let socket = checkpoint_socket::CheckpointSocket::observe(
            self.root_path(id).join(HOT_FANOUT_VSOCK),
            self.config.vm_uid,
            self.config.vm_gid,
        )?;
        let stream = socket.connect(expected.pid)?;
        self.verify_original_source(&original, false)?;
        socket.require_current()?;
        let remaining = crate::hot_fanout_wire::time_left(deadline)?;
        stream.set_read_timeout(Some(remaining))?;
        stream.set_write_timeout(Some(remaining))?;
        Ok((original, socket, stream))
    }

    fn api_stream(&self, id: &str, timeout: Duration) -> Result<UnixStream, RuntimeError> {
        let record = self.read_record(id)?;
        if verified_process(&record)?.is_none() {
            return Err(RuntimeError::IdentityMismatch(
                "API original VMM is not alive",
            ));
        }
        self.require_launch_jail(id, 0)?;
        let stream = UnixStream::connect(self.socket_path(id))?;
        let peer = rustix::net::sockopt::socket_peercred(&stream).map_err(errno_to_io)?;
        if u32::try_from(peer.pid.as_raw_nonzero().get()).ok() != Some(record.pid)
            || peer.uid.as_raw() != self.config.vm_uid
            || peer.gid.as_raw() != self.config.vm_gid
            || verified_process(&record)?.is_none()
        {
            return Err(RuntimeError::IdentityMismatch(
                "API connected peer differs from original VMM",
            ));
        }
        stream.set_read_timeout(Some(timeout))?;
        stream.set_write_timeout(Some(timeout))?;
        Ok(stream)
    }

    fn api_with_timeout(
        &self,
        id: &str,
        method: &str,
        path: &str,
        body: Option<&[u8]>,
        timeout: Duration,
    ) -> Result<Vec<u8>, RuntimeError> {
        let (status, body) = self.api_reply(id, method, path, body, timeout)?;
        if !(200..300).contains(&status) {
            return Err(RuntimeError::Api {
                status,
                body: String::from_utf8_lossy(&body).into_owned(),
            });
        }
        Ok(body)
    }

    fn api_reply(
        &self,
        id: &str,
        method: &str,
        path: &str,
        body: Option<&[u8]>,
        timeout: Duration,
    ) -> Result<(u16, Vec<u8>), RuntimeError> {
        let mut stream = self.api_stream(id, timeout)?;
        let data = body.unwrap_or_default();
        write!(
            stream,
            "{method} {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
            data.len()
        )?;
        stream.write_all(data)?;
        api_response::read_reply(&mut stream)
    }
}

fn validate_socket_path(path: &Path) -> Result<(), RuntimeError> {
    if path.as_os_str().as_bytes().len() >= 108 {
        return Err(RuntimeError::InvalidConfiguration(
            "Firecracker API socket path exceeds Linux limit",
        ));
    }
    Ok(())
}

fn validate_id(id: &str) -> Result<(), RuntimeError> {
    if id.is_empty()
        || id.len() > 64
        || !id
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'-')
        || id.starts_with('-')
    {
        return Err(RuntimeError::InvalidId);
    }
    Ok(())
}

fn verify_netns_handle(
    path: &Path,
    expected_uid: u32,
    expected_inode: u64,
    expected_device: u64,
    message: &'static str,
) -> Result<fs::Metadata, RuntimeError> {
    let meta = fs::symlink_metadata(path)?;
    if !meta.is_file()
        || meta.uid() != expected_uid
        || meta.ino() != expected_inode
        || meta.dev() != expected_device
    {
        return Err(RuntimeError::IdentityMismatch(message));
    }
    Ok(meta)
}

fn run_mount_bind(source: &Path, target: &Path) -> Result<(), RuntimeError> {
    let out = Command::new("/usr/bin/mount")
        .arg("--bind")
        .arg(source)
        .arg(target)
        .env_clear()
        .stdin(Stdio::null())
        .output()?;
    if !out.status.success() {
        return Err(host_command_error("bind prewarmed namespace", &out.stderr));
    }
    Ok(())
}

fn run_umount(target: &Path) -> Result<(), RuntimeError> {
    let out = Command::new("/usr/bin/umount")
        .arg(target)
        .env_clear()
        .stdin(Stdio::null())
        .output()?;
    if !out.status.success() {
        return Err(host_command_error(
            "umount prewarmed namespace",
            &out.stderr,
        ));
    }
    Ok(())
}

fn rollback_adopted_netns(namespace: &Path, umount: fn(&Path) -> Result<(), RuntimeError>) {
    let _ = umount(namespace);
    let _ = fs::remove_file(namespace);
}

fn host_command_error(operation: &'static str, stderr: &[u8]) -> RuntimeError {
    RuntimeError::HostCommand {
        operation,
        stderr: String::from_utf8_lossy(&stderr[..stderr.len().min(4096)]).into_owned(),
    }
}

fn read_prepare_intent_private_netns(id: &str, claim: &Path) -> Result<bool, RuntimeError> {
    let intent_path = claim.join(prepare_intent::PREPARE_INTENT_FILE);
    if !path_present(&intent_path)? {
        return Ok(false);
    }
    let intent: prepare_intent::PrepareIntent = read_trusted_record(&intent_path)?;
    if intent.version != prepare_intent::PREPARE_INTENT_VERSION || intent.resource_id != id {
        return Err(RuntimeError::IdentityMismatch("prepare intent resource ID"));
    }
    Ok(intent.private_netns)
}

fn validate_namespace_id(namespace: &Path, id: &str) -> Result<(), RuntimeError> {
    if namespace.file_name().and_then(std::ffi::OsStr::to_str) != Some(id) {
        return Err(RuntimeError::InvalidConfiguration(
            "network namespace must match the exact VM resource ID",
        ));
    }
    Ok(())
}

/// Check a root-owned, non-symlink path and all of its components.
/// # Errors
/// Rejects a component which a less trusted process can replace.
pub fn check_trusted_path(path: &Path) -> Result<(), RuntimeError> {
    check_trusted_path_for_owner(path, 0)
}

/// Check a registered service-owned path with root or that service owning all
/// ancestors. The owner is trusted deployment configuration, never a guest or
/// request parameter. Callers additionally check the exact leaf owner.
/// # Errors
/// Rejects the same replaceable, writable or symlink components as the root
/// check; unrelated service and guest owners are not trusted.
pub fn check_trusted_path_for_owner(path: &Path, trusted_owner: u32) -> Result<(), RuntimeError> {
    if !path.is_absolute() {
        return Err(RuntimeError::InvalidConfiguration("paths must be absolute"));
    }
    let mut current = PathBuf::from("/");
    for component in path.components().skip(1) {
        current.push(component);
        let metadata = fs::symlink_metadata(&current)?;
        if metadata.file_type().is_symlink()
            || ![0, trusted_owner].contains(&metadata.uid())
            || metadata.mode() & 0o022 != 0
        {
            return Err(RuntimeError::InvalidConfiguration(
                "runtime path has a symlink or writable/non-root-owned component",
            ));
        }
    }
    Ok(())
}

fn check_kvm(path: &Path) -> Result<(), RuntimeError> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .map(|_| ())
        .map_err(RuntimeError::KvmUnavailable)
}

fn try_ficlone_same_xfs_with(
    input: &File,
    output: &File,
    check_same_xfs: impl FnOnce(&File, &File) -> Result<(), RuntimeError>,
    ficlone: impl FnOnce(&File, &File) -> Result<(), rustix::io::Errno>,
) -> Result<bool, RuntimeError> {
    if check_same_xfs(input, output).is_err() {
        return Ok(false);
    }
    match ficlone(output, input) {
        Ok(()) => Ok(true),
        Err(
            rustix::io::Errno::XDEV
            | rustix::io::Errno::OPNOTSUPP
            | rustix::io::Errno::INVAL
            | rustix::io::Errno::NOSYS,
        ) => Ok(false),
        Err(error) => Err(errno_to_io(error).into()),
    }
}

fn copy_private_kernel(
    source: &Path,
    destination: &Path,
    user_id: u32,
    group_id: u32,
) -> Result<File, RuntimeError> {
    copy_private_kernel_with(
        source,
        destination,
        user_id,
        group_id,
        require_same_xfs_mount,
        |output, input| rustix::fs::ioctl_ficlone(output, input),
    )
}

fn try_hardlink_shared_readonly_kernel(
    source: &Path,
    destination: &Path,
    original: &fs::Metadata,
    user_id: u32,
    group_id: u32,
) -> Result<Option<File>, RuntimeError> {
    let source_mode = original.mode() & 0o7777;
    let shareable_readonly = original.uid() == 0
        && ((original.gid() == 0 && source_mode == 0o444)
            || (original.gid() == group_id && source_mode == 0o440));
    if rustix::process::geteuid().as_raw() != 0
        || user_id == 0
        || !shareable_readonly
        || fs::hard_link(source, destination).is_err()
    {
        return Ok(None);
    }
    let linked = File::from(
        rustix::fs::open(
            destination,
            rustix::fs::OFlags::RDONLY
                | rustix::fs::OFlags::CLOEXEC
                | rustix::fs::OFlags::NOFOLLOW
                | rustix::fs::OFlags::NONBLOCK,
            rustix::fs::Mode::empty(),
        )
        .map_err(errno_to_io)?,
    );
    let linked_meta = linked.metadata()?;
    let current = fs::symlink_metadata(destination)?;
    if !current.is_file()
        || !linked_meta.is_file()
        || current.dev() != original.dev()
        || current.ino() != original.ino()
        || linked_meta.dev() != original.dev()
        || linked_meta.ino() != original.ino()
        || current.len() != original.len()
        || current.uid() != 0
        || current.gid() != original.gid()
        || current.mode() & 0o7777 != source_mode
    {
        return Err(RuntimeError::IdentityMismatch("hardlinked kernel replaced"));
    }
    File::open(destination.parent().ok_or(RuntimeError::InvalidId)?)?.sync_all()?;
    Ok(Some(linked))
}

fn copy_private_kernel_with(
    source: &Path,
    destination: &Path,
    user_id: u32,
    group_id: u32,
    check_same_xfs: impl FnOnce(&File, &File) -> Result<(), RuntimeError>,
    ficlone: impl FnOnce(&File, &File) -> Result<(), rustix::io::Errno>,
) -> Result<File, RuntimeError> {
    let mut input = File::from(
        rustix::fs::open(
            source,
            rustix::fs::OFlags::RDONLY
                | rustix::fs::OFlags::CLOEXEC
                | rustix::fs::OFlags::NOFOLLOW
                | rustix::fs::OFlags::NONBLOCK,
            rustix::fs::Mode::empty(),
        )
        .map_err(errno_to_io)?,
    );
    let original = input.metadata()?;
    if !original.is_file() {
        return Err(RuntimeError::InvalidConfiguration("kernel is not a file"));
    }
    if let Some(linked) =
        try_hardlink_shared_readonly_kernel(source, destination, &original, user_id, group_id)?
    {
        return Ok(linked);
    }
    // The cached template remains untouched. A fresh inode avoids following or
    // overwriting a same-name file/link left by interrupted preparation.
    let mut output = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(destination)?;
    let cloned = if original.len() > 0 {
        try_ficlone_same_xfs_with(&input, &output, check_same_xfs, ficlone)?
    } else {
        false
    };
    if cloned {
        if output.metadata()?.len() != original.len() {
            return Err(RuntimeError::IdentityMismatch("kernel length changed"));
        }
    } else if io::copy(&mut input, &mut output)? != original.len() {
        return Err(RuntimeError::IdentityMismatch("kernel length changed"));
    }
    if FileStamp::from_metadata(&original) != FileStamp::from_metadata(&input.metadata()?) {
        return Err(RuntimeError::IdentityMismatch("kernel length changed"));
    }
    // When running as root for a non-root jail, keep the kernel copy owned by
    // `root:vm_gid` mode `0o440` so Firecracker can read it while `Pause` can
    // safely reuse the `FileStamp`-keyed SHA-256 cache (non-writable by guest).
    // Unprivileged unit tests and `uid == 0` fixtures keep `user_id:group_id 0o400`.
    let (target_uid, target_mode) = if rustix::process::geteuid().as_raw() == 0 && user_id != 0 {
        (0, 0o440)
    } else {
        (user_id, 0o400)
    };
    rustix::fs::fchown(
        &output,
        Some(Uid::from_raw(target_uid)),
        Some(Gid::from_raw(group_id)),
    )
    .map_err(errno_to_io)?;
    output.set_permissions(fs::Permissions::from_mode(target_mode))?;
    output.sync_all()?;
    let copied = output.metadata()?;
    let current = fs::symlink_metadata(destination)?;
    if !current.is_file()
        || !copied.is_file()
        || current.dev() != copied.dev()
        || current.ino() != copied.ino()
        || current.nlink() != 1
        || copied.nlink() != 1
        || current.len() != original.len()
        || copied.len() != original.len()
        || current.uid() != target_uid
        || current.gid() != group_id
        || current.mode() & 0o7777 != target_mode
    {
        return Err(RuntimeError::IdentityMismatch("private kernel replaced"));
    }
    File::open(destination.parent().ok_or(RuntimeError::InvalidId)?)?.sync_all()?;
    // A failed stage remains under the original claim/cleanup responsibility;
    // it is not overwritten on retry or reported as a booted VM.
    Ok(output)
}

fn verify_workcheckpoint_legacy_kernel(
    file: &mut File,
    sha256: &str,
    bytes: u64,
) -> Result<(), RuntimeError> {
    use sha2::{Digest, Sha256};

    let before = file.metadata()?;
    if before.len() != bytes {
        return Err(RuntimeError::IdentityMismatch(
            "workcheckpoint kernel length",
        ));
    }
    file.rewind()?;
    let mut reader = file.take(bytes + 1);
    let mut hash = Sha256::new();
    let mut buffer = vec![0; 64 * 1024];
    loop {
        let count = reader.read(&mut buffer)?;
        if count == 0 {
            break;
        }
        hash.update(&buffer[..count]);
    }
    if reader.limit() != 1
        || format!("{:x}", hash.finalize()) != sha256
        || FileStamp::from_metadata(&before)
            != FileStamp::from_metadata(&reader.get_ref().metadata()?)
    {
        return Err(RuntimeError::IdentityMismatch(
            "workcheckpoint kernel bytes",
        ));
    }
    Ok(())
}

fn clone_private_disk(
    source: &File,
    directory: &File,
    uid: Uid,
    gid: Gid,
) -> Result<(), RuntimeError> {
    let name = OsStr::new("rootfs.ext4");
    // The original jail claim owns the new file even if clone, ownership,
    // verification or sync fails. Never replace or remove a name here.
    let output = File::from(
        openat(
            directory,
            name,
            OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::RUSR | Mode::WUSR,
        )
        .map_err(errno_to_io)?,
    );
    output.set_permissions(fs::Permissions::from_mode(0o600))?;
    clone_template_file(source, &output)?;
    rustix::fs::fchown(&output, Some(uid), Some(gid)).map_err(errno_to_io)?;
    output.sync_all()?;
    matches_entry(directory, name, &output)?;
    let prepared = output.metadata()?;
    if prepared.uid() != uid.as_raw()
        || prepared.gid() != gid.as_raw()
        || prepared.mode() & 0o7777 != 0o600
        || prepared.nlink() != 1
    {
        return Err(RuntimeError::IdentityMismatch("private cold disk changed"));
    }
    directory.sync_all()?;
    Ok(())
}

pub(crate) fn write_new_record<T: Serialize>(path: &Path, value: &T) -> Result<(), RuntimeError> {
    let parent = path
        .parent()
        .ok_or(RuntimeError::InvalidConfiguration("record parent"))?;
    let mut file = tempfile::NamedTempFile::new_in(parent)?;
    serde_json::to_writer(&mut file, value)?;
    file.as_file_mut().sync_all()?;
    file.persist_noclobber(path)
        .map_err(|error| RuntimeError::Io(error.error))?;
    File::open(parent)?.sync_all()?;
    Ok(())
}

fn netns_has_processes_via_proc(expected_dev: u64, expected_ino: u64) -> Option<bool> {
    netns_has_processes_via_proc_at(Path::new("/proc"), expected_dev, expected_ino)
}

fn proc_errno_gone(error: Errno) -> bool {
    error == Errno::NOENT || error == Errno::SRCH
}

fn proc_errno_ignored(error: Errno, is_root: bool) -> bool {
    proc_errno_gone(error) || (is_root && matches!(error, Errno::ACCESS | Errno::PERM))
}

fn is_ascii_digits(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(u8::is_ascii_digit)
}

fn open_proc_subdir(
    dir: &impl AsFd,
    name: &CStr,
    is_root: bool,
) -> Result<Option<std::os::fd::OwnedFd>, ()> {
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
    match openat(dir, name, flags, Mode::empty()) {
        Ok(fd) => Ok(Some(fd)),
        Err(error) if proc_errno_ignored(error, is_root) => Ok(None),
        Err(_) => Err(()),
    }
}

fn stat_matches_netns(
    dir: &impl AsFd,
    name: &CStr,
    expected_dev: u64,
    expected_ino: u64,
    is_root: bool,
) -> Result<bool, ()> {
    match statat(dir, name, AtFlags::empty()) {
        Ok(meta) => Ok(meta.st_dev == expected_dev && meta.st_ino == expected_ino),
        Err(error) if proc_errno_ignored(error, is_root) => Ok(false),
        Err(_) => Err(()),
    }
}

fn task_holds_netns(
    task_dir: &impl AsFd,
    expected_dev: u64,
    expected_ino: u64,
    is_root: bool,
) -> Option<bool> {
    if stat_matches_netns(task_dir, c"ns/net", expected_dev, expected_ino, is_root).ok()? {
        return Some(true);
    }
    let Some(fd_dir) = open_proc_subdir(task_dir, c"fd", is_root).ok()? else {
        return Some(false);
    };
    let entries = match Dir::read_from(&fd_dir) {
        Ok(entries) => entries,
        Err(error) if proc_errno_ignored(error, is_root) => return Some(false),
        Err(_) => return None,
    };
    for descriptor in entries {
        let Ok(descriptor) = descriptor else {
            continue;
        };
        let fd_name = descriptor.file_name();
        if !is_ascii_digits(fd_name.to_bytes()) {
            continue;
        }
        if stat_matches_netns(&fd_dir, fd_name, expected_dev, expected_ino, is_root).ok()? {
            return Some(true);
        }
    }
    Some(false)
}

fn netns_has_processes_via_proc_at(
    proc_root: &Path,
    expected_dev: u64,
    expected_ino: u64,
) -> Option<bool> {
    let proc_dir = open(
        proc_root,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .ok()?;
    let is_root = rustix::process::geteuid().as_raw() == 0;
    for entry in Dir::read_from(&proc_dir).ok()? {
        let Ok(entry) = entry else {
            continue;
        };
        let pid_name = entry.file_name();
        if !is_ascii_digits(pid_name.to_bytes()) {
            continue;
        }
        let Some(pid_dir) = open_proc_subdir(&proc_dir, pid_name, is_root).ok()? else {
            continue;
        };
        let Some(tasks_dir) = open_proc_subdir(&pid_dir, c"task", is_root).ok()? else {
            continue;
        };
        let tasks = match Dir::read_from(&tasks_dir) {
            Ok(tasks) => tasks,
            Err(error) if proc_errno_ignored(error, is_root) => continue,
            Err(_) => return None,
        };
        for task in tasks {
            let Ok(task) = task else {
                continue;
            };
            let tid_name = task.file_name();
            if !is_ascii_digits(tid_name.to_bytes()) {
                continue;
            }
            let Some(thread_dir) = open_proc_subdir(&tasks_dir, tid_name, is_root).ok()? else {
                continue;
            };
            if task_holds_netns(&thread_dir, expected_dev, expected_ino, is_root)? {
                return Some(true);
            }
        }
    }
    Some(false)
}

fn path_present(path: &Path) -> Result<bool, RuntimeError> {
    match fs::symlink_metadata(path) {
        Ok(_) => Ok(true),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error.into()),
    }
}

fn read_bounded_record_fd<T: DeserializeOwned>(
    path: &Path,
    expected_owner: Option<u32>,
) -> Result<T, RuntimeError> {
    let file = File::from(
        rustix::fs::open(
            path,
            rustix::fs::OFlags::RDONLY
                | rustix::fs::OFlags::NOFOLLOW
                | rustix::fs::OFlags::NONBLOCK
                | rustix::fs::OFlags::CLOEXEC,
            rustix::fs::Mode::empty(),
        )
        .map_err(errno_to_io)?,
    );
    let metadata = file.metadata()?;
    if !metadata.is_file()
        || metadata.nlink() != 1
        || metadata.mode() & 0o077 != 0
        || expected_owner.is_some_and(|owner| metadata.uid() != owner)
    {
        return Err(RuntimeError::IdentityMismatch("record type or permissions"));
    }
    if metadata.len() > MAX_CLAIM_RECORD_BYTES {
        return Err(RuntimeError::IdentityMismatch("record exceeds byte bound"));
    }
    let mut bytes = Vec::new();
    file.take(MAX_CLAIM_RECORD_BYTES + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX_CLAIM_RECORD_BYTES {
        return Err(RuntimeError::IdentityMismatch("record exceeds byte bound"));
    }
    Ok(serde_json::from_slice(&bytes)?)
}

pub(crate) fn read_trusted_record<T: DeserializeOwned>(path: &Path) -> Result<T, RuntimeError> {
    check_trusted_path(path)?;
    if path.parent().is_none() {
        return Err(RuntimeError::InvalidId);
    }
    read_bounded_record_fd(path, Some(0))
}

#[cfg(test)]
pub(crate) fn run_ip(operation: &'static str, arguments: &[&str]) -> Result<(), RuntimeError> {
    let output = Command::new("/usr/bin/ip")
        .args(arguments)
        .env_clear()
        .stdin(Stdio::null())
        .output()?;
    if !output.status.success() {
        return Err(RuntimeError::HostCommand {
            operation,
            stderr: String::from_utf8_lossy(&output.stderr[..output.stderr.len().min(4096)])
                .into_owned(),
        });
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn run_nft_in_namespace(
    id: &str,
    operation: &'static str,
    arguments: &[&str],
    input: Option<&str>,
) -> Result<Vec<u8>, RuntimeError> {
    let mut child = Command::new("/usr/bin/ip")
        .args(["netns", "exec", id, "/usr/sbin/nft"])
        .args(arguments)
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(input) = input {
        child
            .stdin
            .take()
            .ok_or(RuntimeError::Protocol("nft stdin"))?
            .write_all(input.as_bytes())?;
    }
    let output = child.wait_with_output()?;
    if !output.status.success() {
        return Err(RuntimeError::HostCommand {
            operation,
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    Ok(output.stdout)
}

#[derive(Debug)]
struct ProcStatus {
    state: char,
    start_time_ticks: u64,
}

fn proc_entry_gone(error: &io::Error) -> bool {
    error.kind() == io::ErrorKind::NotFound
        || rustix::io::Errno::from_io_error(error) == Some(rustix::io::Errno::SRCH)
}

fn read_proc(pid: u32) -> Result<Option<ProcStatus>, RuntimeError> {
    let path = format!("/proc/{pid}/stat");
    let stat = match fs::read_to_string(path) {
        Ok(value) => value,
        Err(error) if proc_entry_gone(&error) => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    Ok(Some(parse_proc_stat(&stat)?))
}

fn parse_proc_stat(stat: &str) -> Result<ProcStatus, RuntimeError> {
    let close = stat
        .rfind(')')
        .ok_or(RuntimeError::Protocol("malformed /proc stat"))?;
    let fields: Vec<&str> = stat[close + 1..].split_whitespace().collect();
    if fields.len() < 20 {
        return Err(RuntimeError::Protocol("short /proc stat"));
    }
    let state = fields[0]
        .chars()
        .next()
        .ok_or(RuntimeError::Protocol("missing process state"))?;
    let start_time_ticks = fields[19]
        .parse()
        .map_err(|_| RuntimeError::Protocol("invalid process start time"))?;
    Ok(ProcStatus {
        state,
        start_time_ticks,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ObservedProcessDisposition {
    SignalTarget,
    AlreadyExitedOrReused,
    CmdlineMismatch,
}

/// Pure anti-PID-reuse & zombie/cmdline guard used by `verified_process`:
/// never signals a reused PID (`observed_start != record_start`), zombie/dead task
/// (`'Z'`/`'X'`), or a task whose command line does not carry `--id`.
pub(crate) fn classify_verified_process(
    record_start: u64,
    observed_start: u64,
    proc_state: u8,
    cmdline_matches_id: bool,
) -> ObservedProcessDisposition {
    if observed_start != record_start {
        return ObservedProcessDisposition::AlreadyExitedOrReused;
    }
    if proc_state == b'Z' || proc_state == b'X' {
        return ObservedProcessDisposition::AlreadyExitedOrReused;
    }
    if !cmdline_matches_id {
        return ObservedProcessDisposition::CmdlineMismatch;
    }
    ObservedProcessDisposition::SignalTarget
}

fn verify_cmdline_or_recheck(
    record: &ProcessRecord,
    status_start_time_ticks: u64,
    state_byte: u8,
    mut read_proc_fn: impl FnMut(u32) -> Result<Option<ProcStatus>, RuntimeError>,
    mut read_cmdline_fn: impl FnMut(u32) -> io::Result<Vec<u8>>,
) -> Result<bool, RuntimeError> {
    let cmdline = match read_cmdline_fn(record.pid) {
        Ok(bytes) => bytes,
        Err(error) if proc_entry_gone(&error) => return Ok(false),
        Err(error) => return Err(error.into()),
    };
    let args: Vec<&[u8]> = cmdline
        .split(|byte| *byte == 0)
        .filter(|arg| !arg.is_empty())
        .collect();
    let exact_id = format!("--id={}", record.resource_id);
    let id_pair = args
        .windows(2)
        .any(|part| part[0] == b"--id" && part[1] == record.resource_id.as_bytes());
    let cmdline_matches_id = args.contains(&exact_id.as_bytes()) || id_pair;
    match classify_verified_process(
        record.start_time_ticks,
        status_start_time_ticks,
        state_byte,
        cmdline_matches_id,
    ) {
        ObservedProcessDisposition::SignalTarget => Ok(true),
        ObservedProcessDisposition::AlreadyExitedOrReused => Ok(false),
        ObservedProcessDisposition::CmdlineMismatch => {
            // Re-verify /proc/<pid>/stat in case the process exited or became
            // zombie while reading cmdline (which yields an empty cmdline).
            let Some(rechecked) = read_proc_fn(record.pid)? else {
                return Ok(false);
            };
            let rechecked_state = u8::try_from(u32::from(rechecked.state)).unwrap_or(0);
            if classify_verified_process(
                record.start_time_ticks,
                rechecked.start_time_ticks,
                rechecked_state,
                false,
            ) == ObservedProcessDisposition::AlreadyExitedOrReused
            {
                return Ok(false);
            }
            Err(RuntimeError::IdentityMismatch("process command line"))
        }
    }
}

fn verified_process(record: &ProcessRecord) -> Result<Option<std::os::fd::OwnedFd>, RuntimeError> {
    if !record.source_identity()?.is_alive()? {
        return Ok(None);
    }
    let pid = Pid::from_raw(
        i32::try_from(record.pid).map_err(|_| RuntimeError::IdentityMismatch("pid range"))?,
    )
    .ok_or(RuntimeError::IdentityMismatch("zero pid"))?;
    let pidfd = match pidfd_open(pid, PidfdFlags::empty()) {
        Ok(fd) => fd,
        Err(error) if error == rustix::io::Errno::SRCH => return Ok(None),
        Err(error) => return Err(errno_to_io(error).into()),
    };
    let Some(status) = read_proc(record.pid)? else {
        return Ok(None);
    };
    let state_byte = u8::try_from(u32::from(status.state)).unwrap_or(0);
    // Short-circuit before reading /proc/<pid>/cmdline when PID was reused or exited.
    if classify_verified_process(
        record.start_time_ticks,
        status.start_time_ticks,
        state_byte,
        true,
    ) == ObservedProcessDisposition::AlreadyExitedOrReused
    {
        return Ok(None);
    }
    if verify_cmdline_or_recheck(
        record,
        status.start_time_ticks,
        state_byte,
        read_proc,
        |pid| fs::read(format!("/proc/{pid}/cmdline")),
    )? {
        Ok(Some(pidfd))
    } else {
        Ok(None)
    }
}

fn errno_to_io(error: rustix::io::Errno) -> io::Error {
    io::Error::from_raw_os_error(error.raw_os_error())
}

fn wait_pidfd_exit(pidfd: &std::os::fd::OwnedFd, timeout: Duration) -> Result<bool, RuntimeError> {
    let mut fds = [PollFd::new(pidfd, PollFlags::IN)];
    let _ = i64::try_from(timeout.as_secs())
        .map_err(|_| RuntimeError::Protocol("invalid stop timeout"))?;
    let deadline = Instant::now()
        .checked_add(timeout)
        .ok_or(RuntimeError::Protocol("invalid stop timeout"))?;
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let ts = Timespec {
            tv_sec: i64::try_from(remaining.as_secs())
                .map_err(|_| RuntimeError::Protocol("invalid stop timeout"))?,
            tv_nsec: i64::from(remaining.subsec_nanos()),
        };
        match poll(&mut fds, Some(&ts)) {
            Ok(ready) => {
                return Ok(ready > 0 && fds[0].revents().intersects(PollFlags::IN | PollFlags::HUP));
            }
            Err(rustix::io::Errno::INTR) if Instant::now() < deadline => {}
            Err(rustix::io::Errno::INTR) => {
                let zero = Timespec {
                    tv_sec: 0,
                    tv_nsec: 0,
                };
                match poll(&mut fds, Some(&zero)) {
                    Ok(ready) => {
                        return Ok(ready > 0
                            && fds[0].revents().intersects(PollFlags::IN | PollFlags::HUP));
                    }
                    Err(rustix::io::Errno::INTR) => return Ok(false),
                    Err(error) => return Err(errno_to_io(error).into()),
                }
            }
            Err(error) => return Err(errno_to_io(error).into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires root to establish distinct registered service and guest owners"]
    fn registered_path_owner_rejects_guest_owner_and_writable_ancestor() {
        let directory = tempfile::tempdir_in("/run").unwrap();
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let parent = directory.path().join("service");
        fs::create_dir(&parent).unwrap();
        fs::set_permissions(&parent, fs::Permissions::from_mode(0o700)).unwrap();
        let leaf = parent.join("artifact");
        fs::write(&leaf, b"trusted").unwrap();
        fs::set_permissions(&leaf, fs::Permissions::from_mode(0o400)).unwrap();
        for path in [&parent, &leaf] {
            std::os::unix::fs::chown(path, Some(64001), None).unwrap();
        }
        assert!(check_trusted_path_for_owner(&leaf, 64001).is_ok());
        assert!(check_trusted_path(&leaf).is_err());
        std::os::unix::fs::chown(&leaf, Some(64002), None).unwrap();
        assert!(check_trusted_path_for_owner(&leaf, 64001).is_err());
        std::os::unix::fs::chown(&leaf, Some(64001), None).unwrap();
        fs::set_permissions(&parent, fs::Permissions::from_mode(0o722)).unwrap();
        assert!(check_trusted_path_for_owner(&leaf, 64001).is_err());
    }

    #[test]
    fn ids_cannot_escape_or_alias_jailer_paths() {
        for id in ["", "-bad", "../other", "a/b", "UPPER", "a_b", "x.y"] {
            assert!(validate_id(id).is_err());
        }
        assert!(validate_id("sandproof-001").is_ok());
        assert!(validate_id(&"a".repeat(65)).is_err());
    }

    #[test]
    fn api_socket_path_limit_is_checked_before_launch() {
        assert!(validate_socket_path(Path::new(&format!("/{}", "a".repeat(105)))).is_ok());
        assert!(validate_socket_path(Path::new(&format!("/{}", "a".repeat(107)))).is_err());
    }

    #[test]
    fn network_cleanup_must_target_same_resource_id() {
        assert!(validate_namespace_id(Path::new("/run/netns/sandbox-a"), "sandbox-a").is_ok());
        assert!(validate_namespace_id(Path::new("/run/netns/sandbox-b"), "sandbox-a").is_err());
    }

    #[test]
    #[ignore = "requires root and an isolated Linux network test host"]
    fn interrupted_namespace_creation_is_reclaimed_without_reusing_the_id() {
        let suffix = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = format!("spr-{:x}-{suffix:x}", std::process::id());
        let base = tempfile::tempdir_in("/var/lib").unwrap();
        let claim = base.path().join(".claims").join(&id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claim)
            .unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/firecracker"),
                chroot_base: base.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: Some(PathBuf::from(format!("/run/netns/{id}"))),
                access_token_hash: None,
            },
        };
        let prepare = prepare_intent::PrepareIntent {
            version: prepare_intent::PREPARE_INTENT_VERSION,
            resource_id: id.clone(),
            host_slot: None,
            jail: jail::JailIntent {
                version: 1,
                resource_id: id.clone(),
                vm_uid: 10001,
                vm_gid: 10001,
                host_slot: None,
                parent: jail::DirectoryIdentity {
                    device: 1,
                    inode: 1,
                    birth_seconds: 0,
                    birth_nanoseconds: 0,
                },
            },
            cgroup: None,
            private_netns: true,
            prewarm_shell_id: None,
            restore: None,
        };
        write_new_record(&claim.join(prepare_intent::PREPARE_INTENT_FILE), &prepare).unwrap();
        run_ip("test namespace add", &["netns", "add", &id]).unwrap();
        assert!(!claim.join("record.json").exists());
        assert!(runtime.reclaim_unlaunched(&id).is_ok());
        assert!(!Path::new(&format!("/run/netns/{id}")).exists());
        assert!(runtime.was_reclaimed_unlaunched(&id).unwrap());
        runtime.reclaim_unlaunched(&id).unwrap();
        assert!(matches!(
            runtime.claim_resource(&id),
            Err(RuntimeError::AlreadyClaimed)
        ));
    }

    #[test]
    #[ignore = "requires root and an isolated Linux network test host"]
    fn stopped_prepare_reclaims_exact_disk_and_network_before_failure_marker() {
        let suffix = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = format!("spr-{:x}-{suffix:x}", std::process::id());
        let base = tempfile::tempdir_in("/var/lib").unwrap();
        let claim = base.path().join(".claims").join(&id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claim)
            .unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/firecracker"),
                chroot_base: base.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: Some(PathBuf::from(format!("/run/netns/{id}"))),
                access_token_hash: None,
            },
        };
        let intent = runtime.build_jail_intent(&id, 0).unwrap();
        let prepare = prepare_intent::PrepareIntent {
            version: prepare_intent::PREPARE_INTENT_VERSION,
            resource_id: id.clone(),
            host_slot: None,
            jail: intent.clone(),
            cgroup: None,
            private_netns: true,
            prewarm_shell_id: None,
            restore: None,
        };
        write_new_record(&claim.join(prepare_intent::PREPARE_INTENT_FILE), &prepare).unwrap();
        let jail_record = runtime.reserve_jail(&id, 0, &intent).unwrap();
        let jail = base.path().join("firecracker").join(&id);
        fs::write(jail.join("root/rootfs.ext4"), b"private disk").unwrap();
        run_ip("test namespace add", &["netns", "add", &id]).unwrap();
        let network = fs::symlink_metadata(format!("/run/netns/{id}")).unwrap();
        write_new_record(
            &claim.join("record.json"),
            &ProcessRecord {
                resource_id: id.clone(),
                pid: i32::MAX as u32,
                start_time_ticks: 1,
                boot_id: "01234567-89ab-cdef-0123-456789abcdef".into(),
                launch_cpu_domain: vec![0],
                jail: Some(jail_record),
                cgroup: None,
                network: Some(NetworkRecord {
                    namespace_device: None,
                    resource_id: id.clone(),
                    namespace_inode: network.ino(),
                }),
            },
        )
        .unwrap();
        runtime.reclaim_stopped_prepare(&id).unwrap();
        assert!(runtime.was_reclaimed_stopped_prepare(&id).unwrap());
        assert!(!jail.exists());
        assert!(!Path::new(&format!("/run/netns/{id}")).exists());
        runtime.reclaim_stopped_prepare(&id).unwrap();
        assert!(matches!(
            runtime.claim_resource(&id),
            Err(RuntimeError::AlreadyClaimed)
        ));
    }

    #[test]
    #[ignore = "requires root and an isolated Linux network test host"]
    fn changed_guest_guard_is_not_accepted_as_a_configured_network() {
        let suffix = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = format!("spr-{:x}-{suffix:x}", std::process::id());
        let base = tempfile::tempdir_in("/var/lib").unwrap();
        let claim = base.path().join(".claims").join(&id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claim)
            .unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/firecracker"),
                chroot_base: base.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: Some(PathBuf::from(format!("/run/netns/{id}"))),
                access_token_hash: None,
            },
        };
        run_ip("test namespace add", &["netns", "add", &id]).unwrap();
        let namespace = fs::symlink_metadata(format!("/run/netns/{id}")).unwrap();
        write_new_record(
            &claim.join("record.json"),
            &ProcessRecord {
                resource_id: id.clone(),
                pid: i32::MAX as u32,
                start_time_ticks: 1,
                boot_id: "01234567-89ab-cdef-0123-456789abcdef".into(),
                launch_cpu_domain: vec![0],
                jail: None,
                cgroup: None,
                network: Some(NetworkRecord {
                    namespace_device: None,
                    resource_id: id.clone(),
                    namespace_inode: namespace.ino(),
                }),
            },
        )
        .unwrap();
        let guest_guard = crate::egress::EgressPolicy::DenyAll
            .guest_guard_script(&[])
            .unwrap();
        run_nft_in_namespace(&id, "test guard", &["-f", "-"], Some(&guest_guard)).unwrap();
        assert_eq!(
            runtime.observe_private_network(&id).unwrap(),
            namespace.ino()
        );
        run_nft_in_namespace(
            &id,
            "test rule mutation",
            &["-f", "-"],
            Some("insert rule inet sandproof_guard guest_out iifname \"tap0\" accept\n"),
        )
        .unwrap();
        assert!(matches!(
            runtime.observe_private_network(&id),
            Err(RuntimeError::IdentityMismatch("guest guard rules"))
        ));
        runtime
            .cleanup_private_network_with_gate(&id, None, None)
            .unwrap();
    }

    #[test]
    fn proc_stat_start_time_uses_field_22() {
        let stat = "123 (name with spaces) S 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 12345 20";
        assert_eq!(parse_proc_stat(stat).unwrap().start_time_ticks, 12345);
        assert!(parse_proc_stat("123 (bad stat)").is_err());
    }

    #[test]
    fn missing_kvm_is_reported_explicitly() {
        assert!(matches!(
            check_kvm(Path::new("/nonexistent-sandproof-kvm")),
            Err(RuntimeError::KvmUnavailable(_))
        ));
    }

    #[test]
    fn launch_gate_requires_explicit_release_and_eof_cannot_start_child() {
        let _serial = PROCESS_TEST_LOCK.lock().unwrap();
        let directory = tempfile::tempdir().unwrap();
        let marker = directory.path().join("started");
        let mut denied = Command::new("/bin/sh")
            .args([
                "-c",
                LAUNCH_GATE_SCRIPT,
                "sandproof-launch-gate",
                "/bin/sh",
                "-c",
            ])
            .arg("printf started > \"$1\"")
            .arg("jailer-test")
            .arg(&marker)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        drop(denied.stdin.take());
        assert!(!denied.wait().unwrap().success());
        assert!(!marker.exists());

        let mut released = Command::new("/bin/sh")
            .args([
                "-c",
                LAUNCH_GATE_SCRIPT,
                "sandproof-launch-gate",
                "/bin/sh",
                "-c",
            ])
            .arg("printf started > \"$1\"")
            .arg("jailer-test")
            .arg(&marker)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        released
            .stdin
            .take()
            .unwrap()
            .write_all(b"release\n")
            .unwrap();
        assert!(released.wait().unwrap().success());
        assert_eq!(fs::read(&marker).unwrap(), b"started");
    }

    #[test]
    fn workcheckpoint_kernel_verification_rejects_wrong_copy_even_at_the_right_length() {
        for (sha256, bytes) in [
            (
                WORKCHECKPOINT_LEGACY_KERNEL_SHA256,
                WORKCHECKPOINT_LEGACY_KERNEL_BYTES,
            ),
            WorkcheckpointKernel::MemcgStableV1.identity(),
        ] {
            let mut file = tempfile::tempfile().unwrap();
            file.write_all(b"wrong kernel").unwrap();
            assert!(matches!(
                verify_workcheckpoint_legacy_kernel(&mut file, sha256, bytes),
                Err(RuntimeError::IdentityMismatch(
                    "workcheckpoint kernel length"
                ))
            ));
            file.set_len(bytes).unwrap();
            assert!(matches!(
                verify_workcheckpoint_legacy_kernel(&mut file, sha256, bytes),
                Err(RuntimeError::IdentityMismatch(
                    "workcheckpoint kernel bytes"
                ))
            ));
        }
    }

    #[test]
    fn private_kernel_is_readonly_independent_and_preserves_the_cached_template() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("template");
        let destination = directory.path().join("vmlinux");
        fs::write(&source, b"immutable cached kernel").unwrap();
        fs::set_permissions(&source, fs::Permissions::from_mode(0o400)).unwrap();
        let original = fs::metadata(&source).unwrap();
        let uid = rustix::process::geteuid().as_raw();
        let gid = rustix::process::getegid().as_raw();

        copy_private_kernel(&source, &destination, uid, gid).unwrap();

        let copied = fs::metadata(&destination).unwrap();
        assert_eq!(copied.mode() & 0o7777, 0o400);
        assert_eq!((copied.uid(), copied.gid()), (uid, gid));
        assert_eq!(copied.nlink(), 1);
        assert_ne!(
            (copied.dev(), copied.ino()),
            (original.dev(), original.ino())
        );
        assert_eq!(fs::read(&destination).unwrap(), b"immutable cached kernel");
        let unchanged = fs::metadata(&source).unwrap();
        assert_eq!(unchanged.dev(), original.dev());
        assert_eq!(unchanged.ino(), original.ino());
        assert_eq!(unchanged.mode(), original.mode());
        assert_eq!(unchanged.uid(), original.uid());
        assert_eq!(unchanged.gid(), original.gid());
        assert_eq!(fs::read(&source).unwrap(), b"immutable cached kernel");
    }

    #[test]
    fn private_kernel_refuses_existing_files_same_inode_symlinks_and_nonfiles() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("template");
        let existing = directory.path().join("existing");
        let hardlink = directory.path().join("same-inode");
        let link = directory.path().join("link");
        let linked_source = directory.path().join("linked-source");
        let fresh = directory.path().join("fresh");
        fs::write(&source, b"cached kernel").unwrap();
        fs::set_permissions(&source, fs::Permissions::from_mode(0o400)).unwrap();
        fs::write(&existing, b"foreign bytes").unwrap();
        fs::hard_link(&source, &hardlink).unwrap();
        std::os::unix::fs::symlink(&existing, &link).unwrap();
        std::os::unix::fs::symlink(&source, &linked_source).unwrap();
        let uid = rustix::process::geteuid().as_raw();
        let gid = rustix::process::getegid().as_raw();
        for destination in [&existing, &hardlink, &link, &source] {
            assert!(copy_private_kernel(&source, destination, uid, gid).is_err());
        }
        for invalid_source in [&linked_source, directory.path()] {
            assert!(copy_private_kernel(invalid_source, &fresh, uid, gid).is_err());
            assert!(!fresh.exists());
        }
        assert_eq!(fs::read(&existing).unwrap(), b"foreign bytes");
        assert_eq!(fs::read(&source).unwrap(), b"cached kernel");
        assert_eq!(fs::metadata(&source).unwrap().mode() & 0o7777, 0o400);
        assert!(
            fs::symlink_metadata(&link)
                .unwrap()
                .file_type()
                .is_symlink()
        );
    }

    #[test]
    #[ignore = "requires root on isolated Linux to verify a distinct jailer guest uid/gid"]
    fn private_kernel_is_readable_after_the_exact_jailer_credentials_are_dropped() {
        use std::os::unix::process::CommandExt;

        assert_eq!(rustix::process::geteuid().as_raw(), 0);
        let directory = tempfile::tempdir().unwrap();
        // The test's executable needs traversal only; production has the
        // original jailer's chroot, not an exposed template parent.
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o711)).unwrap();
        let source = directory.path().join("template");
        let destination = directory.path().join("vmlinux");
        fs::write(&source, b"cached kernel").unwrap();
        fs::set_permissions(&source, fs::Permissions::from_mode(0o400)).unwrap();
        let original = fs::metadata(&source).unwrap();
        let uid = 3_100_000;
        let gid = 3_100_001;

        copy_private_kernel(&source, &destination, uid, gid).unwrap();

        let copied = fs::metadata(&destination).unwrap();
        assert_eq!((copied.uid(), copied.gid()), (uid, gid));
        assert_eq!(copied.mode() & 0o7777, 0o400);
        let result = Command::new("/bin/cat")
            .arg(&destination)
            .uid(uid)
            .gid(gid)
            .output()
            .unwrap();
        assert!(result.status.success());
        assert_eq!(result.stdout, b"cached kernel");
        let refused = Command::new("/bin/cat")
            .arg(&source)
            .uid(uid)
            .gid(gid)
            .output()
            .unwrap();
        assert!(!refused.status.success());
        assert_eq!(fs::metadata(&source).unwrap().uid(), original.uid());
        assert_eq!(fs::metadata(&source).unwrap().mode(), original.mode());
        assert_eq!(fs::read(&source).unwrap(), b"cached kernel");
    }

    #[test]
    fn private_kernel_ficlone_same_xfs_post_clone_and_cross_volume_fallback() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("template");
        let payload = b"vmlinux-reflink-kernel-image";
        fs::write(&source, payload).unwrap();
        fs::set_permissions(&source, fs::Permissions::from_mode(0o400)).unwrap();
        let original = fs::metadata(&source).unwrap();
        let uid = rustix::process::geteuid().as_raw();
        let gid = rustix::process::getegid().as_raw();

        // 1. Same-XFS mount check passes and ficlone succeeds -> skips io::copy and enforces 0400/ownership/integrity.
        let cloned_dest = directory.path().join("vmlinux-cloned");
        let cloned_file = copy_private_kernel_with(
            &source,
            &cloned_dest,
            uid,
            gid,
            |_, _| Ok(()),
            |output, input| {
                let mut src = input.try_clone().map_err(|_| Errno::IO)?;
                let mut dst = output.try_clone().map_err(|_| Errno::IO)?;
                io::copy(&mut src, &mut dst).map_err(|_| Errno::IO)?;
                Ok(())
            },
        )
        .unwrap();
        let cloned_meta = cloned_file.metadata().unwrap();
        let disk_meta = fs::symlink_metadata(&cloned_dest).unwrap();
        assert_eq!(cloned_meta.mode() & 0o7777, 0o400);
        assert_eq!(disk_meta.mode() & 0o7777, 0o400);
        assert_eq!((disk_meta.uid(), disk_meta.gid()), (uid, gid));
        assert_eq!(disk_meta.nlink(), 1);
        assert_eq!(disk_meta.len(), original.len());
        assert_eq!(
            (disk_meta.dev(), disk_meta.ino()),
            (cloned_meta.dev(), cloned_meta.ino())
        );
        assert_ne!(
            (disk_meta.dev(), disk_meta.ino()),
            (original.dev(), original.ino())
        );
        assert_eq!(fs::read(&cloned_dest).unwrap(), payload);

        // 2. Cross-mount / non-XFS check fails -> skips ficlone and falls back to io::copy.
        let cross_mount_dest = directory.path().join("vmlinux-cross-mount");
        copy_private_kernel_with(
            &source,
            &cross_mount_dest,
            uid,
            gid,
            |_, _| Err(RuntimeError::IdentityMismatch("different mount")),
            |_, _| panic!("ficlone must not be called when same-XFS mount check fails"),
        )
        .unwrap();
        let cross_meta = fs::symlink_metadata(&cross_mount_dest).unwrap();
        assert_eq!(cross_meta.mode() & 0o7777, 0o400);
        assert_eq!((cross_meta.uid(), cross_meta.gid()), (uid, gid));
        assert_eq!(cross_meta.nlink(), 1);
        assert_eq!(fs::read(&cross_mount_dest).unwrap(), payload);

        // 3. Same-XFS mount check passes, but ioctl_ficlone returns XDEV/OPNOTSUPP/INVAL/NOSYS -> falls back to io::copy.
        for (idx, errno) in [Errno::XDEV, Errno::OPNOTSUPP, Errno::INVAL, Errno::NOSYS]
            .into_iter()
            .enumerate()
        {
            let fallback_dest = directory.path().join(format!("vmlinux-fallback-{idx}"));
            copy_private_kernel_with(
                &source,
                &fallback_dest,
                uid,
                gid,
                |_, _| Ok(()),
                |_, _| Err(errno),
            )
            .unwrap();
            let fb_meta = fs::symlink_metadata(&fallback_dest).unwrap();
            assert_eq!(fb_meta.mode() & 0o7777, 0o400);
            assert_eq!((fb_meta.uid(), fb_meta.gid()), (uid, gid));
            assert_eq!(fb_meta.nlink(), 1);
            assert_eq!(fs::read(&fallback_dest).unwrap(), payload);
        }
    }

    #[test]
    fn private_kernel_ficlone_rejects_non_fallback_errors_and_integrity_drift() {
        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("template");
        let payload = b"vmlinux-reflink-kernel-image";
        fs::write(&source, payload).unwrap();
        fs::set_permissions(&source, fs::Permissions::from_mode(0o400)).unwrap();
        let uid = rustix::process::geteuid().as_raw();
        let gid = rustix::process::getegid().as_raw();

        // 1. Non-fallback ficlone error (e.g. ENOSPC) fails closed without io::copy fallback.
        let nospc_dest = directory.path().join("vmlinux-nospc");
        assert!(matches!(
            copy_private_kernel_with(
                &source,
                &nospc_dest,
                uid,
                gid,
                |_, _| Ok(()),
                |_, _| Err(Errno::NOSPC),
            ),
            Err(RuntimeError::Io(_))
        ));

        // 2. Post-clone length mismatch is rejected by integrity verification.
        let truncated_dest = directory.path().join("vmlinux-truncated");
        assert!(matches!(
            copy_private_kernel_with(
                &source,
                &truncated_dest,
                uid,
                gid,
                |_, _| Ok(()),
                |output, _| {
                    let mut dst = output.try_clone().map_err(|_| Errno::IO)?;
                    dst.write_all(b"short").map_err(|_| Errno::IO)?;
                    Ok(())
                },
            ),
            Err(RuntimeError::IdentityMismatch("kernel length changed"))
        ));

        // 3. Source FileStamp change during fallback io::copy is rejected by integrity verification.
        let mutable_source = directory.path().join("mutable-template");
        fs::write(&mutable_source, payload).unwrap();
        let mutated_dest = directory.path().join("vmlinux-mutated-source");
        assert!(matches!(
            copy_private_kernel_with(
                &mutable_source,
                &mutated_dest,
                uid,
                gid,
                |_, _| Ok(()),
                |_, _| {
                    fs::set_permissions(&mutable_source, fs::Permissions::from_mode(0o444))
                        .map_err(|_| Errno::IO)?;
                    Err(Errno::XDEV)
                },
            ),
            Err(RuntimeError::IdentityMismatch("kernel length changed"))
        ));
    }

    #[test]
    fn cold_disk_clones_keep_template_and_sibling_writes_independent() {
        use std::io::{Seek, SeekFrom};
        use std::os::unix::fs::FileExt;

        let directory = tempfile::tempdir().unwrap();
        let template = directory.path().join("template");
        let mut file = File::create(&template).unwrap();
        let offset = 1024 * 1024 + 7;
        file.seek(SeekFrom::Start(offset)).unwrap();
        file.write_all(b"original").unwrap();
        file.set_len(2 * 1024 * 1024 + 13).unwrap();
        file.sync_all().unwrap();
        drop(file);
        fs::set_permissions(&template, fs::Permissions::from_mode(0o444)).unwrap();

        let source = File::open(&template).unwrap();
        let original = source.metadata().unwrap();
        let mut paths = Vec::new();
        let uid = rustix::process::geteuid();
        let gid = rustix::process::getegid();
        for name in ["first", "second"] {
            let root = directory.path().join(name);
            fs::create_dir(&root).unwrap();
            clone_private_disk(&source, &File::open(&root).unwrap(), uid, gid).unwrap();
            let path = root.join("rootfs.ext4");
            let clone = path.metadata().unwrap();
            assert_ne!(clone.ino(), original.ino());
            assert_eq!(clone.len(), original.len());
            assert_eq!((clone.uid(), clone.gid()), (uid.as_raw(), gid.as_raw()));
            assert_eq!(clone.mode() & 0o7777, 0o600);
            assert_eq!(fs::read(&path).unwrap(), fs::read(&template).unwrap());
            paths.push(path);
        }
        assert_ne!(
            paths[0].metadata().unwrap().ino(),
            paths[1].metadata().unwrap().ino()
        );
        for (path, bytes) in paths.iter().zip([b"first VM", b"secondVM"]) {
            let mut private = OpenOptions::new().write(true).open(path).unwrap();
            private.seek(SeekFrom::Start(offset)).unwrap();
            private.write_all(bytes).unwrap();
        }
        let written_bytes = |path: &Path| {
            let mut bytes = [0; 8];
            File::open(path)
                .unwrap()
                .read_exact_at(&mut bytes, offset)
                .unwrap();
            bytes
        };
        assert_eq!(written_bytes(&paths[0]), *b"first VM");
        assert_eq!(written_bytes(&paths[1]), *b"secondVM");
        assert_eq!(written_bytes(&template), *b"original");
        assert_eq!(template.metadata().unwrap().mode() & 0o7777, 0o444);
    }

    #[test]
    fn cold_disk_clone_failure_retains_original_destination_for_cleanup() {
        let directory = tempfile::tempdir().unwrap();
        let root = File::open(directory.path()).unwrap();
        let template = directory.path().join("template");
        fs::write(&template, b"group-writable source").unwrap();
        fs::set_permissions(&template, fs::Permissions::from_mode(0o660)).unwrap();
        let source = File::open(&template).unwrap();
        let target = directory.path().join("rootfs.ext4");
        let uid = rustix::process::geteuid();
        let gid = rustix::process::getegid();
        assert!(matches!(
            clone_private_disk(&source, &root, uid, gid),
            Err(RuntimeError::IdentityMismatch(_))
        ));
        let partial = target.metadata().unwrap();
        assert_eq!(partial.len(), 0);
        assert!(matches!(
            clone_private_disk(&source, &root, uid, gid),
            Err(RuntimeError::Io(error)) if error.kind() == io::ErrorKind::AlreadyExists
        ));
        assert_eq!(target.metadata().unwrap().ino(), partial.ino());
        fs::remove_file(&target).unwrap();

        std::os::unix::fs::symlink(&template, &target).unwrap();
        assert!(matches!(
            clone_private_disk(&source, &root, uid, gid),
            Err(RuntimeError::Io(error)) if error.kind() == io::ErrorKind::AlreadyExists
        ));
        assert!(target.symlink_metadata().unwrap().is_symlink());
        assert_eq!(fs::read(template).unwrap(), b"group-writable source");
    }
}

#[cfg(test)]
mod console_policy_tests {
    use super::*;

    #[test]
    fn explicit_discard_creates_no_console_file_and_drops_both_streams() {
        let _serial = PROCESS_TEST_LOCK.lock().unwrap();
        let directory = tempfile::tempdir().unwrap();
        let (stdout, stderr) =
            console_output(directory.path(), Some(ConsolePolicy::Discard)).unwrap();
        let status = Command::new("/bin/sh")
            .args(["-c", "printf stdout; printf stderr >&2"])
            .stdout(stdout)
            .stderr(stderr)
            .status()
            .unwrap();
        assert!(status.success());
        assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 0);
    }

    #[test]
    fn legacy_file_logging_is_preserved_without_an_explicit_policy() {
        let _serial = PROCESS_TEST_LOCK.lock().unwrap();
        let directory = tempfile::tempdir().unwrap();
        let (stdout, stderr) = console_output(directory.path(), None).unwrap();
        let status = Command::new("/bin/sh")
            .args(["-c", "printf stdout; printf stderr >&2"])
            .stdout(stdout)
            .stderr(stderr)
            .status()
            .unwrap();
        assert!(status.success());
        let path = directory.path().join("console.log");
        assert_eq!(fs::read(&path).unwrap(), b"stdoutstderr");
        assert_eq!(fs::metadata(path).unwrap().mode() & 0o777, 0o600);
    }

    #[test]
    fn console_policy_has_no_implicit_retained_tail_or_unbounded_alias() {
        assert_eq!(
            serde_json::from_str::<ConsolePolicy>("\"discard\"").unwrap(),
            ConsolePolicy::Discard
        );
        assert!(serde_json::from_str::<ConsolePolicy>("\"file\"").is_err());
        assert!(serde_json::from_str::<ConsolePolicy>("\"bounded_tail\"").is_err());
    }
}

#[cfg(test)]
mod p3_cleanup_tests {
    use super::*;

    #[test]
    fn has_private_netns_and_read_record_without_claim_dir_sync() {
        let dir = tempfile::tempdir().unwrap();
        let id = "vm-p3-read";
        let claim = dir.path().join(".claims").join(id);
        fs::create_dir_all(&claim).unwrap();
        let record = ProcessRecord {
            resource_id: id.into(),
            pid: 12345,
            start_time_ticks: 67890,
            boot_id: "11111111-2222-4333-8444-555555555555".into(),
            launch_cpu_domain: vec![0],
            jail: None,
            cgroup: None,
            network: None,
        };
        write_new_record(&claim.join("record.json"), &record).unwrap();

        let base_cfg = RuntimeConfig {
            workcheckpoint_legacy_mmio: false,
            workcheckpoint_kernel: None,
            guest_instance_id: "guest".into(),
            console_policy: Some(ConsolePolicy::Discard),
            host_slot: None,
            jailer: PathBuf::from("/usr/bin/true"),
            firecracker: PathBuf::from("/usr/bin/firecracker"),
            chroot_base: dir.path().to_path_buf(),
            kernel: PathBuf::new(),
            rootfs: PathBuf::new(),
            vm_uid: 10001,
            vm_gid: 10001,
            vcpu_count: 1,
            memory_mib: 128,
            host_resources: None,
            private_netns: None,
            access_token_hash: None,
        };
        let rt_no_net = Runtime {
            config: base_cfg.clone(),
        };
        assert!(!rt_no_net.has_private_netns());
        assert_eq!(rt_no_net.read_record(id).unwrap(), record);

        let rt_net = Runtime {
            config: RuntimeConfig {
                private_netns: Some(PathBuf::from(format!("/run/netns/{id}"))),
                ..base_cfg
            },
        };
        assert!(rt_net.has_private_netns());
    }

    #[test]
    fn read_record_rejects_symlink_loose_mode_and_oversized_record() {
        use std::os::unix::fs::{OpenOptionsExt, PermissionsExt, symlink};
        let dir = tempfile::tempdir().unwrap();
        let id = "vm-m2-record";
        let claim = dir.path().join(".claims").join(id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claim)
            .unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/firecracker"),
                chroot_base: dir.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: None,
                access_token_hash: None,
            },
        };
        let target = dir.path().join("external-record.json");
        let record = ProcessRecord {
            resource_id: id.into(),
            pid: 12345,
            start_time_ticks: 67890,
            boot_id: "11111111-2222-4333-8444-555555555555".into(),
            launch_cpu_domain: vec![0],
            jail: None,
            cgroup: None,
            network: None,
        };
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&target)
            .unwrap()
            .write_all(&serde_json::to_vec(&record).unwrap())
            .unwrap();
        let record_path = claim.join("record.json");
        symlink(&target, &record_path).unwrap();
        assert!(
            runtime.read_record(id).is_err(),
            "read_record must reject symlinked record.json"
        );
        fs::remove_file(&record_path).unwrap();

        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&record_path)
            .unwrap()
            .write_all(&serde_json::to_vec(&record).unwrap())
            .unwrap();
        fs::set_permissions(&record_path, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(
            runtime.read_record(id).is_err(),
            "read_record must reject group/other readable 0644 record.json"
        );

        fs::set_permissions(&record_path, fs::Permissions::from_mode(0o600)).unwrap();
        let huge = fs::OpenOptions::new()
            .write(true)
            .truncate(true)
            .open(&record_path)
            .unwrap();
        huge.set_len(MAX_CLAIM_RECORD_BYTES + 1).unwrap();
        assert!(
            runtime.read_record(id).is_err(),
            "read_record must reject oversized record.json"
        );
    }

    #[test]
    fn netns_has_processes_via_proc_detects_non_main_thread_and_open_fd() {
        let proc_root = tempfile::tempdir().unwrap();
        let task_main = proc_root.path().join("123/task/123");
        let task_worker = proc_root.path().join("123/task/124");
        fs::create_dir_all(proc_root.path().join("123/ns")).unwrap();
        fs::create_dir_all(task_main.join("ns")).unwrap();
        fs::create_dir_all(task_main.join("fd")).unwrap();
        fs::create_dir_all(task_worker.join("ns")).unwrap();
        fs::create_dir_all(task_worker.join("fd")).unwrap();

        fs::write(proc_root.path().join("123/ns/net"), b"host-net").unwrap();
        fs::write(task_main.join("ns/net"), b"host-net").unwrap();
        let target_ns = proc_root.path().join("target-netns");
        fs::write(&target_ns, b"target-netns").unwrap();
        let target_meta = fs::metadata(&target_ns).unwrap();
        let dev = target_meta.dev();
        let ino = target_meta.ino();

        // Non-main thread holding target namespace in ns/net must be detected.
        fs::hard_link(&target_ns, task_worker.join("ns/net")).unwrap();
        assert_eq!(
            netns_has_processes_via_proc_at(proc_root.path(), dev, ino),
            Some(true),
            "non-main thread ns/net must be detected"
        );

        // Move target namespace to an open fd in the non-main thread.
        fs::rename(task_worker.join("ns/net"), task_worker.join("fd/7")).unwrap();
        assert_eq!(
            netns_has_processes_via_proc_at(proc_root.path(), dev, ino),
            Some(true),
            "open netns fd in task/<tid>/fd/* must be detected"
        );

        // Once closed, namespace is clear.
        fs::remove_file(task_worker.join("fd/7")).unwrap();
        assert_eq!(
            netns_has_processes_via_proc_at(proc_root.path(), dev, ino),
            Some(false)
        );

        // Symlinked fd (e.g. bind-mounted /run/netns/<id> target) must also be detected.
        std::os::unix::fs::symlink(&target_ns, task_worker.join("fd/8")).unwrap();
        assert_eq!(
            netns_has_processes_via_proc_at(proc_root.path(), dev, ino),
            Some(true),
            "symlinked open netns fd (bind-mount path) must be detected"
        );
        fs::remove_file(task_worker.join("fd/8")).unwrap();
        assert_eq!(
            netns_has_processes_via_proc_at(proc_root.path(), dev, ino),
            Some(false)
        );

        // Unreadable/non-dir fd table returns None (unknown).
        fs::remove_dir(task_worker.join("fd")).unwrap();
        fs::write(task_worker.join("fd"), b"unreadable").unwrap();
        assert_eq!(
            netns_has_processes_via_proc_at(proc_root.path(), dev, ino),
            None
        );
    }

    #[test]
    fn verified_process_cmdline_race_and_esrch_handling() {
        let rec = ProcessRecord {
            resource_id: "vm-esrch".into(),
            pid: 9999,
            start_time_ticks: 77,
            boot_id: "11111111-2222-4333-8444-555555555555".into(),
            launch_cpu_domain: vec![0],
            jail: None,
            cgroup: None,
            network: None,
        };
        assert!(proc_entry_gone(&io::Error::from_raw_os_error(
            rustix::io::Errno::SRCH.raw_os_error(),
        )));
        assert!(proc_entry_gone(&io::Error::from(io::ErrorKind::NotFound)));

        // ESRCH on cmdline read -> exited (Ok(false)).
        assert!(
            !verify_cmdline_or_recheck(
                &rec,
                77,
                b'S',
                |_| unreachable!(),
                |_| Err(io::Error::from_raw_os_error(
                    rustix::io::Errno::SRCH.raw_os_error(),
                )),
            )
            .unwrap()
        );

        // Empty cmdline during exit race -> re-verifies read_proc and sees exit -> Ok(false).
        assert!(
            !verify_cmdline_or_recheck(&rec, 77, b'S', |_| Ok(None), |_| Ok(Vec::new())).unwrap()
        );

        // Empty cmdline when read_proc re-verify sees zombie -> Ok(false).
        assert!(
            !verify_cmdline_or_recheck(
                &rec,
                77,
                b'S',
                |_| {
                    Ok(Some(ProcStatus {
                        state: 'Z',
                        start_time_ticks: 77,
                    }))
                },
                |_| Ok(Vec::new()),
            )
            .unwrap()
        );

        // Live non-zombie process with wrong cmdline -> IdentityMismatch error.
        assert!(
            verify_cmdline_or_recheck(
                &rec,
                77,
                b'S',
                |_| {
                    Ok(Some(ProcStatus {
                        state: 'S',
                        start_time_ticks: 77,
                    }))
                },
                |_| Ok(b"firecracker\0--id=other\0".to_vec()),
            )
            .is_err()
        );
    }

    #[test]
    fn prewarmed_network_handoff_validation_rejects_malformed_inputs() {
        let valid = PrewarmedNetworkHandoff {
            source_netns: "sp-prewarm-slot-01".into(),
            expected_inode: 12345,
            expected_device: 42,
        };
        assert!(valid.validate().is_ok());

        for bad in [
            PrewarmedNetworkHandoff {
                source_netns: "other-slot-01".into(),
                expected_inode: 12345,
                expected_device: 42,
            },
            PrewarmedNetworkHandoff {
                source_netns: "sp-prewarm-".into(),
                expected_inode: 12345,
                expected_device: 42,
            },
            PrewarmedNetworkHandoff {
                source_netns: "sp-prewarm-../escape".into(),
                expected_inode: 12345,
                expected_device: 42,
            },
            PrewarmedNetworkHandoff {
                source_netns: "sp-prewarm-a/b".into(),
                expected_inode: 12345,
                expected_device: 42,
            },
            PrewarmedNetworkHandoff {
                source_netns: "sp-prewarm-a..b".into(),
                expected_inode: 12345,
                expected_device: 42,
            },
            PrewarmedNetworkHandoff {
                source_netns: "sp-prewarm-bad_underscore".into(),
                expected_inode: 12345,
                expected_device: 42,
            },
            PrewarmedNetworkHandoff {
                source_netns: "sp-prewarm-slot-01".into(),
                expected_inode: 0,
                expected_device: 42,
            },
        ] {
            assert!(
                bad.validate().is_err(),
                "expected invalid handoff to be rejected: {bad:?}"
            );
        }
    }

    #[test]
    #[allow(
        clippy::too_many_lines,
        reason = "covers bad handoff, existing target, missing source, bound mismatch, and umount rollback"
    )]
    fn adopt_prewarmed_network_error_and_rollback_paths() {
        let dir = tempfile::tempdir().unwrap();
        let netns_root = dir.path().join("netns");
        let claim = dir.path().join("claim");
        fs::create_dir_all(&netns_root).unwrap();
        fs::create_dir_all(&claim).unwrap();

        let id = "vm-adopt-1";
        let target_ns = netns_root.join(id);
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/firecracker"),
                chroot_base: dir.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: Some(target_ns.clone()),
                access_token_hash: None,
            },
        };
        let uid = rustix::process::geteuid().as_raw();
        let allow_path = |_: &Path| Ok(());
        let noop_ok = |_: &Path| Ok(());
        let noop_bind = |_: &Path, _: &Path| Ok(());
        let fail_umount = |_: &Path| -> Result<(), RuntimeError> {
            Err(RuntimeError::HostCommand {
                operation: "umount prewarmed namespace",
                stderr: "injected umount failure".into(),
            })
        };

        let write_prepare_intent = |claim_dir: &Path| {
            let prepare = prepare_intent::PrepareIntent {
                version: prepare_intent::PREPARE_INTENT_VERSION,
                resource_id: id.into(),
                host_slot: None,
                jail: jail::JailIntent {
                    version: 1,
                    resource_id: id.into(),
                    vm_uid: 10001,
                    vm_gid: 10001,
                    host_slot: None,
                    parent: jail::DirectoryIdentity {
                        device: 1,
                        inode: 1,
                        birth_seconds: 0,
                        birth_nanoseconds: 0,
                    },
                },
                cgroup: None,
                private_netns: true,
                prewarm_shell_id: None,
                restore: None,
            };
            write_new_record(
                &claim_dir.join(prepare_intent::PREPARE_INTENT_FILE),
                &prepare,
            )
            .unwrap();
        };

        // 1. Bad handoff rejected before anything runs.
        let bad_handoff = PrewarmedNetworkHandoff {
            source_netns: "bad-prefix".into(),
            expected_inode: 1,
            expected_device: 1,
        };
        assert!(
            runtime
                .adopt_prewarmed_network(id, &claim, &bad_handoff)
                .is_err()
        );

        // 2. Already-existing target netns returns AlreadyClaimed.
        fs::write(&target_ns, b"existing").unwrap();
        let valid_handoff = PrewarmedNetworkHandoff {
            source_netns: "sp-prewarm-slot-1".into(),
            expected_inode: 1,
            expected_device: 1,
        };
        assert!(matches!(
            runtime.adopt_prewarmed_network_with(
                &netns_root,
                &target_ns,
                id,
                &claim,
                &valid_handoff,
                uid,
                allow_path,
                noop_bind,
                noop_ok,
            ),
            Err(RuntimeError::AlreadyClaimed)
        ));
        fs::remove_file(&target_ns).unwrap();

        // 3. Missing prepare-intent.json fails without creating target.
        let claim_no_intent = dir.path().join("claim-no-intent");
        fs::create_dir_all(&claim_no_intent).unwrap();
        assert!(
            runtime
                .adopt_prewarmed_network_with(
                    &netns_root,
                    &target_ns,
                    id,
                    &claim_no_intent,
                    &valid_handoff,
                    uid,
                    allow_path,
                    noop_bind,
                    noop_ok,
                )
                .is_err()
        );
        assert!(!target_ns.exists());

        // 3b. Missing source netns fails without creating target.
        let claim_missing = dir.path().join("claim-missing");
        fs::create_dir_all(&claim_missing).unwrap();
        write_prepare_intent(&claim_missing);
        assert!(
            runtime
                .adopt_prewarmed_network_with(
                    &netns_root,
                    &target_ns,
                    id,
                    &claim_missing,
                    &valid_handoff,
                    uid,
                    allow_path,
                    noop_bind,
                    noop_ok,
                )
                .is_err()
        );
        assert!(!target_ns.exists());

        // 4. Bound inode mismatch triggers rollback of target_ns and returns Err.
        let source_ns = netns_root.join("sp-prewarm-slot-1");
        fs::write(&source_ns, b"ns").unwrap();
        let source_meta = fs::symlink_metadata(&source_ns).unwrap();
        let handoff = PrewarmedNetworkHandoff {
            source_netns: "sp-prewarm-slot-1".into(),
            expected_inode: source_meta.ino(),
            expected_device: source_meta.dev(),
        };
        let claim_mismatch = dir.path().join("claim-mismatch");
        fs::create_dir_all(&claim_mismatch).unwrap();
        write_prepare_intent(&claim_mismatch);
        assert!(matches!(
            runtime.adopt_prewarmed_network_with(
                &netns_root,
                &target_ns,
                id,
                &claim_mismatch,
                &handoff,
                uid,
                allow_path,
                noop_bind,
                noop_ok,
            ),
            Err(RuntimeError::IdentityMismatch(
                "bound prewarmed network namespace mismatch"
            ))
        ));
        assert!(!target_ns.exists(), "rollback must unlink target_ns");

        // 5. Failing umount(source_path) rolls back target_ns and returns Err.
        // Simulate bind mounting by cloning source inode onto target_ns via hard link.
        let link_bind = |src: &Path, dst: &Path| -> Result<(), RuntimeError> {
            fs::remove_file(dst)?;
            fs::hard_link(src, dst)?;
            Ok(())
        };
        let claim_umount = dir.path().join("claim-umount");
        fs::create_dir_all(&claim_umount).unwrap();
        write_prepare_intent(&claim_umount);
        assert!(matches!(
            runtime.adopt_prewarmed_network_with(
                &netns_root,
                &target_ns,
                id,
                &claim_umount,
                &handoff,
                uid,
                allow_path,
                link_bind,
                fail_umount,
            ),
            Err(RuntimeError::HostCommand {
                operation: "umount prewarmed namespace",
                ..
            })
        ));
        assert!(
            !target_ns.exists(),
            "rollback must unlink target_ns on umount failure"
        );

        // 6. Successful adoption returns NetworkRecord and removes <chroot_base>/.prewarm/<source_netns> immediately.
        let prewarm_dir = dir.path().join(".prewarm").join("sp-prewarm-slot-1");
        fs::create_dir_all(&prewarm_dir).unwrap();
        fs::set_permissions(&prewarm_dir, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(prewarm_dir.join("meta.json"), b"{}").unwrap();
        let claim_ok = dir.path().join("claim-ok");
        fs::create_dir_all(&claim_ok).unwrap();
        write_prepare_intent(&claim_ok);
        let net_record = runtime
            .adopt_prewarmed_network_with(
                &netns_root,
                &target_ns,
                id,
                &claim_ok,
                &handoff,
                uid,
                allow_path,
                link_bind,
                noop_ok,
            )
            .unwrap();
        assert_eq!(net_record.resource_id, id);
        assert_eq!(net_record.namespace_inode, source_meta.ino());
        assert_eq!(net_record.namespace_device, Some(source_meta.dev()));
        assert!(!source_ns.exists());
        assert!(
            !prewarm_dir.exists(),
            "adopted prewarm shell directory must be removed immediately"
        );
    }

    #[test]
    fn netns_empty_via_o1_cgroup_guard_falls_back_without_gate_or_slot() {
        let dir = tempfile::tempdir().unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: PathBuf::from("/usr/bin/true"),
                firecracker: PathBuf::from("/usr/bin/firecracker"),
                chroot_base: dir.path().to_path_buf(),
                kernel: PathBuf::new(),
                rootfs: PathBuf::new(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: None,
                access_token_hash: None,
            },
        };
        assert!(
            !runtime
                .netns_empty_via_o1_cgroup_guard("vm-test-1", None, None)
                .unwrap()
        );
    }

    #[test]
    fn raise_tap_args_sets_fixed_host_mac_atomically_with_up() {
        assert_eq!(HOST_TAP_MAC, "06:00:ac:10:00:01");
        assert_eq!(
            raise_tap_args("vm-test-1"),
            [
                "netns",
                "exec",
                "vm-test-1",
                "/usr/bin/ip",
                "link",
                "set",
                "dev",
                "tap0",
                "address",
                "06:00:ac:10:00:01",
                "up",
            ]
        );
    }

    #[test]
    fn adopt_or_fallback_private_network_only_falls_back_on_clean_rollback() {
        let mut fallback_called = false;
        let record = adopt_or_fallback_private_network(
            Err(RuntimeError::IdentityMismatch("stale prewarm")),
            || Ok(false),
            || {
                fallback_called = true;
                Ok(NetworkRecord {
                    resource_id: "vm-fb-1".into(),
                    namespace_inode: 42,
                    namespace_device: Some(7),
                })
            },
        )
        .unwrap();
        assert!(fallback_called);
        assert_eq!(record.resource_id, "vm-fb-1");

        let mut dirty_fallback_called = false;
        let err = adopt_or_fallback_private_network(
            Err(RuntimeError::IdentityMismatch("dirty prewarm")),
            || Ok(true),
            || {
                dirty_fallback_called = true;
                Err(RuntimeError::AlreadyClaimed)
            },
        )
        .unwrap_err();
        assert!(!dirty_fallback_called);
        assert!(matches!(
            err,
            RuntimeError::IdentityMismatch("dirty prewarm")
        ));
    }
}

fn adopt_or_fallback_private_network(
    adopt_result: Result<NetworkRecord, RuntimeError>,
    namespace_present: impl FnOnce() -> Result<bool, RuntimeError>,
    fallback: impl FnOnce() -> Result<NetworkRecord, RuntimeError>,
) -> Result<NetworkRecord, RuntimeError> {
    match adopt_result {
        Ok(record) => Ok(record),
        Err(adopt_err) => {
            if namespace_present()? {
                Err(adopt_err)
            } else {
                fallback()
            }
        }
    }
}

fn raise_tap_args(id: &str) -> [&str; 11] {
    [
        "netns",
        "exec",
        id,
        "/usr/bin/ip",
        "link",
        "set",
        "dev",
        "tap0",
        "address",
        HOST_TAP_MAC,
        "up",
    ]
}

#[cfg(test)]
#[path = "source_identity_tests.rs"]
mod source_identity_tests;
