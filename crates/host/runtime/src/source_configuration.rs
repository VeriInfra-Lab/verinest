//! Independent, nonmutating facts for the original accepted source work.
//! The node still checks the registered epoch/template and constructs the
//! compatibility profile; these bytes are neither admission nor Stop rights.
use super::{OriginalVmSource, Runtime, RuntimeError, RuntimeProcessIdentity, error};
use crate::RuntimeConfig;
use crate::snapshot_store::{FileStamp, ImmutableFileKey, matches_entry};
use rustix::fs::{self, Mode, OFlags};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{
    collections::HashMap,
    ffi::OsStr,
    fs::{File, Metadata},
    io::{self, Read},
    os::unix::fs::MetadataExt,
    sync::{Mutex, OnceLock},
};

#[derive(Clone, Copy, Debug)]
pub struct SourceConfigurationLimits {
    pub executable_bytes: u64,
    pub kernel_bytes: u64,
    pub disk_bytes: u64,
    pub configuration_bytes: usize,
}

/// Actual read-time facts only. Private construction does not prove a future
/// live source, CPU compatibility or a successful persistent registration.
pub struct OriginalConfigurationObservation {
    resource_id: String,
    source: RuntimeProcessIdentity,
    configuration: Vec<u8>,
    executable_sha256: [u8; 32],
    kernel_sha256: [u8; 32],
    kernel_bytes: u64,
    disk_bytes: u64,
}

impl OriginalConfigurationObservation {
    #[must_use]
    pub fn resource_id(&self) -> &str {
        &self.resource_id
    }
    #[must_use]
    pub fn source(&self) -> &RuntimeProcessIdentity {
        &self.source
    }
    #[must_use]
    pub fn configuration(&self) -> &[u8] {
        &self.configuration
    }
    #[must_use]
    pub fn executable_sha256(&self) -> &[u8; 32] {
        &self.executable_sha256
    }
    #[must_use]
    pub fn kernel_sha256(&self) -> &[u8; 32] {
        &self.kernel_sha256
    }
    #[must_use]
    pub fn kernel_bytes(&self) -> u64 {
        self.kernel_bytes
    }
    #[must_use]
    pub fn disk_bytes(&self) -> u64 {
        self.disk_bytes
    }
}

#[derive(Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct InstanceInfo {
    app_name: String,
    id: String,
    state: String,
    vmm_version: String,
}

fn limits_valid(limits: SourceConfigurationLimits) -> bool {
    (1..=64 * 1024 * 1024).contains(&limits.executable_bytes)
        && (1..=256 * 1024 * 1024).contains(&limits.kernel_bytes)
        && (1..=i64::MAX as u64).contains(&limits.disk_bytes)
        && (1..=1024 * 1024).contains(&limits.configuration_bytes)
}

fn instance(bytes: &[u8], id: &str) -> Result<InstanceInfo, RuntimeError> {
    let info: InstanceInfo = serde_json::from_slice(bytes)?;
    if info.id != id
        || info.app_name != "Firecracker"
        || info.vmm_version != "1.16.1"
        || !matches!(info.state.as_str(), "Running" | "Paused")
    {
        return Err(error("original source instance/version/state differs"));
    }
    Ok(info)
}

fn executable(pid: u32) -> Result<File, RuntimeError> {
    // This one kernel-owned magic link intentionally selects the actual
    // executing inode, not the current configured executable pathname.
    Ok(File::from(
        fs::open(
            format!("/proc/{pid}/exe").as_str(),
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NONBLOCK,
            Mode::empty(),
        )
        .map_err(io::Error::from)?,
    ))
}

fn original_file(original: &OriginalVmSource, name: &str) -> Result<File, RuntimeError> {
    let file = File::from(
        fs::openat(
            &original.root,
            name,
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NONBLOCK | OFlags::NOFOLLOW,
            Mode::empty(),
        )
        .map_err(io::Error::from)?,
    );
    matches_entry(&original.root, OsStr::new(name), &file)?;
    Ok(file)
}

struct BoundedDigestCache {
    entries: HashMap<ImmutableFileKey, [u8; 32]>,
    order: std::collections::VecDeque<ImmutableFileKey>,
    capacity: usize,
}

impl BoundedDigestCache {
    fn new(capacity: usize) -> Self {
        Self {
            entries: HashMap::with_capacity(capacity.min(64)),
            order: std::collections::VecDeque::with_capacity(capacity.min(64)),
            capacity: capacity.max(1),
        }
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn get(&mut self, key: &ImmutableFileKey) -> Option<[u8; 32]> {
        let digest = self.entries.get(key).copied()?;
        if self.order.back() != Some(key) {
            if let Some(pos) = self.order.iter().position(|k| k == key) {
                self.order.remove(pos);
            }
            self.order.push_back(*key);
        }
        Some(digest)
    }

    fn insert(&mut self, key: ImmutableFileKey, digest: [u8; 32]) {
        if let std::collections::hash_map::Entry::Occupied(mut entry) = self.entries.entry(key) {
            entry.insert(digest);
            if self.order.back() != Some(&key) {
                if let Some(pos) = self.order.iter().position(|k| k == &key) {
                    self.order.remove(pos);
                }
                self.order.push_back(key);
            }
            return;
        }
        while self.entries.len() >= self.capacity {
            if let Some(oldest) = self.order.pop_front() {
                self.entries.remove(&oldest);
            } else {
                break;
            }
        }
        self.order.push_back(key);
        self.entries.insert(key, digest);
    }
}

const SOURCE_DIGEST_CACHE_CAPACITY: usize = 64;

fn readonly_root_digest_cache() -> &'static Mutex<BoundedDigestCache> {
    static CACHE: OnceLock<Mutex<BoundedDigestCache>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY)))
}

#[cfg(test)]
fn is_cache_eligible(uid: u32, mode: u32, allow_owner_write_executable: bool) -> bool {
    is_cache_eligible_for_owner(uid, 0, mode, allow_owner_write_executable)
}

fn is_cache_eligible_for_owner(
    uid: u32,
    required_uid: u32,
    mode: u32,
    allow_owner_write_executable: bool,
) -> bool {
    if allow_owner_write_executable {
        uid == required_uid && (mode & 0o022) == 0 && (mode & 0o111) != 0
    } else {
        uid == required_uid && (mode & 0o222) == 0
    }
}

/// Shared immutable read-only kernel check accepting either:
/// - `required_uid:0 0o444` (host `bootstrap/kernel` hardlinked across all VM slots), or
/// - `required_uid:vm_gid 0o440` (per-group read-only kernel).
fn is_shared_readonly_kernel_metadata(metadata: &Metadata, required_uid: u32, vm_gid: u32) -> bool {
    let mode = metadata.mode() & 0o7777;
    metadata.uid() == required_uid
        && ((metadata.gid() == 0 && mode == 0o444) || (metadata.gid() == vm_gid && mode == 0o440))
}

fn kernel_nlink_allowed(metadata: &Metadata, required_uid: u32) -> bool {
    let mode = metadata.mode() & 0o7777;
    if metadata.uid() == required_uid && matches!(mode, 0o440 | 0o444) {
        metadata.nlink() >= 1
    } else {
        metadata.nlink() == 1
    }
}

fn lookup_cached_readonly_digest(
    file: &File,
    maximum: u64,
    required_uid: u32,
) -> Option<(FileStamp, [u8; 32])> {
    let metadata = file.metadata().ok()?;
    if !metadata.is_file()
        || !kernel_nlink_allowed(&metadata, required_uid)
        || metadata.len() == 0
        || metadata.len() > maximum
        || !is_cache_eligible_for_owner(metadata.uid(), required_uid, metadata.mode(), false)
    {
        return None;
    }
    let stamp = FileStamp::from_metadata(&metadata);
    let key = stamp.immutable_key();
    let digest = readonly_root_digest_cache()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .get(&key)?;
    if !FileStamp::from_metadata(&file.metadata().ok()?).matches_immutable_content(&stamp) {
        return None;
    }
    Some((stamp, digest))
}

fn measure_cached_readonly_root(
    file: &mut File,
    maximum: u64,
    allow_owner_write_executable: bool,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    measure_cached_in(
        file,
        maximum,
        allow_owner_write_executable,
        0,
        readonly_root_digest_cache(),
    )
}

fn measure_cached_readonly_kernel_with_hint(
    file: &mut File,
    maximum: u64,
    hint: Option<(&FileStamp, &[u8; 32])>,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    measure_cached_readonly_kernel_with_hint_for_owner(
        file,
        maximum,
        0,
        hint,
        readonly_root_digest_cache(),
    )
}

fn measure_cached_readonly_kernel_with_hint_for_owner(
    file: &mut File,
    maximum: u64,
    required_uid: u32,
    hint: Option<(&FileStamp, &[u8; 32])>,
    cache: &Mutex<BoundedDigestCache>,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    let metadata = file.metadata()?;
    if !metadata.is_file()
        || !kernel_nlink_allowed(&metadata, required_uid)
        || metadata.len() == 0
        || metadata.len() > maximum
    {
        return Err(error("source profile file type, links or budget"));
    }
    let stamp = FileStamp::from_metadata(&metadata);
    let cache_eligible =
        is_cache_eligible_for_owner(metadata.uid(), required_uid, metadata.mode(), false);
    if cache_eligible
        && let Some((hint_stamp, hint_digest)) = hint
        && hint_stamp.matches_immutable_content(&stamp)
    {
        // Fast path across parent -> cold capture-worker: verify immutable
        // content identity via fstat (ignoring volatile st_nlink/st_ctime
        // mutated by concurrent link(2)/unlink(2)) without rereading 45 MiB.
        if !FileStamp::from_metadata(&file.metadata()?).matches_immutable_content(&stamp) {
            return Err(error("source profile file changed"));
        }
        cache
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(stamp.immutable_key(), *hint_digest);
        return Ok((*hint_digest, stamp));
    }
    // Fail-closed fallback: any missing/mismatched immutable stamp hashes full bytes.
    measure_cached_in(file, maximum, false, required_uid, cache)
}

fn measure_cached_in(
    file: &mut File,
    maximum: u64,
    allow_owner_write_executable: bool,
    required_uid: u32,
    cache: &Mutex<BoundedDigestCache>,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    let metadata = file.metadata()?;
    let nlink_ok = if allow_owner_write_executable {
        metadata.nlink() == 1
    } else {
        kernel_nlink_allowed(&metadata, required_uid)
    };
    if !metadata.is_file() || !nlink_ok || metadata.len() == 0 || metadata.len() > maximum {
        return Err(error("source profile file type, links or budget"));
    }
    let stamp = FileStamp::from_metadata(&metadata);
    let key = stamp.immutable_key();
    let allow_shared_readonly_link = !allow_owner_write_executable
        && metadata.uid() == required_uid
        && matches!(metadata.mode() & 0o7777, 0o440 | 0o444);
    let cache_eligible = is_cache_eligible_for_owner(
        metadata.uid(),
        required_uid,
        metadata.mode(),
        allow_owner_write_executable,
    );
    if cache_eligible {
        let cached = cache
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&key);
        if let Some(digest) = cached {
            let current = FileStamp::from_metadata(&file.metadata()?);
            let same = if allow_shared_readonly_link {
                current.matches_immutable_content(&stamp)
            } else {
                current == stamp
            };
            if !same {
                return Err(error("source profile file changed"));
            }
            return Ok((digest, stamp));
        }
    }
    let (digest, measured_stamp) =
        measure_allowing_hardlink(file, maximum, allow_shared_readonly_link)?;
    let still_same = if allow_shared_readonly_link {
        measured_stamp.matches_immutable_content(&stamp)
    } else {
        measured_stamp == stamp
    };
    if cache_eligible && still_same {
        cache
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(measured_stamp.immutable_key(), digest);
    }
    Ok((digest, measured_stamp))
}

fn measure(file: &mut File, maximum: u64) -> Result<([u8; 32], FileStamp), RuntimeError> {
    measure_with_opts(file, maximum, false, || Ok(()))
}

fn measure_allowing_hardlink(
    file: &mut File,
    maximum: u64,
    allow_shared_readonly_link: bool,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    measure_with_opts(file, maximum, allow_shared_readonly_link, || Ok(()))
}

#[cfg(test)]
fn measure_with(
    file: &mut File,
    maximum: u64,
    after_read: impl FnOnce() -> Result<(), RuntimeError>,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    measure_with_opts(file, maximum, false, after_read)
}

fn measure_with_opts(
    file: &mut File,
    maximum: u64,
    allow_shared_readonly_link: bool,
    after_read: impl FnOnce() -> Result<(), RuntimeError>,
) -> Result<([u8; 32], FileStamp), RuntimeError> {
    let metadata = file.metadata()?;
    let nlink_ok = if allow_shared_readonly_link {
        metadata.nlink() >= 1
    } else {
        metadata.nlink() == 1
    };
    if !metadata.is_file() || !nlink_ok || metadata.len() == 0 || metadata.len() > maximum {
        return Err(error("source profile file type, links or budget"));
    }
    let stamp = FileStamp::from_metadata(&metadata);
    let _ = rustix::fs::fadvise(&*file, 0, None, rustix::fs::Advice::Sequential);
    let mut count = 0_u64;
    let mut hasher = Sha256::new();
    let buf_len = usize::try_from(metadata.len().clamp(1, 1024 * 1024)).unwrap_or(64 * 1024);
    let mut buffer = vec![0_u8; buf_len];
    loop {
        let capacity = usize::try_from((metadata.len() - count + 1).min(buffer.len() as u64))
            .map_err(|_| error("source profile read size"))?;
        let read = file.read(&mut buffer[..capacity])?;
        if read == 0 {
            break;
        }
        count += read as u64;
        if count > metadata.len() {
            return Err(error("source profile file grew"));
        }
        hasher.update(&buffer[..read]);
    }
    after_read()?;
    let current = FileStamp::from_metadata(&file.metadata()?);
    let unchanged = if allow_shared_readonly_link {
        current.matches_immutable_content(&stamp)
    } else {
        current == stamp
    };
    if count != metadata.len() || !unchanged {
        return Err(error("source profile file changed"));
    }
    Ok((hasher.finalize().into(), stamp))
}

fn private_metadata(
    metadata: &Metadata,
    owner: u32,
    group: u32,
    mode: u32,
    maximum: u64,
) -> Result<(), RuntimeError> {
    let nlink_ok = if owner == 0 && matches!(mode, 0o440 | 0o444) {
        metadata.nlink() >= 1
    } else {
        metadata.nlink() == 1
    };
    if !metadata.is_file()
        || metadata.uid() != owner
        || metadata.gid() != group
        || metadata.mode() & 0o7777 != mode
        || !nlink_ok
        || metadata.len() == 0
        || metadata.len() > maximum
    {
        return Err(error("original profile file ownership, mode or budget"));
    }
    Ok(())
}

impl RuntimeConfig {
    /// Hash the launch device plan before opening any runtime resources.
    /// # Errors
    /// An unencodable plan cannot be used as a compatibility identity.
    pub fn boot_plan_digest(&self) -> Result<[u8; 32], RuntimeError> {
        super::super::boot_plan::BootPlan::for_runtime(self).digest()
    }
}

impl Runtime {
    pub(in crate::linux) fn verify_restored_workcheckpoint_kernel(
        &self,
        original: &OriginalVmSource,
    ) -> Result<(), RuntimeError> {
        let mut kernel = original_file(original, "vmlinux")?;
        let (sha256, bytes) = self
            .config
            .workcheckpoint_kernel_identity()
            .ok_or_else(|| error("missing protected restore kernel profile"))?;
        super::super::verify_workcheckpoint_legacy_kernel(&mut kernel, sha256, bytes)?;
        matches_entry(&original.root, OsStr::new("vmlinux"), &kernel)
    }

    /// Fingerprint the same local plan used by actual cold startup and visible
    /// configuration checks. This does not observe or certify a live VM.
    /// # Errors
    /// An encoding failure cannot invent a device/profile identity.
    pub fn boot_plan_digest(&self) -> Result<[u8; 32], RuntimeError> {
        self.config.boot_plan_digest()
    }

    /// Inspect the same original source under its already accepted read work.
    /// Uses only GET and readonly file descriptors, without `Pause`/`Full`/`Stop`,
    /// chmod, new files or replacement-source adoption. The caller holds its
    /// original work/gate, then rechecks its version and commits these facts
    /// against the protected epoch/template before any capture effect. Visible
    /// device JSON must match the same `BootPlan` used at launch. Hidden custom
    /// CPU/logger/metrics state, actual image provenance and CPU compatibility
    /// still need the original protected deployment and writer checks.
    /// # Errors
    /// Unknown/missing/changed sources, files or replies remain unresolved. No
    /// error grants cleanup or implies that the unique original state is gone.
    /// Look up the verified `(FileStamp, sha256)` of a read-only `0:vm_gid 0o440`
    /// kernel from the parent process's in-memory cache without re-reading the file.
    #[must_use]
    pub fn cached_verified_kernel(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        max_kernel_bytes: u64,
    ) -> Option<(FileStamp, [u8; 32])> {
        let original = self.open_original_source(id, expected).ok()?;
        let kernel = original_file(&original, "vmlinux").ok()?;
        let meta = kernel.metadata().ok()?;
        if !is_shared_readonly_kernel_metadata(&meta, 0, self.config.vm_gid) {
            return None;
        }
        lookup_cached_readonly_digest(&kernel, max_kernel_bytes, 0)
    }

    /// Inspect the same original source under its already accepted read work.
    ///
    /// # Errors
    /// Returns [`RuntimeError`] if the source process, configuration, files, or
    /// ownership/budget invariants cannot be verified.
    #[allow(clippy::too_many_lines)]
    pub fn observe_original_configuration(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        limits: SourceConfigurationLimits,
    ) -> Result<OriginalConfigurationObservation, RuntimeError> {
        self.observe_original_configuration_with_kernel_hint(id, expected, limits, None)
    }

    /// Like [`Self::observe_original_configuration`], but allows a cold
    /// `capture-worker` process to skip rereading the 45 MiB read-only
    /// `0:vm_gid 0o440` kernel when `kernel_hint`'s `FileStamp` matches `fstat`
    /// exactly. Any mismatch fails closed and falls back to full SHA-256 hashing.
    ///
    /// # Errors
    /// Unknown/missing/changed sources, files or replies remain unresolved.
    #[allow(clippy::too_many_lines)]
    pub fn observe_original_configuration_with_kernel_hint(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
        limits: SourceConfigurationLimits,
        kernel_hint: Option<(&FileStamp, &[u8; 32])>,
    ) -> Result<OriginalConfigurationObservation, RuntimeError> {
        if !limits_valid(limits) {
            return Err(error("source profile observation limits"));
        }
        super::super::uid_retirement::require_host_namespaces(std::path::Path::new("/proc"))?;
        let original = self.open_original_source(id, expected)?;
        let before = instance(&self.api(id, "GET", "/", None)?, id)?;
        let configuration = self.api(id, "GET", "/vm/config", None)?;
        if configuration.is_empty() || configuration.len() > limits.configuration_bytes {
            return Err(error("source configuration response budget"));
        }
        let tracked_restore = self.tracked_restore(id)?.is_some();
        super::super::boot_plan::BootPlan::for_runtime(&self.config)
            .check_full_configuration(&configuration, tracked_restore)?;
        let mut actual_executable = executable(expected.pid)?;
        let (executable_sha256, executable_stamp) =
            measure_cached_readonly_root(&mut actual_executable, limits.executable_bytes, true)?;
        let mut kernel = original_file(&original, "vmlinux")?;
        let kernel_meta = kernel.metadata()?;
        let shared_readonly_kernel =
            is_shared_readonly_kernel_metadata(&kernel_meta, 0, self.config.vm_gid);
        let (kernel_sha256, kernel_stamp) = if shared_readonly_kernel {
            private_metadata(
                &kernel_meta,
                0,
                kernel_meta.gid(),
                kernel_meta.mode() & 0o7777,
                limits.kernel_bytes,
            )?;
            measure_cached_readonly_kernel_with_hint(&mut kernel, limits.kernel_bytes, kernel_hint)?
        } else {
            private_metadata(
                &kernel_meta,
                self.config.vm_uid,
                self.config.vm_gid,
                0o400,
                limits.kernel_bytes,
            )?;
            measure(&mut kernel, limits.kernel_bytes)?
        };
        if let Some((sha256, bytes)) = self.config.workcheckpoint_kernel_identity()
            && (kernel.metadata()?.len() != bytes
                || format!("{:x}", sha2::digest::Output::<Sha256>::from(kernel_sha256)) != sha256)
        {
            return Err(error("workcheckpoint original kernel identity differs"));
        }
        let disk = original_file(&original, "rootfs.ext4")?;
        private_metadata(
            &disk.metadata()?,
            self.config.vm_uid,
            self.config.vm_gid,
            0o600,
            limits.disk_bytes,
        )?;
        let disk_bytes = disk.metadata()?.len();
        if self.api(id, "GET", "/vm/config", None)? != configuration
            || instance(&self.api(id, "GET", "/", None)?, id)? != before
        {
            return Err(error(
                "original source configuration changed during observation",
            ));
        }
        self.verify_original_source(&original, false)?;
        matches_entry(&original.root, OsStr::new("vmlinux"), &kernel)?;
        matches_entry(&original.root, OsStr::new("rootfs.ext4"), &disk)?;
        let kernel_metadata = kernel.metadata()?;
        let post_shared_readonly =
            is_shared_readonly_kernel_metadata(&kernel_metadata, 0, self.config.vm_gid);
        if post_shared_readonly {
            private_metadata(
                &kernel_metadata,
                0,
                kernel_metadata.gid(),
                kernel_metadata.mode() & 0o7777,
                limits.kernel_bytes,
            )?;
        } else {
            private_metadata(
                &kernel_metadata,
                self.config.vm_uid,
                self.config.vm_gid,
                0o400,
                limits.kernel_bytes,
            )?;
        }
        let kernel_unchanged = if shared_readonly_kernel && post_shared_readonly {
            FileStamp::from_metadata(&kernel_metadata).matches_immutable_content(&kernel_stamp)
        } else {
            FileStamp::from_metadata(&kernel_metadata) == kernel_stamp
        };
        if !kernel_unchanged
            || FileStamp::from_metadata(&executable(expected.pid)?.metadata()?) != executable_stamp
        {
            return Err(error("original source executable/kernel changed"));
        }
        private_metadata(
            &disk.metadata()?,
            self.config.vm_uid,
            self.config.vm_gid,
            0o600,
            limits.disk_bytes,
        )?;
        if disk.metadata()?.len() != disk_bytes {
            return Err(error("original disk size changed"));
        }
        // Writable disk timestamps/content may change while Running. Its full
        // bytes belong to the later continuously paused Full-capture interval.
        Ok(OriginalConfigurationObservation {
            resource_id: id.to_owned(),
            source: expected.clone(),
            configuration,
            executable_sha256,
            kernel_sha256,
            kernel_bytes: kernel_metadata.len(),
            disk_bytes,
        })
    }
}

#[cfg(test)]
#[path = "source_configuration_tests.rs"]
mod tests;
