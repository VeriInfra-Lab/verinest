//! Per-VM cgroup v2 limits, configured before the recorded launch gate opens.
//! The operator delegates a private, root-owned parent with CPU/memory enabled.
//! This module never enables controllers in shared ancestors or kills a group.

use super::{
    AbortedRecord, ProcessRecord, Runtime, RuntimeError, check_trusted_path, path_present,
    prepare_intent::{PREPARE_INTENT_FILE, PrepareIntent},
    read_trusted_record, validate_id,
};
use rustix::event::{PollFd, PollFlags, Timespec, poll};
use rustix::fs::{Mode, OFlags, open};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::path::{Component, Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

/// Unforgeable in-process witness proving that a cgroup v2 leaf was observed
/// empty (`cgroup.procs` empty and `cgroup.events` `populated 0`) and removed
/// via `rmdir` within this process lifetime. Vanishes on host restart.
pub(crate) struct CgroupDrainedWitness {
    chroot_base: PathBuf,
    resource_id: String,
    cgroup_parent: PathBuf,
}

impl CgroupDrainedWitness {
    fn matches(&self, chroot_base: &Path, resource_id: &str, cgroup_parent: &Path) -> bool {
        self.chroot_base == chroot_base
            && self.resource_id == resource_id
            && self.cgroup_parent == cgroup_parent
    }
}

/// Keyed by `(chroot_base, cgroup_parent, vm_uid) -> last_drained_id` so memory
/// is strictly O(slots) and the witness survives `retire_claim_locked` until a
/// new VM is prepared/spawned in the same slot.
type DrainedCgroupSlotKey = (PathBuf, PathBuf, u32);
static IN_PROCESS_DRAINED_CGROUPS: OnceLock<Mutex<BTreeMap<DrainedCgroupSlotKey, String>>> =
    OnceLock::new();

fn drained_cgroups_registry() -> &'static Mutex<BTreeMap<DrainedCgroupSlotKey, String>> {
    IN_PROCESS_DRAINED_CGROUPS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

/// Clear all in-process drained cgroup witnesses. Intended for crash-matrix
/// tests that simulate a host restart within the same test process.
pub fn clear_in_process_drained_cgroups_for_test() {
    drained_cgroups_registry()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .clear();
}

const CGROUP_ROOT: &str = "/sys/fs/cgroup";
const CPU_PERIOD_US: u64 = 100_000;
const CGROUP2_MAGIC: i64 = 0x6367_7270;
const CGROUP_KILL_POLL_SLICE: Duration = Duration::from_millis(25);
const CGROUP_KILL_FALLBACK_SLEEP: Duration = Duration::from_millis(5);

/// Pure parser for Linux cgroup v2 `cgroup.events` contents.
/// Returns `true` iff `"populated 0"` is present and no conflicting
/// `"populated ..."` line appears.
pub(crate) fn cgroup_events_populated_zero(events: &str) -> bool {
    let mut populated_zero = false;
    for line in events.lines() {
        if line == "populated 0" {
            populated_zero = true;
        } else if line.starts_with("populated ") {
            return false;
        }
    }
    populated_zero
}

/// Return `true` iff `cgroup_parent` resides on `cgroup2` (`CGROUP2_MAGIC`)
/// and exposes a writable `cgroup.kill` file alongside `cgroup.events`.
pub(crate) fn cgroup_v2_kill_supported(cgroup_parent: &Path) -> bool {
    cgroup_v2_kill_supported_with(cgroup_parent, |path| {
        rustix::fs::statfs(path).is_ok_and(|status| status.f_type == CGROUP2_MAGIC)
    })
}

fn cgroup_v2_kill_supported_with(
    cgroup_parent: &Path,
    is_cgroup2_fs: impl FnOnce(&Path) -> bool,
) -> bool {
    let Ok(parent_meta) = fs::symlink_metadata(cgroup_parent) else {
        return false;
    };
    if !parent_meta.is_dir() || !is_cgroup2_fs(cgroup_parent) {
        return false;
    }
    let Ok(kill_meta) = fs::symlink_metadata(cgroup_parent.join("cgroup.kill")) else {
        return false;
    };
    if !kill_meta.is_file() || kill_meta.permissions().readonly() || kill_meta.mode() & 0o200 == 0 {
        return false;
    }
    let Ok(events_meta) = fs::symlink_metadata(cgroup_parent.join("cgroup.events")) else {
        return false;
    };
    events_meta.is_file()
}

/// Trusted deployment settings, never supplied by a sandbox API request.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostResources {
    pub cgroup_parent: PathBuf,
    /// Entire Firecracker process group, including guest RAM and VMM overhead.
    /// This is not the guest's advertised memory size or a host reservation.
    pub memory_max_bytes: u64,
}

impl HostResources {
    /// Validate limits and the already-delegated cgroup parent without mutation.
    /// # Errors
    /// Rejects untrusted paths, non-v2 filesystems, unavailable controllers, or
    /// a host memory ceiling that cannot accommodate the configured guest RAM.
    pub fn validate(&self, guest_memory_mib: u32) -> Result<(), RuntimeError> {
        self.validate_values(guest_memory_mib)?;
        check_trusted_path(&self.cgroup_parent)?;
        let metadata = fs::symlink_metadata(&self.cgroup_parent)?;
        if !metadata.is_dir() || metadata.mode() & 0o077 != 0 {
            return Err(RuntimeError::InvalidConfiguration(
                "cgroup parent must be root-only",
            ));
        }
        let status = rustix::fs::statfs(&self.cgroup_parent).map_err(std::io::Error::from)?;
        if status.f_type != CGROUP2_MAGIC {
            return Err(RuntimeError::InvalidConfiguration(
                "host limits require cgroup v2",
            ));
        }
        let controllers = fs::read_to_string(self.cgroup_parent.join("cgroup.subtree_control"))?;
        if !["cpu", "memory"]
            .iter()
            .all(|name| controllers.split_whitespace().any(|item| item == *name))
            || !fs::read_to_string(self.cgroup_parent.join("cgroup.procs"))?
                .trim()
                .is_empty()
            || fs::read_to_string(self.cgroup_parent.join("cgroup.type"))?.trim() != "domain"
        {
            return Err(RuntimeError::InvalidConfiguration(
                "cgroup parent must be an empty domain with CPU/memory delegated",
            ));
        }
        Ok(())
    }

    fn validate_values(&self, guest_memory_mib: u32) -> Result<(), RuntimeError> {
        let root = Path::new(CGROUP_ROOT);
        if self.cgroup_parent == root
            || !self.cgroup_parent.starts_with(root)
            || self
                .cgroup_parent
                .components()
                .any(|part| !matches!(part, Component::RootDir | Component::Normal(_)))
            || self.cgroup_parent.to_str().is_none()
            || self.memory_max_bytes <= u64::from(guest_memory_mib) * 1024 * 1024
            || self.memory_max_bytes > i64::MAX as u64
            || !self.memory_max_bytes.is_multiple_of(4096)
        {
            return Err(RuntimeError::InvalidConfiguration(
                "invalid private cgroup path or VMM memory budget",
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Intent {
    pub(super) resource_id: String,
    pub(super) parent: PathBuf,
    pub(super) parent_device: u64,
    pub(super) parent_inode: u64,
    pub(super) boot_id: String,
    pub(super) cpu_quota_us: u64,
    pub(super) memory_max_bytes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Record {
    pub(super) intent: Intent,
    pub(super) device: u64,
    pub(super) inode: u64,
}

impl Runtime {
    fn cgroup_claim(&self, id: &str) -> PathBuf {
        self.config.chroot_base.join(".claims").join(id)
    }

    fn read_cgroup_intent(&self, id: &str) -> Result<Option<Intent>, RuntimeError> {
        let path = self.cgroup_claim(id).join(PREPARE_INTENT_FILE);
        if !path_present(&path)? {
            return Ok(None);
        }
        let prepare: PrepareIntent = read_trusted_record(&path)?;
        if prepare.version != 1 || prepare.resource_id != id {
            return Err(RuntimeError::IdentityMismatch("prepare intent context"));
        }
        Ok(prepare.cgroup)
    }

    fn read_cgroup_record(&self, id: &str) -> Result<(Option<Record>, bool), RuntimeError> {
        let claim = self.cgroup_claim(id);
        let record_path = claim.join("record.json");
        if path_present(&record_path)? {
            let process: ProcessRecord = read_trusted_record(&record_path)?;
            if process.resource_id != id {
                return Err(RuntimeError::IdentityMismatch("process record context"));
            }
            return Ok((process.cgroup, true));
        }
        let aborted_path = claim.join("aborted.json");
        if path_present(&aborted_path)? {
            let aborted: AbortedRecord = read_trusted_record(&aborted_path)?;
            if aborted.resource_id != id {
                return Err(RuntimeError::IdentityMismatch("abort record context"));
            }
            return Ok((aborted.cgroup, true));
        }
        Ok((None, false))
    }

    fn cgroup_settings(&self, id: &str) -> Result<Option<&HostResources>, RuntimeError> {
        validate_id(id)?;
        let intent = self.read_cgroup_intent(id)?;
        let (record, _) = self.read_cgroup_record(id)?;
        if let Some(settings) = &self.config.host_resources {
            if let Some(intent) = &intent {
                validate_intent_settings(intent, id, settings, self.config.vcpu_count)?;
            } else if record.is_some() {
                return Err(RuntimeError::IdentityMismatch(
                    "cgroup record lost its durable intent",
                ));
            }
        }
        if self.config.host_resources.is_none() && (intent.is_some() || record.is_some()) {
            return Err(RuntimeError::IdentityMismatch(
                "recorded host limits cannot be disabled during recovery",
            ));
        }
        Ok(self.config.host_resources.as_ref())
    }

    pub(super) fn cgroup_intent(
        &self,
        id: &str,
        settings: &HostResources,
    ) -> Result<Intent, RuntimeError> {
        let parent = fs::symlink_metadata(&settings.cgroup_parent)?;
        Ok(Intent {
            resource_id: id.to_owned(),
            parent: settings.cgroup_parent.clone(),
            parent_device: parent.dev(),
            parent_inode: parent.ino(),
            boot_id: fs::read_to_string("/proc/sys/kernel/random/boot_id")?
                .trim()
                .to_owned(),
            cpu_quota_us: u64::from(self.config.vcpu_count) * CPU_PERIOD_US,
            memory_max_bytes: settings.memory_max_bytes,
        })
    }

    pub(super) fn clear_in_process_cgroup_drained_witness_for_slot(&self) {
        if let Some(settings) = &self.config.host_resources {
            drained_cgroups_registry()
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .remove(&(
                    self.config.chroot_base.clone(),
                    settings.cgroup_parent.clone(),
                    self.config.vm_uid,
                ));
        }
    }

    pub(super) fn prepare_cgroup(
        &self,
        id: &str,
        intent: Option<&Intent>,
    ) -> Result<Option<Record>, RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(None);
        };
        let intent = intent.ok_or(RuntimeError::IdentityMismatch(
            "cgroup intent missing from prepare-intent.json",
        ))?;
        validate_intent_settings(intent, id, settings, self.config.vcpu_count)?;
        settings.validate(self.config.memory_mib)?;
        if *intent != self.cgroup_intent(id, settings)? {
            return Err(RuntimeError::IdentityMismatch(
                "cgroup intent, parent, boot or limits",
            ));
        }
        let path = settings.cgroup_parent.join(id);
        // Check before creating: a pre-existing group is not ours.
        if path_present(&path)? {
            return Err(RuntimeError::AlreadyClaimed);
        }
        self.clear_in_process_cgroup_drained_witness_for_slot();
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let metadata = fs::symlink_metadata(&path)?;
        let record = Record {
            intent: intent.clone(),
            device: metadata.dev(),
            inode: metadata.ino(),
        };
        for (name, value) in limits(&record.intent) {
            fs::write(path.join(name), value)?;
        }
        self.verify_cgroup_with_record(id, settings, &record, None)?;
        Ok(Some(record))
    }

    pub(super) fn jailer_cgroup(&self, id: &str) -> Result<Option<PathBuf>, RuntimeError> {
        Ok(self.cgroup_settings(id)?.map(|settings| {
            // validate_values established this prefix; jailer expects a relative path.
            settings
                .cgroup_parent
                .strip_prefix(CGROUP_ROOT)
                .expect("validated cgroup parent")
                .join(id)
        }))
    }

    /// Observe the recorded cgroup identity, even for a stopped VM. Absence is
    /// distinct from a missing/corrupt record or a replaced kernel object.
    /// # Errors
    /// Refuses unrecorded groups, inode reuse, another boot, or changed settings.
    pub fn cgroup_inode(&self, id: &str) -> Result<Option<u64>, RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(None);
        };
        let path = settings.cgroup_parent.join(id);
        if !path_present(&path)? {
            return Ok(None);
        }
        let (record, has_terminal_record) = self.read_cgroup_record(id)?;
        if record.is_none()
            && !has_terminal_record
            && let Some(intent) = self.read_cgroup_intent(id)?
        {
            if intent != self.cgroup_intent(id, settings)? {
                return Err(RuntimeError::IdentityMismatch("unlaunched cgroup intent"));
            }
            return Ok(Some(validate_unlaunched_cgroup_dir(
                &path,
                check_trusted_path,
            )?));
        }
        let record = self.checked_cgroup_record(id, settings)?;
        Ok(Some(record.inode))
    }

    fn verify_cgroup_record_against_fs(
        &self,
        id: &str,
        settings: &HostResources,
        intent: &Intent,
        record: &Record,
    ) -> Result<(), RuntimeError> {
        if *intent != record.intent || record.intent != self.cgroup_intent(id, settings)? {
            return Err(RuntimeError::IdentityMismatch(
                "cgroup intent, parent, boot or limits",
            ));
        }
        let path = settings.cgroup_parent.join(id);
        check_trusted_path(&path)?;
        let metadata = fs::symlink_metadata(path)?;
        if !metadata.is_dir()
            || metadata.dev() != record.device
            || metadata.ino() != record.inode
            || metadata.mode() & 0o077 != 0
        {
            return Err(RuntimeError::IdentityMismatch(
                "cgroup inode or permissions",
            ));
        }
        Ok(())
    }

    fn checked_cgroup_record(
        &self,
        id: &str,
        settings: &HostResources,
    ) -> Result<Record, RuntimeError> {
        let (record, _) = self.read_cgroup_record(id)?;
        let record = record.ok_or(RuntimeError::IdentityMismatch(
            "cgroup record missing from record.json/aborted.json",
        ))?;
        let intent = self
            .read_cgroup_intent(id)?
            .ok_or(RuntimeError::IdentityMismatch(
                "cgroup intent missing from prepare-intent.json",
            ))?;
        self.verify_cgroup_record_against_fs(id, settings, &intent, &record)?;
        Ok(record)
    }

    fn verify_cgroup_with_record(
        &self,
        id: &str,
        settings: &HostResources,
        record: &Record,
        pid: Option<u32>,
    ) -> Result<(), RuntimeError> {
        self.verify_cgroup_record_against_fs(id, settings, &record.intent, record)?;
        let path = settings.cgroup_parent.join(id);
        for (name, expected) in limits(&record.intent) {
            if fs::read_to_string(path.join(name))?.trim() != expected {
                return Err(RuntimeError::IdentityMismatch("host cgroup limits changed"));
            }
        }
        if let Some(pid) = pid {
            let relative = path
                .strip_prefix(CGROUP_ROOT)
                .expect("validated cgroup path");
            let expected = format!("0::/{}", relative.display());
            if fs::read_to_string(format!("/proc/{pid}/cgroup"))?.trim() != expected {
                return Err(RuntimeError::IdentityMismatch(
                    "VMM is outside its recorded cgroup",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn verify_cgroup(&self, id: &str, pid: Option<u32>) -> Result<(), RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(());
        };
        let record = self.checked_cgroup_record(id, settings)?;
        self.verify_cgroup_with_record(id, settings, &record, pid)
    }

    /// Refuse cleanup success while a configured cgroup still exists.
    /// # Errors
    /// Rejects extant groups, unavailable paths, or disabled recorded settings.
    pub fn require_cgroup_absent(&self, id: &str) -> Result<(), RuntimeError> {
        if let Some(settings) = self.cgroup_settings(id)?
            && path_present(&settings.cgroup_parent.join(id))?
        {
            return Err(RuntimeError::IdentityMismatch("VM cgroup still exists"));
        }
        Ok(())
    }

    pub(super) fn kill_cgroup_and_wait_empty(
        &self,
        id: &str,
        timeout: Duration,
    ) -> Result<(), RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(());
        };
        let path = settings.cgroup_parent.join(id);
        if !path_present(&path)? {
            return Ok(());
        }
        self.checked_cgroup_record(id, settings)?;
        kill_cgroup_path_and_wait_empty(&path, timeout)
    }

    pub(super) fn kill_and_cleanup_cgroup(
        &self,
        id: &str,
        timeout: Duration,
    ) -> Result<Option<CgroupDrainedWitness>, RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(None);
        };
        let path = settings.cgroup_parent.join(id);
        if !path_present(&path)? {
            return Ok(None);
        }
        if path_present(&path.join("cgroup.kill"))? {
            self.kill_cgroup_and_wait_empty(id, timeout)?;
        }
        self.cleanup_cgroup(id, false)
    }

    pub(super) fn evict_in_process_cgroup_drained_witness(&self, id: &str) {
        drained_cgroups_registry()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .retain(|(base, _, uid), drained_id| {
                !(base == &self.config.chroot_base
                    && *uid == self.config.vm_uid
                    && drained_id == id)
            });
    }

    /// Cache an already-proven-absent cgroup leaf after a full `LegacyProcScan`
    /// confirms zero live processes for this exclusive slot UID and namespace,
    /// so repeated retirement observations on the same `Free` slot avoid
    /// re-scanning `/proc`. Immediately cleared when the slot is reused.
    pub(super) fn record_proven_absent_cgroup_for_slot(&self, id: &str) {
        if self.config.host_slot.is_none() {
            return;
        }
        let Ok(Some(settings)) = self.cgroup_settings(id) else {
            return;
        };
        if !cgroup_v2_kill_supported(&settings.cgroup_parent) {
            return;
        }
        if self.require_cgroup_absent(id).is_ok() {
            drained_cgroups_registry()
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .insert(
                    (
                        self.config.chroot_base.clone(),
                        settings.cgroup_parent.clone(),
                        self.config.vm_uid,
                    ),
                    id.to_owned(),
                );
        }
    }

    pub(super) fn cgroup_leaf_proven_empty_and_removed(
        &self,
        id: &str,
        witness: Option<&CgroupDrainedWitness>,
    ) -> Result<bool, RuntimeError> {
        self.cgroup_leaf_proven_empty_and_removed_with(id, witness, cgroup_v2_kill_supported)
    }

    fn cgroup_leaf_proven_empty_and_removed_with(
        &self,
        id: &str,
        witness: Option<&CgroupDrainedWitness>,
        kill_supported: impl FnOnce(&Path) -> bool,
    ) -> Result<bool, RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(false);
        };
        if !kill_supported(&settings.cgroup_parent) {
            return Ok(false);
        }
        let witness_matches = witness
            .is_some_and(|w| w.matches(&self.config.chroot_base, id, &settings.cgroup_parent));
        let registry_has = !witness_matches
            && drained_cgroups_registry()
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .get(&(
                    self.config.chroot_base.clone(),
                    settings.cgroup_parent.clone(),
                    self.config.vm_uid,
                ))
                .is_some_and(|drained_id| drained_id == id);
        if !witness_matches && !registry_has {
            return Ok(false);
        }
        match self.require_cgroup_absent(id) {
            Ok(()) => Ok(true),
            Err(RuntimeError::IdentityMismatch(_)) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// Validate an unlaunched cgroup directory against `prepare-intent.json`
    /// and return its captured `Record` witness so `reclaim_unlaunched` can
    /// embed it in `aborted.json` before deletion.
    pub(super) fn capture_unlaunched_cgroup(
        &self,
        id: &str,
    ) -> Result<Option<Record>, RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(None);
        };
        let path = settings.cgroup_parent.join(id);
        if !path_present(&path)? {
            return Ok(None);
        }
        let (record, has_terminal_record) = self.read_cgroup_record(id)?;
        if let Some(record) = record {
            let intent = self
                .read_cgroup_intent(id)?
                .ok_or(RuntimeError::IdentityMismatch(
                    "cgroup intent missing from prepare-intent.json",
                ))?;
            self.verify_cgroup_record_against_fs(id, settings, &intent, &record)?;
            if !fs::read_to_string(path.join("cgroup.procs"))?
                .trim()
                .is_empty()
                || !cgroup_events_populated_zero(&fs::read_to_string(path.join("cgroup.events"))?)
            {
                return Err(RuntimeError::IdentityMismatch(
                    "cgroup still contains tasks",
                ));
            }
            return Ok(Some(record));
        }
        if has_terminal_record {
            return Err(RuntimeError::IdentityMismatch(
                "cgroup has no identity record",
            ));
        }
        let intent = self
            .read_cgroup_intent(id)?
            .ok_or(RuntimeError::IdentityMismatch(
                "cgroup intent missing from prepare-intent.json",
            ))?;
        if intent != self.cgroup_intent(id, settings)? {
            return Err(RuntimeError::IdentityMismatch("unlaunched cgroup intent"));
        }
        let inode = validate_unlaunched_cgroup_dir(&path, check_trusted_path)?;
        let metadata = fs::symlink_metadata(&path)?;
        Ok(Some(Record {
            intent,
            device: metadata.dev(),
            inode,
        }))
    }

    pub(super) fn cleanup_cgroup(
        &self,
        id: &str,
        unlaunched: bool,
    ) -> Result<Option<CgroupDrainedWitness>, RuntimeError> {
        let Some(settings) = self.cgroup_settings(id)? else {
            return Ok(None);
        };
        let path = settings.cgroup_parent.join(id);
        if !path_present(&path)? {
            return Ok(None);
        }
        let (record, has_terminal_record) = self.read_cgroup_record(id)?;
        if let Some(record) = record {
            let intent = self
                .read_cgroup_intent(id)?
                .ok_or(RuntimeError::IdentityMismatch(
                    "cgroup intent missing from prepare-intent.json",
                ))?;
            self.verify_cgroup_record_against_fs(id, settings, &intent, &record)?;
        } else if unlaunched && !has_terminal_record {
            // A private parent has one allocator, and resource IDs are never
            // reused. Reclaim only an empty intent-bound creation interrupted
            // before recording its inode, with no launch gate ever released.
            let intent = self
                .read_cgroup_intent(id)?
                .ok_or(RuntimeError::IdentityMismatch(
                    "cgroup intent missing from prepare-intent.json",
                ))?;
            if intent != self.cgroup_intent(id, settings)? {
                return Err(RuntimeError::IdentityMismatch("unlaunched cgroup intent"));
            }
            check_trusted_path(&path)?;
            let metadata = fs::symlink_metadata(&path)?;
            if !metadata.is_dir() || metadata.mode() & 0o077 != 0 {
                return Err(RuntimeError::IdentityMismatch(
                    "unlaunched cgroup permissions",
                ));
            }
        } else {
            return Err(RuntimeError::IdentityMismatch(
                "cgroup has no identity record",
            ));
        }
        if !fs::read_to_string(path.join("cgroup.procs"))?
            .trim()
            .is_empty()
            || !cgroup_events_populated_zero(&fs::read_to_string(path.join("cgroup.events"))?)
        {
            return Err(RuntimeError::IdentityMismatch(
                "cgroup still contains tasks",
            ));
        }
        // rmdir also refuses child groups; never recursively remove a subtree.
        fs::remove_dir(path)?;
        drained_cgroups_registry()
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(
                (
                    self.config.chroot_base.clone(),
                    settings.cgroup_parent.clone(),
                    self.config.vm_uid,
                ),
                id.to_owned(),
            );
        Ok(Some(CgroupDrainedWitness {
            chroot_base: self.config.chroot_base.clone(),
            resource_id: id.to_owned(),
            cgroup_parent: settings.cgroup_parent.clone(),
        }))
    }
}

fn cgroup_procs_empty(path: &Path) -> Result<bool, RuntimeError> {
    let mut procs_file = fs::File::from(
        open(
            path.join("cgroup.procs"),
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(io::Error::from)?,
    );
    if !procs_file.metadata()?.is_file() {
        return Err(RuntimeError::IdentityMismatch("invalid cgroup.procs file"));
    }
    let mut procs = String::new();
    procs_file.read_to_string(&mut procs)?;
    Ok(procs.trim().is_empty())
}

fn kill_cgroup_path_and_wait_empty(path: &Path, timeout: Duration) -> Result<(), RuntimeError> {
    let mut events_file = fs::File::from(
        open(
            path.join("cgroup.events"),
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(io::Error::from)?,
    );
    if !events_file.metadata()?.is_file() {
        return Err(RuntimeError::IdentityMismatch("invalid cgroup.events file"));
    }

    match open(
        path.join("cgroup.kill"),
        OFlags::WRONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => {
            let mut kill_file = fs::File::from(fd);
            if !kill_file.metadata()?.is_file() {
                return Err(RuntimeError::IdentityMismatch("invalid cgroup.kill file"));
            }
            kill_file.write_all(b"1")?;
        }
        Err(rustix::io::Errno::NOENT) => {}
        Err(error) => return Err(io::Error::from(error).into()),
    }

    let _ = i64::try_from(timeout.as_secs())
        .map_err(|_| RuntimeError::Protocol("invalid cgroup kill timeout"))?;
    let deadline = Instant::now()
        .checked_add(timeout)
        .ok_or(RuntimeError::Protocol("invalid cgroup kill timeout"))?;
    let mut events = String::new();
    loop {
        events.clear();
        events_file.seek(SeekFrom::Start(0))?;
        events_file.read_to_string(&mut events)?;
        if cgroup_events_populated_zero(&events) && cgroup_procs_empty(path)? {
            return Ok(());
        }
        let now = Instant::now();
        if now >= deadline {
            return Err(RuntimeError::TimedOut("cgroup kill drain"));
        }
        let remaining = deadline.saturating_duration_since(now);
        let wait = remaining.min(CGROUP_KILL_POLL_SLICE);
        let ts = Timespec {
            tv_sec: i64::try_from(wait.as_secs())
                .map_err(|_| RuntimeError::Protocol("invalid cgroup kill timeout"))?,
            tv_nsec: i64::from(wait.subsec_nanos()),
        };
        let mut fds = [PollFd::new(&events_file, PollFlags::PRI | PollFlags::ERR)];
        let before_poll = Instant::now();
        match poll(&mut fds, Some(&ts)) {
            Ok(ready) => {
                if ready > 0 && !fds[0].revents().intersects(PollFlags::PRI | PollFlags::ERR) {
                    thread::sleep(remaining.min(CGROUP_KILL_FALLBACK_SLEEP));
                } else if ready > 0 && before_poll.elapsed() < Duration::from_millis(1) {
                    events.clear();
                    events_file.seek(SeekFrom::Start(0))?;
                    events_file.read_to_string(&mut events)?;
                    if cgroup_events_populated_zero(&events) && cgroup_procs_empty(path)? {
                        return Ok(());
                    }
                    thread::sleep(
                        deadline
                            .saturating_duration_since(Instant::now())
                            .min(CGROUP_KILL_FALLBACK_SLEEP),
                    );
                }
            }
            Err(rustix::io::Errno::INTR) => {}
            Err(_) => {
                thread::sleep(remaining.min(CGROUP_KILL_FALLBACK_SLEEP));
            }
        }
    }
}

fn limits(intent: &Intent) -> [(&'static str, String); 5] {
    [
        (
            "cpu.max",
            format!("{} {CPU_PERIOD_US}", intent.cpu_quota_us),
        ),
        ("cpu.max.burst", "0".into()),
        ("memory.max", intent.memory_max_bytes.to_string()),
        ("memory.swap.max", "0".into()),
        ("memory.oom.group", "1".into()),
    ]
}

fn validate_unlaunched_cgroup_dir(
    path: &Path,
    check_path: impl FnOnce(&Path) -> Result<(), RuntimeError>,
) -> Result<u64, RuntimeError> {
    check_path(path)?;
    let metadata = fs::symlink_metadata(path)?;
    if !metadata.is_dir() || metadata.mode() & 0o077 != 0 {
        return Err(RuntimeError::IdentityMismatch(
            "unlaunched cgroup permissions",
        ));
    }
    if !fs::read_to_string(path.join("cgroup.procs"))?
        .trim()
        .is_empty()
        || !cgroup_events_populated_zero(&fs::read_to_string(path.join("cgroup.events"))?)
    {
        return Err(RuntimeError::IdentityMismatch(
            "cgroup still contains tasks",
        ));
    }
    Ok(metadata.ino())
}

fn validate_intent_settings(
    intent: &Intent,
    id: &str,
    settings: &HostResources,
    vcpu_count: u8,
) -> Result<(), RuntimeError> {
    // Check even when the configured path is absent. Otherwise changing the
    // parent could make an old, still-populated group disappear from recovery.
    if intent.resource_id != id
        || intent.parent != settings.cgroup_parent
        || intent.memory_max_bytes != settings.memory_max_bytes
        || intent.cpu_quota_us != u64::from(vcpu_count) * CPU_PERIOD_US
    {
        return Err(RuntimeError::IdentityMismatch(
            "configured host resources differ from durable intent",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::write_new_record;
    use super::*;
    use crate::RuntimeConfig;
    use std::process::{Child, Command};
    use std::time::{SystemTime, UNIX_EPOCH};

    fn settings() -> HostResources {
        HostResources {
            cgroup_parent: PathBuf::from("/sys/fs/cgroup/sandproof-test"),
            memory_max_bytes: 256 * 1024 * 1024,
        }
    }

    #[test]
    fn budgets_require_private_paths_and_explicit_memory_headroom() {
        assert!(settings().validate_values(128).is_ok());
        for path in [
            "/sys/fs/cgroup",
            "/tmp/cgroup",
            "/sys/fs/cgroup/a/../b",
            "relative",
        ] {
            assert!(
                HostResources {
                    cgroup_parent: path.into(),
                    ..settings()
                }
                .validate_values(128)
                .is_err()
            );
        }
        for memory_max_bytes in [0, 128 * 1024 * 1024, 256 * 1024 * 1024 + 1, u64::MAX] {
            assert!(
                HostResources {
                    memory_max_bytes,
                    ..settings()
                }
                .validate_values(128)
                .is_err()
            );
        }
    }

    #[test]
    fn changed_configuration_cannot_hide_old_groups_from_recovery() {
        let config = settings();
        let intent = Intent {
            resource_id: "vm-test-1".into(),
            parent: config.cgroup_parent.clone(),
            parent_device: 1,
            parent_inode: 2,
            boot_id: "boot".into(),
            cpu_quota_us: CPU_PERIOD_US,
            memory_max_bytes: config.memory_max_bytes,
        };
        assert!(validate_intent_settings(&intent, "vm-test-1", &config, 1).is_ok());
        assert!(validate_intent_settings(&intent, "vm-test-2", &config, 1).is_err());
        assert!(validate_intent_settings(&intent, "vm-test-1", &config, 2).is_err());
        let moved = HostResources {
            cgroup_parent: PathBuf::from("/sys/fs/cgroup/empty-new-parent"),
            ..config.clone()
        };
        assert!(validate_intent_settings(&intent, "vm-test-1", &moved, 1).is_err());
        let increased = HostResources {
            memory_max_bytes: config.memory_max_bytes * 2,
            ..config
        };
        assert!(validate_intent_settings(&intent, "vm-test-1", &increased, 1).is_err());
    }

    fn fixture() -> (Runtime, PathBuf, String) {
        let parent = PathBuf::from(
            std::env::var("SANDPROOF_TEST_CGROUP_PARENT").expect("dedicated cgroup parent"),
        );
        let scratch = PathBuf::from(
            std::env::var("SANDPROOF_TEST_SCRATCH").expect("root-only scratch parent"),
        );
        check_trusted_path(&scratch).unwrap();
        let work = tempfile::tempdir_in(scratch).unwrap().keep();
        let id = format!(
            "sp-cgroup-{}-{:x}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        );
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: "/unused/jailer".into(),
                firecracker: "/unused/firecracker".into(),
                chroot_base: work.clone(),
                kernel: "/unused/kernel".into(),
                rootfs: "/unused/rootfs".into(),
                vm_uid: 60001,
                vm_gid: 60001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: Some(HostResources {
                    cgroup_parent: parent,
                    ..settings()
                }),
                private_netns: None,
                access_token_hash: None,
            },
        };
        runtime.claim_resource(&id).unwrap();
        eprintln!("cgroup test resource {id}; evidence {}", work.display());
        (runtime, work, id)
    }

    struct ChildGuard(Child);
    impl Drop for ChildGuard {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    fn gated_child(path: &Path, program: &str) -> ChildGuard {
        use std::io::Write;
        use std::process::Stdio;
        let mut child = ChildGuard(
            Command::new("/usr/bin/python3")
                .arg("-c")
                .arg(format!("import sys\nsys.stdin.buffer.read(1)\n{program}"))
                .stdin(Stdio::piped())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .unwrap(),
        );
        fs::write(path.join("cgroup.procs"), child.0.id().to_string()).unwrap();
        child.0.stdin.take().unwrap().write_all(b"x").unwrap();
        child
    }

    fn counter(path: &Path, name: &str) -> u64 {
        let text = fs::read_to_string(path).unwrap();
        text.lines()
            .find_map(|line| {
                let (key, value) = line.split_once(' ')?;
                (key == name).then(|| value.parse::<u64>().unwrap())
            })
            .expect("required kernel counter")
    }

    fn write_prepare_intent_with_cgroup(runtime: &Runtime, id: &str, cgroup: Intent) {
        let claim = runtime.cgroup_claim(id);
        write_new_record(
            &claim.join(PREPARE_INTENT_FILE),
            &PrepareIntent {
                version: 1,
                resource_id: id.to_owned(),
                host_slot: runtime.jail_slot(),
                jail: super::super::jail::JailIntent {
                    version: 1,
                    resource_id: id.to_owned(),
                    vm_uid: runtime.config.vm_uid,
                    vm_gid: runtime.config.vm_gid,
                    host_slot: runtime.jail_slot(),
                    parent: super::super::jail::DirectoryIdentity {
                        device: 1,
                        inode: 1,
                        birth_seconds: 0,
                        birth_nanoseconds: 0,
                    },
                },
                cgroup: Some(cgroup),
                private_netns: runtime.config.private_netns.is_some(),
                prewarm_shell_id: None,
                restore: None,
            },
        )
        .unwrap();
    }

    #[test]
    #[ignore = "requires root, at least two available CPUs and a dedicated cgroup v2 parent"]
    fn real_cgroup_throttles_cpu_and_contains_memory_oom() {
        use std::os::unix::process::ExitStatusExt;
        use std::time::{Duration, Instant};
        assert!(
            std::thread::available_parallelism().unwrap().get() >= 2,
            "CPU enforcement probe requires at least two available host CPUs"
        );
        let (runtime, work, id) = fixture();
        let cg_intent = runtime
            .cgroup_intent(&id, runtime.config.host_resources.as_ref().unwrap())
            .unwrap();
        write_prepare_intent_with_cgroup(&runtime, &id, cg_intent.clone());
        runtime.prepare_cgroup(&id, Some(&cg_intent)).unwrap();
        let path = runtime
            .config
            .host_resources
            .as_ref()
            .unwrap()
            .cgroup_parent
            .join(&id);
        let before = counter(&path.join("cpu.stat"), "nr_throttled");
        {
            // Both children wait for membership before starting load.
            let _first = gated_child(&path, "while True: pass");
            let _second = gated_child(&path, "while True: pass");
            let deadline = Instant::now() + Duration::from_secs(5);
            while counter(&path.join("cpu.stat"), "nr_throttled") == before {
                assert!(
                    Instant::now() < deadline,
                    "host CPU limit did not throttle competing workers"
                );
                std::thread::sleep(Duration::from_millis(10));
            }
        }
        let before = counter(&path.join("memory.events"), "oom_kill");
        {
            let mut child = gated_child(&path, "data = bytearray(512 * 1024 * 1024)");
            let deadline = Instant::now() + Duration::from_secs(10);
            let status = loop {
                if let Some(status) = child.0.try_wait().unwrap() {
                    break status;
                }
                assert!(
                    Instant::now() < deadline,
                    "memory-limited child did not finish"
                );
                std::thread::sleep(Duration::from_millis(10));
            };
            assert_eq!(status.signal(), Some(9));
            assert!(counter(&path.join("memory.events"), "oom_kill") > before);
        }
        runtime.cleanup_cgroup(&id, false).unwrap();
        runtime.require_cgroup_absent(&id).unwrap();
        fs::remove_dir_all(work).unwrap();
    }

    #[test]
    #[ignore = "requires root and an exclusively delegated cgroup v2 parent"]
    fn real_cgroup_rejects_tampering_live_tasks_and_replacement() {
        let (runtime, work, id) = fixture();
        let cg_intent = runtime
            .cgroup_intent(&id, runtime.config.host_resources.as_ref().unwrap())
            .unwrap();
        write_prepare_intent_with_cgroup(&runtime, &id, cg_intent.clone());
        let cg_record = runtime
            .prepare_cgroup(&id, Some(&cg_intent))
            .unwrap()
            .unwrap();
        write_new_record(
            &runtime.cgroup_claim(&id).join("record.json"),
            &ProcessRecord {
                resource_id: id.clone(),
                pid: i32::MAX as u32,
                start_time_ticks: 1,
                boot_id: "01234567-89ab-cdef-0123-456789abcdef".into(),
                launch_cpu_domain: vec![0],
                jail: None,
                cgroup: Some(cg_record),
                network: None,
            },
        )
        .unwrap();
        let config = runtime.config.host_resources.as_ref().unwrap();
        let path = config.cgroup_parent.join(&id);
        let inode = runtime.cgroup_inode(&id).unwrap().unwrap();
        runtime.verify_cgroup(&id, None).unwrap();
        fs::write(path.join("cpu.max"), "200000 100000").unwrap();
        assert!(runtime.verify_cgroup(&id, None).is_err());
        fs::write(path.join("cpu.max"), "100000 100000").unwrap();
        {
            let child = ChildGuard(Command::new("/usr/bin/sleep").arg("60").spawn().unwrap());
            fs::write(path.join("cgroup.procs"), child.0.id().to_string()).unwrap();
            runtime.verify_cgroup(&id, Some(child.0.id())).unwrap();
            assert!(runtime.cleanup_cgroup(&id, false).is_err());
            assert_eq!(runtime.cgroup_inode(&id).unwrap(), Some(inode));
        }
        let disabled = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_resources: None,
                ..runtime.config.clone()
            },
        };
        assert!(disabled.require_cgroup_absent(&id).is_err());
        runtime.cleanup_cgroup(&id, false).unwrap();
        runtime.require_cgroup_absent(&id).unwrap();
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        assert_ne!(fs::metadata(&path).unwrap().ino(), inode);
        assert!(runtime.cgroup_inode(&id).is_err());
        assert!(runtime.cleanup_cgroup(&id, false).is_err());
        // This replacement was created by this test; production refused it.
        fs::remove_dir(&path).unwrap();
        runtime.cleanup_cgroup(&id, false).unwrap();
        fs::remove_dir_all(work).unwrap();
    }

    #[test]
    #[ignore = "requires root and an exclusively delegated cgroup v2 parent"]
    fn real_interrupted_creation_is_reclaimed_without_adopting_replacement() {
        let (runtime, work, id) = fixture();
        let config = runtime.config.host_resources.as_ref().unwrap();
        config.validate(runtime.config.memory_mib).unwrap();
        let path = config.cgroup_parent.join(&id);
        let cg_intent = runtime.cgroup_intent(&id, config).unwrap();
        write_prepare_intent_with_cgroup(&runtime, &id, cg_intent);
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        runtime.reclaim_unlaunched(&id).unwrap();
        assert!(runtime.was_reclaimed_unlaunched(&id).unwrap());
        runtime.reclaim_unlaunched(&id).unwrap();
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        assert!(runtime.was_reclaimed_unlaunched(&id).is_err());
        assert!(runtime.reclaim_unlaunched(&id).is_err());
        fs::remove_dir(path).unwrap();
        fs::remove_dir_all(work).unwrap();
    }

    #[test]
    fn cgroup_events_populated_zero_parses_kernel_states() {
        assert!(cgroup_events_populated_zero("populated 0\nfrozen 0\n"));
        assert!(cgroup_events_populated_zero("frozen 0\npopulated 0\n"));
        assert!(cgroup_events_populated_zero("populated 0"));
        assert!(cgroup_events_populated_zero("populated 0\r\nfrozen 0\r\n"));

        assert!(!cgroup_events_populated_zero("populated 1\nfrozen 0\n"));
        assert!(!cgroup_events_populated_zero("populated 1"));
        assert!(!cgroup_events_populated_zero(""));
        assert!(!cgroup_events_populated_zero("frozen 0\n"));
        assert!(!cgroup_events_populated_zero("populated 00\n"));
        assert!(!cgroup_events_populated_zero("populated 0 \n"));
        assert!(!cgroup_events_populated_zero("unpopulated 0\n"));
        assert!(!cgroup_events_populated_zero("populated 1\npopulated 0\n"));
        assert!(!cgroup_events_populated_zero("populated 0\npopulated 1\n"));
    }

    #[test]
    fn cgroup_v2_kill_supported_checks_magic_and_kill_events_files() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let parent = dir.path();

        // Missing files -> false even when fs magic matches.
        assert!(!cgroup_v2_kill_supported_with(parent, |_| true));

        let kill = parent.join("cgroup.kill");
        let events = parent.join("cgroup.events");
        fs::write(&kill, b"").unwrap();
        fs::set_permissions(&kill, fs::Permissions::from_mode(0o200)).unwrap();
        assert!(!cgroup_v2_kill_supported_with(parent, |_| true));

        fs::write(&events, b"populated 0\n").unwrap();
        fs::set_permissions(&events, fs::Permissions::from_mode(0o444)).unwrap();
        assert!(cgroup_v2_kill_supported_with(parent, |_| true));

        // Real statfs on a regular tempdir is not CGROUP2_MAGIC -> false.
        assert!(!cgroup_v2_kill_supported(parent));

        // Read-only cgroup.kill must be rejected.
        fs::set_permissions(&kill, fs::Permissions::from_mode(0o444)).unwrap();
        assert!(!cgroup_v2_kill_supported_with(parent, |_| true));

        // Symlinked cgroup.kill must be rejected.
        fs::set_permissions(&kill, fs::Permissions::from_mode(0o600)).unwrap();
        fs::remove_file(&kill).unwrap();
        let target = parent.join("other");
        fs::write(&target, b"").unwrap();
        std::os::unix::fs::symlink(&target, &kill).unwrap();
        assert!(!cgroup_v2_kill_supported_with(parent, |_| true));
    }

    fn test_runtime(chroot_base: PathBuf, host_resources: Option<HostResources>) -> Runtime {
        Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest-instance".into(),
                console_policy: None,
                host_slot: None,
                jailer: "/unused/jailer".into(),
                firecracker: "/unused/firecracker".into(),
                chroot_base,
                kernel: "/unused/kernel".into(),
                rootfs: "/unused/rootfs".into(),
                vm_uid: 60001,
                vm_gid: 60001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources,
                private_netns: None,
                access_token_hash: None,
            },
        }
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn cgroup_leaf_proven_empty_and_removed_requires_in_process_witness() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let chroot_base = dir.path().join("chroot");
        let parent = dir.path().join("cgroup_parent");
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&chroot_base)
            .unwrap();
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&parent)
            .unwrap();
        fs::write(parent.join("cgroup.kill"), b"").unwrap();
        fs::set_permissions(
            parent.join("cgroup.kill"),
            fs::Permissions::from_mode(0o200),
        )
        .unwrap();
        fs::write(parent.join("cgroup.events"), b"populated 0\n").unwrap();

        let id = "vm-leaf-proof-1";
        let witness = CgroupDrainedWitness {
            chroot_base: chroot_base.clone(),
            resource_id: id.to_owned(),
            cgroup_parent: parent.clone(),
        };
        let wrong_witness = CgroupDrainedWitness {
            chroot_base: chroot_base.clone(),
            resource_id: "vm-other".to_owned(),
            cgroup_parent: parent.clone(),
        };
        let no_res = test_runtime(chroot_base.clone(), None);
        assert!(
            !no_res
                .cgroup_leaf_proven_empty_and_removed_with(id, Some(&witness), |_| true)
                .unwrap()
        );

        let rt = test_runtime(
            chroot_base.clone(),
            Some(HostResources {
                cgroup_parent: parent.clone(),
                memory_max_bytes: 256 * 1024 * 1024,
            }),
        );
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(rt.cgroup_claim(id))
            .unwrap();

        // Real cgroup_v2_kill_supported returns false on non-cgroup2 fs -> Ok(false).
        assert!(
            !rt.cgroup_leaf_proven_empty_and_removed(id, Some(&witness))
                .unwrap()
        );

        // Cold restart (no witness, not in in-process registry) -> Ok(false), even with
        // prepare-intent.json and record.json persisted on disk.
        let claim = rt.cgroup_claim(id);
        let intent = rt
            .cgroup_intent(id, rt.config.host_resources.as_ref().unwrap())
            .unwrap();
        write_prepare_intent_with_cgroup(&rt, id, intent.clone());
        write_new_record(
            &claim.join("record.json"),
            &ProcessRecord {
                resource_id: id.to_owned(),
                pid: i32::MAX as u32,
                start_time_ticks: 1,
                boot_id: "01234567-89ab-cdef-0123-456789abcdef".into(),
                launch_cpu_domain: vec![0],
                jail: None,
                cgroup: Some(Record {
                    intent,
                    device: 1,
                    inode: 2,
                }),
                network: None,
            },
        )
        .unwrap();
        if rustix::process::geteuid().as_raw() == 0 {
            assert!(
                !rt.cgroup_leaf_proven_empty_and_removed_with(id, None, |_| true)
                    .unwrap()
            );
            assert!(
                !rt.cgroup_leaf_proven_empty_and_removed_with(id, Some(&wrong_witness), |_| true)
                    .unwrap()
            );
        }

        // Leaf still present -> Ok(false) even with matching witness.
        let leaf = parent.join(id);
        fs::DirBuilder::new().mode(0o700).create(&leaf).unwrap();
        if rustix::process::geteuid().as_raw() == 0 {
            assert!(
                !rt.cgroup_leaf_proven_empty_and_removed_with(id, Some(&witness), |_| true)
                    .unwrap()
            );
        }

        // Leaf removed + matching witness -> Ok(true).
        fs::remove_dir(&leaf).unwrap();
        if rustix::process::geteuid().as_raw() == 0 {
            assert!(
                rt.cgroup_leaf_proven_empty_and_removed_with(id, Some(&witness), |_| true)
                    .unwrap()
            );

            // In-process registry entry permits witness=None until cleared by slot reuse.
            drained_cgroups_registry()
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .insert((chroot_base, parent, rt.config.vm_uid), id.to_owned());
            assert!(
                rt.cgroup_leaf_proven_empty_and_removed_with(id, None, |_| true)
                    .unwrap()
            );
            rt.clear_in_process_cgroup_drained_witness_for_slot();
            assert!(
                !rt.cgroup_leaf_proven_empty_and_removed_with(id, None, |_| true)
                    .unwrap()
            );
        } else {
            // Non-root fails closed on root-only record validation.
            assert!(
                rt.cgroup_leaf_proven_empty_and_removed_with(id, Some(&witness), |_| true)
                    .is_err()
            );
        }
    }

    #[test]
    fn staging_record_blocks_unlaunched_cgroup_cleanup_and_inode_inspection() {
        let dir = tempfile::tempdir().unwrap();
        let chroot_base = dir.path().join("chroot");
        let parent = dir.path().join("cgroup_parent");
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&chroot_base)
            .unwrap();
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&parent)
            .unwrap();
        let id = "vm-cg-staging-rec";
        let rt = test_runtime(
            chroot_base,
            Some(HostResources {
                cgroup_parent: parent.clone(),
                memory_max_bytes: 256 * 1024 * 1024,
            }),
        );
        let claim = rt.cgroup_claim(id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&claim)
            .unwrap();
        let leaf = parent.join(id);
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&leaf)
            .unwrap();
        fs::write(leaf.join("cgroup.procs"), b"").unwrap();
        fs::write(leaf.join("cgroup.events"), b"populated 0\nfrozen 0\n").unwrap();
        let intent = rt
            .cgroup_intent(id, rt.config.host_resources.as_ref().unwrap())
            .unwrap();
        write_prepare_intent_with_cgroup(&rt, id, intent);
        fs::write(claim.join(".staging-record.json"), b"{}").unwrap();
        // H-1: `.staging-record.json` without `record.json` is unlaunched staging.
        // On a synthetic regular directory (not real cgroupfs), `rmdir` passes the
        // guard and returns ENOTEMPTY due to the fake control files.
        assert!(rt.cgroup_inode(id).unwrap().is_some());
        match rt.cleanup_cgroup(id, true) {
            Ok(_) => assert!(!leaf.exists()),
            Err(RuntimeError::Io(err))
                if err.raw_os_error() == Some(rustix::io::Errno::NOTEMPTY.raw_os_error()) => {}
            Err(other) => {
                panic!("expected Ok or synthetic ENOTEMPTY from cleanup_cgroup, got {other:?}")
            }
        }
    }

    #[test]
    fn jailer_cgroup_binds_leaf_under_root_only_parent_before_uid_drop() {
        let dir = tempfile::tempdir().unwrap();
        let chroot_base = dir.path().join("chroot");
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&chroot_base)
            .unwrap();
        let id = "vm-jailer-cg-1";
        let rt = test_runtime(
            chroot_base,
            Some(HostResources {
                cgroup_parent: PathBuf::from("/sys/fs/cgroup/sandproof-test"),
                memory_max_bytes: 256 * 1024 * 1024,
            }),
        );
        let relative = rt.jailer_cgroup(id).unwrap().unwrap();
        assert_eq!(relative, PathBuf::from("sandproof-test").join(id));
        assert!(
            rt.config
                .host_resources
                .as_ref()
                .unwrap()
                .validate_values(rt.config.memory_mib)
                .is_ok()
        );
    }

    #[test]
    fn kill_cgroup_path_and_wait_empty_handles_empty_and_timeout_paths() {
        let dir = tempfile::tempdir().unwrap();
        let leaf = dir.path().join("leaf");
        fs::create_dir(&leaf).unwrap();
        fs::write(leaf.join("cgroup.kill"), b"").unwrap();
        fs::write(leaf.join("cgroup.events"), b"populated 0\nfrozen 0\n").unwrap();
        fs::write(leaf.join("cgroup.procs"), b"").unwrap();

        kill_cgroup_path_and_wait_empty(&leaf, Duration::ZERO).unwrap();
        assert_eq!(fs::read(leaf.join("cgroup.kill")).unwrap(), b"1");

        // Non-empty cgroup must time out cleanly even after writing cgroup.kill.
        fs::write(leaf.join("cgroup.kill"), b"").unwrap();
        fs::write(leaf.join("cgroup.events"), b"populated 1\nfrozen 0\n").unwrap();
        fs::write(leaf.join("cgroup.procs"), b"12345\n").unwrap();
        let result = kill_cgroup_path_and_wait_empty(&leaf, Duration::from_millis(15));
        assert!(matches!(result, Err(RuntimeError::TimedOut(_))));
        assert_eq!(fs::read(leaf.join("cgroup.kill")).unwrap(), b"1");
    }

    #[test]
    fn validate_unlaunched_cgroup_dir_enforces_mode_and_emptiness() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let leaf = dir.path().join("leaf");
        fs::create_dir(&leaf).unwrap();
        fs::set_permissions(&leaf, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(leaf.join("cgroup.procs"), b"").unwrap();
        fs::write(leaf.join("cgroup.events"), b"populated 0\nfrozen 0\n").unwrap();
        let expected_ino = fs::symlink_metadata(&leaf).unwrap().ino();
        assert_eq!(
            validate_unlaunched_cgroup_dir(&leaf, |_| Ok(())).unwrap(),
            expected_ino
        );

        // Non-empty cgroup.procs must fail closed.
        fs::write(leaf.join("cgroup.procs"), b"42\n").unwrap();
        assert!(matches!(
            validate_unlaunched_cgroup_dir(&leaf, |_| Ok(())),
            Err(RuntimeError::IdentityMismatch(
                "cgroup still contains tasks"
            ))
        ));
        fs::write(leaf.join("cgroup.procs"), b"").unwrap();

        // populated 1 must fail closed.
        fs::write(leaf.join("cgroup.events"), b"populated 1\nfrozen 0\n").unwrap();
        assert!(matches!(
            validate_unlaunched_cgroup_dir(&leaf, |_| Ok(())),
            Err(RuntimeError::IdentityMismatch(
                "cgroup still contains tasks"
            ))
        ));
        fs::write(leaf.join("cgroup.events"), b"populated 0\nfrozen 0\n").unwrap();

        // Group/world-accessible mode must fail closed.
        fs::set_permissions(&leaf, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(matches!(
            validate_unlaunched_cgroup_dir(&leaf, |_| Ok(())),
            Err(RuntimeError::IdentityMismatch(
                "unlaunched cgroup permissions"
            ))
        ));
    }

    #[test]
    #[ignore = "requires root, cgroup.kill support and an exclusively delegated cgroup v2 parent"]
    fn real_cgroup_kill_empties_leaf_and_allows_rmdir() {
        let (runtime, work, id) = fixture();
        let parent = &runtime
            .config
            .host_resources
            .as_ref()
            .unwrap()
            .cgroup_parent;
        assert!(
            cgroup_v2_kill_supported(parent),
            "delegated cgroup v2 parent must support cgroup.kill"
        );
        let cg_intent = runtime
            .cgroup_intent(&id, runtime.config.host_resources.as_ref().unwrap())
            .unwrap();
        write_prepare_intent_with_cgroup(&runtime, &id, cg_intent.clone());
        let cg_record = runtime
            .prepare_cgroup(&id, Some(&cg_intent))
            .unwrap()
            .unwrap();
        write_new_record(
            &runtime.cgroup_claim(&id).join("record.json"),
            &ProcessRecord {
                resource_id: id.clone(),
                pid: i32::MAX as u32,
                start_time_ticks: 1,
                boot_id: "01234567-89ab-cdef-0123-456789abcdef".into(),
                launch_cpu_domain: vec![0],
                jail: None,
                cgroup: Some(cg_record),
                network: None,
            },
        )
        .unwrap();
        let path = parent.join(&id);
        {
            let child = ChildGuard(Command::new("/usr/bin/sleep").arg("60").spawn().unwrap());
            fs::write(path.join("cgroup.procs"), child.0.id().to_string()).unwrap();
            runtime.verify_cgroup(&id, Some(child.0.id())).unwrap();
            assert!(runtime.cleanup_cgroup(&id, false).is_err());
            assert!(
                !runtime
                    .cgroup_leaf_proven_empty_and_removed(&id, None)
                    .unwrap()
            );
            let witness = runtime
                .kill_and_cleanup_cgroup(&id, Duration::from_secs(5))
                .unwrap();
            assert!(witness.is_some());
            runtime.require_cgroup_absent(&id).unwrap();
            assert!(
                runtime
                    .cgroup_leaf_proven_empty_and_removed(&id, witness.as_ref())
                    .unwrap()
            );
        }
        fs::remove_dir_all(work).unwrap();
    }
}
