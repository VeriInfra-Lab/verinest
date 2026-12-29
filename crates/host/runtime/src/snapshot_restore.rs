//! Load one protected Full into one never-reused candidate; never cold boot it.
//! Durable claim/pins/MayHaveExecuted are controller obligations, not inferred
//! from a path, this physical record, or a paused response.
use super::{
    OriginalPauseObservation, PrewarmedNetworkHandoff, Runtime, RuntimeConfig, RuntimeError,
    RuntimeProcessIdentity, SnapshotLayout, boot_plan::BootPlan, copy_private_kernel,
    read_trusted_record, validate_id, validate_socket_path, verify_workcheckpoint_legacy_kernel,
};
use crate::snapshot_store::{FileStamp, SnapshotArtifact, SnapshotBundle, matches_entry};
use rustix::fs::{self, Mode, OFlags};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    ffi::OsStr,
    fs::File,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    time::Duration,
};

#[path = "snapshot_restore/balloon.rs"]
pub mod balloon;
#[path = "snapshot_restore/template_create.rs"]
pub mod template_create;
#[path = "snapshot_restore/uffd.rs"]
pub mod uffd;

/// Physical state of the same candidate. Exited does not permit replaying its
/// source: the controller's irreversible execution marker decides state loss.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadedSnapshotState {
    Paused,
    Running,
    Exited,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedSnapshotObservation {
    pub process: RuntimeProcessIdentity,
    pub state: LoadedSnapshotState,
}

/// Result of inspecting and cleaning partial `Resume` `PrepareVm` staging
/// before `MayHaveExecuted` is set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnloadedRestoreCleanup {
    ReadyToLoad,
    AlreadyLoaded,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RestoreIntent {
    version: u32,
    resource_id: String,
    pub(super) config: RuntimeConfig,
    directory_key: [u8; 32],
    manifest_sha256: [u8; 32],
    work_sha256: [u8; 32],
    #[serde(default, skip_serializing_if = "Option::is_none")]
    protected_boot_plan: Option<[u8; 32]>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    track_dirty_pages: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LoadedRecord {
    intent_sha256: [u8; 32],
    process: RuntimeProcessIdentity,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    diff_parent: Option<FileStamp>,
}

#[derive(Clone, Copy)]
pub struct SnapshotRestoreOptions {
    pub timeout: Duration,
    pub track_dirty_pages: bool,
    /// Protected compatibility digest from the committed Full work. Required
    /// for the legacy `workcheckpoint` profile and absent for ordinary restore.
    pub protected_boot_plan: Option<[u8; 32]>,
}

const RESTORE_PREFETCH_MEMORY_BYTES: u64 = 128 * 1024 * 1024;
const RESTORE_PREFETCH_DISK_BYTES: u64 = 64 * 1024 * 1024;

fn invalid(message: &'static str) -> RuntimeError {
    RuntimeError::IdentityMismatch(message)
}

/// Pure boot-plan compatibility guard for `require_snapshot_boot_plan`.
pub(crate) fn restore_boot_plan_valid(
    legacy_mmio: bool,
    protected_matches_expected_legacy: bool,
    protected_is_none: bool,
) -> bool {
    if legacy_mmio {
        protected_matches_expected_legacy
    } else {
        protected_is_none
    }
}

/// Pure version/id/config/digest/boot-plan guard for `RestoreIntent::require`.
#[allow(clippy::fn_params_excessive_bools)]
pub(crate) fn restore_intent_valid(
    version: u32,
    same_resource_id: bool,
    same_config: bool,
    same_manifest_sha256: bool,
    same_work_sha256: bool,
    boot_plan_ok: bool,
) -> bool {
    version == 1
        && same_resource_id
        && same_config
        && same_manifest_sha256
        && same_work_sha256
        && boot_plan_ok
}

/// Pure loaded-record binding check (`tracked_restore_parent` & `observe_loaded_snapshot`).
pub(crate) fn loaded_record_matches(same_intent_sha256: bool, same_process: bool) -> bool {
    same_intent_sha256 && same_process
}

/// Pure restore API timeout guard (`1s <= timeout <= 300s`).
pub(crate) fn restore_timeout_valid(secs: u64, nanos: u32) -> bool {
    if secs < 1 {
        return false;
    }
    secs < 300 || (secs == 300 && nanos == 0)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ActivationStep {
    SendResume,
    AlreadyRunning,
}

/// Pure pre-activation transition decision for `activate_loaded_snapshot` /
/// `activate_same_loaded_candidate`: rejects foreign process or exited candidate,
/// resumes `Paused`, and avoids redundant resume on already `Running`.
pub(crate) fn decide_activation_step(
    before_state: LoadedSnapshotState,
    same_expected_process: bool,
) -> Option<ActivationStep> {
    if !same_expected_process {
        return None;
    }
    match before_state {
        LoadedSnapshotState::Paused => Some(ActivationStep::SendResume),
        LoadedSnapshotState::Running => Some(ActivationStep::AlreadyRunning),
        LoadedSnapshotState::Exited => None,
    }
}

/// Pure post-activation confirmation guard: must observe the exact same process in `Running`.
pub(crate) fn accepts_activation_outcome(
    same_process: bool,
    after_state: LoadedSnapshotState,
) -> bool {
    same_process && after_state == LoadedSnapshotState::Running
}

/// Pure invariant for Firecracker snapshot load requests: never auto-resumes or remaps network.
pub(crate) fn load_request_paused_only(
    resume_vm: bool,
    clock_realtime: bool,
    network_overrides_empty: bool,
) -> bool {
    !resume_vm && !clock_realtime && network_overrides_empty
}

pub(super) fn require_snapshot_boot_plan(
    config: &RuntimeConfig,
    protected: Option<[u8; 32]>,
) -> Result<(), RuntimeError> {
    let ok = if config.workcheckpoint_legacy_mmio {
        let expected = BootPlan::for_runtime(config).digest()?;
        restore_boot_plan_valid(true, protected == Some(expected), protected.is_none())
    } else {
        restore_boot_plan_valid(false, false, protected.is_none())
    };
    if ok {
        return Ok(());
    }
    Err(invalid("restore requested boot plan differs"))
}

fn require_snapshot_version(response: &[u8]) -> Result<(), RuntimeError> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Version {
        firecracker_version: String,
    }
    let version: Version = serde_json::from_slice(response)?;
    if version.firecracker_version != "1.16.1" {
        return Err(invalid(
            "snapshot requires the Firecracker 1.16.1 interface",
        ));
    }
    Ok(())
}

pub(super) fn sync_restore_staging(
    root: &File,
    backing: &File,
    rootfs: &File,
    tracked_memory: Option<&File>,
) -> Result<(), RuntimeError> {
    rootfs.sync_all()?;
    if let Some(memory) = tracked_memory {
        memory.sync_all()?;
    }
    backing.sync_all()?;
    root.sync_all()?;
    Ok(())
}

fn plan_claim_file_deletion_phases(names: &[String]) -> [Vec<String>; 3] {
    let mut phase_records = Vec::new();
    let mut phase_other = Vec::new();
    let mut phase_intents = Vec::new();
    for name in names {
        match name.as_str() {
            "record.json" | ".staging-record.json" => phase_records.push(name.clone()),
            ".staging-restore-intent.json" | "restore-intent.json" => {
                phase_intents.push(name.clone());
            }
            _ => phase_other.push(name.clone()),
        }
    }
    [phase_records, phase_other, phase_intents]
}

fn open_and_validate_claim_entries(claim: &Path) -> Result<(File, Vec<String>), RuntimeError> {
    let claim_dir = File::from(
        fs::open(
            claim,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(std::io::Error::from)?,
    );
    let mut names = Vec::new();
    for entry in fs::Dir::read_from(&claim_dir).map_err(std::io::Error::from)? {
        let entry = entry.map_err(std::io::Error::from)?;
        let raw = entry.file_name().to_bytes();
        if raw == b"." || raw == b".." {
            continue;
        }
        let name_str = std::str::from_utf8(raw)
            .map_err(|_| invalid("restore claim contains non-UTF-8 entry"))?;
        let st = fs::statat(&claim_dir, name_str, fs::AtFlags::SYMLINK_NOFOLLOW)
            .map_err(std::io::Error::from)?;
        if fs::FileType::from_raw_mode(st.st_mode) != fs::FileType::RegularFile
            || !super::staging::known_claim_file(name_str)
        {
            return Err(invalid("restore claim contains unexpected entry"));
        }
        names.push(name_str.to_owned());
    }
    Ok((claim_dir, names))
}

fn remove_claim_files_in_crash_safe_order(claim: &Path) -> Result<(), RuntimeError> {
    let (claim_dir, names) = open_and_validate_claim_entries(claim)?;
    let [phase_records, phase_other, phase_intents] = plan_claim_file_deletion_phases(&names);
    for name in &phase_records {
        fs::unlinkat(&claim_dir, name.as_str(), fs::AtFlags::empty())
            .map_err(std::io::Error::from)?;
    }
    if !phase_records.is_empty() {
        claim_dir.sync_all()?;
    }
    for name in &phase_other {
        fs::unlinkat(&claim_dir, name.as_str(), fs::AtFlags::empty())
            .map_err(std::io::Error::from)?;
    }
    if !phase_other.is_empty() {
        claim_dir.sync_all()?;
    }
    for name in &phase_intents {
        fs::unlinkat(&claim_dir, name.as_str(), fs::AtFlags::empty())
            .map_err(std::io::Error::from)?;
    }
    Ok(())
}

fn prefetch_restore_working_set(root: &File, backing: &File, tracked_memory: Option<&File>) {
    if crate::snapshot_store::host_memory_low() {
        return;
    }
    if let Some(memory) = tracked_memory {
        let _ = uffd::advise_restore_working_set_willneed(memory, RESTORE_PREFETCH_MEMORY_BYTES);
    } else if let Ok(fd) = fs::openat(
        backing,
        "restore-memory.bin",
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        let memory = File::from(fd);
        let _ = uffd::advise_restore_working_set_willneed(&memory, RESTORE_PREFETCH_MEMORY_BYTES);
    }
    if let Ok(fd) = fs::openat(
        root,
        "rootfs.ext4",
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        let disk = File::from(fd);
        let _ = uffd::advise_restore_working_set_willneed(&disk, RESTORE_PREFETCH_DISK_BYTES);
    }
}

fn load_request_with_backend(
    track_dirty_pages: bool,
    mem_backend: &uffd::MemBackend,
) -> Result<Vec<u8>, RuntimeError> {
    let request = uffd::SnapshotLoadRequest::new(
        "/restore/restore-state.bin",
        mem_backend.clone(),
        track_dirty_pages,
        false,
    )?;
    if !load_request_paused_only(
        request.resume_vm,
        request.clock_realtime,
        request.network_overrides.is_empty(),
    ) {
        return Err(invalid(
            "snapshot load must remain paused without network remap",
        ));
    }
    request.to_json_bytes()
}

#[cfg(test)]
fn load_request(track_dirty_pages: bool) -> serde_json::Value {
    // Fixed Firecracker 1.16.1 interface. No request-controlled file paths,
    // implicit auto-resume, UFFD handler or network remapping.
    serde_json::to_value(uffd::SnapshotLoadRequest::default_paused_file(
        track_dirty_pages,
    ))
    .expect("fixed SnapshotLoadRequest always serializes")
}

// Keep the actual state-dependent resume decision shared with the interruption
// regression. The caller still holds the original helper gate and intent.
pub(super) fn activate_same_loaded_candidate(
    before: &LoadedSnapshotObservation,
    expected: &RuntimeProcessIdentity,
    resume: impl FnOnce() -> Result<(), RuntimeError>,
    observe: impl FnOnce() -> Result<LoadedSnapshotObservation, RuntimeError>,
) -> Result<LoadedSnapshotObservation, RuntimeError> {
    match decide_activation_step(before.state, before.process == *expected) {
        Some(ActivationStep::SendResume) => resume()?,
        Some(ActivationStep::AlreadyRunning) => {}
        None => return Err(invalid("restore candidate exited")),
    }
    let after = observe()?;
    if !accepts_activation_outcome(after.process == before.process, after.state) {
        return Err(invalid(
            "restore activation not observed on original candidate",
        ));
    }
    Ok(after)
}

impl RestoreIntent {
    fn digest(&self) -> Result<[u8; 32], RuntimeError> {
        Ok(Sha256::digest(serde_json::to_vec(self)?).into())
    }
    fn require(
        &self,
        runtime: &Runtime,
        id: &str,
        manifest: [u8; 32],
        work: [u8; 32],
    ) -> Result<(), RuntimeError> {
        let boot_plan_ok =
            require_snapshot_boot_plan(&runtime.config, self.protected_boot_plan).is_ok();
        if !restore_intent_valid(
            self.version,
            self.resource_id == id,
            self.config == runtime.config,
            self.manifest_sha256 == manifest,
            self.work_sha256 == work,
            boot_plan_ok,
        ) {
            return Err(invalid("restore candidate intent differs"));
        }
        require_snapshot_boot_plan(&runtime.config, self.protected_boot_plan)
    }
}

impl Runtime {
    pub(super) fn tracked_restore(
        &self,
        id: &str,
    ) -> Result<Option<(PathBuf, RestoreIntent)>, RuntimeError> {
        validate_id(id)?;
        let claim = self.config.chroot_base.join(".claims").join(id);
        match read_trusted_record::<RestoreIntent>(&claim.join("restore-intent.json")) {
            Ok(intent) if intent.version != 1 || intent.resource_id != id => {
                Err(invalid("tracked restore intent differs"))
            }
            Ok(intent) => {
                require_snapshot_boot_plan(&self.config, intent.protected_boot_plan)?;
                Ok(intent.track_dirty_pages.then_some((claim, intent)))
            }
            Err(RuntimeError::Io(error)) if error.kind() == std::io::ErrorKind::NotFound => {
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    pub(super) fn tracked_restore_parent(
        claim: &Path,
        intent: &RestoreIntent,
        process: &RuntimeProcessIdentity,
    ) -> Result<Option<FileStamp>, RuntimeError> {
        match read_trusted_record::<LoadedRecord>(&claim.join("restore-loaded.json")) {
            Ok(loaded)
                if loaded_record_matches(
                    loaded.intent_sha256 == intent.digest()?,
                    loaded.process == *process,
                ) =>
            {
                Ok(loaded.diff_parent)
            }
            Ok(_) => Err(invalid("dirty capture loaded process or intent differs")),
            Err(RuntimeError::Io(error)) if error.kind() == std::io::ErrorKind::NotFound => {
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    /// Issue the only load for a fresh candidate, with data access closed.
    /// The caller has durably acquired unique authority, source pin and space
    /// for private RAM/disk/state before entry. Existing claims are rejected;
    /// after any error use `observe_loaded_snapshot` on this same candidate.
    /// The private RAM File backend lives until exact VMM exit and jail cleanup.
    /// Neither a successful return nor dropping `bundle` ends that obligation.
    /// # Errors
    /// Every error preserves the claim, source and partial private materials.
    pub fn load_paused_snapshot(
        &self,
        id: &str,
        bundle: &SnapshotBundle,
        layout: &SnapshotLayout,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        options: SnapshotRestoreOptions,
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        self.load_paused_snapshot_with_handoff(
            id,
            bundle,
            layout,
            manifest_sha256,
            work_sha256,
            options,
            None,
        )
    }

    /// Issue the only load for a fresh candidate, optionally adopting a validated
    /// prewarmed network namespace shell when `prewarm_net` is `Some`.
    /// # Errors
    /// Every error preserves the claim, source and partial private materials.
    #[allow(clippy::too_many_arguments)]
    pub fn load_paused_snapshot_with_handoff(
        &self,
        id: &str,
        bundle: &SnapshotBundle,
        layout: &SnapshotLayout,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        options: SnapshotRestoreOptions,
        prewarm_net: Option<&PrewarmedNetworkHandoff>,
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        self.validate_restore_preconditions(
            id,
            bundle,
            layout,
            manifest_sha256,
            options,
            prewarm_net,
            &uffd::MemBackend::default_restore_file(),
        )?;
        self.load_paused_snapshot_with_lazy_handoff(
            id,
            bundle,
            layout,
            manifest_sha256,
            work_sha256,
            options,
            || prewarm_net.cloned(),
        )
    }

    /// Issue the only load for a fresh candidate, invoking `claim_prewarm` lazily
    /// only after claim, jail, cgroup, and `network-intent.json` are durable.
    /// # Errors
    /// Every error preserves the claim, source and partial private materials.
    #[allow(clippy::too_many_arguments)]
    pub fn load_paused_snapshot_with_lazy_handoff(
        &self,
        id: &str,
        bundle: &SnapshotBundle,
        layout: &SnapshotLayout,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        options: SnapshotRestoreOptions,
        claim_prewarm: impl FnOnce() -> Option<PrewarmedNetworkHandoff>,
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        self.load_paused_snapshot_inner(
            id,
            bundle,
            layout,
            manifest_sha256,
            work_sha256,
            options,
            None,
            claim_prewarm,
            &uffd::MemBackend::default_restore_file(),
            |_, _| Ok(()),
        )
    }

    /// Issue a single paused snapshot load backed by a host `userfaultfd` pager
    /// listening on `uffd_uds_path` inside the jailer chroot.
    ///
    /// `prepare_uffd` is invoked with `(jail_root, restore_memory_path)` after
    /// private backing files are cloned and synced, immediately before
    /// `PUT /snapshot/load`.
    /// # Errors
    /// Every error preserves the claim, source and partial private materials.
    #[allow(clippy::too_many_arguments)]
    pub fn load_paused_snapshot_with_uffd(
        &self,
        id: &str,
        bundle: &SnapshotBundle,
        layout: &SnapshotLayout,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        options: SnapshotRestoreOptions,
        uffd_uds_path: &str,
        prepare_uffd: impl FnOnce(&Path, &Path) -> Result<(), RuntimeError>,
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        if options.track_dirty_pages {
            return Err(RuntimeError::InvalidConfiguration(
                "UFFD memory backend does not support dirty-page diff tracking",
            ));
        }
        let mem_backend = uffd::MemBackend::Uffd {
            uds_path: uffd_uds_path.to_owned(),
        };
        mem_backend.validate()?;
        self.load_paused_snapshot_inner(
            id,
            bundle,
            layout,
            manifest_sha256,
            work_sha256,
            options,
            None,
            || None,
            &mem_backend,
            prepare_uffd,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_restore_preconditions(
        &self,
        id: &str,
        bundle: &SnapshotBundle,
        layout: &SnapshotLayout,
        manifest_sha256: [u8; 32],
        options: SnapshotRestoreOptions,
        prewarm_net: Option<&PrewarmedNetworkHandoff>,
        mem_backend: &uffd::MemBackend,
    ) -> Result<(), RuntimeError> {
        mem_backend.validate()?;
        if options.track_dirty_pages && matches!(mem_backend, uffd::MemBackend::Uffd { .. }) {
            return Err(RuntimeError::InvalidConfiguration(
                "UFFD memory backend does not support dirty-page diff tracking",
            ));
        }
        if let Some(handoff) = prewarm_net {
            if self.config.private_netns.is_none() {
                return Err(RuntimeError::InvalidConfiguration(
                    "prewarmed network handoff requires private_netns",
                ));
            }
            handoff.validate()?;
        }
        require_snapshot_boot_plan(&self.config, options.protected_boot_plan)?;
        if !restore_timeout_valid(options.timeout.as_secs(), options.timeout.subsec_nanos()) {
            return Err(invalid("restore API timeout"));
        }
        validate_id(id)?;
        self.validate_network_id(id)?;
        validate_socket_path(&self.socket_path(id))?;
        layout.store_for_runtime(&self.config.chroot_base)?;
        bundle.verify_unchanged()?;
        if bundle.manifest_sha256() != manifest_sha256 {
            return Err(invalid("restore original full manifest digest"));
        }
        // Validate the fixed template kernel, but never copy its pristine disk
        // over the saved writable drive.
        super::check_trusted_path(&self.config.kernel)?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn load_paused_snapshot_inner(
        &self,
        id: &str,
        bundle: &SnapshotBundle,
        layout: &SnapshotLayout,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        options: SnapshotRestoreOptions,
        prewarm_net: Option<&PrewarmedNetworkHandoff>,
        claim_prewarm: impl FnOnce() -> Option<PrewarmedNetworkHandoff>,
        mem_backend: &uffd::MemBackend,
        prepare_uffd: impl FnOnce(&Path, &Path) -> Result<(), RuntimeError>,
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        self.validate_restore_preconditions(
            id,
            bundle,
            layout,
            manifest_sha256,
            options,
            prewarm_net,
            mem_backend,
        )?;
        let SnapshotRestoreOptions {
            timeout,
            track_dirty_pages,
            protected_boot_plan,
        } = options;
        let intent = RestoreIntent {
            version: 1,
            resource_id: id.into(),
            config: self.config.clone(),
            directory_key: *bundle.directory_key(),
            manifest_sha256,
            work_sha256,
            protected_boot_plan,
            track_dirty_pages,
        };
        let claim = self.claim_resource(id)?;
        self.write_new_record(&claim.join("restore-intent.json"), &intent)?;
        self.reserve_jail(id, 0)?;
        self.prepare_cgroup(id)?;
        self.prepare_network_with_lazy_handoff(id, &claim, claim_prewarm)?;
        // Network helpers have completed; hold the original exclusive gate
        // across process launch, private clones and the load API exchange.
        let _gate = self.acquire_helper_gate()?;
        let record = self.spawn_jailer(id, &claim)?;
        self.wait_api_socket(id, record.pid)?;
        self.require_launch_jail(id, 0)?;
        let root = File::from(
            fs::open(
                self.root_path(id).as_path(),
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(std::io::Error::from)?,
        );
        self.stage_restore_kernel(id, &root, protected_boot_plan.is_some())?;
        let backing = self.stage_restore_backing(&root, layout, bundle)?;
        let diff_parent =
            self.prepare_restore_memory_backing(&backing, track_dirty_pages, mem_backend)?;
        let rootfs_file = bundle.clone_for_restore(
            &root,
            SnapshotArtifact::Disk(0),
            self.config.vm_uid,
            self.config.vm_gid,
        )?;
        sync_restore_staging(
            &root,
            &backing,
            &rootfs_file,
            diff_parent.as_ref().map(|(memory, _)| memory),
        )?;
        let jail_root_path = self.root_path(id);
        prepare_uffd(
            &jail_root_path,
            &jail_root_path.join("restore").join("restore-memory.bin"),
        )?;
        self.require_launch_jail(id, 0)?;
        bundle.verify_unchanged()?;
        if track_dirty_pages || protected_boot_plan.is_some() {
            require_snapshot_version(&self.api(id, "GET", "/version", None)?)?;
        }
        let load_bytes = load_request_with_backend(track_dirty_pages, mem_backend)?;
        self.api_with_timeout(id, "PUT", "/snapshot/load", Some(&load_bytes), timeout)?;
        if matches!(mem_backend, uffd::MemBackend::File { .. }) {
            prefetch_restore_working_set(
                &root,
                &backing,
                diff_parent.as_ref().map(|(memory, _)| memory),
            );
        }
        let observed = self.observe_loaded_snapshot(id, manifest_sha256, work_sha256)?;
        if observed.state != LoadedSnapshotState::Paused {
            return Err(invalid("load did not leave exact candidate paused"));
        }
        if let Some((memory, stamp)) = &diff_parent {
            matches_entry(&root, std::ffi::OsStr::new("restore"), &backing)?;
            matches_entry(&backing, std::ffi::OsStr::new("restore-memory.bin"), memory)?;
            if FileStamp::from_metadata(&memory.metadata()?) != *stamp {
                return Err(invalid(
                    "dirty restore backing changed during snapshot load",
                ));
            }
        }
        let loaded = LoadedRecord {
            intent_sha256: intent.digest()?,
            process: observed.process.clone(),
            diff_parent: diff_parent.map(|(_, stamp)| stamp),
        };
        self.write_new_record(&claim.join("restore-loaded.json"), &loaded)?;
        Ok(observed)
    }

    /// Verify and clean partial staging from a `Resume` `PrepareVm` interrupted
    /// before `PUT /snapshot/load` completed (`MayHaveExecuted` must still be unset).
    ///
    /// - Window W1 (no `.claims/<id>`): verifies jail, netns, cgroup, and uplink are absent.
    /// - Window W2 (`.claims/<id>` without `record.json`): verifies no loaded/abort/failed
    ///   marker, validates any `restore-intent.json`, cleans jail/netns/cgroup, and removes
    ///   only known claim files before removing the claim directory.
    /// - Window W3 (`record.json` present): requires matching `restore-intent.json`; returns
    ///   `AlreadyLoaded` if Firecracker reports `"Paused"` or `"Running"`; stops and cleans
    ///   only if definitively `"Exited"` or `"Not started"`. Any ambiguous state fails closed.
    /// # Errors
    /// Refuses loaded/aborted/failed markers, foreign files, mismatched intents, or ambiguous VMM state.
    pub fn reset_unloaded_restore_staging(
        &self,
        id: &str,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
    ) -> Result<UnloadedRestoreCleanup, RuntimeError> {
        self.reset_unloaded_restore_staging_for_owner(id, manifest_sha256, work_sha256, 0)
    }

    fn reset_unloaded_restore_staging_for_owner(
        &self,
        id: &str,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        owner: u32,
    ) -> Result<UnloadedRestoreCleanup, RuntimeError> {
        validate_id(id)?;
        self.validate_network_id(id)?;
        let claims_dir = self.config.chroot_base.join(".claims");
        let claim = claims_dir.join(id);
        let jail = self
            .config
            .chroot_base
            .join(self.firecracker_name())
            .join(id);
        if !super::path_present(&claim)? {
            if super::path_present(&jail)? {
                return Err(invalid("restore jail exists without claim directory"));
            }
            if let Some(namespace) = &self.config.private_netns
                && super::path_present(namespace)?
            {
                return Err(invalid("restore netns exists without claim directory"));
            }
            self.require_cgroup_absent(id)?;
            if self.config.private_netns.is_some() && !self.uplink_resources_absent(id)? {
                return Err(invalid("restore uplink exists without claim directory"));
            }
            return Ok(UnloadedRestoreCleanup::ReadyToLoad);
        }
        super::check_trusted_path_for_owner(&claim, owner)?;
        let claim_meta = std::fs::symlink_metadata(&claim)?;
        if !claim_meta.is_dir() || claim_meta.permissions().mode() & 0o077 != 0 {
            return Err(invalid("restore claim directory permissions"));
        }
        for forbidden in ["restore-loaded.json", "aborted.json", "failed-prepare.json"] {
            if super::path_present(&claim.join(forbidden))? {
                return Err(RuntimeError::InvalidConfiguration(
                    "restore claim already has loaded or terminal marker",
                ));
            }
        }
        // Validate every entry in `.claims/<id>` BEFORE any destructive cleanup
        // of jail, network namespace, or cgroup resources.
        let _ = open_and_validate_claim_entries(&claim)?;
        let has_intent = super::path_present(&claim.join("restore-intent.json"))?;
        if has_intent {
            let intent_path = claim.join("restore-intent.json");
            super::check_trusted_path_for_owner(&intent_path, owner)?;
            let intent: RestoreIntent = super::read_bounded_record_fd(&intent_path, Some(owner))?;
            intent.require(self, id, manifest_sha256, work_sha256)?;
        }
        if super::path_present(&claim.join("record.json"))? {
            if !has_intent {
                return Err(RuntimeError::InvalidConfiguration(
                    "restore process record exists without restore-intent.json",
                ));
            }
            let record = self.read_record(id)?;
            let process = record.source_identity()?;
            match self.observe_restore_startup_process_state(id, &process)? {
                super::snapshot::RestoreStartupProcessState::Paused
                | super::snapshot::RestoreStartupProcessState::Running => {
                    return Ok(UnloadedRestoreCleanup::AlreadyLoaded);
                }
                super::snapshot::RestoreStartupProcessState::NotStarted => {
                    if self.stop(id)?.state != super::VmState::Stopped {
                        return Err(invalid("unloaded restore VMM did not stop"));
                    }
                }
                super::snapshot::RestoreStartupProcessState::Exited => {}
            }
            self.cleanup_for_owner(id, owner)?;
        } else {
            self.cleanup_jail(id, owner, true)?;
            self.reclaim_unlaunched_network(id, &claim)?;
            self.cleanup_cgroup(id, true)?;
        }
        remove_claim_files_in_crash_safe_order(&claim)?;
        std::fs::remove_dir(&claim)?;
        File::open(&claims_dir)?.sync_all()?;
        self.evict_in_process_cgroup_drained_witness(id);
        if super::path_present(&claim)? || super::path_present(&jail)? {
            return Err(invalid("restore staging still present after cleanup"));
        }
        self.require_cgroup_absent(id)?;
        if let Some(namespace) = &self.config.private_netns
            && super::path_present(namespace)?
        {
            return Err(invalid("restore netns still present after cleanup"));
        }
        Ok(UnloadedRestoreCleanup::ReadyToLoad)
    }

    fn stage_restore_kernel(
        &self,
        id: &str,
        root: &File,
        protected: bool,
    ) -> Result<(), RuntimeError> {
        let mut kernel = copy_private_kernel(
            &self.config.kernel,
            &self.root_path(id).join("vmlinux"),
            self.config.vm_uid,
            self.config.vm_gid,
        )?;
        if protected {
            let (sha256, bytes) = self
                .config
                .workcheckpoint_kernel_identity()
                .ok_or_else(|| invalid("missing protected restore kernel profile"))?;
            verify_workcheckpoint_legacy_kernel(&mut kernel, sha256, bytes)?;
            matches_entry(root, OsStr::new("vmlinux"), &kernel)?;
        }
        Ok(())
    }

    fn prepare_restore_memory_backing(
        &self,
        backing: &File,
        track_dirty_pages: bool,
        mem_backend: &uffd::MemBackend,
    ) -> Result<Option<(File, FileStamp)>, RuntimeError> {
        let use_file_backend = matches!(mem_backend, uffd::MemBackend::File { .. });
        if track_dirty_pages {
            let (memory, stamp) = self.restored_memory_backing(backing)?;
            if use_file_backend {
                uffd::advise_lazy_file_backing(&memory)?;
            }
            return Ok(Some((memory, stamp)));
        }
        if use_file_backend {
            let memory = File::from(
                fs::openat(
                    backing,
                    "restore-memory.bin",
                    OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                    Mode::empty(),
                )
                .map_err(std::io::Error::from)?,
            );
            uffd::advise_lazy_file_backing(&memory)?;
        }
        Ok(None)
    }

    fn stage_restore_backing(
        &self,
        root: &File,
        layout: &SnapshotLayout,
        bundle: &SnapshotBundle,
    ) -> Result<File, RuntimeError> {
        // Private File backing is charged to the same enforced material
        // project BEFORE RAM/state files acquire shared extents. The writable disk
        // remains in the separately reserved runtime position.
        fs::mkdirat(root, "restore", Mode::RWXU).map_err(std::io::Error::from)?;
        let backing = File::from(
            fs::openat(
                root,
                "restore",
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(std::io::Error::from)?,
        );
        layout.assign_new_capture_project(&backing)?;
        for role in [SnapshotArtifact::State, SnapshotArtifact::Memory] {
            bundle.clone_for_restore(&backing, role, self.config.vm_uid, self.config.vm_gid)?;
        }
        fs::fchown(
            &backing,
            Some(rustix::process::Uid::from_raw(self.config.vm_uid)),
            Some(rustix::process::Gid::from_raw(self.config.vm_gid)),
        )
        .map_err(std::io::Error::from)?;
        backing.set_permissions(std::fs::Permissions::from_mode(0o500))?;
        Ok(backing)
    }

    /// Read only the existing intent/process. No load, fallback, new VM, file
    /// copying or fresh identity adoption occurs after uncertain completion.
    /// # Errors
    /// Missing/incomplete claims and unobservable API state remain unknown.
    pub fn observe_loaded_snapshot(
        &self,
        id: &str,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        validate_id(id)?;
        let claim = self.config.chroot_base.join(".claims").join(id);
        let intent: RestoreIntent = read_trusted_record(&claim.join("restore-intent.json"))?;
        intent.require(self, id, manifest_sha256, work_sha256)?;
        let record = self.read_record(id)?;
        let process = record.source_identity()?;
        match read_trusted_record::<LoadedRecord>(&claim.join("restore-loaded.json")) {
            Ok(loaded)
                if loaded_record_matches(
                    loaded.intent_sha256 == intent.digest()?,
                    loaded.process == process,
                ) => {}
            Ok(_) => return Err(invalid("restore loaded process differs")),
            Err(RuntimeError::Io(error)) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
        let state = match self.observe_original_pause_state(id, &process)? {
            OriginalPauseObservation::Paused(_) => LoadedSnapshotState::Paused,
            OriginalPauseObservation::Running => LoadedSnapshotState::Running,
            OriginalPauseObservation::Exited => LoadedSnapshotState::Exited,
        };
        if intent.protected_boot_plan.is_some() && state != LoadedSnapshotState::Exited {
            let source = self.open_original_source(id, &process)?;
            BootPlan::for_runtime(&self.config).check_full_configuration(
                &self.api(id, "GET", "/vm/config", None)?,
                intent.track_dirty_pages,
            )?;
            self.verify_restored_workcheckpoint_kernel(&source)?;
            self.verify_original_source(&source, state == LoadedSnapshotState::Paused)?;
        }
        Ok(LoadedSnapshotObservation { process, state })
    }

    /// Continue the same loaded candidate only after the controller has
    /// durably recorded `MayHaveExecuted`. Repeated calls do not reload bytes.
    /// Current credential metadata is replaced while still paused, before any
    /// resumed guest can accept traffic. Guest readiness is a separate step.
    /// # Errors
    /// Unknown activation keeps the same candidate and all backing obligations.
    pub fn activate_loaded_snapshot(
        &self,
        id: &str,
        manifest_sha256: [u8; 32],
        work_sha256: [u8; 32],
        expected: &RuntimeProcessIdentity,
    ) -> Result<LoadedSnapshotObservation, RuntimeError> {
        let _gate = self.acquire_helper_gate()?;
        let before = self.observe_loaded_snapshot(id, manifest_sha256, work_sha256)?;
        if decide_activation_step(before.state, before.process == *expected).is_none() {
            return Err(invalid(
                "restore activation original candidate differs or exited",
            ));
        }
        activate_same_loaded_candidate(
            &before,
            expected,
            || {
                self.configure_access_metadata(id)?;
                self.api(
                    id,
                    "PATCH",
                    "/vm",
                    Some(&serde_json::to_vec(&json!({"state":"Resumed"}))?),
                )?;
                Ok(())
            },
            || self.observe_loaded_snapshot(id, manifest_sha256, work_sha256),
        )
    }

    /// Physical continuation after an ordinary capture failure. The caller
    /// first durably revokes capture eligibility and resolves every old worker
    /// and commit; this method supplies no such business authority.
    /// # Errors
    /// Rejects a replaced, exited or unobservable source. No source is reloaded.
    pub fn continue_original_vm(
        &self,
        id: &str,
        expected: &RuntimeProcessIdentity,
    ) -> Result<(), RuntimeError> {
        match self.observe_original_pause_state(id, expected)? {
            OriginalPauseObservation::Running => return Ok(()),
            OriginalPauseObservation::Paused(_) => {}
            OriginalPauseObservation::Exited => return Err(invalid("continue original exited")),
        }
        self.api(
            id,
            "PATCH",
            "/vm",
            Some(&serde_json::to_vec(&json!({"state":"Resumed"}))?),
        )?;
        match self.observe_original_pause_state(id, expected)? {
            OriginalPauseObservation::Running => Ok(()),
            _ => Err(invalid("original continuation not observed")),
        }
    }
}

#[cfg(test)]
pub(super) fn write_tracked_restore_fixture(
    runtime: &Runtime,
    resource_id: &str,
    recorded: RuntimeProcessIdentity,
    stamp: FileStamp,
) {
    let claim = runtime.config.chroot_base.join(".claims").join(resource_id);
    std::fs::create_dir_all(&claim).unwrap();
    let intent = RestoreIntent {
        version: 1,
        resource_id: resource_id.into(),
        config: runtime.config.clone(),
        directory_key: [42; 32],
        manifest_sha256: [43; 32],
        work_sha256: [44; 32],
        protected_boot_plan: None,
        track_dirty_pages: true,
    };
    runtime
        .write_new_record(&claim.join("restore-intent.json"), &intent)
        .unwrap();
    runtime
        .write_new_record(
            &claim.join("restore-loaded.json"),
            &LoadedRecord {
                intent_sha256: intent.digest().unwrap(),
                process: recorded,
                diff_parent: Some(stamp),
            },
        )
        .unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    fn candidate(state: LoadedSnapshotState) -> LoadedSnapshotObservation {
        LoadedSnapshotObservation {
            process: RuntimeProcessIdentity {
                pid: 7,
                start_time_ticks: 11,
                boot_id: "00000000-0000-0000-0000-000000000001".into(),
            },
            state,
        }
    }

    #[test]
    fn effectful_lost_resume_recovers_running_identity_without_second_patch() {
        let state = Cell::new(LoadedSnapshotState::Paused);
        let patches = Cell::new(0);
        let expected = candidate(LoadedSnapshotState::Paused).process;
        let failed = activate_same_loaded_candidate(
            &candidate(state.get()),
            &expected,
            || {
                patches.set(patches.get() + 1);
                state.set(LoadedSnapshotState::Running);
                Err(invalid("reply lost after actual resume"))
            },
            || panic!("lost reply must remain unknown"),
        );
        assert!(failed.is_err());
        assert_eq!(state.get(), LoadedSnapshotState::Running);
        let recovered = activate_same_loaded_candidate(
            &candidate(state.get()),
            &expected,
            || panic!("an already running candidate must not be resumed again"),
            || Ok(candidate(state.get())),
        )
        .unwrap();
        assert_eq!(recovered, candidate(LoadedSnapshotState::Running));
        assert_eq!(patches.get(), 1);
    }

    #[test]
    fn activation_refuses_exit_and_replacement_instead_of_reloading() {
        let expected = candidate(LoadedSnapshotState::Paused).process;
        assert!(
            activate_same_loaded_candidate(
                &candidate(LoadedSnapshotState::Exited),
                &expected,
                || panic!("cannot resume a dead candidate"),
                || panic!("cannot adopt a new candidate")
            )
            .is_err()
        );
        assert!(
            activate_same_loaded_candidate(
                &candidate(LoadedSnapshotState::Running),
                &expected,
                || panic!("running must not send PATCH"),
                || {
                    let mut foreign = candidate(LoadedSnapshotState::Running);
                    foreign.process.start_time_ticks += 1;
                    Ok(foreign)
                }
            )
            .is_err()
        );
    }
    #[test]
    fn experimental_dirty_capture_is_bound_to_the_reviewed_firecracker_release() {
        assert!(require_snapshot_version(br#"{"firecracker_version":"1.16.1"}"#).is_ok());
        assert!(require_snapshot_version(br#"{"firecracker_version":"1.16.2"}"#).is_err());
        assert!(require_snapshot_version(br#"{"version":"1.16.1"}"#).is_err());
    }

    #[test]
    fn fixed_load_request_cannot_auto_run_or_select_other_devices() {
        let request = load_request(false);
        assert_eq!(request["resume_vm"], false);
        assert_eq!(request["mem_backend"]["backend_type"], "File");
        assert_eq!(
            request["mem_backend"]["backend_path"],
            "/restore/restore-memory.bin"
        );
        assert_eq!(request["snapshot_path"], "/restore/restore-state.bin");
        assert_eq!(request["network_overrides"], json!([]));
        assert_eq!(request["track_dirty_pages"], false);
        assert_eq!(load_request(true)["track_dirty_pages"], true);
        assert_eq!(request["clock_realtime"], false);

        let uffd_bytes = load_request_with_backend(
            true,
            &uffd::MemBackend::Uffd {
                uds_path: "/restore/uffd.sock".into(),
            },
        )
        .unwrap();
        let uffd_req: serde_json::Value = serde_json::from_slice(&uffd_bytes).unwrap();
        assert_eq!(uffd_req["mem_backend"]["backend_type"], "Uffd");
        assert_eq!(
            uffd_req["mem_backend"]["backend_path"],
            "/restore/uffd.sock"
        );
        assert_eq!(uffd_req["track_dirty_pages"], true);
        assert_eq!(uffd_req["resume_vm"], false);
    }

    #[test]
    fn sync_restore_staging_syncs_directories_without_syncfs() {
        let dir = tempfile::tempdir().unwrap();
        let sub = dir.path().join("restore");
        std::fs::create_dir(&sub).unwrap();
        std::fs::write(sub.join("restore-state.bin"), b"state").unwrap();
        std::fs::write(sub.join("restore-memory.bin"), b"memory").unwrap();
        std::fs::write(dir.path().join("rootfs.ext4"), b"disk").unwrap();
        let root_fd = File::open(dir.path()).unwrap();
        let backing_fd = File::open(&sub).unwrap();
        let rootfs_fd = File::open(dir.path().join("rootfs.ext4")).unwrap();
        let memory_fd = File::open(sub.join("restore-memory.bin")).unwrap();
        sync_restore_staging(&root_fd, &backing_fd, &rootfs_fd, None).unwrap();
        sync_restore_staging(&root_fd, &backing_fd, &rootfs_fd, Some(&memory_fd)).unwrap();

        // rootfs, optional tracked_memory, backing, and root descriptors must all be synced.
        let opath_rootfs = File::from(
            fs::open(
                dir.path().join("rootfs.ext4"),
                OFlags::PATH | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .unwrap(),
        );
        assert!(sync_restore_staging(&root_fd, &backing_fd, &opath_rootfs, None).is_err());
        let opath_memory = File::from(
            fs::open(
                sub.join("restore-memory.bin"),
                OFlags::PATH | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .unwrap(),
        );
        assert!(
            sync_restore_staging(&root_fd, &backing_fd, &rootfs_fd, Some(&opath_memory)).is_err()
        );
        let opath_backing = File::from(
            fs::open(
                &sub,
                OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .unwrap(),
        );
        assert!(sync_restore_staging(&root_fd, &opath_backing, &rootfs_fd, None).is_err());
        let opath_root = File::from(
            fs::open(
                dir.path(),
                OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .unwrap(),
        );
        assert!(sync_restore_staging(&opath_root, &backing_fd, &rootfs_fd, None).is_err());

        // Targeted fsync via write_new_record remains intact for restore-intent.json and restore-loaded.json.
        let claim = dir.path().join("claim");
        std::fs::create_dir(&claim).unwrap();
        let intent = RestoreIntent {
            version: 1,
            resource_id: "vm-sync-test".into(),
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest".into(),
                console_policy: None,
                host_slot: None,
                jailer: "/usr/bin/true".into(),
                firecracker: "/usr/bin/true".into(),
                chroot_base: dir.path().to_path_buf(),
                kernel: "/kernel".into(),
                rootfs: "/rootfs".into(),
                vm_uid: 10001,
                vm_gid: 10001,
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: None,
                access_token_hash: None,
            },
            directory_key: [1; 32],
            manifest_sha256: [2; 32],
            work_sha256: [3; 32],
            protected_boot_plan: None,
            track_dirty_pages: false,
        };
        let intent_path = claim.join("restore-intent.json");
        crate::linux::write_new_record(&intent_path, &intent).unwrap();
        let loaded = LoadedRecord {
            intent_sha256: intent.digest().unwrap(),
            process: RuntimeProcessIdentity {
                pid: 42,
                start_time_ticks: 99,
                boot_id: "00000000-0000-0000-0000-000000000001".into(),
            },
            diff_parent: None,
        };
        let loaded_path = claim.join("restore-loaded.json");
        crate::linux::write_new_record(&loaded_path, &loaded).unwrap();

        let parsed_intent: RestoreIntent =
            serde_json::from_slice(&std::fs::read(&intent_path).unwrap()).unwrap();
        let parsed_loaded: LoadedRecord =
            serde_json::from_slice(&std::fs::read(&loaded_path).unwrap()).unwrap();
        assert_eq!(parsed_intent, intent);
        assert_eq!(parsed_loaded, loaded);
    }

    #[test]
    fn load_paused_snapshot_with_uffd_rejects_track_dirty_pages() {
        let temp = tempfile::tempdir().unwrap();
        std::fs::set_permissions(temp.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let layout =
            SnapshotLayout::initialize_for_owner_without_xfs_probe(temp.path(), [1; 32], owner)
                .unwrap();
        let key = [7_u8; 32];
        let mut hex = String::from("capture-");
        for byte in key {
            use std::fmt::Write as _;
            write!(&mut hex, "{byte:02x}").unwrap();
        }
        let bundle_dir = layout.store_root().join(hex);
        std::fs::create_dir(&bundle_dir).unwrap();
        for (name, bytes) in [
            ("manifest.json", b"manifest" as &[u8]),
            ("state.bin", b"state"),
            ("memory.bin", b"memory"),
            ("disk-0.img", b"disk"),
        ] {
            let p = bundle_dir.join(name);
            std::fs::write(&p, bytes).unwrap();
            std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o400)).unwrap();
        }
        std::fs::set_permissions(&bundle_dir, std::fs::Permissions::from_mode(0o500)).unwrap();
        let bundle = layout
            .open_bundle_for_test(
                key,
                crate::snapshot_store::BundleReadLimits {
                    state_bytes: 64,
                    memory_bytes: 64,
                    disk_bytes: 64,
                },
            )
            .unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest".into(),
                console_policy: None,
                host_slot: None,
                jailer: "/usr/bin/true".into(),
                firecracker: "/usr/bin/true".into(),
                chroot_base: layout.runtime_root(),
                kernel: "/kernel".into(),
                rootfs: "/rootfs".into(),
                vm_uid: owner,
                vm_gid: rustix::process::getegid().as_raw(),
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: None,
                access_token_hash: None,
            },
        };
        let result = runtime.load_paused_snapshot_with_uffd(
            "vm-uffd-dirty",
            &bundle,
            &layout,
            [1; 32],
            [2; 32],
            SnapshotRestoreOptions {
                timeout: Duration::from_secs(5),
                track_dirty_pages: true,
                protected_boot_plan: None,
            },
            "/restore/uffd.sock",
            |_, _| Ok(()),
        );
        std::fs::set_permissions(&bundle_dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(matches!(result, Err(RuntimeError::InvalidConfiguration(_))));
    }

    fn test_handoff_fixture(
        key: [u8; 32],
    ) -> (
        tempfile::TempDir,
        SnapshotLayout,
        SnapshotBundle,
        PathBuf,
        RuntimeConfig,
    ) {
        let temp = tempfile::tempdir().unwrap();
        std::fs::set_permissions(temp.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let layout =
            SnapshotLayout::initialize_for_owner_without_xfs_probe(temp.path(), [1; 32], owner)
                .unwrap();
        let mut hex = String::from("capture-");
        for byte in key {
            use std::fmt::Write as _;
            write!(&mut hex, "{byte:02x}").unwrap();
        }
        let bundle_dir = layout.store_root().join(hex);
        std::fs::create_dir(&bundle_dir).unwrap();
        for (name, bytes) in [
            ("manifest.json", b"manifest" as &[u8]),
            ("state.bin", b"state"),
            ("memory.bin", b"memory"),
            ("disk-0.img", b"disk"),
        ] {
            let p = bundle_dir.join(name);
            std::fs::write(&p, bytes).unwrap();
            std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o400)).unwrap();
        }
        std::fs::set_permissions(&bundle_dir, std::fs::Permissions::from_mode(0o500)).unwrap();
        let bundle = layout
            .open_bundle_for_test(
                key,
                crate::snapshot_store::BundleReadLimits {
                    state_bytes: 64,
                    memory_bytes: 64,
                    disk_bytes: 64,
                },
            )
            .unwrap();
        let config = RuntimeConfig {
            workcheckpoint_legacy_mmio: false,
            workcheckpoint_kernel: None,
            guest_instance_id: "guest".into(),
            console_policy: None,
            host_slot: None,
            jailer: "/usr/bin/true".into(),
            firecracker: "/usr/bin/true".into(),
            chroot_base: layout.runtime_root(),
            kernel: "/kernel".into(),
            rootfs: "/rootfs".into(),
            vm_uid: owner,
            vm_gid: rustix::process::getegid().as_raw(),
            vcpu_count: 1,
            memory_mib: 128,
            host_resources: None,
            private_netns: None,
            access_token_hash: None,
        };
        (temp, layout, bundle, bundle_dir, config)
    }

    #[test]
    fn load_paused_snapshot_with_handoff_validates_prewarm_before_claiming() {
        let (_temp, layout, bundle, bundle_dir, base_config) = test_handoff_fixture([9_u8; 32]);
        let valid_handoff = PrewarmedNetworkHandoff {
            source_netns: "sp-prewarm-0123456789abcdef-0".into(),
            expected_inode: 42,
            expected_device: 7,
        };
        let no_netns_runtime = Runtime {
            config: base_config.clone(),
        };
        let missing_netns_err = no_netns_runtime.load_paused_snapshot_with_handoff(
            "vm-handoff-no-netns",
            &bundle,
            &layout,
            [1; 32],
            [2; 32],
            SnapshotRestoreOptions {
                timeout: Duration::from_secs(5),
                track_dirty_pages: false,
                protected_boot_plan: None,
            },
            Some(&valid_handoff),
        );
        assert!(matches!(
            missing_netns_err,
            Err(RuntimeError::InvalidConfiguration(_))
        ));
        assert!(
            !layout
                .runtime_root()
                .join(".claims")
                .join("vm-handoff-no-netns")
                .exists()
        );

        let mut netns_config = base_config;
        netns_config.private_netns = Some(PathBuf::from("/run/netns/vm-handoff-bad"));
        let netns_runtime = Runtime {
            config: netns_config,
        };
        let bad_handoff = PrewarmedNetworkHandoff {
            source_netns: "not-a-prewarm-ns".into(),
            expected_inode: 42,
            expected_device: 7,
        };
        let bad_handoff_err = netns_runtime.load_paused_snapshot_with_handoff(
            "vm-handoff-bad",
            &bundle,
            &layout,
            [1; 32],
            [2; 32],
            SnapshotRestoreOptions {
                timeout: Duration::from_secs(5),
                track_dirty_pages: false,
                protected_boot_plan: None,
            },
            Some(&bad_handoff),
        );
        assert!(matches!(
            bad_handoff_err,
            Err(RuntimeError::InvalidConfiguration(_))
        ));
        assert!(
            !layout
                .runtime_root()
                .join(".claims")
                .join("vm-handoff-bad")
                .exists()
        );
        std::fs::set_permissions(&bundle_dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    }

    #[test]
    fn prefetch_restore_working_set_preserves_sparse_files_and_handles_missing_files() {
        use std::os::unix::fs::MetadataExt as _;

        let dir = tempfile::tempdir().unwrap();
        let restore_dir = dir.path().join("restore");
        std::fs::create_dir(&restore_dir).unwrap();
        let mem_file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(restore_dir.join("restore-memory.bin"))
            .unwrap();
        mem_file.set_len(256 * 1024 * 1024).unwrap();
        let disk_file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(dir.path().join("rootfs.ext4"))
            .unwrap();
        disk_file.set_len(128 * 1024 * 1024).unwrap();

        let root_fd = File::open(dir.path()).unwrap();
        let backing_fd = File::open(&restore_dir).unwrap();

        prefetch_restore_working_set(&root_fd, &backing_fd, None);
        assert_eq!(mem_file.metadata().unwrap().blocks(), 0);
        assert_eq!(disk_file.metadata().unwrap().blocks(), 0);

        prefetch_restore_working_set(&root_fd, &backing_fd, Some(&mem_file));
        assert_eq!(mem_file.metadata().unwrap().blocks(), 0);
        assert_eq!(disk_file.metadata().unwrap().blocks(), 0);

        // Missing files or symlinks must not panic or error.
        let empty_dir = tempfile::tempdir().unwrap();
        let empty_fd = File::open(empty_dir.path()).unwrap();
        prefetch_restore_working_set(&empty_fd, &empty_fd, None);
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn reset_unloaded_restore_staging_handles_w1_w2_and_rejects_unsafe_markers() {
        let temp = tempfile::tempdir().unwrap();
        std::fs::set_permissions(temp.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let chroot = temp.path().join("chroot");
        let claims = chroot.join(".claims");
        std::fs::create_dir_all(&claims).unwrap();
        std::fs::set_permissions(&chroot, std::fs::Permissions::from_mode(0o700)).unwrap();
        std::fs::set_permissions(&claims, std::fs::Permissions::from_mode(0o700)).unwrap();
        let runtime = Runtime {
            config: RuntimeConfig {
                workcheckpoint_legacy_mmio: false,
                workcheckpoint_kernel: None,
                guest_instance_id: "guest".into(),
                console_policy: None,
                host_slot: None,
                jailer: "/usr/bin/true".into(),
                firecracker: "/usr/bin/firecracker".into(),
                chroot_base: chroot.clone(),
                kernel: "/kernel".into(),
                rootfs: "/rootfs".into(),
                vm_uid: owner,
                vm_gid: rustix::process::getegid().as_raw(),
                vcpu_count: 1,
                memory_mib: 128,
                host_resources: None,
                private_netns: None,
                access_token_hash: None,
            },
        };
        let manifest = [0x11_u8; 32];
        let work = [0x22_u8; 32];
        let make_intent = |id: &str, m: [u8; 32], w: [u8; 32]| RestoreIntent {
            version: 1,
            resource_id: id.into(),
            config: runtime.config.clone(),
            directory_key: [0x33_u8; 32],
            manifest_sha256: m,
            work_sha256: w,
            protected_boot_plan: None,
            track_dirty_pages: false,
        };
        let write_json = |path: &Path, val: &serde_json::Value| {
            std::fs::write(path, serde_json::to_vec(val).unwrap()).unwrap();
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600)).unwrap();
        };

        // W1: absent claim dir with no jail/netns/cgroup returns ReadyToLoad.
        assert_eq!(
            runtime
                .reset_unloaded_restore_staging_for_owner("vm-w1", manifest, work, owner)
                .unwrap(),
            UnloadedRestoreCleanup::ReadyToLoad
        );

        // W2: valid restore-intent.json without record.json is cleaned and returns ReadyToLoad.
        let w2 = claims.join("vm-w2");
        std::fs::create_dir(&w2).unwrap();
        std::fs::set_permissions(&w2, std::fs::Permissions::from_mode(0o700)).unwrap();
        write_json(
            &w2.join("restore-intent.json"),
            &serde_json::to_value(make_intent("vm-w2", manifest, work)).unwrap(),
        );
        assert_eq!(
            runtime
                .reset_unloaded_restore_staging_for_owner("vm-w2", manifest, work, owner)
                .unwrap(),
            UnloadedRestoreCleanup::ReadyToLoad
        );
        assert!(!w2.exists());

        // Forbidden markers must refuse and preserve the claim directory intact.
        for forbidden in ["restore-loaded.json", "aborted.json", "failed-prepare.json"] {
            let id = format!("vm-forbid-{}", forbidden.replace('.', "-"));
            let dir = claims.join(&id);
            std::fs::create_dir(&dir).unwrap();
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
            write_json(
                &dir.join(forbidden),
                &serde_json::json!({"resource_id": id}),
            );
            assert!(
                runtime
                    .reset_unloaded_restore_staging_for_owner(&id, manifest, work, owner)
                    .is_err(),
                "expected refusal for {forbidden}"
            );
            assert!(dir.exists());
        }

        // Mismatched manifest or work digest must refuse and preserve claim dir.
        let bad_dig = claims.join("vm-bad-dig");
        std::fs::create_dir(&bad_dig).unwrap();
        std::fs::set_permissions(&bad_dig, std::fs::Permissions::from_mode(0o700)).unwrap();
        write_json(
            &bad_dig.join("restore-intent.json"),
            &serde_json::to_value(make_intent("vm-bad-dig", [0x99; 32], work)).unwrap(),
        );
        assert!(
            runtime
                .reset_unloaded_restore_staging_for_owner("vm-bad-dig", manifest, work, owner)
                .is_err()
        );
        assert!(bad_dig.exists());

        // record.json without restore-intent.json must refuse.
        let no_intent = claims.join("vm-no-intent");
        std::fs::create_dir(&no_intent).unwrap();
        std::fs::set_permissions(&no_intent, std::fs::Permissions::from_mode(0o700)).unwrap();
        write_json(&no_intent.join("record.json"), &serde_json::json!({}));
        assert!(
            runtime
                .reset_unloaded_restore_staging_for_owner("vm-no-intent", manifest, work, owner)
                .is_err()
        );
        assert!(no_intent.exists());

        // Unexpected foreign file inside claim directory must refuse.
        let foreign = claims.join("vm-foreign");
        std::fs::create_dir(&foreign).unwrap();
        std::fs::set_permissions(&foreign, std::fs::Permissions::from_mode(0o700)).unwrap();
        write_json(
            &foreign.join("restore-intent.json"),
            &serde_json::to_value(make_intent("vm-foreign", manifest, work)).unwrap(),
        );
        write_json(&foreign.join("mystery.tmp"), &serde_json::json!({}));
        assert!(
            runtime
                .reset_unloaded_restore_staging_for_owner("vm-foreign", manifest, work, owner)
                .is_err()
        );
        assert!(foreign.exists());
    }

    #[test]
    fn claim_file_deletion_phases_delete_records_first_and_intents_last() {
        let names = vec![
            "restore-intent.json".to_owned(),
            "network.json".to_owned(),
            ".staging-restore-intent.json".to_owned(),
            ".staging-record.json".to_owned(),
            "jail.json".to_owned(),
            "record.json".to_owned(),
            "console.log".to_owned(),
        ];
        let [records, other, intents] = plan_claim_file_deletion_phases(&names);
        assert_eq!(records, vec![".staging-record.json", "record.json"]);
        assert_eq!(other, vec!["network.json", "jail.json", "console.log"]);
        assert_eq!(
            intents,
            vec!["restore-intent.json", ".staging-restore-intent.json"]
        );

        let dir = tempfile::tempdir().unwrap();
        let claim = dir.path().join("vm-order");
        std::fs::create_dir(&claim).unwrap();
        for name in &names {
            std::fs::write(claim.join(name), b"{}").unwrap();
        }
        remove_claim_files_in_crash_safe_order(&claim).unwrap();
        assert_eq!(std::fs::read_dir(&claim).unwrap().count(), 0);
    }
}
