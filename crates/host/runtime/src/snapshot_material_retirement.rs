//! Finite original-key cleanup, including stages that never became bundles.
//! The durable service owns writer/reader drain and eligibility, not this plan.
use super::retirement::DirectoryIdentity;
use super::{FileStamp, SnapshotStore, invalid, key_name, matches_entry, os_error};
use crate::RuntimeError;
use rustix::fs::{self, AtFlags, Mode, OFlags};
use serde::{Deserialize, Serialize};
use std::{
    ffi::OsStr,
    fs::{File, Permissions},
    os::unix::fs::{MetadataExt, PermissionsExt},
};

const FILES: [&str; 4] = ["manifest.json", "state.bin", "memory.bin", "disk-0.img"];
const BASE_TEMPLATE_ARTIFACTS: [&str; 4] = [
    "base-state.bin",
    "base-mem.bin",
    "base-rootfs.ext4",
    "template-manifest.json",
];
const MARKERS: [&str; 4] = [
    "completed-",
    "completion-stage-",
    "api-returned-",
    "api-return-stage-",
];

#[must_use]
pub const fn allow_artifact_retirement(
    is_base_template_artifact: bool,
    closure_retirement_ok: bool,
) -> bool {
    !is_base_template_artifact && closure_retirement_ok
}

#[must_use]
pub(crate) fn is_base_template_artifact_name(name: &str) -> bool {
    let file_name = std::path::Path::new(name)
        .file_name()
        .and_then(OsStr::to_str)
        .unwrap_or(name);
    BASE_TEMPLATE_ARTIFACTS.contains(&file_name)
}

fn has_base_template_artifact_entry(directory: &File) -> Result<bool, RuntimeError> {
    for name in BASE_TEMPLATE_ARTIFACTS {
        match fs::statat(directory, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(_) => return Ok(true),
            Err(rustix::io::Errno::NOENT) => {}
            Err(error) => return Err(os_error(error)),
        }
    }
    Ok(false)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct RetiredDirectory {
    identity: DirectoryIdentity,
    files: Vec<Option<FileStamp>>,
}

/// Read-only preparation creates no cleanup authority. Persist the exact bytes
/// before calling retirement; a missing file never authorizes deleting a new one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaptureStoreRetirement {
    version: u32,
    key: [u8; 32],
    parent: DirectoryIdentity,
    stage: Option<RetiredDirectory>,
    capture: Option<RetiredDirectory>,
    markers: Vec<Option<FileStamp>>,
}

pub(crate) fn directory_at(parent: &File, name: &str) -> Result<Option<File>, RuntimeError> {
    match fs::openat(
        parent,
        name,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => {
            let file = File::from(fd);
            matches_entry(parent, OsStr::new(name), &file)?;
            Ok(Some(file))
        }
        Err(rustix::io::Errno::NOENT) => Ok(None),
        Err(error) => Err(os_error(error)),
    }
}
fn leaf(parent: &File, name: &str, owner: u32) -> Result<Option<FileStamp>, RuntimeError> {
    let file = match fs::openat(
        parent,
        name,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => File::from(fd),
        Err(rustix::io::Errno::NOENT) => return Ok(None),
        Err(error) => return Err(os_error(error)),
    };
    let metadata = file.metadata()?;
    if !metadata.is_file()
        || metadata.uid() != owner
        || metadata.nlink() != 1
        || metadata.mode() & 0o7022 != 0
    {
        return Err(invalid("retiring material file type, owner, links or mode"));
    }
    matches_entry(parent, OsStr::new(name), &file)?;
    Ok(Some(FileStamp::from_metadata(&metadata)))
}
fn known(directory: &File, names: &[&str]) -> Result<(), RuntimeError> {
    for entry in fs::Dir::read_from(directory).map_err(os_error)? {
        let entry = entry.map_err(os_error)?;
        let name = entry.file_name().to_bytes();
        if name != b"." && name != b".." {
            let is_known = names.iter().any(|known| known.as_bytes() == name);
            let is_base = std::str::from_utf8(name).is_ok_and(is_base_template_artifact_name);
            if !allow_artifact_retirement(is_base, is_known) {
                if is_base {
                    return Err(invalid("base template artifact cannot be retired"));
                }
                return Err(invalid("unplanned entry in retiring material directory"));
            }
        }
    }
    Ok(())
}
impl RetiredDirectory {
    pub(crate) fn capture(
        parent: &File,
        name: &str,
        owners: &[u32],
        names: &[&str],
    ) -> Result<Option<Self>, RuntimeError> {
        let Some(directory) = directory_at(parent, name)? else {
            return Ok(None);
        };
        let metadata = directory.metadata()?;
        if !owners.contains(&metadata.uid())
            || ![0o500, 0o700].contains(&(metadata.mode() & 0o7777))
        {
            return Err(invalid("retiring material directory owner or mode"));
        }
        known(&directory, names)?;
        let files = names
            .iter()
            .map(|name| leaf(&directory, name, metadata.uid()))
            .collect::<Result<_, _>>()?;
        Ok(Some(Self {
            identity: DirectoryIdentity::capture(&directory)?,
            files,
        }))
    }
    pub(crate) fn verify(
        parent: &File,
        name: &str,
        plan: Option<&Self>,
        names: &[&str],
    ) -> Result<Option<File>, RuntimeError> {
        if plan.is_some_and(|plan| plan.files.len() != names.len()) {
            return Err(invalid("material retirement file set shape differs"));
        }
        let Some(directory) = directory_at(parent, name)? else {
            return Ok(None);
        };
        let plan = plan.ok_or_else(|| invalid("unplanned material directory appeared"))?;
        if DirectoryIdentity::capture(&directory)? != plan.identity
            || ![0o500, 0o700].contains(&(directory.metadata()?.mode() & 0o7777))
        {
            return Err(invalid("retiring material original directory changed"));
        }
        known(&directory, names)?;
        let owner = directory.metadata()?.uid();
        for (name, expected) in names.iter().zip(&plan.files) {
            verify_leaf(&directory, name, owner, expected.as_ref())?;
        }
        Ok(Some(directory))
    }
    pub(crate) fn retire(
        parent: &File,
        name: &str,
        plan: Option<&Self>,
        names: &[&str],
    ) -> Result<(), RuntimeError> {
        let Some(directory) = Self::verify(parent, name, plan, names)? else {
            parent.sync_all()?;
            return Ok(());
        };
        let plan = plan.ok_or_else(|| invalid("missing material retirement plan"))?;
        directory.set_permissions(Permissions::from_mode(0o700))?;
        directory.sync_all()?;
        let owner = directory.metadata()?.uid();
        for (name, expected) in names.iter().zip(&plan.files) {
            if verify_leaf(&directory, name, owner, expected.as_ref())? {
                fs::unlinkat(&directory, *name, AtFlags::empty()).map_err(os_error)?;
                directory.sync_all()?;
            }
        }
        matches_entry(parent, OsStr::new(name), &directory)?;
        fs::unlinkat(parent, name, AtFlags::REMOVEDIR).map_err(os_error)?;
        parent.sync_all()?;
        Ok(())
    }
}
fn verify_leaf(
    parent: &File,
    name: &str,
    owner: u32,
    expected: Option<&FileStamp>,
) -> Result<bool, RuntimeError> {
    match leaf(parent, name, owner)? {
        None => Ok(false),
        Some(actual) if Some(&actual) == expected => Ok(true),
        Some(_) => Err(invalid(
            "retiring material original file changed or appeared",
        )),
    }
}
impl CaptureStoreRetirement {
    #[must_use]
    pub fn directory_key(&self) -> &[u8; 32] {
        &self.key
    }
}
impl SnapshotStore {
    pub(crate) fn retirement_manifest_sha256(
        &self,
        key: [u8; 32],
    ) -> Result<[u8; 32], RuntimeError> {
        use sha2::{Digest, Sha256};
        use std::io::Read;
        let name = key_name("capture-", &key);
        let directory = directory_at(&self.directory, &name)?
            .ok_or_else(|| invalid("retiring committed bundle is absent"))?;
        let metadata = directory.metadata()?;
        if metadata.uid() != self.owner || metadata.mode() & 0o7777 != 0o500 {
            return Err(invalid("retiring committed bundle owner or mode"));
        }
        let file = super::bundle::original_file(
            &directory,
            "manifest.json",
            self.owner,
            super::MAX_MANIFEST_BYTES as u64,
        )?;
        let before = FileStamp::from_metadata(&file.metadata()?);
        let mut bytes = Vec::new();
        (&file)
            .take(super::MAX_MANIFEST_BYTES as u64 + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() as u64 != before.length
            || before != FileStamp::from_metadata(&file.metadata()?)
        {
            return Err(invalid("retiring manifest changed while reading"));
        }
        matches_entry(&directory, OsStr::new("manifest.json"), &file)?;
        Ok(Sha256::digest(&bytes).into())
    }

    /// Capture fixed stage/bundle and four marker identities without changing
    /// files or depending on a valid manifest. Partial output remains removable.
    /// # Errors
    /// Foreign entries, nonregular files or untrusted parents refuse preparation.
    pub fn capture_retirement_plan(
        &self,
        key: [u8; 32],
    ) -> Result<CaptureStoreRetirement, RuntimeError> {
        let stage = RetiredDirectory::capture(
            &self.directory,
            &key_name("staging-", &key),
            &[self.owner],
            &FILES,
        )?;
        let capture = RetiredDirectory::capture(
            &self.directory,
            &key_name("capture-", &key),
            &[self.owner],
            &FILES,
        )?;
        if stage.is_some() && capture.is_some() {
            return Err(invalid("capture and stage cannot both be original"));
        }
        let markers = MARKERS
            .iter()
            .map(|prefix| leaf(&self.directory, &key_name(prefix, &key), self.owner))
            .collect::<Result<_, _>>()?;
        Ok(CaptureStoreRetirement {
            version: 1,
            key,
            parent: DirectoryIdentity::capture(&self.directory)?,
            stage,
            capture,
            markers,
        })
    }
    pub(crate) fn verify_capture_retirement(
        &self,
        plan: &CaptureStoreRetirement,
    ) -> Result<(), RuntimeError> {
        let stage_name = key_name("staging-", &plan.key);
        let capture_name = key_name("capture-", &plan.key);
        let is_base_artifact = is_base_template_artifact_name(&stage_name)
            || is_base_template_artifact_name(&capture_name)
            || MARKERS
                .iter()
                .any(|prefix| is_base_template_artifact_name(&key_name(prefix, &plan.key)))
            || has_base_template_artifact_entry(&self.directory)?;
        let closure_retirement_ok = plan.version == 1
            && plan.markers.len() == MARKERS.len()
            && !(plan.stage.is_some() && plan.capture.is_some())
            && DirectoryIdentity::capture(&self.directory)? == plan.parent;
        if !allow_artifact_retirement(is_base_artifact, closure_retirement_ok) {
            if is_base_artifact {
                return Err(invalid("base template artifact cannot be retired"));
            }
            return Err(invalid("material retirement store or shape differs"));
        }
        RetiredDirectory::verify(&self.directory, &stage_name, plan.stage.as_ref(), &FILES)?;
        RetiredDirectory::verify(
            &self.directory,
            &capture_name,
            plan.capture.as_ref(),
            &FILES,
        )?;
        for (prefix, expected) in MARKERS.iter().zip(&plan.markers) {
            verify_leaf(
                &self.directory,
                &key_name(prefix, &plan.key),
                self.owner,
                expected.as_ref(),
            )?;
        }
        Ok(())
    }
    /// Remove only this saved finite set; missing entries permit replay, while
    /// replacements and late output refuse. Errors retain the original charge.
    /// # Errors
    /// Changed entries or failed unlink/fsync do not confirm reclamation.
    pub fn retire_capture_material(
        &self,
        plan: &CaptureStoreRetirement,
    ) -> Result<(), RuntimeError> {
        self.verify_capture_retirement(plan)?;
        let mut cached = self
            .verified_bundle
            .lock()
            .map_err(|_| invalid("bundle verification cache unavailable"))?;
        if let Some(cache) = cached.as_mut() {
            cache.evict_key(plan.key);
        }
        drop(cached);
        RetiredDirectory::retire(
            &self.directory,
            &key_name("staging-", &plan.key),
            plan.stage.as_ref(),
            &FILES,
        )?;
        RetiredDirectory::retire(
            &self.directory,
            &key_name("capture-", &plan.key),
            plan.capture.as_ref(),
            &FILES,
        )?;
        for (prefix, expected) in MARKERS.iter().zip(&plan.markers) {
            let name = key_name(prefix, &plan.key);
            if verify_leaf(&self.directory, &name, self.owner, expected.as_ref())? {
                fs::unlinkat(&self.directory, name.as_str(), AtFlags::empty()).map_err(os_error)?;
                self.directory.sync_all()?;
            }
        }
        self.directory.sync_all()?;
        self.verify_capture_absence(plan)?;
        super::bundle::shared_memory::remove_best_effort(&self.directory, &plan.key, self.owner);
        gc_merkle_leaves_best_effort(&self.directory, self.owner);
        Ok(())
    }
    fn verify_capture_absence(&self, plan: &CaptureStoreRetirement) -> Result<(), RuntimeError> {
        for prefix in [
            "staging-",
            "capture-",
            "completed-",
            "completion-stage-",
            "api-returned-",
            "api-return-stage-",
        ] {
            match fs::statat(
                &self.directory,
                key_name(prefix, &plan.key).as_str(),
                AtFlags::SYMLINK_NOFOLLOW,
            ) {
                Err(rustix::io::Errno::NOENT) => {}
                Ok(_) => return Err(invalid("retired material remains present")),
                Err(error) => return Err(os_error(error)),
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "snapshot_material_retirement_tests.rs"]
mod tests;

fn stale_tmp_pid_dead(name: &str) -> bool {
    let Some(rest) = name.strip_prefix(".tmp-") else {
        return false;
    };
    let Some((pid_str, _)) = rest.split_once('-') else {
        return false;
    };
    let Ok(pid) = pid_str.parse::<u32>() else {
        return false;
    };
    if pid == std::process::id() {
        return false;
    }
    matches!(
        std::fs::symlink_metadata(format!("/proc/{pid}")),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound
    )
}

fn leaves_sidecar_hex(name: &str) -> Option<&str> {
    let hex = name.strip_suffix(".leaves")?;
    (hex.len() == 64
        && hex
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase()))
    .then_some(hex)
}

fn unlink_regular_owned_file_best_effort(dir: &File, name: &str, owner: u32) -> bool {
    let Ok(st) = fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) else {
        return false;
    };
    if fs::FileType::from_raw_mode(st.st_mode) != fs::FileType::RegularFile || st.st_uid != owner {
        return false;
    }
    fs::unlinkat(dir, name, AtFlags::empty()).is_ok()
}

fn collect_live_merkle_hexes(
    store_dir: &File,
    leaves_dir: &File,
    template_records: &[String],
    owner: u32,
) -> Option<std::collections::BTreeSet<String>> {
    let mut live = std::collections::BTreeSet::new();
    for entry in fs::Dir::read_from(store_dir).ok()? {
        let entry = entry.ok()?;
        let raw = entry.file_name().to_bytes();
        if raw == b"." || raw == b".." {
            continue;
        }
        let Ok(name) = std::str::from_utf8(raw) else {
            return None;
        };
        if !name.starts_with("capture-") && !name.starts_with("staging-") {
            continue;
        }
        let subdir = match directory_at(store_dir, name) {
            Ok(Some(dir)) => dir,
            Ok(None) => continue,
            Err(_) => return None,
        };
        match fs::statat(&subdir, "manifest.json", AtFlags::SYMLINK_NOFOLLOW) {
            Ok(_) => {}
            Err(rustix::io::Errno::NOENT) => continue,
            Err(_) => return None,
        }
        let bytes = super::read_sealed_bounded_bytes(
            &subdir,
            "manifest.json",
            owner,
            super::MAX_MANIFEST_BYTES as u64,
        )?;
        let manifest: sandproof_protocol::lifecycle::SnapshotManifest =
            serde_json::from_slice(&bytes).ok()?;
        for file in manifest.files {
            live.insert(super::hex_32(&file.digest.into_bytes()));
        }
    }
    for record_name in template_records {
        let bytes = super::read_sealed_bounded_bytes(
            leaves_dir,
            record_name,
            owner,
            super::MAX_MANIFEST_BYTES as u64,
        )?;
        let record: super::TemplateMerkleRecord = serde_json::from_slice(&bytes).ok()?;
        live.insert(super::hex_32(&record.memory_root));
        live.insert(super::hex_32(&record.disk_root));
    }
    Some(live)
}

fn gc_merkle_leaves_best_effort(store_dir: &File, owner: u32) {
    let Some(leaves_dir) = super::open_merkle_leaves_dir_if_exists(store_dir, owner) else {
        return;
    };
    let mut unlinked = false;
    let mut leaf_candidates: Vec<(String, String)> = Vec::new();
    let mut template_records: Vec<String> = Vec::new();
    let Ok(iter) = fs::Dir::read_from(&leaves_dir) else {
        return;
    };
    for entry in iter {
        let Ok(entry) = entry else {
            return;
        };
        let raw = entry.file_name().to_bytes();
        if raw == b"." || raw == b".." {
            continue;
        }
        let Ok(name) = std::str::from_utf8(raw) else {
            return;
        };
        if stale_tmp_pid_dead(name) {
            if unlink_regular_owned_file_best_effort(&leaves_dir, name, owner) {
                unlinked = true;
            }
            continue;
        }
        if let Some(hex) = leaves_sidecar_hex(name) {
            leaf_candidates.push((name.to_owned(), hex.to_owned()));
        } else if name.starts_with("template-")
            && std::path::Path::new(name)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("json"))
        {
            template_records.push(name.to_owned());
        }
    }
    if let Some(live) = collect_live_merkle_hexes(store_dir, &leaves_dir, &template_records, owner)
    {
        for (file_name, hex) in leaf_candidates {
            if !live.contains(&hex)
                && unlink_regular_owned_file_best_effort(&leaves_dir, &file_name, owner)
            {
                unlinked = true;
            }
        }
    }
    if unlinked {
        let _ = leaves_dir.sync_all();
    }
}

#[cfg(test)]
mod gc_tests {
    use super::*;
    use sandproof_protocol::internal::{NodeIdentity, PositiveCounter};
    use sandproof_protocol::lifecycle::{
        CaptureBinding, CaptureId, ContentDigest, ExpectedSession, IncarnationId,
        MANIFEST_FORMAT_VERSION, OperationBinding, OperationKey, PROTOCOL_VERSION, RequestSequence,
        RequestWindowId, SessionId, SnapshotFile, SnapshotFileKind, SnapshotManifest,
        VmCompatibility, WritableDrive,
    };
    use sandproof_protocol::{DeploymentId, NodeId, ResourceId, TenantId};

    fn write_sealed(path: &std::path::Path, bytes: &[u8]) {
        std::fs::write(path, bytes).unwrap();
        std::fs::set_permissions(path, Permissions::from_mode(0o400)).unwrap();
    }

    fn make_manifest(mem_digest: [u8; 32], disk_digest: [u8; 32]) -> Vec<u8> {
        let d = ContentDigest::from_sha256([0x10; 32]);
        let drive_id = ResourceId::try_from("rootfs").unwrap();
        let node = NodeIdentity {
            deployment_id: DeploymentId::try_from("deployment").unwrap(),
            node_id: NodeId::try_from("host").unwrap(),
            node_generation: PositiveCounter::try_from(1).unwrap(),
        };
        serde_json::to_vec(&SnapshotManifest {
            format_version: MANIFEST_FORMAT_VERSION,
            binding: CaptureBinding {
                operation: OperationBinding {
                    protocol_version: PROTOCOL_VERSION,
                    key: OperationKey {
                        deployment: node.deployment_id.clone(),
                        owner: TenantId::try_from("owner").unwrap(),
                        window: RequestWindowId::try_from(1).unwrap(),
                        sequence: RequestSequence::try_from(1).unwrap(),
                    },
                    node,
                    session: SessionId::try_from("session-1").unwrap(),
                    expected: ExpectedSession::Version(1),
                },
                source_incarnation: IncarnationId::try_from(1).unwrap(),
                capture: CaptureId::try_from(1).unwrap(),
            },
            compatibility: VmCompatibility {
                snapshot_format: 1,
                tool: d,
                cpu: d,
                devices: d,
                image_configuration: d,
                writable_drives: vec![WritableDrive {
                    drive_id: drive_id.clone(),
                    jail_relative_path: "rootfs.ext4".into(),
                }],
            },
            files: vec![
                SnapshotFile {
                    kind: SnapshotFileKind::Memory {},
                    relative_path: "memory.bin".into(),
                    length: 4096,
                    digest: ContentDigest::from_sha256(mem_digest),
                },
                SnapshotFile {
                    kind: SnapshotFileKind::Disk { drive_id },
                    relative_path: "disk-0.img".into(),
                    length: 4096,
                    digest: ContentDigest::from_sha256(disk_digest),
                },
            ],
        })
        .unwrap()
    }

    #[test]
    fn gc_merkle_leaves_removes_dead_tmp_and_unreferenced_only() {
        let tmp = tempfile::tempdir().unwrap();
        let store_path = tmp.path();
        std::fs::set_permissions(store_path, Permissions::from_mode(0o700)).unwrap();
        let leaves_path = store_path.join(super::super::MERKLE_LEAVES_DIR);
        std::fs::create_dir(&leaves_path).unwrap();
        std::fs::set_permissions(&leaves_path, Permissions::from_mode(0o700)).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let store_fd = File::open(store_path).unwrap();

        let dead_tmp = leaves_path.join(format!(".tmp-{}-0-dead.leaves", u32::MAX));
        let live_tmp = leaves_path.join(format!(".tmp-{}-0-live.leaves", std::process::id()));
        write_sealed(&dead_tmp, b"stale");
        write_sealed(&live_tmp, b"active");

        let cap_mem = [0x11; 32];
        let cap_disk = [0x12; 32];
        let stg_mem = [0x21; 32];
        let stg_disk = [0x22; 32];
        let tmpl_mem = [0x31; 32];
        let tmpl_disk = [0x32; 32];
        let orphan = [0x99; 32];

        for d in [
            cap_mem, cap_disk, stg_mem, stg_disk, tmpl_mem, tmpl_disk, orphan,
        ] {
            write_sealed(
                &leaves_path.join(format!("{}.leaves", super::super::hex_32(&d))),
                b"leaf",
            );
        }

        let cap_dir = store_path.join(key_name("capture-", &[0xAA; 32]));
        std::fs::create_dir(&cap_dir).unwrap();
        write_sealed(
            &cap_dir.join("manifest.json"),
            &make_manifest(cap_mem, cap_disk),
        );
        std::fs::set_permissions(&cap_dir, Permissions::from_mode(0o500)).unwrap();

        let stg_dir = store_path.join(key_name("staging-", &[0xBB; 32]));
        std::fs::create_dir(&stg_dir).unwrap();
        std::fs::set_permissions(&stg_dir, Permissions::from_mode(0o700)).unwrap();
        write_sealed(
            &stg_dir.join("manifest.json"),
            &make_manifest(stg_mem, stg_disk),
        );

        let dummy_stamp = FileStamp::from_metadata(&std::fs::metadata(&live_tmp).unwrap());
        let tmpl_record = super::super::TemplateMerkleRecord {
            memory_path: store_path.join("base-mem.bin"),
            memory_stamp: dummy_stamp.clone(),
            memory_root: tmpl_mem,
            disk_path: store_path.join("base-rootfs.ext4"),
            disk_stamp: dummy_stamp,
            disk_root: tmpl_disk,
        };
        write_sealed(
            &leaves_path.join(format!(
                "template-{}.json",
                super::super::hex_32(&[0xCC; 32])
            )),
            &serde_json::to_vec(&tmpl_record).unwrap(),
        );

        gc_merkle_leaves_best_effort(&store_fd, owner);
        assert!(!dead_tmp.exists());
        assert!(live_tmp.exists());
        assert!(
            !leaves_path
                .join(format!("{}.leaves", super::super::hex_32(&orphan)))
                .exists()
        );
        for d in [cap_mem, cap_disk, stg_mem, stg_disk, tmpl_mem, tmpl_disk] {
            assert!(
                leaves_path
                    .join(format!("{}.leaves", super::super::hex_32(&d)))
                    .exists()
            );
        }

        // Corrupt manifest fails safe and deletes zero remaining .leaves files.
        let orphan2 = [0x88; 32];
        let orphan2_path = leaves_path.join(format!("{}.leaves", super::super::hex_32(&orphan2)));
        write_sealed(&orphan2_path, b"leaf");
        let bad_stg = store_path.join(key_name("staging-", &[0xDD; 32]));
        std::fs::create_dir(&bad_stg).unwrap();
        std::fs::set_permissions(&bad_stg, Permissions::from_mode(0o700)).unwrap();
        write_sealed(&bad_stg.join("manifest.json"), b"{not-json");

        gc_merkle_leaves_best_effort(&store_fd, owner);
        assert!(orphan2_path.exists());
    }
}
