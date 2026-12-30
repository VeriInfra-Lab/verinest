//! Config-bound deterministic staging for trusted node records. Only an exact
//! reserved stage is recoverable; arbitrary temporary files stay unknown.
use super::{NodeConfig, NodeResult, artifact_digest, check_trusted_path};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::RwLock;
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) const MAX_PAYLOAD: usize = 16 * 1024 * 1024;
pub(super) const STAGE_FILES: &[&str] = &["identity.json", "payload"];
pub(super) const STAGING_POOL_DIR: &str = ".staging";
static STAGING_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug, Serialize, Deserialize)]
struct Identity {
    version: u32,
    mapping: String,
    target: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct OwnedFile {
    device: u64,
    inode: u64,
    owner: u32,
    size: u64,
    digest: String,
}

#[derive(Clone, Debug)]
struct Stage {
    directory: (u64, u64),
    identity: Option<OwnedFile>,
    payload: Option<OwnedFile>,
}

pub(super) fn path(target: &Path) -> NodeResult<PathBuf> {
    let filename = target
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or("invalid stage target")?;
    Ok(target.with_file_name(format!(".{filename}.stage")))
}

fn identity(config: &NodeConfig, target: &Path) -> NodeResult<Identity> {
    Ok(Identity {
        version: 1,
        mapping: format!("{:x}", Sha256::digest(serde_json::to_vec(config)?)),
        target: target.to_owned(),
    })
}

pub(super) fn identity_bytes(config: &NodeConfig, target: &Path) -> NodeResult<u64> {
    Ok(u64::try_from(
        serde_json::to_vec(&identity(config, target)?)?.len(),
    )?)
}

fn owned_file(path: &Path, owner: u32) -> NodeResult<Option<OwnedFile>> {
    let metadata = match fs::symlink_metadata(path) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    if !metadata.is_file()
        || metadata.file_type().is_symlink()
        || metadata.uid() != owner
        || metadata.mode() & 0o077 != 0
        || metadata.len() > MAX_PAYLOAD as u64
    {
        return Err("untrusted deterministic stage file".into());
    }
    Ok(Some(OwnedFile {
        device: metadata.dev(),
        inode: metadata.ino(),
        owner,
        size: metadata.len(),
        digest: artifact_digest(File::open(path)?)?,
    }))
}

fn inspect_stage(target: &Path, expected: &Identity, owner: u32) -> NodeResult<Option<Stage>> {
    let directory = path(target)?;
    let metadata = match fs::symlink_metadata(&directory) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    if !metadata.is_dir()
        || metadata.file_type().is_symlink()
        || metadata.uid() != owner
        || metadata.mode() & 0o077 != 0
    {
        return Err("untrusted deterministic stage directory".into());
    }
    for entry in fs::read_dir(&directory)? {
        if !entry?
            .file_name()
            .to_str()
            .is_some_and(|name| STAGE_FILES.contains(&name))
        {
            return Err("unknown deterministic stage entry".into());
        }
    }
    let identity = owned_file(&directory.join("identity.json"), owner)?;
    let payload = owned_file(&directory.join("payload"), owner)?;
    let expected_bytes = serde_json::to_vec(expected)?;
    let actual = if identity.is_some() {
        fs::read(directory.join("identity.json"))?
    } else {
        Vec::new()
    };
    if !expected_bytes.starts_with(&actual) || (payload.is_some() && actual != expected_bytes) {
        return Err("stage identity does not match exact deployment and target".into());
    }
    Ok(Some(Stage {
        directory: (metadata.dev(), metadata.ino()),
        identity,
        payload,
    }))
}

fn remove_file(path: &Path, expected: Option<&OwnedFile>, owner: u32) -> NodeResult<()> {
    let actual = owned_file(path, owner)?;
    if actual.as_ref() != expected {
        return Err("stage file changed during recovery".into());
    }
    if actual.is_some() {
        fs::remove_file(path)?;
    }
    Ok(())
}

#[cfg(test)]
std::thread_local! {
    static TEST_SYNC_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn sync_handle(file: &File) -> NodeResult<()> {
    #[cfg(test)]
    TEST_SYNC_COUNT.with(|count| count.set(count.get() + 1));
    file.sync_all()?;
    Ok(())
}

fn clean_stage_entries(target: &Path, expected: &Identity, owner: u32) -> NodeResult<bool> {
    let Some(stage) = inspect_stage(target, expected, owner)? else {
        return Ok(false);
    };
    let directory = path(target)?;
    remove_file(&directory.join("payload"), stage.payload.as_ref(), owner)?;
    remove_file(
        &directory.join("identity.json"),
        stage.identity.as_ref(),
        owner,
    )?;
    let metadata = fs::symlink_metadata(&directory)?;
    if (metadata.dev(), metadata.ino()) != stage.directory || metadata.uid() != owner {
        return Err("stage directory changed during recovery".into());
    }
    fs::remove_dir(&directory)?;
    Ok(true)
}

fn clean_stage(target: &Path, expected: &Identity, owner: u32) -> NodeResult<()> {
    let _ = clean_stage_entries(target, expected, owner)?;
    sync_handle(&File::open(target.parent().ok_or("stage parent")?)?)?;
    Ok(())
}

pub(super) fn inspect(config: &NodeConfig, target: &Path) -> NodeResult<()> {
    let stage = path(target)?;
    if stage.try_exists()? {
        check_trusted_path(&stage)?;
    }
    inspect_stage(target, &identity(config, target)?, 0)?;
    Ok(())
}

pub(super) fn cleanup(config: &NodeConfig, target: &Path) -> NodeResult<()> {
    inspect(config, target)?;
    clean_stage(target, &identity(config, target)?, 0)
}

fn create_file_with_sync(path: &Path, bytes: &[u8], sync: bool) -> NodeResult<()> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    file.write_all(bytes)?;
    if sync {
        sync_handle(&file)?;
    }
    Ok(())
}

#[cfg(test)]
fn create_file(path: &Path, bytes: &[u8]) -> NodeResult<()> {
    create_file_with_sync(path, bytes, false)
}

fn write_owned(
    target: &Path,
    bytes: &[u8],
    replace: bool,
    expected: &Identity,
    owner: u32,
) -> NodeResult<()> {
    if bytes.len() > MAX_PAYLOAD {
        return Err("node record exceeds staged byte limit".into());
    }
    let identity_bytes = serde_json::to_vec(expected)?;
    if identity_bytes.len() > MAX_PAYLOAD {
        return Err("node stage identity exceeds staged byte limit".into());
    }
    let parent = target.parent().ok_or("stage parent")?;
    let _ = clean_stage_entries(target, expected, owner)?;
    let directory = path(target)?;
    fs::DirBuilder::new().mode(0o700).create(&directory)?;
    create_file_with_sync(&directory.join("identity.json"), &identity_bytes, false)?;
    let payload_path = directory.join("payload");
    create_file_with_sync(&payload_path, bytes, true)?;
    if replace {
        fs::rename(&payload_path, target)?;
    } else {
        // The target is published atomically and can never clobber a previous
        // identity. A crash leaves at most another link to the same inode.
        fs::hard_link(&payload_path, target)?;
        fs::remove_file(&payload_path)?;
    }
    fs::remove_file(directory.join("identity.json"))?;
    fs::remove_dir(&directory)?;
    sync_handle(&File::open(parent)?)?;
    Ok(())
}

pub(super) fn write(
    config: &NodeConfig,
    target: &Path,
    bytes: &[u8],
    replace: bool,
) -> NodeResult<()> {
    check_trusted_path(target.parent().ok_or("stage parent")?)?;
    write_owned(target, bytes, replace, &identity(config, target)?, 0)
}

fn ensure_staging_pool(config: &NodeConfig, owner: u32) -> NodeResult<PathBuf> {
    let pool = config.state_dir.join(STAGING_POOL_DIR);
    match fs::DirBuilder::new().mode(0o700).create(&pool) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(error) => return Err(error.into()),
    }
    if owner == 0 {
        check_trusted_path(&pool)?;
    }
    let metadata = fs::symlink_metadata(&pool)?;
    if !metadata.is_dir()
        || metadata.file_type().is_symlink()
        || metadata.uid() != owner
        || metadata.mode() & 0o077 != 0
    {
        return Err("untrusted staging pool directory".into());
    }
    Ok(pool)
}

fn write_pooled_owned(
    config: &NodeConfig,
    target: &Path,
    bytes: &[u8],
    replace: bool,
    owner: u32,
    lock: Option<&RwLock<()>>,
) -> NodeResult<()> {
    if bytes.len() > MAX_PAYLOAD {
        return Err("node record exceeds staged byte limit".into());
    }
    let expected = identity(config, target)?;
    let identity_bytes = serde_json::to_vec(&expected)?;
    if identity_bytes.len() > MAX_PAYLOAD {
        return Err("node stage identity exceeds staged byte limit".into());
    }
    let parent = target.parent().ok_or("stage parent")?;
    let pool = ensure_staging_pool(config, owner)?;
    let seq = STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage_dir = pool.join(format!("{}-{seq}", std::process::id()));
    fs::DirBuilder::new().mode(0o700).create(&stage_dir)?;
    let identity_path = stage_dir.join("identity.json");
    let payload_path = stage_dir.join("payload");
    let stage_res = (|| -> NodeResult<()> {
        create_file_with_sync(&identity_path, &identity_bytes, false)?;
        // File fsync runs strictly OUTSIDE node_state_lock so concurrent readers
        // and writers on distinct slots never stall on storage latency.
        create_file_with_sync(&payload_path, bytes, true)
    })();
    if let Err(error) = stage_res {
        let _ = fs::remove_file(&payload_path);
        let _ = fs::remove_file(&identity_path);
        let _ = fs::remove_dir(&stage_dir);
        return Err(error);
    }
    // Hold node_state_lock.write() ONLY for the atomic rename/hard_link+unlink
    // syscalls so no concurrent reader ever observes target with nlink == 2.
    let publish_res: std::io::Result<()> = {
        let _guard = lock.map(|l| l.write().unwrap_or_else(std::sync::PoisonError::into_inner));
        if replace {
            fs::rename(&payload_path, target)
        } else {
            fs::hard_link(&payload_path, target).and_then(|()| fs::remove_file(&payload_path))
        }
    };
    if let Err(error) = publish_res {
        let _ = fs::remove_file(&payload_path);
        let _ = fs::remove_file(&identity_path);
        let _ = fs::remove_dir(&stage_dir);
        return Err(error.into());
    }
    fs::remove_file(&identity_path)?;
    fs::remove_dir(&stage_dir)?;
    // Parent directory fsync runs strictly AFTER releasing node_state_lock.
    sync_handle(&File::open(parent)?)?;
    Ok(())
}

/// Stage in `state_dir/.staging/<pid>-<seq>/`, fsync outside `lock`, acquire
/// `lock.write()` ONLY for the atomic `rename`/`hard_link`, and fsync parent
/// strictly after releasing `lock`.
pub(super) fn write_with_lock(
    config: &NodeConfig,
    target: &Path,
    bytes: &[u8],
    replace: bool,
    lock: Option<&RwLock<()>>,
) -> NodeResult<()> {
    check_trusted_path(target.parent().ok_or("stage parent")?)?;
    write_pooled_owned(config, target, bytes, replace, 0, lock)
}

fn cleanup_staging_pool_owned(config: &NodeConfig, owner: u32) -> NodeResult<()> {
    let pool = config.state_dir.join(STAGING_POOL_DIR);
    let metadata = match fs::symlink_metadata(&pool) {
        Ok(meta) => meta,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error.into()),
    };
    if owner == 0 {
        check_trusted_path(&pool)?;
    }
    if !metadata.is_dir()
        || metadata.file_type().is_symlink()
        || metadata.uid() != owner
        || metadata.mode() & 0o077 != 0
    {
        return Err("untrusted staging pool directory".into());
    }
    let mapping = format!("{:x}", Sha256::digest(serde_json::to_vec(config)?));
    let mut removed = false;
    for entry in fs::read_dir(&pool)? {
        let dir = entry?.path();
        if owner == 0 {
            check_trusted_path(&dir)?;
        }
        let dir_meta = fs::symlink_metadata(&dir)?;
        if !dir_meta.is_dir()
            || dir_meta.file_type().is_symlink()
            || dir_meta.uid() != owner
            || dir_meta.mode() & 0o077 != 0
        {
            return Err("untrusted staging pool entry".into());
        }
        for child in fs::read_dir(&dir)? {
            if !child?
                .file_name()
                .to_str()
                .is_some_and(|name| STAGE_FILES.contains(&name))
            {
                return Err("unknown staging pool entry file".into());
            }
        }
        let identity_path = dir.join("identity.json");
        let payload_path = dir.join("payload");
        let id_file = owned_file(&identity_path, owner)?;
        let payload_file = owned_file(&payload_path, owner)?;
        if let Some(id_meta) = &id_file {
            let parsed: Identity = serde_json::from_slice(&fs::read(&identity_path)?)?;
            if parsed.version != 1 || parsed.mapping != mapping {
                return Err("staging pool entry mapping mismatch".into());
            }
            let _ = id_meta;
        } else if payload_file.is_some() {
            return Err("staging pool payload missing identity".into());
        }
        remove_file(&payload_path, payload_file.as_ref(), owner)?;
        remove_file(&identity_path, id_file.as_ref(), owner)?;
        fs::remove_dir(&dir)?;
        removed = true;
    }
    if removed {
        sync_handle(&File::open(&pool)?)?;
    }
    Ok(())
}

/// Remove stale deterministic entries from `state_dir/.staging/` during cold
/// boot recovery (single-threaded, before workers start).
pub(super) fn cleanup_staging_pool(config: &NodeConfig) -> NodeResult<()> {
    cleanup_staging_pool_owned(config, 0)
}

#[cfg(test)]
pub(super) fn write_with_lock_for_test(
    config: &NodeConfig,
    target: &Path,
    bytes: &[u8],
    replace: bool,
    owner: u32,
    lock: Option<&RwLock<()>>,
) -> NodeResult<()> {
    write_pooled_owned(config, target, bytes, replace, owner, lock)
}

#[cfg(test)]
pub(super) fn cleanup_staging_pool_for_test(config: &NodeConfig, owner: u32) -> NodeResult<()> {
    cleanup_staging_pool_owned(config, owner)
}

#[cfg(test)]
pub(super) fn write_for_test(
    config: &NodeConfig,
    target: &Path,
    bytes: &[u8],
    replace: bool,
    owner: u32,
) -> NodeResult<()> {
    write_owned(target, bytes, replace, &identity(config, target)?, owner)
}

#[cfg(test)]
pub(super) fn inspect_for_test(config: &NodeConfig, target: &Path, owner: u32) -> NodeResult<()> {
    inspect_stage(target, &identity(config, target)?, owner)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    fn expected(target: &Path) -> Identity {
        Identity {
            version: 1,
            mapping: "fixed-config".into(),
            target: target.to_owned(),
        }
    }
    fn stage(target: &Path) -> PathBuf {
        let stage = path(target).unwrap();
        fs::DirBuilder::new().mode(0o700).create(&stage).unwrap();
        stage
    }
    fn owner() -> u32 {
        rustix::process::geteuid().as_raw()
    }

    #[test]
    fn every_interrupted_owned_stage_can_resume_without_reusing_identity() {
        for cut in 0..5 {
            let directory = tempfile::tempdir().unwrap();
            let target = directory.path().join("record.json");
            let identity = expected(&target);
            let stage = stage(&target);
            let bytes = serde_json::to_vec(&identity).unwrap();
            if cut >= 1 {
                create_file(
                    &stage.join("identity.json"),
                    if cut == 1 {
                        &bytes[..bytes.len() / 2]
                    } else {
                        &bytes
                    },
                )
                .unwrap();
            }
            if cut >= 3 {
                create_file(&stage.join("payload"), b"partial old payload").unwrap();
            }
            if cut == 4 {
                fs::hard_link(stage.join("payload"), &target).unwrap();
            }
            let restored: Identity =
                serde_json::from_slice(&serde_json::to_vec(&identity).unwrap()).unwrap();
            clean_stage(&target, &restored, owner()).unwrap();
            assert!(!stage.exists());
            if cut == 4 {
                assert_eq!(fs::read(&target).unwrap(), b"partial old payload");
            }
            write_owned(&target, b"next record", cut == 4, &restored, owner()).unwrap();
            assert_eq!(fs::read(&target).unwrap(), b"next record");
            assert!(!stage.exists());
        }
    }

    #[test]
    fn foreign_stage_cannot_be_deleted_or_hide_uncommitted_payload() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("record.json");
        let stage = stage(&target);
        create_file(&stage.join("payload"), b"foreign").unwrap();
        assert!(clean_stage(&target, &expected(&target), owner()).is_err());
        assert!(stage.join("payload").exists());
        fs::remove_file(stage.join("payload")).unwrap();
        create_file(&stage.join("identity.json"), b"wrong identity").unwrap();
        assert!(clean_stage(&target, &expected(&target), owner()).is_err());
        fs::set_permissions(&stage, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(clean_stage(&target, &expected(&target), owner()).is_err());
    }

    #[test]
    fn new_write_never_overwrites_an_authoritative_record() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("record.json");
        let identity = expected(&target);
        write_owned(&target, b"first", false, &identity, owner()).unwrap();
        assert!(write_owned(&target, b"second", false, &identity, owner()).is_err());
        assert_eq!(fs::read(&target).unwrap(), b"first");
        clean_stage(&target, &identity, owner()).unwrap();
        assert_eq!(fs::read(&target).unwrap(), b"first");
    }
    #[test]
    fn exact_stage_cleanup_refuses_replaced_file_and_syncs_absent_retry() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("record.json");
        let stage = stage(&target);
        let payload = stage.join("payload");
        create_file(&payload, b"old").unwrap();
        let observed = owned_file(&payload, owner()).unwrap().unwrap();
        fs::rename(&payload, stage.join("saved")).unwrap();
        create_file(&payload, b"old").unwrap();
        assert!(remove_file(&payload, Some(&observed), owner()).is_err());
        assert_eq!(fs::read(payload).unwrap(), b"old");
        let absent = directory.path().join("absent.json");
        clean_stage(&absent, &expected(&absent), owner()).unwrap();
    }

    #[test]
    fn write_owned_uses_two_syncs_and_preserves_atomic_durability() {
        let directory = tempfile::tempdir().unwrap();
        let target = directory.path().join("record.json");
        let identity = expected(&target);

        TEST_SYNC_COUNT.with(|count| count.set(0));
        write_owned(&target, b"initial-payload", false, &identity, owner()).unwrap();
        assert_eq!(TEST_SYNC_COUNT.with(std::cell::Cell::get), 2);
        assert_eq!(fs::read(&target).unwrap(), b"initial-payload");
        assert!(!path(&target).unwrap().exists());

        TEST_SYNC_COUNT.with(|count| count.set(0));
        write_owned(&target, b"replaced-payload", true, &identity, owner()).unwrap();
        assert_eq!(TEST_SYNC_COUNT.with(std::cell::Cell::get), 2);
        assert_eq!(fs::read(&target).unwrap(), b"replaced-payload");
        assert!(!path(&target).unwrap().exists());
    }
}
