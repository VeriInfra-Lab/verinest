//! Config-bound deterministic staging pool for trusted node records. Only an
//! exact owned entry inside `state_dir/.staging/` is recoverable on cold boot;
//! arbitrary temporary files stay unknown.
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
    let expected_prefix = format!("{{\"version\":1,\"mapping\":\"{mapping}\",\"target\":");
    let mut removed = false;
    for entry in fs::read_dir(&pool)? {
        let entry = entry?;
        let dir = entry.path();
        let dir_name = entry
            .file_name()
            .into_string()
            .map_err(|_| "non-UTF8 staging pool entry name")?;
        let Some((pid_str, seq_str)) = dir_name.split_once('-') else {
            return Err("unexpected staging pool entry name".into());
        };
        if pid_str.is_empty()
            || seq_str.is_empty()
            || !pid_str.bytes().all(|b| b.is_ascii_digit())
            || !seq_str.bytes().all(|b| b.is_ascii_digit())
        {
            return Err("unexpected staging pool entry name".into());
        }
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
        // Never call serde_json::from_slice during cold boot: a crash mid-write
        // leaves a 0-byte or truncated identity.json that must be cleaned
        // idempotently instead of locking up startup on EOF.
        if id_file.is_some() {
            let actual = fs::read(&identity_path)?;
            if actual.len() <= expected_prefix.len() {
                if !expected_prefix.as_bytes().starts_with(&actual) || payload_file.is_some() {
                    return Err("staging pool entry identity prefix mismatch".into());
                }
            } else if !actual.starts_with(expected_prefix.as_bytes()) {
                return Err("staging pool entry mapping mismatch".into());
            }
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
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    fn owner() -> u32 {
        rustix::process::geteuid().as_raw()
    }

    fn test_config(state_dir: &Path) -> NodeConfig {
        let mut config = super::super::host_slots::tests::test_node_config(state_dir);
        config.state_dir = state_dir.to_owned();
        config
    }

    #[test]
    fn cleanup_staging_pool_handles_zero_byte_truncated_and_complete_entries() {
        for cut in 0..6 {
            let dir = tempfile::tempdir().unwrap();
            let config = test_config(dir.path());
            let pool = ensure_staging_pool(&config, owner()).unwrap();
            let stage_dir = pool.join(format!("1234-{cut}"));
            fs::DirBuilder::new()
                .mode(0o700)
                .create(&stage_dir)
                .unwrap();
            let target = dir.path().join("record.json");
            let id_bytes = serde_json::to_vec(&identity(&config, &target).unwrap()).unwrap();
            match cut {
                0 => {} // empty stage dir
                1 => create_file_with_sync(&stage_dir.join("identity.json"), b"", false).unwrap(),
                2 => {
                    create_file_with_sync(&stage_dir.join("identity.json"), &id_bytes[..10], false)
                        .unwrap();
                }
                3 => create_file_with_sync(
                    &stage_dir.join("identity.json"),
                    &id_bytes[..id_bytes.len() - 4],
                    false,
                )
                .unwrap(),
                4 => {
                    create_file_with_sync(&stage_dir.join("identity.json"), &id_bytes, false)
                        .unwrap();
                }
                _ => {
                    create_file_with_sync(&stage_dir.join("identity.json"), &id_bytes, false)
                        .unwrap();
                    create_file_with_sync(&stage_dir.join("payload"), b"partial", false).unwrap();
                }
            }
            cleanup_staging_pool_owned(&config, owner()).unwrap();
            assert!(!stage_dir.exists(), "cut {cut} must be cleaned");
            // Idempotent repeat cleanup.
            cleanup_staging_pool_owned(&config, owner()).unwrap();
        }
    }

    #[test]
    fn cleanup_staging_pool_rejects_foreign_mapping_and_untrusted_permissions() {
        let dir = tempfile::tempdir().unwrap();
        let config = test_config(dir.path());
        let pool = ensure_staging_pool(&config, owner()).unwrap();

        let bad_payload = pool.join("100-0");
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&bad_payload)
            .unwrap();
        create_file_with_sync(&bad_payload.join("payload"), b"foreign", false).unwrap();
        assert!(cleanup_staging_pool_owned(&config, owner()).is_err());
        fs::remove_dir_all(&bad_payload).unwrap();

        let bad_id = pool.join("100-1");
        fs::DirBuilder::new().mode(0o700).create(&bad_id).unwrap();
        create_file_with_sync(&bad_id.join("identity.json"), b"wrong identity", false).unwrap();
        assert!(cleanup_staging_pool_owned(&config, owner()).is_err());
        fs::remove_dir_all(&bad_id).unwrap();

        let loose = pool.join("100-2");
        fs::DirBuilder::new().mode(0o700).create(&loose).unwrap();
        fs::set_permissions(&loose, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(cleanup_staging_pool_owned(&config, owner()).is_err());
    }

    #[test]
    fn write_pooled_uses_two_syncs_and_never_overwrites_authoritative_record() {
        let dir = tempfile::tempdir().unwrap();
        let config = test_config(dir.path());
        let target = dir.path().join("record.json");
        let lock = RwLock::new(());

        TEST_SYNC_COUNT.with(|count| count.set(0));
        write_pooled_owned(&config, &target, b"first", false, owner(), Some(&lock)).unwrap();
        assert_eq!(TEST_SYNC_COUNT.with(std::cell::Cell::get), 2);
        assert_eq!(fs::read(&target).unwrap(), b"first");
        assert!(
            write_pooled_owned(&config, &target, b"second", false, owner(), Some(&lock)).is_err()
        );
        assert_eq!(fs::read(&target).unwrap(), b"first");

        TEST_SYNC_COUNT.with(|count| count.set(0));
        write_pooled_owned(&config, &target, b"replaced", true, owner(), Some(&lock)).unwrap();
        assert_eq!(TEST_SYNC_COUNT.with(std::cell::Cell::get), 2);
        assert_eq!(fs::read(&target).unwrap(), b"replaced");
        assert!(
            fs::read_dir(dir.path().join(STAGING_POOL_DIR))
                .unwrap()
                .next()
                .is_none()
        );
    }
}
