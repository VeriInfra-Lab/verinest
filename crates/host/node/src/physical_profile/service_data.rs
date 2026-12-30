//! Bounded observation of pre-provisioned service material, not a new quota.
use sandproof_controller_service::physical_storage::{PhysicalServiceData, PhysicalStorageProfile};
use std::{
    collections::BTreeSet,
    error::Error,
    fs,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::PathBuf,
    time::{Duration, Instant},
};

type Result = std::result::Result<(), Box<dyn Error>>;
struct ObservedDirectory {
    path: PathBuf,
    identity: (u64, u64),
    stamp: (i64, i64, i64, i64),
}

const MIN_SCAN_DEADLINE_SECS: u64 = 10;
const MAX_SCAN_DEADLINE_SECS: u64 = 300;

/// Derive the `service_data` startup observation deadline from total configured
/// inode budgets and pool host slots (floor `10s`, ceiling `300s`).
pub(super) fn derive_scan_deadline(total_inodes: u64, pool_slots: u64) -> Duration {
    let inode_bonus_secs = total_inodes / 4096;
    let slot_bonus_secs = pool_slots / 8;
    let secs = MIN_SCAN_DEADLINE_SECS
        .saturating_add(inode_bonus_secs)
        .saturating_add(slot_bonus_secs)
        .min(MAX_SCAN_DEADLINE_SECS);
    Duration::from_secs(secs)
}

pub(super) fn validate(profile: &PhysicalStorageProfile, device: u64, trusted: bool) -> Result {
    let total_inodes = profile.service_data.iter().fold(0_u64, |acc, service| {
        acc.saturating_add(service.inode_budget)
    });
    let pool_slots = profile
        .pools
        .iter()
        .fold(0_u64, |acc, pool| acc.saturating_add(pool.max_host_slots));
    let deadline = Instant::now() + derive_scan_deadline(total_inodes, pool_slots);
    for service in &profile.service_data {
        inventory(service, device, trusted, deadline)?;
    }
    Ok(())
}

fn exact(metadata: &fs::Metadata, service: &PhysicalServiceData, device: u64) -> Result {
    if ![metadata.is_dir(), metadata.is_file()].contains(&true)
        || metadata.uid() != service.owner_uid
        || metadata.dev() != device
        || metadata.mode() & 0o077 != 0
        || (metadata.is_file() && metadata.nlink() != 1)
    {
        return Err("service material must have its exact private owner/filesystem/type".into());
    }
    Ok(())
}

fn identity(metadata: &fs::Metadata) -> (u64, u64) {
    (metadata.dev(), metadata.ino())
}
fn directory_stamp(metadata: &fs::Metadata) -> (i64, i64, i64, i64) {
    (
        metadata.mtime(),
        metadata.mtime_nsec(),
        metadata.ctime(),
        metadata.ctime_nsec(),
    )
}

fn inventory(
    service: &PhysicalServiceData,
    device: u64,
    trusted: bool,
    deadline: Instant,
) -> Result {
    if !fs::symlink_metadata(&service.root)?.is_dir() {
        return Err("service material root must be a registered directory".into());
    }
    let mut pending = vec![service.root.clone()];
    let mut observed = BTreeSet::new();
    let mut directories = Vec::new();
    let mut bytes = 0u64;
    while let Some(path) = pending.pop() {
        if Instant::now() >= deadline {
            return Err("service material observation deadline exceeded".into());
        }
        if trusted {
            sandbox_runtime::check_trusted_path_for_owner(&path, service.owner_uid)?;
        }
        let before = fs::symlink_metadata(&path)?;
        exact(&before, service, device)?;
        if !observed.insert(identity(&before)) || observed.len() as u64 > service.inode_budget {
            return Err("service material aliases or exceeds its complete inode provision".into());
        }
        if before.is_dir() {
            for entry in fs::read_dir(&path)? {
                if (observed.len() + pending.len()) as u64 >= service.inode_budget {
                    return Err("service material exceeds its complete inode provision".into());
                }
                pending.push(entry?.path());
            }
            directories.push(ObservedDirectory {
                path,
                identity: identity(&before),
                stamp: directory_stamp(&before),
            });
        } else {
            let file = fs::OpenOptions::new()
                .read(true)
                .custom_flags(i32::try_from(
                    (rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK).bits(),
                )?)
                .open(&path)?;
            let opened = file.metadata()?;
            let current = fs::symlink_metadata(&path)?;
            exact(&opened, service, device)?;
            exact(&current, service, device)?;
            if identity(&before) != identity(&opened) || identity(&opened) != identity(&current) {
                return Err("service material file identity changed during observation".into());
            }
            bytes = bytes
                .checked_add(before.len().max(opened.len()).max(current.len()))
                .ok_or("service material byte count overflow")?;
            if bytes > service.peak_bytes {
                return Err("service material exceeds its complete logical byte provision".into());
            }
        }
    }
    for directory in directories {
        if Instant::now() >= deadline {
            return Err("service material observation deadline exceeded".into());
        }
        let current = fs::symlink_metadata(directory.path)?;
        exact(&current, service, device)?;
        if identity(&current) != directory.identity || directory_stamp(&current) != directory.stamp
        {
            return Err("service material directory changed during observation".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_deadline_scales_with_inodes_and_slots_and_clamps() {
        assert_eq!(derive_scan_deadline(0, 0), Duration::from_secs(10));
        assert_eq!(derive_scan_deadline(4096 * 4, 64), Duration::from_secs(22));
        assert!(derive_scan_deadline(65536, 256) > derive_scan_deadline(4096, 16));
        assert_eq!(
            derive_scan_deadline(u64::MAX, u64::MAX),
            Duration::from_mins(5)
        );
    }

    /// Simulates Mode-1 `Fork` private restore-memory cloning (independent
    /// `0o400`, `nlink == 1` inode placed inside the child jail outside
    /// `<store_root>`, matching `SnapshotBundle::clone_for_restore`) and
    /// verifies `service_data::validate` passes both while the child sandbox
    /// is in-flight AND after the child sandbox is destroyed.
    #[test]
    fn fork_private_clone_preserves_service_data_invariants_inflight_and_destroyed() {
        use std::os::unix::fs::PermissionsExt as _;

        let root = tempfile::tempdir().unwrap();
        let store_root = root.path().join("store");
        let bundle_dir = store_root.join("capture-abc");
        let child_jail = root.path().join("jail-child-1").join("restore");
        fs::create_dir_all(&bundle_dir).unwrap();
        fs::set_permissions(&store_root, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&bundle_dir, fs::Permissions::from_mode(0o700)).unwrap();

        let source_mem = bundle_dir.join("memory.bin");
        let payload = vec![0x5a_u8; 4096];
        fs::write(&source_mem, &payload).unwrap();
        fs::set_permissions(&source_mem, fs::Permissions::from_mode(0o400)).unwrap();

        let owner_uid = fs::symlink_metadata(&store_root).unwrap().uid();
        let device = fs::symlink_metadata(&store_root).unwrap().dev();
        let profile = PhysicalStorageProfile {
            device_id: "test-dev".into(),
            total_bytes: 1024 * 1024,
            filesystem_overhead_bytes: 0,
            total_inodes: 64,
            reserved_inodes: 0,
            host_template_caches: vec![],
            pools: vec![],
            service_data: vec![PhysicalServiceData {
                id: sandproof_protocol::ResourceId::try_from("snapshot-store").unwrap(),
                root: store_root.clone(),
                owner_uid,
                peak_bytes: payload.len() as u64,
                inode_budget: 3, // store_root + capture-abc + memory.bin (no .fork-shared!)
                on_demand_capture: false,
            }],
        };

        // 1. Fork child in-flight: independent private clone outside store_root.
        fs::create_dir_all(&child_jail).unwrap();
        let child_mem = child_jail.join("restore-memory.bin");
        fs::copy(&source_mem, &child_mem).unwrap();
        fs::set_permissions(&child_mem, fs::Permissions::from_mode(0o400)).unwrap();

        let src_meta = fs::symlink_metadata(&source_mem).unwrap();
        let dst_meta = fs::symlink_metadata(&child_mem).unwrap();
        assert_eq!(src_meta.nlink(), 1);
        assert_eq!(dst_meta.nlink(), 1);
        assert_eq!(src_meta.mode() & 0o077, 0);
        assert_eq!(dst_meta.mode() & 0o077, 0);
        assert_ne!(src_meta.ino(), dst_meta.ino());
        validate(&profile, device, false).unwrap();

        // 2. Fork child destroyed: source bundle remains intact and exact.
        fs::remove_dir_all(root.path().join("jail-child-1")).unwrap();
        let src_after = fs::symlink_metadata(&source_mem).unwrap();
        assert_eq!(src_after.nlink(), 1);
        assert_eq!(src_after.mode() & 0o077, 0);
        assert_eq!(src_after.len(), payload.len() as u64);
        validate(&profile, device, false).unwrap();
    }
}
