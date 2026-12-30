//! Per-bundle shared read-only `memory.bin` backing with POSIX ACLs (`0 unsafe`).
//!
//! When `!track_dirty_pages` and running as Linux root, concurrent restores from
//! the same immutable sealed bundle hardlink `<jail>/root/restore/restore-memory.bin`
//! to `<store_root>/.fork-shared/<dir_key_hex>.mem` so all K children share one
//! physical inode and one kernel page cache without ever modifying
//! `original/memory.bin` (`nlink == 1`, exact `FileStamp` preserved).
//!
//! Cross-tenant isolation: `.fork-shared/<dir_key_hex>.mem` is `root:root`,
//! `ACL_USER_OBJ = r--`, `ACL_GROUP_OBJ = ---`, `ACL_MASK = r--`, `ACL_OTHER = ---`,
//! and sorted deduplicated `ACL_USER = <vm_uid>:r--` entries only for authorized
//! restoring VMs (never write/exec bits). If `EOPNOTSUPP`/`ENOSYS` or ACL entries
//! would exceed `MAX_SHARED_MEMORY_ACL_USERS`, callers fall back safely to private
//! `clone_for_restore`.

use super::{
    FileStamp, SnapshotArtifact, SnapshotBundle, clone_whole_file, invalid, matches_entry, os_error,
};
use crate::RuntimeError;
use rustix::fs::{self, AtFlags, Mode, OFlags, XattrFlags};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs::{File, Permissions},
    os::unix::fs::{MetadataExt, PermissionsExt},
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

pub(crate) const FORK_SHARED_DIR: &str = ".fork-shared";
pub(crate) const MAX_SHARED_MEMORY_ACL_USERS: usize = 512;

const POSIX_ACL_XATTR_NAME: &str = "system.posix_acl_access";
const POSIX_ACL_XATTR_VERSION: u32 = 2;
const ACL_USER_OBJ: u16 = 0x0001;
const ACL_USER: u16 = 0x0002;
const ACL_GROUP_OBJ: u16 = 0x0004;
const ACL_MASK: u16 = 0x0010;
const ACL_OTHER: u16 = 0x0020;
const ACL_READ: u16 = 0x0004;
const ACL_UNDEFINED_ID: u32 = u32::MAX;
const ACL_HEADER_BYTES: usize = 4;
const ACL_ENTRY_BYTES: usize = 8;
const MAX_ACL_XATTR_BYTES: usize =
    ACL_HEADER_BYTES + (4 + MAX_SHARED_MEMORY_ACL_USERS) * ACL_ENTRY_BYTES;

type SharedDirCacheKey = (u64, u64, u32);
type DirIdentity = (u64, u64);

static SHARED_MEMORY_LOCK: Mutex<()> = Mutex::new(());
// Guarded by SHARED_MEMORY_LOCK: maps (store_dev, store_ino, project_id) ->
// verified (fork_shared_dev, fork_shared_ino) so K=64 concurrent restores skip
// 63/64 serialized `lsattr -pd` subprocess forks while keeping matches_entry()
// unconditional and preventing cross-project/None poisoning.
static VERIFIED_SHARED_DIRS: Mutex<BTreeMap<SharedDirCacheKey, DirIdentity>> =
    Mutex::new(BTreeMap::new());
static SHARED_TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn shared_dir_cache_hit(
    cache: &BTreeMap<SharedDirCacheKey, DirIdentity>,
    key: SharedDirCacheKey,
    dir_id: DirIdentity,
) -> bool {
    cache.get(&key).copied() == Some(dir_id)
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum AclMerge {
    Unchanged,
    Updated(Vec<u8>),
    TooManyUsers,
}

pub(super) enum SharedLinkOutcome {
    Linked(File),
    FallbackPrivate,
}

fn push_acl_entry(out: &mut Vec<u8>, tag: u16, perm: u16, id: u32) {
    out.extend_from_slice(&tag.to_le_bytes());
    out.extend_from_slice(&perm.to_le_bytes());
    out.extend_from_slice(&id.to_le_bytes());
}

fn read_acl_entry(bytes: &[u8]) -> (u16, u16, u32) {
    let tag = u16::from_le_bytes([bytes[0], bytes[1]]);
    let perm = u16::from_le_bytes([bytes[2], bytes[3]]);
    let id = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    (tag, perm, id)
}

/// Encode a canonical Linux `posix_acl_xattr_header` v2 granting read-only
/// access exclusively to root (`USER_OBJ`) and the sorted `users` UIDs.
pub(crate) fn encode_readonly_acl(users: &BTreeSet<u32>) -> Result<Vec<u8>, RuntimeError> {
    if users.len() > MAX_SHARED_MEMORY_ACL_USERS {
        return Err(invalid("shared memory ACL exceeds max user entries"));
    }
    if users.contains(&0) || users.contains(&ACL_UNDEFINED_ID) {
        return Err(invalid("shared memory ACL contains reserved uid"));
    }
    let mut out = Vec::with_capacity(ACL_HEADER_BYTES + (4 + users.len()) * ACL_ENTRY_BYTES);
    out.extend_from_slice(&POSIX_ACL_XATTR_VERSION.to_le_bytes());
    push_acl_entry(&mut out, ACL_USER_OBJ, ACL_READ, ACL_UNDEFINED_ID);
    for &uid in users {
        push_acl_entry(&mut out, ACL_USER, ACL_READ, uid);
    }
    push_acl_entry(&mut out, ACL_GROUP_OBJ, 0, ACL_UNDEFINED_ID);
    push_acl_entry(&mut out, ACL_MASK, ACL_READ, ACL_UNDEFINED_ID);
    push_acl_entry(&mut out, ACL_OTHER, 0, ACL_UNDEFINED_ID);
    Ok(out)
}

/// Strictly decode and verify a canonical read-only POSIX ACL. Rejects any
/// write/exec bits, group/other permissions, duplicate or unsorted UIDs, or
/// unexpected tags.
pub(crate) fn decode_readonly_acl(bytes: &[u8]) -> Result<BTreeSet<u32>, RuntimeError> {
    let min_len = ACL_HEADER_BYTES + 4 * ACL_ENTRY_BYTES;
    if bytes.len() < min_len || !(bytes.len() - ACL_HEADER_BYTES).is_multiple_of(ACL_ENTRY_BYTES) {
        return Err(invalid("shared memory ACL byte length invalid"));
    }
    let version = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    if version != POSIX_ACL_XATTR_VERSION {
        return Err(invalid("shared memory ACL version mismatch"));
    }
    let entries: Vec<(u16, u16, u32)> = bytes[ACL_HEADER_BYTES..]
        .chunks_exact(ACL_ENTRY_BYTES)
        .map(read_acl_entry)
        .collect();
    if entries[0] != (ACL_USER_OBJ, ACL_READ, ACL_UNDEFINED_ID) {
        return Err(invalid("shared memory ACL USER_OBJ must be read-only"));
    }
    let tail = entries.len() - 3;
    if entries[tail] != (ACL_GROUP_OBJ, 0, ACL_UNDEFINED_ID)
        || entries[tail + 1] != (ACL_MASK, ACL_READ, ACL_UNDEFINED_ID)
        || entries[tail + 2] != (ACL_OTHER, 0, ACL_UNDEFINED_ID)
    {
        return Err(invalid(
            "shared memory ACL tail must deny group/other and mask read-only",
        ));
    }
    let mut users = BTreeSet::new();
    let mut prev: Option<u32> = None;
    for &(tag, perm, uid) in &entries[1..tail] {
        if tag != ACL_USER || perm != ACL_READ || uid == 0 || uid == ACL_UNDEFINED_ID {
            return Err(invalid(
                "shared memory ACL contains non-readonly user entry",
            ));
        }
        if prev.is_some_and(|p| uid <= p) {
            return Err(invalid("shared memory ACL user entries unsorted/duplicate"));
        }
        prev = Some(uid);
        users.insert(uid);
    }
    if users.len() > MAX_SHARED_MEMORY_ACL_USERS {
        return Err(invalid("shared memory ACL exceeds max user entries"));
    }
    Ok(users)
}

/// Merge `vm_uid:r--` into an existing canonical read-only ACL, returning
/// `TooManyUsers` if adding a new entry would exceed `MAX_SHARED_MEMORY_ACL_USERS`.
pub(crate) fn merge_readonly_acl_bytes(
    existing: Option<&[u8]>,
    vm_uid: u32,
) -> Result<AclMerge, RuntimeError> {
    if vm_uid == 0 || vm_uid == ACL_UNDEFINED_ID {
        return Ok(AclMerge::Unchanged);
    }
    let mut users = match existing {
        Some(bytes) => decode_readonly_acl(bytes)?,
        None => BTreeSet::new(),
    };
    if users.contains(&vm_uid) {
        return Ok(AclMerge::Unchanged);
    }
    if users.len() >= MAX_SHARED_MEMORY_ACL_USERS {
        return Ok(AclMerge::TooManyUsers);
    }
    users.insert(vm_uid);
    Ok(AclMerge::Updated(encode_readonly_acl(&users)?))
}

fn shared_memory_name(key: &[u8; 32]) -> String {
    format!("{}.mem", super::super::hex_32(key))
}

#[cfg(test)]
fn is_valid_mem_name(name: &str) -> bool {
    name.strip_suffix(".mem").is_some_and(|hex| {
        hex.len() == 64
            && hex
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    })
}

fn is_dead_tmp_name(name: &str) -> bool {
    let Some((pid_str, _)) = name.strip_prefix(".tmp-").and_then(|r| r.split_once('-')) else {
        return false;
    };
    let Ok(pid) = pid_str.parse::<u32>() else {
        return false;
    };
    pid != std::process::id()
        && matches!(
            std::fs::symlink_metadata(format!("/proc/{pid}")),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound
        )
}

fn open_or_create_fork_shared_dir(
    store_dir: &File,
    layout: &crate::SnapshotLayout,
    owner: u32,
) -> Result<Option<File>, RuntimeError> {
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let (dir, created) = match fs::openat(store_dir, FORK_SHARED_DIR, flags, Mode::empty()) {
        Ok(fd) => (File::from(fd), false),
        Err(rustix::io::Errno::NOENT) => {
            let created = match fs::mkdirat(store_dir, FORK_SHARED_DIR, Mode::RWXU) {
                Ok(()) => true,
                Err(rustix::io::Errno::EXIST) => false,
                Err(err) => return Err(os_error(err)),
            };
            let fd =
                fs::openat(store_dir, FORK_SHARED_DIR, flags, Mode::empty()).map_err(os_error)?;
            (File::from(fd), created)
        }
        Err(err) => return Err(os_error(err)),
    };
    let meta = dir.metadata()?;
    if !super::super::trusted_directory(&meta, owner, true) || (meta.mode() & 0o7777) != 0o700 {
        return Err(invalid("fork-shared directory owner or mode invalid"));
    }
    matches_entry(store_dir, OsStr::new(FORK_SHARED_DIR), &dir)?;
    let store_meta = store_dir.metadata()?;
    let cache_key = layout
        .capture_project_id()
        .map(|project_id| (store_meta.dev(), store_meta.ino(), project_id));
    let dir_id = (meta.dev(), meta.ino());
    if created {
        if layout.assign_new_capture_project(&dir).is_err() {
            if let Some(key) = cache_key {
                VERIFIED_SHARED_DIRS
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .remove(&key);
            }
            // Avoid leaving an unlabelled directory that would cause EXDEV later.
            let _ = fs::unlinkat(store_dir, FORK_SHARED_DIR, AtFlags::REMOVEDIR);
            let _ = store_dir.sync_all();
            return Ok(None);
        }
        store_dir.sync_all()?;
        if let Some(key) = cache_key {
            VERIFIED_SHARED_DIRS
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .insert(key, dir_id);
        }
    } else if let Some(key) = cache_key {
        let already_verified = shared_dir_cache_hit(
            &VERIFIED_SHARED_DIRS
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
            key,
            dir_id,
        );
        if !already_verified {
            if layout.require_capture_project(&dir).is_err() {
                VERIFIED_SHARED_DIRS
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .remove(&key);
                return Ok(None);
            }
            VERIFIED_SHARED_DIRS
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .insert(key, dir_id);
        }
    }
    Ok(Some(dir))
}

fn open_fork_shared_dir_if_exists(store_dir: &File, owner: u32) -> Option<File> {
    let dir = File::from(
        fs::openat(
            store_dir,
            FORK_SHARED_DIR,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .ok()?,
    );
    let meta = dir.metadata().ok()?;
    if !super::super::trusted_directory(&meta, owner, true) || (meta.mode() & 0o7777) != 0o700 {
        return None;
    }
    matches_entry(store_dir, OsStr::new(FORK_SHARED_DIR), &dir).ok()?;
    Some(dir)
}

fn is_xattr_unsupported(err: rustix::io::Errno) -> bool {
    matches!(err, rustix::io::Errno::OPNOTSUPP | rustix::io::Errno::NOSYS)
}

fn ensure_acl_grants_readonly(file: &File, vm_uid: u32) -> Result<bool, RuntimeError> {
    let mut buf = vec![0_u8; MAX_ACL_XATTR_BYTES];
    let existing = match fs::fgetxattr(file, POSIX_ACL_XATTR_NAME, &mut buf) {
        Ok(len) => Some(&buf[..len]),
        Err(rustix::io::Errno::NODATA) => None,
        Err(err) if is_xattr_unsupported(err) => return Ok(false),
        Err(err) => return Err(os_error(err)),
    };
    match merge_readonly_acl_bytes(existing, vm_uid)? {
        AclMerge::Unchanged => Ok(true),
        AclMerge::TooManyUsers => Ok(false),
        AclMerge::Updated(acl) => {
            match fs::fsetxattr(file, POSIX_ACL_XATTR_NAME, &acl, XattrFlags::empty()) {
                Ok(()) => Ok(true),
                Err(err) if is_xattr_unsupported(err) => Ok(false),
                Err(err) => Err(os_error(err)),
            }
        }
    }
}

fn create_shared_memory_file(
    bundle: &SnapshotBundle,
    original: &super::OriginalFile,
    shared_dir: &File,
    name: &str,
    vm_uid: u32,
) -> Result<Option<File>, RuntimeError> {
    let seq = SHARED_TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(".tmp-{}-{seq}", std::process::id());
    let tmp_file = File::from(
        fs::openat(
            shared_dir,
            tmp_name.as_str(),
            OFlags::CREATE | OFlags::EXCL | OFlags::RDWR | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::RUSR | Mode::WUSR,
        )
        .map_err(os_error)?,
    );
    let setup_res = (|| -> Result<bool, RuntimeError> {
        clone_whole_file(&original.file, &tmp_file)?;
        if tmp_file.metadata()?.len() != original.measurement.length {
            return Err(invalid("fork-shared clone length differs"));
        }
        if FileStamp::from_metadata(&original.file.metadata()?) != original.stamp {
            return Err(invalid("original bundle memory file changed"));
        }
        matches_entry(
            &bundle.directory,
            OsStr::new(&SnapshotArtifact::Memory.relative_path()),
            &original.file,
        )?;
        fs::fchown(
            &tmp_file,
            Some(rustix::process::Uid::from_raw(0)),
            Some(rustix::process::Gid::from_raw(0)),
        )
        .map_err(os_error)?;
        tmp_file.set_permissions(Permissions::from_mode(0o400))?;
        let mut users = BTreeSet::new();
        users.insert(vm_uid);
        let acl = encode_readonly_acl(&users)?;
        match fs::fsetxattr(&tmp_file, POSIX_ACL_XATTR_NAME, &acl, XattrFlags::empty()) {
            Ok(()) => Ok(true),
            Err(err) if is_xattr_unsupported(err) => Ok(false),
            Err(err) => Err(os_error(err)),
        }
    })();
    match setup_res {
        Ok(true) => {
            tmp_file.sync_all()?;
            if let Err(err) = fs::renameat(shared_dir, tmp_name.as_str(), shared_dir, name) {
                let _ = fs::unlinkat(shared_dir, tmp_name.as_str(), AtFlags::empty());
                return Err(os_error(err));
            }
            shared_dir.sync_all()?;
            // Reopen strictly O_RDONLY rather than returning the O_RDWR creation fd.
            let ro_file = File::from(
                fs::openat(
                    shared_dir,
                    name,
                    OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                    Mode::empty(),
                )
                .map_err(os_error)?,
            );
            matches_entry(shared_dir, OsStr::new(name), &ro_file)?;
            Ok(Some(ro_file))
        }
        Ok(false) => {
            let _ = fs::unlinkat(shared_dir, tmp_name.as_str(), AtFlags::empty());
            Ok(None)
        }
        Err(err) => {
            let _ = fs::unlinkat(shared_dir, tmp_name.as_str(), AtFlags::empty());
            Err(err)
        }
    }
}

/// Hardlink `<backing>/restore-memory.bin` to the per-bundle shared read-only
/// inode in `<store_root>/.fork-shared/<dir_key_hex>.mem` with POSIX ACL
/// `u:<vm_uid>:r--`, leaving `original/memory.bin` completely untouched.
pub(super) fn link_shared_memory_for_restore(
    bundle: &SnapshotBundle,
    layout: &crate::SnapshotLayout,
    backing: &File,
    vm_uid: u32,
) -> Result<SharedLinkOutcome, RuntimeError> {
    if rustix::process::geteuid().as_raw() != 0 || vm_uid == 0 || vm_uid == ACL_UNDEFINED_ID {
        return Ok(SharedLinkOutcome::FallbackPrivate);
    }
    let original = bundle
        .files
        .iter()
        .find(|file| file.measurement.artifact == SnapshotArtifact::Memory)
        .ok_or_else(|| invalid("missing restore memory artifact"))?;
    let _guard = SHARED_MEMORY_LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let Some(shared_dir) = open_or_create_fork_shared_dir(&bundle.parent, layout, bundle.owner)?
    else {
        return Ok(SharedLinkOutcome::FallbackPrivate);
    };
    let name = shared_memory_name(&bundle.directory_key);
    let shared_file = match fs::openat(
        &shared_dir,
        name.as_str(),
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => {
            let file = File::from(fd);
            let meta = file.metadata()?;
            if !meta.is_file()
                || meta.uid() != 0
                || meta.gid() != 0
                || !matches!(meta.mode() & 0o7777, 0o400 | 0o440)
                || meta.len() != original.measurement.length
            {
                return Err(invalid("fork-shared memory file metadata changed"));
            }
            matches_entry(&shared_dir, OsStr::new(&name), &file)?;
            if !ensure_acl_grants_readonly(&file, vm_uid)? {
                return Ok(SharedLinkOutcome::FallbackPrivate);
            }
            file
        }
        Err(rustix::io::Errno::NOENT) => {
            let Some(file) =
                create_shared_memory_file(bundle, original, &shared_dir, name.as_str(), vm_uid)?
            else {
                return Ok(SharedLinkOutcome::FallbackPrivate);
            };
            file
        }
        Err(err) => return Err(os_error(err)),
    };
    match fs::linkat(
        &shared_dir,
        name.as_str(),
        backing,
        "restore-memory.bin",
        AtFlags::empty(),
    ) {
        Ok(()) => {}
        Err(
            rustix::io::Errno::XDEV
            | rustix::io::Errno::MLINK
            | rustix::io::Errno::OPNOTSUPP
            | rustix::io::Errno::NOSYS,
        ) => {
            return Ok(SharedLinkOutcome::FallbackPrivate);
        }
        Err(err) => return Err(os_error(err)),
    }
    matches_entry(backing, OsStr::new("restore-memory.bin"), &shared_file)?;
    Ok(SharedLinkOutcome::Linked(shared_file))
}

/// Best-effort unlink of `<store_root>/.fork-shared/<key_hex>.mem` on bundle
/// retirement, serialized under `SHARED_MEMORY_LOCK`, while cleaning dead
/// `.tmp-<dead_pid>-*` files and rejecting unexpected/symlink entries.
pub(crate) fn remove_best_effort(store_dir: &File, key: &[u8; 32], owner: u32) {
    let _guard = SHARED_MEMORY_LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let Some(shared_dir) = open_fork_shared_dir_if_exists(store_dir, owner) else {
        return;
    };
    let name = shared_memory_name(key);
    let mut unlinked = false;
    if let Ok(st) = fs::statat(&shared_dir, name.as_str(), AtFlags::SYMLINK_NOFOLLOW)
        && fs::FileType::from_raw_mode(st.st_mode) == fs::FileType::RegularFile
        && st.st_uid == owner
        && fs::unlinkat(&shared_dir, name.as_str(), AtFlags::empty()).is_ok()
    {
        unlinked = true;
    }
    if let Ok(iter) = fs::Dir::read_from(&shared_dir) {
        for entry in iter.flatten() {
            let raw = entry.file_name().to_bytes();
            if raw == b"." || raw == b".." {
                continue;
            }
            let Ok(entry_name) = std::str::from_utf8(raw) else {
                continue;
            };
            if is_dead_tmp_name(entry_name)
                && let Ok(st) = fs::statat(&shared_dir, entry_name, AtFlags::SYMLINK_NOFOLLOW)
                && fs::FileType::from_raw_mode(st.st_mode) == fs::FileType::RegularFile
                && st.st_uid == owner
                && fs::unlinkat(&shared_dir, entry_name, AtFlags::empty()).is_ok()
            {
                unlinked = true;
            }
        }
    }
    if unlinked {
        let _ = shared_dir.sync_all();
    }
}

/// Strictly validate that every entry in `<store_root>/.fork-shared` is a
/// regular non-symlink `.mem` or `.tmp-*` file owned by `owner`.
#[cfg(test)]
fn audit_fork_shared_dir(store_dir: &File, owner: u32) -> Result<(), RuntimeError> {
    let Some(shared_dir) = open_fork_shared_dir_if_exists(store_dir, owner) else {
        return Ok(());
    };
    for entry in fs::Dir::read_from(&shared_dir).map_err(os_error)? {
        let entry = entry.map_err(os_error)?;
        let raw = entry.file_name().to_bytes();
        if raw == b"." || raw == b".." {
            continue;
        }
        let name =
            std::str::from_utf8(raw).map_err(|_| invalid("non-UTF8 entry inside .fork-shared"))?;
        if !is_valid_mem_name(name) && !name.starts_with(".tmp-") {
            return Err(invalid("unexpected entry inside .fork-shared"));
        }
        let st = fs::statat(&shared_dir, name, AtFlags::SYMLINK_NOFOLLOW).map_err(os_error)?;
        if fs::FileType::from_raw_mode(st.st_mode) != fs::FileType::RegularFile
            || st.st_uid != owner
        {
            return Err(invalid("untrusted entry inside .fork-shared"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn readonly_acl_encode_decode_and_merge_enforce_strict_invariants() {
        let mut set = BTreeSet::new();
        set.insert(10_002);
        set.insert(10_000);
        let encoded = encode_readonly_acl(&set).unwrap();
        assert_eq!(encoded.len(), ACL_HEADER_BYTES + 6 * ACL_ENTRY_BYTES);
        let decoded = decode_readonly_acl(&encoded).unwrap();
        assert_eq!(decoded, set);

        // Adding existing uid is a no-op.
        assert_eq!(
            merge_readonly_acl_bytes(Some(&encoded), 10_000).unwrap(),
            AclMerge::Unchanged
        );
        // Adding root uid is a no-op.
        assert_eq!(
            merge_readonly_acl_bytes(Some(&encoded), 0).unwrap(),
            AclMerge::Unchanged
        );
        // Adding new uid produces sorted deduplicated ACL.
        let AclMerge::Updated(merged) = merge_readonly_acl_bytes(Some(&encoded), 10_001).unwrap()
        else {
            panic!("expected Updated");
        };
        assert_eq!(
            decode_readonly_acl(&merged).unwrap(),
            BTreeSet::from([10_000, 10_001, 10_002])
        );

        // Reject write bit on ACL_USER.
        let mut tampered = merged.clone();
        tampered[ACL_HEADER_BYTES + ACL_ENTRY_BYTES + 2] = 0x06; // rw-
        assert!(decode_readonly_acl(&tampered).is_err());

        // Reject non-zero OTHER perm.
        let mut bad_other = merged.clone();
        let other_off = bad_other.len() - ACL_ENTRY_BYTES + 2;
        bad_other[other_off] = ACL_READ.to_le_bytes()[0];
        assert!(decode_readonly_acl(&bad_other).is_err());

        // Reject unsorted/duplicate ACL_USER entries.
        let mut unsorted = merged.clone();
        let id1_off = ACL_HEADER_BYTES + ACL_ENTRY_BYTES + 4;
        let id2_off = id1_off + ACL_ENTRY_BYTES;
        let id1 = unsorted[id1_off..id1_off + 4].to_vec();
        let id2 = unsorted[id2_off..id2_off + 4].to_vec();
        unsorted[id1_off..id1_off + 4].copy_from_slice(&id2);
        unsorted[id2_off..id2_off + 4].copy_from_slice(&id1);
        assert!(decode_readonly_acl(&unsorted).is_err());

        // Reaching MAX_SHARED_MEMORY_ACL_USERS triggers TooManyUsers fallback.
        let full: BTreeSet<u32> =
            (10_000..10_000 + u32::try_from(MAX_SHARED_MEMORY_ACL_USERS).unwrap()).collect();
        let full_acl = encode_readonly_acl(&full).unwrap();
        assert_eq!(
            merge_readonly_acl_bytes(Some(&full_acl), 99_999).unwrap(),
            AclMerge::TooManyUsers
        );
        // Existing member inside full ACL remains Unchanged.
        assert_eq!(
            merge_readonly_acl_bytes(Some(&full_acl), 10_000).unwrap(),
            AclMerge::Unchanged
        );
    }

    #[test]
    fn shared_dir_cache_binds_project_id_and_invalidates_on_change() {
        let mut cache = BTreeMap::new();
        let key_p1 = (1, 100, 42);
        let key_p2 = (1, 100, 99);
        cache.insert(key_p1, (1, 200));
        assert!(shared_dir_cache_hit(&cache, key_p1, (1, 200)));
        // Replaced directory inode misses.
        assert!(!shared_dir_cache_hit(&cache, key_p1, (1, 201)));
        // Different project_id on same store inode misses.
        assert!(!shared_dir_cache_hit(&cache, key_p2, (1, 200)));
        // Failure eviction removes entry.
        cache.remove(&key_p1);
        assert!(!shared_dir_cache_hit(&cache, key_p1, (1, 200)));
    }

    #[test]
    #[ignore = "requires root Linux on ACL-capable XFS/ext4"]
    fn shared_memory_acl_shares_inode_preserves_original_and_enforces_dac() {
        use std::os::unix::process::CommandExt;
        use std::process::Command;

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::set_permissions(root, Permissions::from_mode(0o711)).unwrap();
        let store_path = root.join("store");
        let shared_path = store_path.join(FORK_SHARED_DIR);
        let jail_a = root.join("jail-a");
        let jail_b = root.join("jail-b");
        for d in [&store_path, &shared_path] {
            std::fs::create_dir_all(d).unwrap();
            std::fs::set_permissions(d, Permissions::from_mode(0o700)).unwrap();
        }
        for d in [&jail_a, &jail_b] {
            std::fs::create_dir_all(d).unwrap();
            std::fs::set_permissions(d, Permissions::from_mode(0o755)).unwrap();
        }
        // Original immutable memory file must stay untouched (nlink == 1, exact stamp).
        let orig_path = store_path.join("memory.bin");
        std::fs::write(&orig_path, b"shared-ram-contents").unwrap();
        std::fs::set_permissions(&orig_path, Permissions::from_mode(0o400)).unwrap();
        let orig_before = FileStamp::from_metadata(&std::fs::symlink_metadata(&orig_path).unwrap());

        let mem_name = shared_memory_name(&[7; 32]);
        let mem_path = shared_path.join(&mem_name);
        std::fs::write(&mem_path, b"shared-ram-contents").unwrap();
        std::fs::set_permissions(&mem_path, Permissions::from_mode(0o400)).unwrap();
        let file = File::open(&mem_path).unwrap();
        assert!(ensure_acl_grants_readonly(&file, 10_001).unwrap());
        assert!(ensure_acl_grants_readonly(&file, 10_002).unwrap());
        let mut buf = vec![0_u8; MAX_ACL_XATTR_BYTES];
        let len = fs::fgetxattr(&file, POSIX_ACL_XATTR_NAME, &mut buf).unwrap();
        assert_eq!(
            decode_readonly_acl(&buf[..len]).unwrap(),
            BTreeSet::from([10_001, 10_002])
        );
        // Link into two distinct jail dirs and confirm identical (dev, ino).
        let link_a = jail_a.join("restore-memory.bin");
        let link_b = jail_b.join("restore-memory.bin");
        std::fs::hard_link(&mem_path, &link_a).unwrap();
        std::fs::hard_link(&mem_path, &link_b).unwrap();
        let meta_a = std::fs::symlink_metadata(&link_a).unwrap();
        let meta_b = std::fs::symlink_metadata(&link_b).unwrap();
        assert_eq!((meta_a.dev(), meta_a.ino()), (meta_b.dev(), meta_b.ino()));
        assert_eq!(meta_a.nlink(), 3);
        let orig_after = FileStamp::from_metadata(&std::fs::symlink_metadata(&orig_path).unwrap());
        assert_eq!(orig_before, orig_after);
        assert_eq!(std::fs::symlink_metadata(&orig_path).unwrap().nlink(), 1);
        // Real kernel DAC: authorized UIDs read-only, unauthorized UID denied.
        let can_read = |uid: u32, p: &std::path::Path| {
            Command::new("cat")
                .arg(p)
                .uid(uid)
                .output()
                .unwrap()
                .status
                .success()
        };
        let can_write = |uid: u32, p: &std::path::Path| {
            Command::new("sh")
                .args(["-c", "echo x >> \"$1\"", "--"])
                .arg(p)
                .uid(uid)
                .output()
                .unwrap()
                .status
                .success()
        };
        assert!(can_read(10_001, &link_a));
        assert!(!can_write(10_001, &link_a));
        assert!(can_read(10_002, &link_b));
        assert!(!can_write(10_002, &link_b));
        assert!(!can_read(10_099, &link_a));
        // Audit accepts valid .mem entry and rejects unexpected entry.
        let store_dir = File::open(&store_path).unwrap();
        audit_fork_shared_dir(&store_dir, 0).unwrap();
        std::fs::write(shared_path.join("bogus"), b"x").unwrap();
        assert!(audit_fork_shared_dir(&store_dir, 0).is_err());
        std::fs::remove_file(shared_path.join("bogus")).unwrap();
        // Retirement unlinks .fork-shared/<key>.mem while live jail links survive.
        remove_best_effort(&store_dir, &[7; 32], 0);
        assert!(!mem_path.exists());
        assert!(can_read(10_001, &link_a));
        assert_eq!(std::fs::symlink_metadata(&link_a).unwrap().nlink(), 2);
    }
}
