//! Ordinary byte/file fixtures. These do not pretend to be a real VMM or a
//! protected epoch; the full public observation still requires the original jail.
use super::*;
use std::{
    fs::{self, OpenOptions},
    io::{Seek, SeekFrom, Write},
    os::unix::fs::{OpenOptionsExt, PermissionsExt, symlink},
};

fn limits() -> SourceConfigurationLimits {
    SourceConfigurationLimits {
        executable_bytes: 64 * 1024 * 1024,
        kernel_bytes: 256 * 1024 * 1024,
        disk_bytes: i64::MAX as u64,
        configuration_bytes: 1024 * 1024,
    }
}

#[test]
fn zero_or_excessive_read_budgets_are_refused() {
    let valid = limits();
    assert!(limits_valid(valid));
    for invalid in [
        SourceConfigurationLimits {
            executable_bytes: 0,
            ..valid
        },
        SourceConfigurationLimits {
            executable_bytes: valid.executable_bytes + 1,
            ..valid
        },
        SourceConfigurationLimits {
            kernel_bytes: 0,
            ..valid
        },
        SourceConfigurationLimits {
            kernel_bytes: valid.kernel_bytes + 1,
            ..valid
        },
        SourceConfigurationLimits {
            disk_bytes: 0,
            ..valid
        },
        SourceConfigurationLimits {
            disk_bytes: u64::MAX,
            ..valid
        },
        SourceConfigurationLimits {
            configuration_bytes: 0,
            ..valid
        },
        SourceConfigurationLimits {
            configuration_bytes: valid.configuration_bytes + 1,
            ..valid
        },
    ] {
        assert!(!limits_valid(invalid));
    }
}

fn valid_instance() -> serde_json::Value {
    serde_json::json!({"app_name":"Firecracker", "id":"source", "state":"Running", "vmm_version":"1.16.1"})
}

#[test]
fn replies_must_describe_the_same_fixed_running_or_paused_instance() {
    let original = valid_instance();
    let bytes = serde_json::to_vec(&original).unwrap();
    assert!(instance(&bytes, "source").is_ok());
    assert!(instance(&bytes, "replacement").is_err());
    for (field, value) in [
        ("app_name", "Other"),
        ("id", "replacement"),
        ("state", "Not started"),
        ("state", "Exited"),
        ("vmm_version", "1.16.0"),
    ] {
        let mut reply = original.clone();
        reply[field] = value.into();
        assert!(instance(&serde_json::to_vec(&reply).unwrap(), "source").is_err());
    }
    let mut paused = original.clone();
    paused["state"] = "Paused".into();
    assert!(instance(&serde_json::to_vec(&paused).unwrap(), "source").is_ok());
    for field in ["app_name", "id", "state", "vmm_version"] {
        let mut reply = original.clone();
        reply.as_object_mut().unwrap().remove(field);
        assert!(instance(&serde_json::to_vec(&reply).unwrap(), "source").is_err());
    }
    let mut unknown = original;
    unknown["extra"] = true.into();
    assert!(instance(&serde_json::to_vec(&unknown).unwrap(), "source").is_err());
    assert!(instance(br#"{"id":"source","id":"replacement"}"#, "source").is_err());
    assert!(instance(b"{", "source").is_err());
}

fn write_file(root: &std::path::Path, bytes: &[u8]) -> std::path::PathBuf {
    let path = root.join("kernel");
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o400)
        .open(&path)
        .unwrap();
    file.write_all(bytes).unwrap();
    path
}

#[test]
fn digest_reads_actual_readonly_bytes_at_the_exact_length_limit() {
    let root = tempfile::tempdir().unwrap();
    let bytes = b"actual original bytes";
    let path = write_file(root.path(), bytes);
    let before = FileStamp::from_metadata(&path.metadata().unwrap());
    let mut file = File::open(&path).unwrap();
    let (digest, stamp) = measure(&mut file, bytes.len() as u64).unwrap();
    assert_eq!(digest, <[u8; 32]>::from(Sha256::digest(bytes)));
    assert_eq!(stamp, before);
    assert_eq!(FileStamp::from_metadata(&path.metadata().unwrap()), before);
    assert_eq!(fs::read(&path).unwrap(), bytes);
    assert!(measure(&mut File::open(&path).unwrap(), bytes.len() as u64 - 1).is_err());
    let directory = File::open(root.path()).unwrap();
    assert!(measure(&mut directory.try_clone().unwrap(), 1024).is_err());
}

#[test]
fn empty_linked_or_unreadable_files_are_not_profile_measurements() {
    let root = tempfile::tempdir().unwrap();
    let path = write_file(root.path(), b"");
    assert!(measure(&mut File::open(&path).unwrap(), 1).is_err());
    fs::remove_file(&path).unwrap();
    let path = write_file(root.path(), b"kernel");
    fs::hard_link(&path, root.path().join("alias")).unwrap();
    assert!(measure(&mut File::open(&path).unwrap(), 100).is_err());
    fs::remove_file(root.path().join("alias")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut write_only = OpenOptions::new().write(true).open(&path).unwrap();
    assert!(measure(&mut write_only, 100).is_err());
}

#[test]
fn same_length_content_or_mode_changes_during_digest_are_refused() {
    let root = tempfile::tempdir().unwrap();
    let path = write_file(root.path(), b"before");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut other = OpenOptions::new().write(true).open(&path).unwrap();
    assert!(
        measure_with(&mut File::open(&path).unwrap(), 100, || {
            other.seek(SeekFrom::Start(0))?;
            other.write_all(b"after!")?;
            other.sync_all()?;
            other.set_modified(
                std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1),
            )?;
            Ok(())
        })
        .is_err()
    );
    assert!(
        measure_with(&mut File::open(&path).unwrap(), 100, || {
            fs::set_permissions(&path, fs::Permissions::from_mode(0o400))?;
            Ok(())
        })
        .is_err()
    );
    assert!(
        measure_with(&mut File::open(&path).unwrap(), 100, || {
            Err(error("injected original file observation failure"))
        })
        .is_err()
    );
}

#[test]
fn kernel_and_disk_metadata_require_exact_owner_group_mode_and_length() {
    let root = tempfile::tempdir().unwrap();
    let path = write_file(root.path(), b"kernel");
    let metadata = path.metadata().unwrap();
    let owner = metadata.uid();
    let group = metadata.gid();
    assert!(private_metadata(&metadata, owner, group, 0o400, 6).is_ok());
    assert!(private_metadata(&metadata, owner.wrapping_add(1), group, 0o400, 6).is_err());
    assert!(private_metadata(&metadata, owner, group.wrapping_add(1), 0o400, 6).is_err());
    assert!(private_metadata(&metadata, owner, group, 0o600, 6).is_err());
    assert!(private_metadata(&metadata, owner, group, 0o400, 5).is_err());
    fs::hard_link(&path, root.path().join("alias")).unwrap();
    assert!(private_metadata(&path.metadata().unwrap(), owner, group, 0o400, 6).is_err());
}

#[test]
fn held_kernel_descriptor_cannot_certify_a_replacement_or_symlink() {
    let root = tempfile::tempdir().unwrap();
    let path = write_file(root.path(), b"kernel");
    let held = File::open(&path).unwrap();
    let directory = File::open(root.path()).unwrap();
    assert!(matches_entry(&directory, OsStr::new("kernel"), &held).is_ok());
    fs::rename(&path, root.path().join("old")).unwrap();
    write_file(root.path(), b"kernel");
    assert!(matches_entry(&directory, OsStr::new("kernel"), &held).is_err());
    fs::remove_file(&path).unwrap();
    symlink("old", &path).unwrap();
    assert!(matches_entry(&directory, OsStr::new("kernel"), &held).is_err());
}

#[test]
fn readonly_root_cache_eligibility_matches_mode_and_owner_rules() {
    assert!(is_cache_eligible(0, 0o100_755, true));
    assert!(!is_cache_eligible(0, 0o100_755, false));
    assert!(!is_cache_eligible(0, 0o100_775, true));
    assert!(!is_cache_eligible(0, 0o100_757, true));
    assert!(is_cache_eligible(0, 0o100_555, false));
    assert!(is_cache_eligible(0, 0o100_555, true));
    assert!(is_cache_eligible(0, 0o100_440, false));
    assert!(!is_cache_eligible(0, 0o100_440, true));
    assert!(!is_cache_eligible(0, 0o100_644, false));
    assert!(!is_cache_eligible(1000, 0o100_755, true));
    assert!(!is_cache_eligible(1000, 0o100_440, false));
}

#[test]
fn executable_cache_hits_only_when_allowed_and_invalidates_on_change() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("firecracker");
    let initial = b"original executable bytes";
    let expected = <[u8; 32]>::from(Sha256::digest(initial));
    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o755)
            .open(&path)
            .unwrap();
        file.write_all(initial).unwrap();
        file.sync_all().unwrap();
    }
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    let owner = path.metadata().unwrap().uid();
    let cache = Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY));

    // Disallowing owner-write skips caching on 0o755.
    let (digest, _) =
        measure_cached_in(&mut File::open(&path).unwrap(), 1024, false, owner, &cache).unwrap();
    assert_eq!(digest, expected);
    assert!(cache.lock().unwrap().is_empty());

    // Wrong required owner never caches even when allow_owner_write_executable is true.
    let (digest, _) = measure_cached_in(
        &mut File::open(&path).unwrap(),
        1024,
        true,
        owner.wrapping_add(1),
        &cache,
    )
    .unwrap();
    assert_eq!(digest, expected);
    assert!(cache.lock().unwrap().is_empty());

    // Allowing owner-write on 0o755 populates and serves the cache.
    let (digest, stamp1) =
        measure_cached_in(&mut File::open(&path).unwrap(), 1024, true, owner, &cache).unwrap();
    assert_eq!(digest, expected);
    assert_eq!(
        cache.lock().unwrap().get(&stamp1.immutable_key()),
        Some(expected)
    );

    let sentinel = [0xAA_u8; 32];
    cache
        .lock()
        .unwrap()
        .insert(stamp1.immutable_key(), sentinel);
    let (hit, hit_stamp) =
        measure_cached_in(&mut File::open(&path).unwrap(), 1024, true, owner, &cache).unwrap();
    assert_eq!(hit, sentinel);
    assert_eq!(hit_stamp, stamp1);

    // Calling with allow_owner_write_executable = false bypasses the cached entry.
    let (bypass, _) =
        measure_cached_in(&mut File::open(&path).unwrap(), 1024, false, owner, &cache).unwrap();
    assert_eq!(bypass, expected);

    // Modifying the file invalidates the stamp and computes/caches the new digest.
    let updated = b"modified executable bytes v2";
    let expected_updated = <[u8; 32]>::from(Sha256::digest(updated));
    {
        let mut file = OpenOptions::new().write(true).open(&path).unwrap();
        file.seek(SeekFrom::Start(0)).unwrap();
        file.write_all(updated).unwrap();
        file.set_len(updated.len() as u64).unwrap();
        file.sync_all().unwrap();
        file.set_modified(std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(2))
            .unwrap();
    }
    let (after, stamp2) =
        measure_cached_in(&mut File::open(&path).unwrap(), 1024, true, owner, &cache).unwrap();
    assert_ne!(stamp2, stamp1);
    assert_eq!(after, expected_updated);
    assert_eq!(
        cache.lock().unwrap().get(&stamp2.immutable_key()),
        Some(expected_updated)
    );
}

#[test]
fn readonly_0440_caches_while_owner_writable_0644_does_not_when_strict() {
    let root = tempfile::tempdir().unwrap();
    let ro_path = root.path().join("vmlinux");
    let ro_bytes = b"readonly kernel bytes";
    let ro_expected = <[u8; 32]>::from(Sha256::digest(ro_bytes));
    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o440)
            .open(&ro_path)
            .unwrap();
        file.write_all(ro_bytes).unwrap();
    }
    fs::set_permissions(&ro_path, fs::Permissions::from_mode(0o440)).unwrap();
    let owner = ro_path.metadata().unwrap().uid();
    let cache = Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY));

    let (digest, stamp) = measure_cached_in(
        &mut File::open(&ro_path).unwrap(),
        1024,
        false,
        owner,
        &cache,
    )
    .unwrap();
    assert_eq!(digest, ro_expected);
    assert_eq!(
        cache.lock().unwrap().get(&stamp.immutable_key()),
        Some(ro_expected)
    );

    let sentinel = [0x55_u8; 32];
    cache
        .lock()
        .unwrap()
        .insert(stamp.immutable_key(), sentinel);
    let (hit, _) = measure_cached_in(
        &mut File::open(&ro_path).unwrap(),
        1024,
        false,
        owner,
        &cache,
    )
    .unwrap();
    assert_eq!(hit, sentinel);

    let rw_path = root.path().join("owner-writable");
    let writable_bytes = b"writable bytes";
    let writable_expected = <[u8; 32]>::from(Sha256::digest(writable_bytes));
    {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o644)
            .open(&rw_path)
            .unwrap();
        file.write_all(writable_bytes).unwrap();
    }
    fs::set_permissions(&rw_path, fs::Permissions::from_mode(0o644)).unwrap();
    let rw_cache = Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY));
    let (rw_digest, _) = measure_cached_in(
        &mut File::open(&rw_path).unwrap(),
        1024,
        false,
        owner,
        &rw_cache,
    )
    .unwrap();
    assert_eq!(rw_digest, writable_expected);
    assert!(rw_cache.lock().unwrap().is_empty());
}

#[test]
fn digest_reads_file_larger_than_buffer_cap_accurately() {
    let root = tempfile::tempdir().unwrap();
    let data: Vec<u8> = (0_u32..(1024 * 1024 + 4097))
        .map(|i| u8::try_from(i % 251).unwrap())
        .collect();
    let path = write_file(root.path(), &data);
    let (digest, stamp) = measure(&mut File::open(&path).unwrap(), data.len() as u64).unwrap();
    assert_eq!(digest, <[u8; 32]>::from(Sha256::digest(&data)));
    assert_eq!(stamp, FileStamp::from_metadata(&path.metadata().unwrap()));
}

#[test]
fn hardlinked_readonly_kernel_allows_0440_and_0444_ignores_nlink_ctime_and_fails_closed() {
    let root = tempfile::tempdir().unwrap();
    for mode in [0o440_u32, 0o444_u32] {
        let src = root.path().join(format!("vmlinux-base-{mode:o}"));
        let link = root.path().join(format!("vmlinux-linked-{mode:o}"));
        let extra = root.path().join(format!("vmlinux-extra-{mode:o}"));
        let payload = format!("vmlinux-hardlink-shared-{mode:o}");
        let expected = <[u8; 32]>::from(Sha256::digest(payload.as_bytes()));
        {
            let mut f = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(mode)
                .open(&src)
                .unwrap();
            f.write_all(payload.as_bytes()).unwrap();
        }
        fs::set_permissions(&src, fs::Permissions::from_mode(mode)).unwrap();
        fs::hard_link(&src, &link).unwrap();
        let meta = link.metadata().unwrap();
        assert_eq!(meta.nlink(), 2);
        let owner = meta.uid();
        assert!(kernel_nlink_allowed(&meta, owner));

        // Cache accepts hardlinked 0o440 / 0o444 read-only files.
        let cache = Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY));
        let (digest, stamp_before) =
            measure_cached_in(&mut File::open(&link).unwrap(), 1024, false, owner, &cache).unwrap();
        assert_eq!(digest, expected);
        assert_eq!(
            cache.lock().unwrap().get(&stamp_before.immutable_key()),
            Some(expected)
        );

        // Concurrent link(2) changes st_nlink (2 -> 3) and st_ctime, but
        // immutable content identity MUST stay equal so hint reuse still hits!
        fs::hard_link(&src, &extra).unwrap();
        let stamp_after = FileStamp::from_metadata(&link.metadata().unwrap());
        assert_ne!(stamp_after, stamp_before, "link(2) mutates nlink/ctime");
        assert!(stamp_after.matches_immutable_content(&stamp_before));

        // Hint hit runs unconditionally on both root and non-root hosts.
        let sentinel = [0x44; 32];
        let mut f_hit = File::open(&link).unwrap();
        let (reused, _) = measure_cached_readonly_kernel_with_hint_for_owner(
            &mut f_hit,
            1024,
            owner,
            Some((&stamp_before, &sentinel)),
            &Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY)),
        )
        .unwrap();
        assert_eq!(reused, sentinel);

        // Mismatched immutable stamp hint ALWAYS fails closed and re-hashes full bytes.
        let other_dir = root.path().join(format!("other-{mode:o}"));
        fs::create_dir(&other_dir).unwrap();
        let other_path = write_file(&other_dir, format!("different kernel {mode:o}").as_bytes());
        let other_stamp = FileStamp::from_metadata(&other_path.metadata().unwrap());
        assert!(!other_stamp.matches_immutable_content(&stamp_after));
        let mut f_miss = File::open(&link).unwrap();
        let (recomputed, _) = measure_cached_readonly_kernel_with_hint_for_owner(
            &mut f_miss,
            1024,
            owner,
            Some((&other_stamp, &[0x99; 32])),
            &Mutex::new(BoundedDigestCache::new(SOURCE_DIGEST_CACHE_CAPACITY)),
        )
        .unwrap();
        assert_eq!(recomputed, expected);

        if owner == 0 {
            assert!(private_metadata(&meta, 0, meta.gid(), mode, 1024).is_ok());
        }
    }

    // Non-0440/0444 file with nlink == 2 is still rejected.
    let rw_src = root.path().join("rw-base");
    let rw_link = root.path().join("rw-link");
    fs::write(&rw_src, b"rw").unwrap();
    fs::set_permissions(&rw_src, fs::Permissions::from_mode(0o600)).unwrap();
    fs::hard_link(&rw_src, &rw_link).unwrap();
    let rw_meta = rw_link.metadata().unwrap();
    assert!(!kernel_nlink_allowed(&rw_meta, rw_meta.uid()));
}

#[test]
fn bounded_digest_cache_evicts_lru_instead_of_clearing_all() {
    let mut cache = BoundedDigestCache::new(2);
    let key = |ino: u64| -> ImmutableFileKey { (1, ino, 0, 0, 0o400, 100, (1, 0)) };
    cache.insert(key(1), [1; 32]);
    cache.insert(key(2), [2; 32]);
    // Touch key(1) so key(2) becomes the least-recently-used entry.
    assert_eq!(cache.get(&key(1)), Some([1; 32]));
    cache.insert(key(3), [3; 32]);
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.get(&key(1)), Some([1; 32]));
    assert_eq!(cache.get(&key(2)), None);
    assert_eq!(cache.get(&key(3)), Some([3; 32]));
}
