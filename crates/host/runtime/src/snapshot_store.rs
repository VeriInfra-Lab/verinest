//! Original-FD `CoW` cloning and durable publication for full snapshot materials.
//!
//! This module owns files, not restore eligibility or VM lifetime. In particular,
//! dropping a stage (including on error) never removes its partial files and never
//! stops a VM. The controller must retain the durable capture work on every error;
//! even an error from the final directory sync may follow a completed rename.
//!
//! Callers serialize the capture against resume/host writers and bind these file
//! measurements to their complete operation/profile manifest before publication.
//! Protected root-owned parents exclude unrelated privileged writers/mount changes.

use crate::{
    RuntimeError,
    snapshot_policy::{SnapshotFileFacts, accepts},
};
use rustix::fs::{
    AtFlags, Mode, OFlags, RenameFlags, mkdirat, open, openat, renameat_with, statat,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    ffi::OsStr,
    fs::{File, Metadata, Permissions},
    io::{self, Read, Seek, SeekFrom, Write},
    num::NonZeroU64,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Component, Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
        mpsc,
    },
};

#[path = "snapshot_bundle.rs"]
mod bundle;
#[path = "snapshot_clone.rs"]
mod file_clone;
pub(crate) use file_clone::{clone_template_file, clone_whole_file, require_same_xfs_mount};
#[path = "snapshot_completion.rs"]
mod completion;
pub(crate) use completion::MAX_COMPLETION_BYTES;
#[cfg(target_os = "linux")]
#[path = "snapshot_store/fiemap.rs"]
mod fiemap;
#[path = "snapshot_material_retirement.rs"]
pub mod material_retirement;
#[path = "snapshot_store/merkle.rs"]
pub mod merkle;
pub use merkle::DigestScheme;
#[path = "snapshot_retirement.rs"]
mod retirement;
pub(crate) use bundle::BundleMeasurements;
pub use bundle::{
    BundleReadLimits, LiveCaptureHandoff, SnapshotBundle,
    configure_bundle_cache_capacity_for_retention, derive_bundle_cache_capacity,
};
pub use material_retirement::CaptureStoreRetirement;

const MAX_MANIFEST_BYTES: usize = 1_048_576;
const COPY_BUFFER_BYTES: usize = 4 * 1024 * 1024;
const FADVISE_DONTNEED_WINDOW_BYTES: u64 = 16 * 1024 * 1024;
const MERKLE_LEAVES_DIR: &str = ".merkle-leaves";
const MERKLE_LEAF_MAGIC: &[u8; 8] = b"VNMKLEAF";
static TEMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

/// A physical artifact role, not an authorization or logical manifest digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SnapshotArtifact {
    State,
    Memory,
    /// Index in the fixed compatibility profile's writable-drive list.
    Disk(u32),
}

/// Real single-artifact work boundaries. Measurement counts bytes READ from the
/// complete clone for SHA-256; it is never physical-copy or disk-write progress.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SnapshotArtifactEvent {
    BeforeClone,
    Cloned,
    Measuring {
        measured_bytes: u64,
        total_bytes: u64,
    },
    BeforeSync,
    Synced,
}

impl SnapshotArtifact {
    #[must_use]
    pub fn relative_path(self) -> String {
        match self {
            Self::State => "state.bin".to_owned(),
            Self::Memory => "memory.bin".to_owned(),
            Self::Disk(index) => format!("disk-{index}.img"),
        }
    }
}

/// SHA-256 of actual logical file bytes. This is not `core::ManifestDigest(u64)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotFileMeasurement {
    pub artifact: SnapshotArtifact,
    pub length: u64,
    pub sha256: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileStamp {
    device: u64,
    inode: u64,
    owner: u32,
    group: u32,
    mode: u32,
    links: u64,
    length: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

/// Immutable file identity/content key excluding `st_nlink` and `st_ctime`,
/// which Linux `link(2)`/`unlink(2)` mutate on concurrent hardlink changes to
/// a shared read-only kernel image.
pub type ImmutableFileKey = (u64, u64, u32, u32, u32, u64, (i64, i64));

impl FileStamp {
    pub(crate) fn from_metadata(metadata: &Metadata) -> Self {
        Self {
            device: metadata.dev(),
            inode: metadata.ino(),
            owner: metadata.uid(),
            group: metadata.gid(),
            mode: metadata.mode(),
            links: metadata.nlink(),
            length: metadata.len(),
            modified: (metadata.mtime(), metadata.mtime_nsec()),
            changed: (metadata.ctime(), metadata.ctime_nsec()),
        }
    }

    /// Return the immutable content-identity tuple ignoring volatile
    /// `st_nlink` and `st_ctime`.
    #[must_use]
    pub const fn immutable_key(&self) -> ImmutableFileKey {
        (
            self.device,
            self.inode,
            self.owner,
            self.group,
            self.mode,
            self.length,
            self.modified,
        )
    }

    /// Compare immutable file identity/content fields while ignoring `st_nlink`
    /// and `st_ctime`.
    #[must_use]
    pub fn matches_immutable_content(&self, other: &Self) -> bool {
        self.immutable_key() == other.immutable_key()
    }
}

struct CopiedFile {
    file: File,
    stamp: FileStamp,
    measurement: SnapshotFileMeasurement,
    leaves: Option<Vec<[u8; 32]>>,
    synced: bool,
}

/// Verified sealed parent artifact and its self-verified `Merkle4M` leaf sidecar.
pub(crate) struct ParentArtifactSource {
    pub(crate) file: File,
    pub(crate) expected_stamp: FileStamp,
    pub(crate) expected_digest: [u8; 32],
    pub(crate) leaves: Vec<[u8; 32]>,
}

/// Optional verified parent hints for incremental `Merkle4M` capture.
#[derive(Default)]
pub(crate) struct ParentArtifacts {
    pub(crate) memory: Option<ParentArtifactSource>,
    pub(crate) disk0: Option<ParentArtifactSource>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct TemplateMerkleRecord {
    pub(crate) memory_path: PathBuf,
    pub(crate) memory_stamp: FileStamp,
    pub(crate) memory_root: [u8; 32],
    pub(crate) disk_path: PathBuf,
    pub(crate) disk_stamp: FileStamp,
    pub(crate) disk_root: [u8; 32],
}

/// An already existing private store, separate from every reusable VM jail.
/// No pathname supplied by a guest/request is used as a destination filename.
pub struct SnapshotStore {
    path: PathBuf,
    directory: File,
    owner: u32,
    digest_scheme: DigestScheme,
    pub(crate) verified_bundle: Arc<Mutex<Option<bundle::BundleMeasurements>>>,
}

/// A unique original directory; interrupted stages are deliberately retained.
pub struct SnapshotStage {
    parent: File,
    directory: File,
    directory_key: [u8; 32],
    stage_name: String,
    owner: u32,
    digest_scheme: DigestScheme,
    copied: Vec<CopiedFile>,
    verified_bundle: Arc<Mutex<Option<bundle::BundleMeasurements>>>,
    start_epoch: u64,
}

/// Physical file and sync facts only. This does not permit stopping the source
/// VM; the controller must durably accept the bound bundle first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublishedSnapshotFiles {
    directory_key: [u8; 32],
    files: Vec<SnapshotFileMeasurement>,
    manifest_sha256: [u8; 32],
}

impl PublishedSnapshotFiles {
    #[must_use]
    pub fn directory_key(&self) -> &[u8; 32] {
        &self.directory_key
    }
    #[must_use]
    pub fn files(&self) -> &[SnapshotFileMeasurement] {
        &self.files
    }
    #[must_use]
    pub fn manifest_sha256(&self) -> &[u8; 32] {
        &self.manifest_sha256
    }
}

fn invalid(message: &'static str) -> RuntimeError {
    RuntimeError::IdentityMismatch(message)
}

fn os_error(error: rustix::io::Errno) -> RuntimeError {
    RuntimeError::Io(io::Error::from(error))
}

fn fadvise_dontneed(file: &File, start: u64, end: u64) {
    if let Some(len) = NonZeroU64::new(end.saturating_sub(start)) {
        let _ = rustix::fs::fadvise(file, start, Some(len), rustix::fs::Advice::DontNeed);
    }
}

/// Parse `/proc/meminfo` text and return `true` iff `MemAvailable < 20% MemTotal`.
///
/// Fails safe to `false` on missing/malformed input or `MemTotal == 0` so healthy
/// or non-Linux hosts retain page cache.
pub(crate) fn parse_meminfo_low_available(meminfo: &str) -> bool {
    let mut total_kb: Option<u64> = None;
    let mut available_kb: Option<u64> = None;
    for line in meminfo.lines() {
        let Some((key, rest)) = line.split_once(':') else {
            continue;
        };
        let target = match key.trim() {
            "MemTotal" => &mut total_kb,
            "MemAvailable" => &mut available_kb,
            _ => continue,
        };
        if target.is_some() {
            return false;
        }
        let mut parts = rest.split_whitespace();
        let Some(val_str) = parts.next() else {
            return false;
        };
        let Ok(val) = val_str.parse::<u64>() else {
            return false;
        };
        if let Some(unit) = parts.next()
            && !unit.eq_ignore_ascii_case("kB")
        {
            return false;
        }
        if parts.next().is_some() {
            return false;
        }
        *target = Some(val);
    }
    let (Some(total), Some(available)) = (total_kb, available_kb) else {
        return false;
    };
    if total == 0 {
        return false;
    }
    u128::from(available) * 5 < u128::from(total)
}

/// Return `true` only when host `/proc/meminfo` reports `MemAvailable < 20% MemTotal`.
/// Fails safe to `false` if `/proc/meminfo` cannot be read or parsed.
pub(crate) fn host_memory_low() -> bool {
    match std::fs::read_to_string("/proc/meminfo") {
        Ok(meminfo) => parse_meminfo_low_available(&meminfo),
        Err(_) => false,
    }
}

pub(super) fn hash_file_streaming(
    file: &mut File,
    expected_stamp: &FileStamp,
    before_message: &'static str,
    during_message: &'static str,
    abort: Option<&AtomicBool>,
    mut on_chunk: impl FnMut(u64) -> Result<(), RuntimeError>,
) -> Result<[u8; 32], RuntimeError> {
    if *expected_stamp != FileStamp::from_metadata(&file.metadata()?) {
        return Err(invalid(before_message));
    }
    file.seek(SeekFrom::Start(0))?;
    // Best-effort sequential readahead hint; only drop page cache (`DontNeed`)
    // on large artifacts when host memory is low (`MemAvailable < 20% MemTotal`).
    let _ = rustix::fs::fadvise(&*file, 0, None, rustix::fs::Advice::Sequential);
    let drop_cache = expected_stamp.length >= FADVISE_DONTNEED_WINDOW_BYTES && host_memory_low();
    let mut digest = Sha256::new();
    let buffer_len = usize::try_from(expected_stamp.length.min(COPY_BUFFER_BYTES as u64))
        .map_err(|_| invalid("snapshot measurement block length"))?;
    let mut buffer = Vec::new();
    if buffer_len > 0 {
        buffer.try_reserve_exact(buffer_len).map_err(|_| {
            RuntimeError::Io(io::Error::other(
                "snapshot measurement buffer allocation failed",
            ))
        })?;
        buffer.resize(buffer_len, 0_u8);
    }
    let mut remaining = expected_stamp.length;
    let mut measured: u64 = 0;
    let mut window_start: u64 = 0;
    while remaining > 0 {
        if abort.is_some_and(|flag| flag.load(Ordering::Relaxed)) {
            return Err(invalid("snapshot measurement aborted by sibling failure"));
        }
        let count = usize::try_from(remaining.min(buffer.len() as u64))
            .map_err(|_| invalid("snapshot measurement block length"))?;
        file.read_exact(&mut buffer[..count])?;
        digest.update(&buffer[..count]);
        remaining -= count as u64;
        measured += count as u64;
        if drop_cache && measured - window_start >= FADVISE_DONTNEED_WINDOW_BYTES {
            fadvise_dontneed(file, window_start, measured);
            window_start = measured;
        }
        on_chunk(measured)?;
    }
    if drop_cache && measured > window_start {
        fadvise_dontneed(file, window_start, measured);
    }
    let mut extra = [0_u8; 1];
    let extra_read = file.read(&mut extra)?;
    if extra_read != 0 {
        return Err(invalid(during_message));
    }
    let stamp_matches = *expected_stamp == FileStamp::from_metadata(&file.metadata()?);
    if !crate::snapshot_policy::accepts_stamped_measurement(stamp_matches, extra_read) {
        return Err(invalid(during_message));
    }
    Ok(digest.finalize().into())
}

struct MeasuredArtifact {
    digest: [u8; 32],
    leaves: Option<Vec<[u8; 32]>>,
    stats: merkle::MerkleMeasureStats,
}

fn measure_clone_observing(
    file: &mut File,
    cloned: &FileStamp,
    artifact: SnapshotArtifact,
    scheme: DigestScheme,
    parent: Option<&ParentArtifactSource>,
    abort: Option<&AtomicBool>,
    observe: &mut impl FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
) -> Result<MeasuredArtifact, RuntimeError> {
    let mut on_chunk = |measured_bytes| {
        observe(
            artifact,
            SnapshotArtifactEvent::Measuring {
                measured_bytes,
                total_bytes: cloned.length,
            },
        )
    };
    match scheme {
        DigestScheme::LinearSha256 => {
            let digest = hash_file_streaming(
                file,
                cloned,
                "snapshot clone changed before measurement",
                "snapshot clone changed during measurement",
                abort,
                on_chunk,
            )?;
            Ok(MeasuredArtifact {
                digest,
                leaves: None,
                stats: merkle::MerkleMeasureStats::default(),
            })
        }
        DigestScheme::Merkle4M => {
            let parent_hint = parent.map(|p| merkle::IncrementalParent {
                file: &p.file,
                expected_stamp: &p.expected_stamp,
                expected_digest: p.expected_digest,
                leaves: &p.leaves,
            });
            let mut stats = merkle::MerkleMeasureStats::default();
            let (digest, leaves) = merkle::hash_file_merkle_stamped_incremental(
                file,
                cloned,
                parent_hint,
                Some(&mut stats),
                "snapshot clone changed before measurement",
                "snapshot clone changed during measurement",
                abort,
                Some(&mut on_chunk),
            )?;
            let kept_leaves = matches!(
                artifact,
                SnapshotArtifact::Memory | SnapshotArtifact::Disk(0)
            )
            .then_some(leaves);
            Ok(MeasuredArtifact {
                digest,
                leaves: kept_leaves,
                stats,
            })
        }
    }
}

fn file_facts(metadata: &Metadata) -> SnapshotFileFacts {
    SnapshotFileFacts {
        owner: metadata.uid(),
        mode: metadata.mode(),
        regular: metadata.is_file(),
        links: metadata.nlink(),
        length: metadata.len(),
    }
}

fn trusted_directory(metadata: &Metadata, owner: u32, private: bool) -> bool {
    crate::snapshot_policy::accepts_trusted_directory(
        metadata.is_dir(),
        metadata.uid(),
        metadata.mode(),
        owner,
        private,
    )
}

pub(crate) fn open_store(path: &Path, owner: u32) -> Result<File, RuntimeError> {
    if !path.is_absolute() || path.as_os_str().len() > 4096 {
        return Err(invalid("snapshot store path"));
    }
    let names: Vec<_> = path
        .components()
        .skip(1)
        .map(|part| match part {
            Component::Normal(name) => Ok(name),
            _ => Err(invalid("snapshot store component")),
        })
        .collect::<Result<_, _>>()?;
    if names.is_empty() || names.len() > 128 {
        return Err(invalid("snapshot store depth"));
    }
    let flags = OFlags::PATH | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let mut current = File::from(open("/", flags, Mode::empty()).map_err(os_error)?);
    if !trusted_directory(&current.metadata()?, owner, false) {
        return Err(invalid("snapshot store root"));
    }
    for (index, name) in names.iter().enumerate() {
        let last = index + 1 == names.len();
        let access = if last {
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC
        } else {
            flags
        };
        current = File::from(openat(&current, *name, access, Mode::empty()).map_err(os_error)?);
        if !trusted_directory(&current.metadata()?, owner, last) {
            return Err(invalid("snapshot store directory"));
        }
    }
    Ok(current)
}

pub(crate) fn matches_entry(
    directory: &File,
    name: &OsStr,
    file: &File,
) -> Result<(), RuntimeError> {
    let entry = statat(directory, name, AtFlags::SYMLINK_NOFOLLOW).map_err(os_error)?;
    let opened = file.metadata()?;
    if entry.st_dev != opened.dev() || entry.st_ino != opened.ino() {
        return Err(invalid("snapshot file or directory replaced"));
    }
    Ok(())
}

fn key_name(prefix: &str, key: &[u8; 32]) -> String {
    use std::fmt::Write as _;
    let mut name = prefix.to_owned();
    for byte in key {
        write!(&mut name, "{byte:02x}").expect("writing to a String cannot fail");
    }
    name
}

impl SnapshotStore {
    pub(crate) fn from_layout(
        path: PathBuf,
        directory: File,
        owner: u32,
        verified_bundle: Arc<Mutex<Option<bundle::BundleMeasurements>>>,
    ) -> Self {
        Self {
            path,
            directory,
            owner,
            digest_scheme: DigestScheme::LinearSha256,
            verified_bundle,
        }
    }
    /// Configure the digest scheme used when measuring new clones and verifying uncached bundles.
    #[must_use]
    pub const fn with_digest_scheme(mut self, scheme: DigestScheme) -> Self {
        self.digest_scheme = scheme;
        self
    }
    /// Current digest scheme configured on this store handle.
    #[must_use]
    pub const fn digest_scheme(&self) -> DigestScheme {
        self.digest_scheme
    }
    /// Open a root-owned protected store through checked ancestor descriptors.
    /// # Errors
    /// Rejects non-root execution, symlinks, replaceable ancestors and loose modes.
    pub fn open(path: &Path) -> Result<Self, RuntimeError> {
        if rustix::process::geteuid().as_raw() != 0 {
            return Err(invalid("snapshot store requires root controller"));
        }
        Self::open_for_owner(path, 0)
    }

    fn open_for_owner(path: &Path, owner: u32) -> Result<Self, RuntimeError> {
        let directory = open_store(path, owner)?;
        material_retirement::gc_merkle_leaves_best_effort(&directory, owner);
        Ok(Self {
            path: path.to_owned(),
            directory,
            owner,
            digest_scheme: DigestScheme::LinearSha256,
            verified_bundle: Arc::default(),
        })
    }

    pub(crate) fn require_separate_from(&self, runtime_root: &Path) -> Result<(), RuntimeError> {
        if !runtime_root.is_absolute()
            || runtime_root
                .components()
                .any(|part| matches!(part, Component::ParentDir | Component::Prefix(_)))
            || self.path.starts_with(runtime_root)
            || runtime_root.starts_with(&self.path)
        {
            return Err(invalid("snapshot store overlaps reusable runtime tree"));
        }
        Ok(())
    }

    /// Create one new stage. The key is derived from the complete bound capture
    /// identity by the caller; it selects storage and never grants permission.
    /// # Errors
    /// Existing stages/bundles are never adopted or overwritten.
    pub fn begin(&self, directory_key: [u8; 32]) -> Result<SnapshotStage, RuntimeError> {
        let start_epoch = bundle::BundleMeasurements::current_epoch(&self.verified_bundle)?;
        let stage_name = key_name("staging-", &directory_key);
        let final_name = key_name("capture-", &directory_key);
        match statat(
            &self.directory,
            final_name.as_str(),
            AtFlags::SYMLINK_NOFOLLOW,
        ) {
            Ok(_) => return Err(RuntimeError::AlreadyClaimed),
            Err(rustix::io::Errno::NOENT) => {}
            Err(error) => return Err(os_error(error)),
        }
        mkdirat(&self.directory, stage_name.as_str(), Mode::RWXU).map_err(os_error)?;
        let directory = File::from(
            openat(
                &self.directory,
                stage_name.as_str(),
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(os_error)?,
        );
        if !trusted_directory(&directory.metadata()?, self.owner, true) {
            return Err(invalid("snapshot stage owner"));
        }
        matches_entry(&self.directory, OsStr::new(&stage_name), &directory)?;
        Ok(SnapshotStage {
            parent: self.directory.try_clone()?,
            directory,
            directory_key,
            stage_name,
            owner: self.owner,
            digest_scheme: self.digest_scheme,
            copied: Vec::new(),
            verified_bundle: Arc::clone(&self.verified_bundle),
            start_epoch,
        })
    }
}

struct PreparedClone<'a> {
    source: &'a mut File,
    before: FileStamp,
    original_len: u64,
    artifact: SnapshotArtifact,
    name: String,
    destination: File,
    cloned: FileStamp,
    parent: Option<ParentArtifactSource>,
}

fn measure_clones_concurrently(
    prepared: &mut [PreparedClone<'_>],
    scheme: DigestScheme,
    observe: &mut Option<
        &mut dyn FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
    >,
) -> Result<Vec<MeasuredArtifact>, RuntimeError> {
    if prepared.len() <= 1 {
        return prepared
            .iter_mut()
            .map(|item| {
                measure_clone_observing(
                    &mut item.destination,
                    &item.cloned,
                    item.artifact,
                    scheme,
                    item.parent.as_ref(),
                    None,
                    &mut |artifact, event| {
                        if let Some(cb) = observe.as_deref_mut() {
                            cb(artifact, event)?;
                        }
                        Ok(())
                    },
                )
            })
            .collect();
    }
    let abort = AtomicBool::new(false);
    match observe.as_deref_mut() {
        None => measure_clones_unobserved(prepared, scheme, &abort),
        Some(cb) => measure_clones_observed(prepared, scheme, &abort, cb),
    }
}

fn measure_clones_unobserved(
    prepared: &mut [PreparedClone<'_>],
    scheme: DigestScheme,
    abort: &AtomicBool,
) -> Result<Vec<MeasuredArtifact>, RuntimeError> {
    let results: Vec<Result<MeasuredArtifact, RuntimeError>> = std::thread::scope(|scope| {
        let handles: Vec<_> = prepared
            .iter_mut()
            .map(|item| {
                scope.spawn(move || {
                    let res = measure_clone_observing(
                        &mut item.destination,
                        &item.cloned,
                        item.artifact,
                        scheme,
                        item.parent.as_ref(),
                        Some(abort),
                        &mut |_, _| Ok(()),
                    );
                    if res.is_err() {
                        abort.store(true, Ordering::Relaxed);
                    }
                    res
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|_| Err(invalid("snapshot measurement worker panicked")))
            })
            .collect()
    });
    results.into_iter().collect()
}

fn measure_clones_observed(
    prepared: &mut [PreparedClone<'_>],
    scheme: DigestScheme,
    abort: &AtomicBool,
    cb: &mut dyn FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
) -> Result<Vec<MeasuredArtifact>, RuntimeError> {
    type EventMsg = (
        SnapshotArtifact,
        SnapshotArtifactEvent,
        mpsc::SyncSender<Result<(), RuntimeError>>,
    );
    let (event_tx, event_rx) = mpsc::channel::<EventMsg>();
    let results: Vec<Result<MeasuredArtifact, RuntimeError>> = std::thread::scope(|scope| {
        let handles: Vec<_> = prepared
            .iter_mut()
            .map(|item| {
                let tx = event_tx.clone();
                scope.spawn(move || {
                    let res = measure_clone_observing(
                        &mut item.destination,
                        &item.cloned,
                        item.artifact,
                        scheme,
                        item.parent.as_ref(),
                        Some(abort),
                        &mut |artifact, event| {
                            let (reply_tx, reply_rx) = mpsc::sync_channel(0);
                            if tx.send((artifact, event, reply_tx)).is_err() {
                                return Err(invalid("snapshot measurement observer closed"));
                            }
                            reply_rx.recv().unwrap_or_else(|_| {
                                Err(invalid("snapshot measurement observer disconnected"))
                            })
                        },
                    );
                    if res.is_err() {
                        abort.store(true, Ordering::Relaxed);
                    }
                    res
                })
            })
            .collect();
        drop(event_tx);
        while let Ok((artifact, event, reply_tx)) = event_rx.recv() {
            let res = cb(artifact, event);
            if res.is_err() {
                abort.store(true, Ordering::Relaxed);
            }
            let _ = reply_tx.send(res);
        }
        handles
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|_| Err(invalid("snapshot measurement worker panicked")))
            })
            .collect()
    });
    results.into_iter().collect()
}

fn sync_stage_before_publish(
    directory: &File,
    manifest: &File,
    copied: &[CopiedFile],
) -> Result<(), RuntimeError> {
    for entry in copied {
        if !entry.synced {
            entry.file.sync_all()?;
        }
    }
    manifest.sync_all()?;
    directory.sync_all()?;
    Ok(())
}

impl SnapshotStage {
    /// Override the digest scheme used by subsequent `copy_artifact*` calls on this stage.
    #[must_use]
    pub const fn with_digest_scheme(mut self, scheme: DigestScheme) -> Self {
        self.digest_scheme = scheme;
        self
    }
    /// Current digest scheme configured on this stage.
    #[must_use]
    pub const fn digest_scheme(&self) -> DigestScheme {
        self.digest_scheme
    }
    #[must_use]
    pub fn directory_key(&self) -> &[u8; 32] {
        &self.directory_key
    }
    #[must_use]
    pub fn measurements(&self) -> Vec<SnapshotFileMeasurement> {
        self.copied
            .iter()
            .map(|entry| entry.measurement.clone())
            .collect()
    }

    /// Clone an original open file, then read/hash its complete logical bytes.
    /// Writers stay drained; file identity/metadata are checked throughout.
    /// # Errors
    /// Clone/read/sync errors, budget overflow, links, duplicate roles and mutation
    /// retain the partial destination under the same capture responsibility.
    pub fn copy_artifact(
        &mut self,
        source: &mut File,
        source_owner: u32,
        artifact: SnapshotArtifact,
        max_length: u64,
    ) -> Result<SnapshotFileMeasurement, RuntimeError> {
        self.copy_artifact_observing(source, source_owner, artifact, max_length, &mut |_, _| {
            Ok(())
        })
    }

    pub(crate) fn copy_artifact_observing(
        &mut self,
        source: &mut File,
        source_owner: u32,
        artifact: SnapshotArtifact,
        max_length: u64,
        observe: &mut impl FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
    ) -> Result<SnapshotFileMeasurement, RuntimeError> {
        let mut results = self.copy_artifacts_observing(
            &mut [(source, source_owner, artifact, max_length)],
            Some(observe),
        )?;
        results
            .pop()
            .ok_or_else(|| invalid("missing copied snapshot measurement"))
    }

    /// Clone and measure one or more independent snapshot artifacts. When multiple
    /// artifacts are provided, SHA-256 measurement runs concurrently across files via
    /// `std::thread::scope` while preserving all size, `FileStamp`, and error checks.
    pub(crate) fn copy_artifacts_observing(
        &mut self,
        sources: &mut [(&mut File, u32, SnapshotArtifact, u64)],
        observe: Option<
            &mut dyn FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
        >,
    ) -> Result<Vec<SnapshotFileMeasurement>, RuntimeError> {
        let mut with_parents: Vec<(
            &mut File,
            u32,
            SnapshotArtifact,
            u64,
            Option<ParentArtifactSource>,
        )> = sources
            .iter_mut()
            .map(|(source, owner, artifact, max_length)| {
                (&mut **source, *owner, *artifact, *max_length, None)
            })
            .collect();
        self.copy_artifacts_observing_with_parents(&mut with_parents, observe)
    }

    pub(crate) fn copy_artifacts_observing_with_parents(
        &mut self,
        sources: &mut [(
            &mut File,
            u32,
            SnapshotArtifact,
            u64,
            Option<ParentArtifactSource>,
        )],
        mut observe: Option<
            &mut dyn FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
        >,
    ) -> Result<Vec<SnapshotFileMeasurement>, RuntimeError> {
        for (index, (_, _, artifact, _, _)) in sources.iter().enumerate() {
            if self
                .copied
                .iter()
                .any(|entry| entry.measurement.artifact == *artifact)
                || sources[..index]
                    .iter()
                    .any(|(_, _, previous, _, _)| previous == artifact)
            {
                return Err(invalid("duplicate snapshot artifact"));
            }
        }
        matches_entry(&self.parent, OsStr::new(&self.stage_name), &self.directory)?;

        let timing_on = crate::timing_log_enabled();
        let clone_t0 = timing_on.then(std::time::Instant::now);
        let mut prepared = Vec::with_capacity(sources.len());
        for (source, source_owner, artifact, max_length, parent) in sources.iter_mut() {
            prepared.push(self.prepare_clone_for_artifact(
                source,
                *source_owner,
                *artifact,
                *max_length,
                parent.take(),
                &mut observe,
            )?);
        }
        if let Some(t0) = clone_t0 {
            eprintln!(
                "[sandproof-timing] stage=clone_artifacts elapsed_ms={:.3}",
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }

        let measure_t0 = timing_on.then(std::time::Instant::now);
        let measured =
            measure_clones_concurrently(&mut prepared, self.digest_scheme, &mut observe)?;
        if let Some(t0) = measure_t0 {
            let reused_chunks: usize = measured.iter().map(|item| item.stats.reused_chunks).sum();
            let hashed_chunks: usize = measured.iter().map(|item| item.stats.hashed_chunks).sum();
            eprintln!(
                "[sandproof-timing] stage=measure_clones scheme={} reused_chunks={} hashed_chunks={} elapsed_ms={:.3}",
                self.digest_scheme.as_str(),
                reused_chunks,
                hashed_chunks,
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }

        let defer_sync = observe.is_none();
        let mut measurements = Vec::with_capacity(prepared.len());
        for (item, outcome) in prepared.into_iter().zip(measured) {
            let measurement = self.finalize_cloned_artifact(
                item,
                outcome.digest,
                outcome.leaves,
                !defer_sync,
                &mut observe,
            )?;
            measurements.push(measurement);
        }
        Ok(measurements)
    }

    fn prepare_clone_for_artifact<'a>(
        &self,
        source: &'a mut File,
        source_owner: u32,
        artifact: SnapshotArtifact,
        max_length: u64,
        parent: Option<ParentArtifactSource>,
        observe: &mut Option<
            &mut dyn FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
        >,
    ) -> Result<PreparedClone<'a>, RuntimeError> {
        let original = source.metadata()?;
        if !accepts(file_facts(&original), source_owner, max_length) {
            return Err(invalid("snapshot source ownership, type or length"));
        }
        let before = FileStamp::from_metadata(&original);
        let name = artifact.relative_path();
        let destination = File::from(
            openat(
                &self.directory,
                name.as_str(),
                OFlags::CREATE | OFlags::EXCL | OFlags::RDWR | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::RUSR | Mode::WUSR,
            )
            .map_err(os_error)?,
        );
        if destination.metadata()?.uid() != self.owner {
            return Err(invalid("snapshot clone destination owner"));
        }
        matches_entry(&self.directory, OsStr::new(&name), &destination)?;
        if let Some(cb) = observe.as_deref_mut() {
            cb(artifact, SnapshotArtifactEvent::BeforeClone)?;
        }
        if before != FileStamp::from_metadata(&source.metadata()?) {
            return Err(invalid("snapshot source changed before FICLONE"));
        }
        clone_whole_file(source, &destination)?;
        let cloned = FileStamp::from_metadata(&destination.metadata()?);
        if let Some(cb) = observe.as_deref_mut() {
            cb(artifact, SnapshotArtifactEvent::Cloned)?;
        }
        if before != FileStamp::from_metadata(&source.metadata()?) {
            return Err(invalid("snapshot source changed before measurement"));
        }
        Ok(PreparedClone {
            source,
            before,
            original_len: original.len(),
            artifact,
            name,
            destination,
            cloned,
            parent,
        })
    }

    fn finalize_cloned_artifact(
        &mut self,
        item: PreparedClone<'_>,
        digest: [u8; 32],
        leaves: Option<Vec<[u8; 32]>>,
        sync_now: bool,
        observe: &mut Option<
            &mut dyn FnMut(SnapshotArtifact, SnapshotArtifactEvent) -> Result<(), RuntimeError>,
        >,
    ) -> Result<SnapshotFileMeasurement, RuntimeError> {
        if let Some(cb) = observe.as_deref_mut() {
            cb(item.artifact, SnapshotArtifactEvent::BeforeSync)?;
        }
        if item.cloned != FileStamp::from_metadata(&item.destination.metadata()?)
            || item.before != FileStamp::from_metadata(&item.source.metadata()?)
        {
            return Err(invalid("snapshot source or clone changed before sync"));
        }
        item.destination
            .set_permissions(Permissions::from_mode(0o400))?;
        if sync_now {
            item.destination.sync_all()?;
        }
        let metadata = item.destination.metadata()?;
        if !accepts(file_facts(&metadata), self.owner, item.original_len)
            || metadata.len() != item.original_len
        {
            return Err(invalid("snapshot destination identity or length"));
        }
        matches_entry(&self.directory, OsStr::new(&item.name), &item.destination)?;
        if let Some(cb) = observe.as_deref_mut() {
            cb(item.artifact, SnapshotArtifactEvent::Synced)?;
        }
        if FileStamp::from_metadata(&metadata)
            != FileStamp::from_metadata(&item.destination.metadata()?)
            || item.before != FileStamp::from_metadata(&item.source.metadata()?)
        {
            return Err(invalid("snapshot source or clone changed after sync"));
        }
        matches_entry(&self.directory, OsStr::new(&item.name), &item.destination)?;
        let measurement = SnapshotFileMeasurement {
            artifact: item.artifact,
            length: item.original_len,
            sha256: digest,
        };
        self.copied.push(CopiedFile {
            file: item.destination,
            stamp: FileStamp::from_metadata(&metadata),
            measurement: measurement.clone(),
            leaves,
            synced: sync_now,
        });
        Ok(measurement)
    }

    /// Publish exact measured files with the caller's completely bound manifest.
    /// The caller must check the manifest's identity/profile/file projection before
    /// this call; this primitive neither parses nor certifies business fields.
    /// # Errors
    /// No error removes materials. Rename/sync errors can have visible effects.
    pub fn publish(
        self,
        manifest: &[u8],
        expected: &[SnapshotFileMeasurement],
    ) -> Result<PublishedSnapshotFiles, RuntimeError> {
        let measurements_match = expected == self.measurements();
        let has_state = expected
            .iter()
            .any(|entry| entry.artifact == SnapshotArtifact::State);
        let has_memory = expected
            .iter()
            .any(|entry| entry.artifact == SnapshotArtifact::Memory);
        let has_disk = expected
            .iter()
            .any(|entry| matches!(entry.artifact, SnapshotArtifact::Disk(_)));
        if !crate::snapshot_policy::accepts_publish_requirements(
            manifest.len(),
            MAX_MANIFEST_BYTES,
            measurements_match,
            has_state,
            has_memory,
            has_disk,
        ) {
            if manifest.is_empty() || manifest.len() > MAX_MANIFEST_BYTES || !measurements_match {
                return Err(invalid("snapshot manifest or file measurements"));
            }
            return Err(invalid("incomplete full snapshot files"));
        }
        matches_entry(&self.parent, OsStr::new(&self.stage_name), &self.directory)?;
        for entry in &self.copied {
            if entry.stamp != FileStamp::from_metadata(&entry.file.metadata()?) {
                return Err(invalid("snapshot copy changed before publication"));
            }
            matches_entry(
                &self.directory,
                OsStr::new(&entry.measurement.artifact.relative_path()),
                &entry.file,
            )?;
        }
        let mut file = File::from(
            openat(
                &self.directory,
                "manifest.json",
                OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::RUSR | Mode::WUSR,
            )
            .map_err(os_error)?,
        );
        file.write_all(manifest)?;
        file.set_permissions(Permissions::from_mode(0o400))?;
        matches_entry(&self.directory, OsStr::new("manifest.json"), &file)?;
        self.directory
            .set_permissions(Permissions::from_mode(0o500))?;
        let timing_on = crate::timing_log_enabled();
        let sync_t0 = timing_on.then(std::time::Instant::now);
        sync_stage_before_publish(&self.directory, &file, &self.copied)?;
        if let Some(t0) = sync_t0 {
            eprintln!(
                "[sandproof-timing] stage=sync_stage_before_publish elapsed_ms={:.3}",
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }
        let pub_t0 = timing_on.then(std::time::Instant::now);
        matches_entry(&self.parent, OsStr::new(&self.stage_name), &self.directory)?;
        let final_name = key_name("capture-", &self.directory_key);
        renameat_with(
            &self.parent,
            self.stage_name.as_str(),
            &self.parent,
            final_name.as_str(),
            RenameFlags::NOREPLACE,
        )
        .map_err(os_error)?;
        self.parent.sync_all()?;
        matches_entry(&self.parent, OsStr::new(&final_name), &self.directory)?;
        if let Some(t0) = pub_t0 {
            eprintln!(
                "[sandproof-timing] stage=publish_rename_sync elapsed_ms={:.3}",
                t0.elapsed().as_secs_f64() * 1_000.0
            );
        }
        // Enqueue best-effort Merkle leaf sidecar persistence on the bounded
        // background writer so it stays genuinely OFF the Pause critical path.
        self.enqueue_published_merkle_leaves();
        let files = self
            .copied
            .iter()
            .filter(|entry| {
                matches!(
                    entry.measurement.artifact,
                    SnapshotArtifact::State | SnapshotArtifact::Memory | SnapshotArtifact::Disk(0)
                )
            })
            .map(|entry| (entry.stamp.clone(), entry.measurement.clone()))
            .collect();
        bundle::BundleMeasurements::record_success(
            &self.verified_bundle,
            self.directory_key,
            self.digest_scheme,
            files,
            Some(self.start_epoch),
        )?;
        Ok(PublishedSnapshotFiles {
            directory_key: self.directory_key,
            files: expected.to_vec(),
            manifest_sha256: Sha256::digest(manifest).into(),
        })
    }

    fn enqueue_published_merkle_leaves(&self) {
        if self.digest_scheme != DigestScheme::Merkle4M || merkle_leaf_persist_deferred() {
            return;
        }
        let mut items = Vec::new();
        for entry in &self.copied {
            if matches!(
                entry.measurement.artifact,
                SnapshotArtifact::Memory | SnapshotArtifact::Disk(0)
            ) && let Some(leaves) = &entry.leaves
            {
                items.push(PendingMerkleLeafItem::Precomputed {
                    sha256: entry.measurement.sha256,
                    length: entry.measurement.length,
                    leaves: leaves.clone(),
                });
            }
        }
        if items.is_empty() {
            return;
        }
        let Ok(parent_dir) = self.parent.try_clone() else {
            return;
        };
        if let Some(tx) = merkle_leaf_writer_tx() {
            let _ = tx.try_send(PendingMerkleLeafJob::Write {
                parent_dir,
                snapshot_dir_name: Some(key_name("capture-", &self.directory_key)),
                owner: self.owner,
                items,
            });
        }
    }
}

static MERKLE_LEAF_PERSIST_DEFERRED: AtomicBool = AtomicBool::new(false);

/// Defer `SnapshotStage::publish()` background Merkle leaf persistence inside
/// short-lived worker processes (such as `capture-worker`) where a detached
/// thread would be killed on exit or risk polluting strict stderr replies.
/// The long-lived parent process calls [`enqueue_bundle_merkle_leaves`] after
/// verifying completion.
pub fn set_merkle_leaf_persist_deferred(deferred: bool) {
    MERKLE_LEAF_PERSIST_DEFERRED.store(deferred, Ordering::Release);
}

#[must_use]
fn merkle_leaf_persist_deferred() -> bool {
    MERKLE_LEAF_PERSIST_DEFERRED.load(Ordering::Acquire)
}

/// Enqueue best-effort Merkle leaf sidecar generation & persistence for a
/// published [`SnapshotBundle`] on the long-lived host process's bounded
/// background worker thread (strictly off the `Pause` critical path).
pub fn enqueue_bundle_merkle_leaves(bundle: &SnapshotBundle) {
    let mut items = Vec::new();
    for entry in &bundle.files {
        if matches!(
            entry.measurement.artifact,
            SnapshotArtifact::Memory | SnapshotArtifact::Disk(0)
        ) && let Ok(file) = entry.file.try_clone()
        {
            items.push(PendingMerkleLeafItem::FromBundleFile {
                file,
                stamp: entry.stamp.clone(),
                expected_sha256: entry.measurement.sha256,
            });
        }
    }
    if items.is_empty() {
        return;
    }
    let Ok(parent_dir) = bundle.parent.try_clone() else {
        return;
    };
    if let Some(tx) = merkle_leaf_writer_tx() {
        let _ = tx.try_send(PendingMerkleLeafJob::Write {
            parent_dir,
            snapshot_dir_name: Some(key_name("capture-", &bundle.directory_key)),
            owner: bundle.owner,
            items,
        });
    }
}

enum PendingMerkleLeafItem {
    Precomputed {
        sha256: [u8; 32],
        length: u64,
        leaves: Vec<[u8; 32]>,
    },
    FromBundleFile {
        file: File,
        stamp: FileStamp,
        expected_sha256: [u8; 32],
    },
}

enum PendingMerkleLeafJob {
    Write {
        parent_dir: File,
        snapshot_dir_name: Option<String>,
        owner: u32,
        items: Vec<PendingMerkleLeafItem>,
    },
    #[cfg(test)]
    Barrier(mpsc::SyncSender<()>),
}

const DEFAULT_MERKLE_LEAF_QUEUE_CAPACITY: usize = 64;
static MERKLE_LEAF_QUEUE_MAX_CAPACITY: AtomicUsize =
    AtomicUsize::new(DEFAULT_MERKLE_LEAF_QUEUE_CAPACITY);

/// Derive bounded Merkle leaf background queue capacity from host slot count:
/// `(slots * 2).max(64)`.
#[must_use]
pub const fn derive_merkle_leaf_queue_capacity(slots: usize) -> usize {
    let scaled = slots.saturating_mul(2);
    if scaled > DEFAULT_MERKLE_LEAF_QUEUE_CAPACITY {
        scaled
    } else {
        DEFAULT_MERKLE_LEAF_QUEUE_CAPACITY
    }
}

/// Monotonically raise the Merkle leaf writer queue capacity for `slots`.
/// Never shrinks below `64`.
pub fn configure_merkle_leaf_queue_capacity_for_slots(slots: usize) -> usize {
    let target = derive_merkle_leaf_queue_capacity(slots);
    MERKLE_LEAF_QUEUE_MAX_CAPACITY
        .fetch_max(target, Ordering::AcqRel)
        .max(target)
}

fn current_merkle_leaf_queue_capacity() -> usize {
    MERKLE_LEAF_QUEUE_MAX_CAPACITY
        .load(Ordering::Acquire)
        .max(DEFAULT_MERKLE_LEAF_QUEUE_CAPACITY)
}

fn merkle_leaf_writer_tx() -> Option<mpsc::SyncSender<PendingMerkleLeafJob>> {
    static TX: std::sync::Mutex<Option<mpsc::SyncSender<PendingMerkleLeafJob>>> =
        std::sync::Mutex::new(None);
    let mut guard = TX.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(tx) = guard.as_ref() {
        return Some(tx.clone());
    }
    let capacity = current_merkle_leaf_queue_capacity();
    let (tx, rx) = mpsc::sync_channel::<PendingMerkleLeafJob>(capacity);
    let spawn_result = std::thread::Builder::new()
        .name("merkle-leaf-persist".to_owned())
        .spawn(move || {
            for job in rx {
                match job {
                    PendingMerkleLeafJob::Write {
                        parent_dir,
                        snapshot_dir_name,
                        owner,
                        items,
                    } => {
                        for item in items {
                            let still_present = snapshot_dir_name.as_deref().is_none_or(|name| {
                                statat(&parent_dir, name, AtFlags::SYMLINK_NOFOLLOW).is_ok()
                            });
                            if !still_present {
                                continue;
                            }
                            match item {
                                PendingMerkleLeafItem::Precomputed {
                                    sha256,
                                    length,
                                    leaves,
                                } => {
                                    let _ = save_merkle_leaves_for_snapshot(
                                        &parent_dir,
                                        snapshot_dir_name.as_deref(),
                                        owner,
                                        sha256,
                                        length,
                                        &leaves,
                                    );
                                }
                                PendingMerkleLeafItem::FromBundleFile {
                                    file,
                                    stamp,
                                    expected_sha256,
                                } => {
                                    if let Ok((root, leaves)) =
                                        merkle::hash_file_merkle_stamped_incremental(
                                            &file,
                                            &stamp,
                                            None,
                                            None,
                                            "bundle changed before background leaf build",
                                            "bundle changed during background leaf build",
                                            None,
                                            None,
                                        )
                                        && root == expected_sha256
                                    {
                                        let _ = save_merkle_leaves_for_snapshot(
                                            &parent_dir,
                                            snapshot_dir_name.as_deref(),
                                            owner,
                                            root,
                                            stamp.length,
                                            &leaves,
                                        );
                                    }
                                }
                            }
                        }
                    }
                    #[cfg(test)]
                    PendingMerkleLeafJob::Barrier(done) => {
                        let _ = done.send(());
                    }
                }
            }
        });
    match spawn_result {
        Ok(_) => {
            *guard = Some(tx.clone());
            Some(tx)
        }
        Err(err) => {
            eprintln!("failed to spawn merkle-leaf-persist worker thread: {err}");
            None
        }
    }
}

/// Deterministically wait for all previously enqueued background Merkle leaf
/// writes to complete (test synchronization hook preventing async races).
#[cfg(test)]
fn flush_pending_merkle_leaves() {
    let (done_tx, done_rx) = mpsc::sync_channel(1);
    if let Some(tx) = merkle_leaf_writer_tx()
        && tx.send(PendingMerkleLeafJob::Barrier(done_tx)).is_ok()
    {
        let _ = done_rx.recv();
    }
}

fn hex_32(key: &[u8; 32]) -> String {
    key_name("", key)
}

fn open_or_create_merkle_leaves_dir(store_dir: &File, owner: u32) -> Result<File, RuntimeError> {
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let dir = match openat(store_dir, MERKLE_LEAVES_DIR, flags, Mode::empty()) {
        Ok(fd) => File::from(fd),
        Err(rustix::io::Errno::NOENT) => {
            match mkdirat(store_dir, MERKLE_LEAVES_DIR, Mode::RWXU) {
                Ok(()) | Err(rustix::io::Errno::EXIST) => {}
                Err(err) => return Err(os_error(err)),
            }
            store_dir.sync_all()?;
            File::from(
                openat(store_dir, MERKLE_LEAVES_DIR, flags, Mode::empty()).map_err(os_error)?,
            )
        }
        Err(err) => return Err(os_error(err)),
    };
    let meta = dir.metadata()?;
    if !trusted_directory(&meta, owner, true) || (meta.mode() & 0o7777) != 0o700 {
        return Err(invalid("merkle leaves directory owner or mode"));
    }
    matches_entry(store_dir, OsStr::new(MERKLE_LEAVES_DIR), &dir)?;
    Ok(dir)
}

fn open_merkle_leaves_dir_if_exists(store_dir: &File, owner: u32) -> Option<File> {
    let dir = File::from(
        openat(
            store_dir,
            MERKLE_LEAVES_DIR,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .ok()?,
    );
    let meta = dir.metadata().ok()?;
    if !trusted_directory(&meta, owner, true) || (meta.mode() & 0o7777) != 0o700 {
        return None;
    }
    matches_entry(store_dir, OsStr::new(MERKLE_LEAVES_DIR), &dir).ok()?;
    Some(dir)
}

fn existing_sealed_file_matches(
    dir: &File,
    final_name: &str,
    owner: u32,
    bytes: &[u8],
) -> Result<bool, RuntimeError> {
    let file = match openat(
        dir,
        final_name,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    ) {
        Ok(fd) => File::from(fd),
        Err(rustix::io::Errno::NOENT) => return Ok(false),
        Err(_) => return Err(invalid("existing sealed file open failed")),
    };
    let meta = file.metadata()?;
    if !meta.is_file() || meta.uid() != owner {
        return Err(invalid("existing sealed file type or owner"));
    }
    if (meta.mode() & 0o7777) != 0o400 || meta.nlink() != 1 || meta.len() != bytes.len() as u64 {
        return Ok(false);
    }
    let before = FileStamp::from_metadata(&meta);
    let mut existing = Vec::new();
    existing
        .try_reserve_exact(bytes.len())
        .map_err(|_| RuntimeError::Io(io::Error::other("sealed file compare allocation failed")))?;
    Read::by_ref(&mut (&file))
        .take(bytes.len() as u64 + 1)
        .read_to_end(&mut existing)?;
    Ok(existing == bytes && FileStamp::from_metadata(&file.metadata()?) == before)
}

fn write_atomic_sealed_file(
    dir: &File,
    owner: u32,
    final_name: &str,
    bytes: &[u8],
) -> Result<(), RuntimeError> {
    let seq = TEMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(".tmp-{}-{seq}-{final_name}", std::process::id());
    let mut file = File::from(
        openat(
            dir,
            tmp_name.as_str(),
            OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::RUSR | Mode::WUSR,
        )
        .map_err(os_error)?,
    );
    let write_res = (|| -> Result<(), RuntimeError> {
        file.write_all(bytes)?;
        file.set_permissions(Permissions::from_mode(0o400))?;
        file.sync_all()?;
        matches_entry(dir, OsStr::new(&tmp_name), &file)?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = rustix::fs::unlinkat(dir, tmp_name.as_str(), AtFlags::empty());
        return Err(err);
    }
    match renameat_with(
        dir,
        tmp_name.as_str(),
        dir,
        final_name,
        RenameFlags::NOREPLACE,
    ) {
        Ok(()) => {
            dir.sync_all()?;
            Ok(())
        }
        Err(rustix::io::Errno::EXIST) => {
            match existing_sealed_file_matches(dir, final_name, owner, bytes) {
                Ok(true) => {
                    let _ = rustix::fs::unlinkat(dir, tmp_name.as_str(), AtFlags::empty());
                    Ok(())
                }
                Ok(false) => {
                    if let Err(err) = renameat_with(
                        dir,
                        tmp_name.as_str(),
                        dir,
                        final_name,
                        RenameFlags::empty(),
                    ) {
                        let _ = rustix::fs::unlinkat(dir, tmp_name.as_str(), AtFlags::empty());
                        return Err(os_error(err));
                    }
                    dir.sync_all()?;
                    Ok(())
                }
                Err(err) => {
                    let _ = rustix::fs::unlinkat(dir, tmp_name.as_str(), AtFlags::empty());
                    Err(err)
                }
            }
        }
        Err(err) => {
            let _ = rustix::fs::unlinkat(dir, tmp_name.as_str(), AtFlags::empty());
            Err(os_error(err))
        }
    }
}

fn save_merkle_leaves_in_dir(
    leaves_dir: &File,
    owner: u32,
    root_digest: [u8; 32],
    file_len: u64,
    leaves: &[[u8; 32]],
) -> Result<(), RuntimeError> {
    if merkle::merkle_root_from_leaves(file_len, leaves)? != root_digest {
        return Err(invalid("merkle leaves do not match root digest"));
    }
    let payload_len = 16usize
        .checked_add(
            leaves
                .len()
                .checked_mul(32)
                .ok_or_else(|| invalid("merkle leaves byte count overflow"))?,
        )
        .ok_or_else(|| invalid("merkle leaves payload overflow"))?;
    let mut payload = Vec::new();
    payload
        .try_reserve_exact(payload_len)
        .map_err(|_| RuntimeError::Io(io::Error::other("merkle leaf sidecar allocation failed")))?;
    payload.extend_from_slice(MERKLE_LEAF_MAGIC);
    payload.extend_from_slice(&file_len.to_le_bytes());
    for leaf in leaves {
        payload.extend_from_slice(leaf);
    }
    let final_name = format!("{}.leaves", hex_32(&root_digest));
    write_atomic_sealed_file(leaves_dir, owner, &final_name, &payload)
}

fn save_merkle_leaves_for_snapshot(
    store_dir: &File,
    snapshot_dir_name: Option<&str>,
    owner: u32,
    root_digest: [u8; 32],
    file_len: u64,
    leaves: &[[u8; 32]],
) -> Result<(), RuntimeError> {
    if merkle::merkle_root_from_leaves(file_len, leaves)? != root_digest {
        return Err(invalid("merkle leaves do not match root digest"));
    }
    let payload_len = 16usize
        .checked_add(
            leaves
                .len()
                .checked_mul(32)
                .ok_or_else(|| invalid("merkle leaves byte count overflow"))?,
        )
        .ok_or_else(|| invalid("merkle leaves payload overflow"))?;
    let mut payload = Vec::new();
    payload
        .try_reserve_exact(payload_len)
        .map_err(|_| RuntimeError::Io(io::Error::other("merkle leaf sidecar allocation failed")))?;
    payload.extend_from_slice(MERKLE_LEAF_MAGIC);
    payload.extend_from_slice(&file_len.to_le_bytes());
    for leaf in leaves {
        payload.extend_from_slice(leaf);
    }
    // Re-check that the parent snapshot directory still exists before creating
    // or atomically renaming the `.leaves` sidecar (closes orphan race with
    // concurrent retirement).
    if let Some(name) = snapshot_dir_name
        && statat(store_dir, name, AtFlags::SYMLINK_NOFOLLOW).is_err()
    {
        return Ok(());
    }
    let leaves_dir = open_or_create_merkle_leaves_dir(store_dir, owner)?;
    let final_name = format!("{}.leaves", hex_32(&root_digest));
    if let Some(name) = snapshot_dir_name
        && statat(store_dir, name, AtFlags::SYMLINK_NOFOLLOW).is_err()
    {
        return Ok(());
    }
    write_atomic_sealed_file(&leaves_dir, owner, &final_name, &payload)
}

#[cfg(test)]
fn save_merkle_leaves(
    store_dir: &File,
    owner: u32,
    root_digest: [u8; 32],
    file_len: u64,
    leaves: &[[u8; 32]],
) -> Result<(), RuntimeError> {
    save_merkle_leaves_for_snapshot(store_dir, None, owner, root_digest, file_len, leaves)
}

fn load_merkle_leaves_from_dir(
    leaves_dir: &File,
    owner: u32,
    expected_root: [u8; 32],
    expected_file_len: u64,
) -> Option<Vec<[u8; 32]>> {
    let file_name = format!("{}.leaves", hex_32(&expected_root));
    let file = File::from(
        openat(
            leaves_dir,
            file_name.as_str(),
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .ok()?,
    );
    let meta = file.metadata().ok()?;
    if !meta.is_file()
        || meta.uid() != owner
        || (meta.mode() & 0o7777) != 0o400
        || meta.nlink() != 1
    {
        return None;
    }
    matches_entry(leaves_dir, OsStr::new(&file_name), &file).ok()?;

    let num_chunks = usize::try_from(expected_file_len.div_ceil(merkle::CHUNK_BYTES_U64)).ok()?;
    let expected_bytes = 16_u64.checked_add(u64::try_from(num_chunks).ok()?.checked_mul(32)?)?;
    if meta.len() != expected_bytes {
        return None;
    }
    let before_stamp = FileStamp::from_metadata(&meta);
    let cap = usize::try_from(expected_bytes).ok()?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(cap).ok()?;
    Read::by_ref(&mut (&file))
        .take(expected_bytes + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    if bytes.len() as u64 != expected_bytes
        || FileStamp::from_metadata(&file.metadata().ok()?) != before_stamp
    {
        return None;
    }
    if &bytes[..8] != MERKLE_LEAF_MAGIC {
        return None;
    }
    let stored_len = u64::from_le_bytes(bytes[8..16].try_into().ok()?);
    if stored_len != expected_file_len {
        return None;
    }
    let mut leaves = Vec::with_capacity(num_chunks);
    for chunk in bytes[16..].chunks_exact(32) {
        let mut arr = [0_u8; 32];
        arr.copy_from_slice(chunk);
        leaves.push(arr);
    }
    if merkle::merkle_root_from_leaves(expected_file_len, &leaves).ok()? != expected_root {
        return None;
    }
    Some(leaves)
}

fn read_sealed_bounded_bytes(
    dir: &File,
    name: &str,
    owner: u32,
    max_bytes: u64,
) -> Option<Vec<u8>> {
    let file = File::from(
        openat(
            dir,
            name,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .ok()?,
    );
    let meta = file.metadata().ok()?;
    if !crate::snapshot_policy::accepts_sealed_file(file_facts(&meta), owner, max_bytes) {
        return None;
    }
    matches_entry(dir, OsStr::new(name), &file).ok()?;
    let before_stamp = FileStamp::from_metadata(&meta);
    let cap = usize::try_from(meta.len()).ok()?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(cap).ok()?;
    Read::by_ref(&mut (&file))
        .take(max_bytes + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    if bytes.len() as u64 != meta.len()
        || FileStamp::from_metadata(&file.metadata().ok()?) != before_stamp
    {
        return None;
    }
    Some(bytes)
}

fn open_trusted_sealed_file_at_path(
    path: &Path,
    owner: u32,
    max_len: u64,
) -> Option<(File, FileStamp)> {
    if !path.is_absolute() || path.as_os_str().len() > 4096 {
        return None;
    }
    let names: Vec<_> = path
        .components()
        .skip(1)
        .map(|part| match part {
            Component::Normal(name) => Some(name),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    if names.is_empty() || names.len() > 128 {
        return None;
    }
    let dir_flags = OFlags::PATH | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let mut current = File::from(open("/", dir_flags, Mode::empty()).ok()?);
    if !trusted_directory(&current.metadata().ok()?, owner, false) {
        return None;
    }
    for &name in &names[..names.len() - 1] {
        current = File::from(openat(&current, name, dir_flags, Mode::empty()).ok()?);
        if !trusted_directory(&current.metadata().ok()?, owner, false) {
            return None;
        }
    }
    let file_name = names[names.len() - 1];
    let file = File::from(
        openat(
            &current,
            file_name,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .ok()?,
    );
    let meta = file.metadata().ok()?;
    if !crate::snapshot_policy::accepts_sealed_file(file_facts(&meta), owner, max_len) {
        return None;
    }
    matches_entry(&current, file_name, &file).ok()?;
    Some((file, FileStamp::from_metadata(&meta)))
}

fn load_bundle_parent_artifacts(
    store_dir: &File,
    owner: u32,
    key: [u8; 32],
    memory_bytes: u64,
    disk_bytes_max: u64,
) -> Option<ParentArtifacts> {
    let leaves_dir = open_merkle_leaves_dir_if_exists(store_dir, owner)?;
    let bundle_name = key_name("capture-", &key);
    let bundle_dir = File::from(
        openat(
            store_dir,
            bundle_name.as_str(),
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .ok()?,
    );
    let dir_meta = bundle_dir.metadata().ok()?;
    if !crate::snapshot_policy::accepts_sealed_bundle_dir(dir_meta.uid(), dir_meta.mode(), owner) {
        return None;
    }
    matches_entry(store_dir, OsStr::new(&bundle_name), &bundle_dir).ok()?;

    let manifest_bytes = read_sealed_bounded_bytes(
        &bundle_dir,
        "manifest.json",
        owner,
        MAX_MANIFEST_BYTES as u64,
    )?;
    let manifest: sandproof_protocol::lifecycle::SnapshotManifest =
        serde_json::from_slice(&manifest_bytes).ok()?;

    let mut result = ParentArtifacts::default();
    if let Some(mem_entry) = manifest.files.iter().find(|entry| {
        matches!(
            entry.kind,
            sandproof_protocol::lifecycle::SnapshotFileKind::Memory {}
        ) && entry.relative_path == "memory.bin"
            && entry.length == memory_bytes
    }) && let Ok(mem_file) =
        bundle::original_file(&bundle_dir, "memory.bin", owner, memory_bytes)
        && let Ok(mem_meta) = mem_file.metadata()
        && mem_meta.len() == mem_entry.length
    {
        let digest = mem_entry.digest.into_bytes();
        if let Some(leaves) =
            load_merkle_leaves_from_dir(&leaves_dir, owner, digest, mem_entry.length)
        {
            result.memory = Some(ParentArtifactSource {
                file: mem_file,
                expected_stamp: FileStamp::from_metadata(&mem_meta),
                expected_digest: digest,
                leaves,
            });
        }
    }

    if let Some(disk_entry) = manifest.files.iter().find(|entry| {
        matches!(
            entry.kind,
            sandproof_protocol::lifecycle::SnapshotFileKind::Disk { .. }
        ) && entry.relative_path == "disk-0.img"
            && entry.length <= disk_bytes_max
    }) && let Ok(disk_file) =
        bundle::original_file(&bundle_dir, "disk-0.img", owner, disk_bytes_max)
        && let Ok(disk_meta) = disk_file.metadata()
        && disk_meta.len() == disk_entry.length
    {
        let digest = disk_entry.digest.into_bytes();
        if let Some(leaves) =
            load_merkle_leaves_from_dir(&leaves_dir, owner, digest, disk_entry.length)
        {
            result.disk0 = Some(ParentArtifactSource {
                file: disk_file,
                expected_stamp: FileStamp::from_metadata(&disk_meta),
                expected_digest: digest,
                leaves,
            });
        }
    }

    Some(result)
}

fn load_template_parent_artifacts(
    store_dir: &File,
    owner: u32,
    binding_key: [u8; 32],
    memory_bytes: u64,
    disk_bytes_max: u64,
) -> ParentArtifacts {
    let mut result = ParentArtifacts::default();
    let Ok(store_meta) = store_dir.metadata() else {
        return result;
    };
    let store_dev = store_meta.dev();
    let Some(leaves_dir) = open_merkle_leaves_dir_if_exists(store_dir, owner) else {
        return result;
    };
    let record_name = format!("template-{}.json", hex_32(&binding_key));
    let Some(record_bytes) =
        read_sealed_bounded_bytes(&leaves_dir, &record_name, owner, MAX_MANIFEST_BYTES as u64)
    else {
        return result;
    };
    let Ok(record) = serde_json::from_slice::<TemplateMerkleRecord>(&record_bytes) else {
        return result;
    };

    if record.memory_stamp.length == memory_bytes
        && record.memory_stamp.device == store_dev
        && let Some((mem_file, mem_stamp)) =
            open_trusted_sealed_file_at_path(&record.memory_path, owner, memory_bytes)
        && mem_stamp == record.memory_stamp
        && mem_file
            .metadata()
            .ok()
            .is_some_and(|meta| meta.dev() == store_dev)
        && let Some(leaves) = load_merkle_leaves_from_dir(
            &leaves_dir,
            owner,
            record.memory_root,
            record.memory_stamp.length,
        )
    {
        result.memory = Some(ParentArtifactSource {
            file: mem_file,
            expected_stamp: mem_stamp,
            expected_digest: record.memory_root,
            leaves,
        });
    }

    if record.disk_stamp.length <= disk_bytes_max
        && record.disk_stamp.device == store_dev
        && let Some((disk_file, disk_stamp)) =
            open_trusted_sealed_file_at_path(&record.disk_path, owner, disk_bytes_max)
        && disk_stamp == record.disk_stamp
        && disk_file
            .metadata()
            .ok()
            .is_some_and(|meta| meta.dev() == store_dev)
        && let Some(leaves) = load_merkle_leaves_from_dir(
            &leaves_dir,
            owner,
            record.disk_root,
            record.disk_stamp.length,
        )
    {
        result.disk0 = Some(ParentArtifactSource {
            file: disk_file,
            expected_stamp: disk_stamp,
            expected_digest: record.disk_root,
            leaves,
        });
    }

    result
}

impl SnapshotStore {
    /// Ensure `<store>/.merkle-leaves/` has `Merkle4M` leaf sidecars and
    /// `template-<binding_hex>.json` for a verified Base Template Snapshot bundle.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn ensure_template_merkle_leaves(
        &self,
        binding_key: [u8; 32],
        memory_path: &Path,
        memory_file: &File,
        memory_stamp: &FileStamp,
        disk_path: &Path,
        disk_file: &File,
        disk_stamp: &FileStamp,
    ) -> Result<(), RuntimeError> {
        let store_dev = self.directory.metadata()?.dev();
        let mem_meta = memory_file.metadata()?;
        let disk_meta = disk_file.metadata()?;
        if mem_meta.dev() != store_dev || disk_meta.dev() != store_dev {
            return Ok(());
        }
        if !crate::snapshot_policy::accepts_sealed_file(file_facts(&mem_meta), self.owner, u64::MAX)
            || FileStamp::from_metadata(&mem_meta) != *memory_stamp
        {
            return Err(invalid("template base memory artifact invalid or unsealed"));
        }
        if !crate::snapshot_policy::accepts_sealed_file(
            file_facts(&disk_meta),
            self.owner,
            u64::MAX,
        ) || FileStamp::from_metadata(&disk_meta) != *disk_stamp
        {
            return Err(invalid("template base disk artifact invalid or unsealed"));
        }

        let leaves_dir = open_or_create_merkle_leaves_dir(&self.directory, self.owner)?;
        let record_name = format!("template-{}.json", hex_32(&binding_key));
        if let Some(bytes) = read_sealed_bounded_bytes(
            &leaves_dir,
            &record_name,
            self.owner,
            MAX_MANIFEST_BYTES as u64,
        ) && let Ok(existing) = serde_json::from_slice::<TemplateMerkleRecord>(&bytes)
            && existing.memory_path == memory_path
            && existing.memory_stamp == *memory_stamp
            && existing.disk_path == disk_path
            && existing.disk_stamp == *disk_stamp
            && load_merkle_leaves_from_dir(
                &leaves_dir,
                self.owner,
                existing.memory_root,
                memory_stamp.length,
            )
            .is_some()
            && load_merkle_leaves_from_dir(
                &leaves_dir,
                self.owner,
                existing.disk_root,
                disk_stamp.length,
            )
            .is_some()
        {
            return Ok(());
        }

        let (memory_root, memory_leaves) = merkle::hash_file_merkle_stamped_incremental(
            memory_file,
            memory_stamp,
            None,
            None,
            "template base memory changed before measurement",
            "template base memory changed during measurement",
            None,
            None,
        )?;
        let (disk_root, disk_leaves) = merkle::hash_file_merkle_stamped_incremental(
            disk_file,
            disk_stamp,
            None,
            None,
            "template base disk changed before measurement",
            "template base disk changed during measurement",
            None,
            None,
        )?;

        save_merkle_leaves_in_dir(
            &leaves_dir,
            self.owner,
            memory_root,
            memory_stamp.length,
            &memory_leaves,
        )?;
        save_merkle_leaves_in_dir(
            &leaves_dir,
            self.owner,
            disk_root,
            disk_stamp.length,
            &disk_leaves,
        )?;

        let record = TemplateMerkleRecord {
            memory_path: memory_path.to_path_buf(),
            memory_stamp: memory_stamp.clone(),
            memory_root,
            disk_path: disk_path.to_path_buf(),
            disk_stamp: disk_stamp.clone(),
            disk_root,
        };
        let encoded = serde_json::to_vec(&record)?;
        write_atomic_sealed_file(&leaves_dir, self.owner, &record_name, &encoded)
    }

    /// Load and self-verify parent `Merkle4M` artifacts + leaves for incremental
    /// capture hashing. Always fails closed to `None` per artifact.
    pub(crate) fn load_parent_artifacts_for_merkle(
        &self,
        key: [u8; 32],
        template_only: bool,
        memory_bytes: u64,
        disk_bytes_max: u64,
    ) -> ParentArtifacts {
        if !template_only
            && let Some(bundle_parents) = load_bundle_parent_artifacts(
                &self.directory,
                self.owner,
                key,
                memory_bytes,
                disk_bytes_max,
            )
        {
            return bundle_parents;
        }
        load_template_parent_artifacts(
            &self.directory,
            self.owner,
            key,
            memory_bytes,
            disk_bytes_max,
        )
    }
}

#[cfg(test)]
#[path = "snapshot_store_tests.rs"]
mod tests;

#[cfg(test)]
mod incremental_tests {
    use super::*;
    use sandproof_protocol::internal::{NodeIdentity, PositiveCounter};
    use sandproof_protocol::lifecycle::{
        CaptureBinding, CaptureId, ContentDigest, ExpectedSession, IncarnationId,
        MANIFEST_FORMAT_VERSION, OperationBinding, OperationKey, PROTOCOL_VERSION, RequestSequence,
        RequestWindowId, SessionId, SnapshotFile, SnapshotFileKind, SnapshotManifest,
        VmCompatibility, WritableDrive,
    };
    use sandproof_protocol::{DeploymentId, NodeId, ResourceId, TenantId};

    fn test_manifest(
        mem_len: u64,
        mem_digest: [u8; 32],
        disk_len: u64,
        disk_digest: [u8; 32],
    ) -> Vec<u8> {
        let d = ContentDigest::from_sha256([0x11; 32]);
        let drive_id = ResourceId::try_from("rootfs").unwrap();
        let node = NodeIdentity {
            deployment_id: DeploymentId::try_from("deployment").unwrap(),
            node_id: NodeId::try_from("host").unwrap(),
            node_generation: PositiveCounter::try_from(1).unwrap(),
        };
        let manifest = SnapshotManifest {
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
                    kind: SnapshotFileKind::State {},
                    relative_path: "state.bin".into(),
                    length: 16,
                    digest: d,
                },
                SnapshotFile {
                    kind: SnapshotFileKind::Memory {},
                    relative_path: "memory.bin".into(),
                    length: mem_len,
                    digest: ContentDigest::from_sha256(mem_digest),
                },
                SnapshotFile {
                    kind: SnapshotFileKind::Disk { drive_id },
                    relative_path: "disk-0.img".into(),
                    length: disk_len,
                    digest: ContentDigest::from_sha256(disk_digest),
                },
            ],
        };
        serde_json::to_vec(&manifest).unwrap()
    }

    #[test]
    fn leaf_sidecar_round_trip_and_tamper_rejection() {
        let root_tmp = tempfile::tempdir().unwrap();
        std::fs::set_permissions(root_tmp.path(), Permissions::from_mode(0o700)).unwrap();
        let store_path = root_tmp.path().join("store");
        std::fs::create_dir(&store_path).unwrap();
        std::fs::set_permissions(&store_path, Permissions::from_mode(0o700)).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let store = SnapshotStore::open_for_owner(&store_path, owner)
            .unwrap()
            .with_digest_scheme(DigestScheme::Merkle4M);

        let file_len = 2 * merkle::CHUNK_BYTES_U64 + 77;
        let leaves = vec![[0x11; 32], [0x22; 32], [0x33; 32]];
        let root_digest = merkle::merkle_root_from_leaves(file_len, &leaves).unwrap();

        save_merkle_leaves(&store.directory, owner, root_digest, file_len, &leaves).unwrap();
        // Saving again with same digest ignores EEXIST cleanly.
        save_merkle_leaves(&store.directory, owner, root_digest, file_len, &leaves).unwrap();

        let leaves_dir = open_merkle_leaves_dir_if_exists(&store.directory, owner).unwrap();
        assert_eq!(leaves_dir.metadata().unwrap().mode() & 0o7777, 0o700);
        let sidecar_path = store_path
            .join(MERKLE_LEAVES_DIR)
            .join(format!("{}.leaves", hex_32(&root_digest)));
        assert_eq!(sidecar_path.metadata().unwrap().mode() & 0o7777, 0o400);

        let loaded =
            load_merkle_leaves_from_dir(&leaves_dir, owner, root_digest, file_len).unwrap();
        assert_eq!(loaded, leaves);

        // Wrong expected file length fails closed.
        assert!(
            load_merkle_leaves_from_dir(&leaves_dir, owner, root_digest, file_len + 1).is_none()
        );

        // Mode != 0o400 fails closed.
        std::fs::set_permissions(&sidecar_path, Permissions::from_mode(0o600)).unwrap();
        assert!(load_merkle_leaves_from_dir(&leaves_dir, owner, root_digest, file_len).is_none());

        // Corrupt leaf payload fails merkle_root_from_leaves check.
        let mut raw = std::fs::read(&sidecar_path).unwrap();
        raw[20] ^= 0x01;
        std::fs::write(&sidecar_path, &raw).unwrap();
        std::fs::set_permissions(&sidecar_path, Permissions::from_mode(0o400)).unwrap();
        assert!(load_merkle_leaves_from_dir(&leaves_dir, owner, root_digest, file_len).is_none());
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn stage_publish_persists_leaves_and_template_parent_lookup_self_verifies() {
        let root_tmp = tempfile::tempdir().unwrap();
        std::fs::set_permissions(root_tmp.path(), Permissions::from_mode(0o700)).unwrap();
        let store_path = root_tmp.path().join("store");
        std::fs::create_dir(&store_path).unwrap();
        std::fs::set_permissions(&store_path, Permissions::from_mode(0o700)).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let store = SnapshotStore::open_for_owner(&store_path, owner)
            .unwrap()
            .with_digest_scheme(DigestScheme::Merkle4M);

        let state_path = root_tmp.path().join("state.bin");
        let mem_path = root_tmp.path().join("memory.bin");
        let disk_path = root_tmp.path().join("disk.img");
        std::fs::write(&state_path, [0xAA; 16]).unwrap();
        std::fs::write(&mem_path, vec![0xBB; 4096]).unwrap();
        std::fs::write(&disk_path, vec![0xCC; 8192]).unwrap();
        for p in [&state_path, &mem_path, &disk_path] {
            std::fs::set_permissions(p, Permissions::from_mode(0o400)).unwrap();
        }
        let mut state_f = File::open(&state_path).unwrap();
        let mut mem_f = File::open(&mem_path).unwrap();
        let mut disk_f = File::open(&disk_path).unwrap();

        let parent_key = [0x44; 32];
        let mut stage = store.begin(parent_key).unwrap();
        let measured = stage
            .copy_artifacts_observing(
                &mut [
                    (&mut state_f, owner, SnapshotArtifact::State, 1024),
                    (&mut mem_f, owner, SnapshotArtifact::Memory, 4096),
                    (&mut disk_f, owner, SnapshotArtifact::Disk(0), 8192),
                ],
                None,
            )
            .unwrap();
        let manifest_bytes = test_manifest(4096, measured[1].sha256, 8192, measured[2].sha256);
        stage.publish(&manifest_bytes, &measured).unwrap();
        flush_pending_merkle_leaves();

        // Bundle directory still contains ONLY the 4 frozen bundle entries.
        let mut bundle_entries: Vec<_> =
            std::fs::read_dir(store_path.join(key_name("capture-", &parent_key)))
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
        bundle_entries.sort();
        assert_eq!(
            bundle_entries,
            vec!["disk-0.img", "manifest.json", "memory.bin", "state.bin"]
        );

        let loaded = store.load_parent_artifacts_for_merkle(parent_key, false, 4096, 8192);
        assert!(loaded.memory.is_some());
        assert!(loaded.disk0.is_some());

        // Also test template-<binding>.json registration & lookup.
        let tmpl_key = [0x55; 32];
        let mem_stamp = FileStamp::from_metadata(&mem_f.metadata().unwrap());
        let disk_stamp = FileStamp::from_metadata(&disk_f.metadata().unwrap());
        store
            .ensure_template_merkle_leaves(
                tmpl_key,
                &mem_path,
                &mem_f,
                &mem_stamp,
                &disk_path,
                &disk_f,
                &disk_stamp,
            )
            .unwrap();
        // Second call hits template cache.
        store
            .ensure_template_merkle_leaves(
                tmpl_key,
                &mem_path,
                &mem_f,
                &mem_stamp,
                &disk_path,
                &disk_f,
                &disk_stamp,
            )
            .unwrap();
        let tmpl_loaded = store.load_parent_artifacts_for_merkle(tmpl_key, true, 4096, 8192);
        assert!(tmpl_loaded.memory.is_some());
        assert!(tmpl_loaded.disk0.is_some());

        // Incremental child capture using loaded parent produces exact Merkle4M digests.
        let child_key = [0x66; 32];
        let mut child_stage = store.begin(child_key).unwrap();
        let child_measured = child_stage
            .copy_artifacts_observing_with_parents(
                &mut [
                    (&mut state_f, owner, SnapshotArtifact::State, 1024, None),
                    (
                        &mut mem_f,
                        owner,
                        SnapshotArtifact::Memory,
                        4096,
                        loaded.memory,
                    ),
                    (
                        &mut disk_f,
                        owner,
                        SnapshotArtifact::Disk(0),
                        8192,
                        loaded.disk0,
                    ),
                ],
                None,
            )
            .unwrap();
        assert_eq!(child_measured, measured);
    }

    #[test]
    fn write_atomic_sealed_file_replaces_corrupt_and_rejects_symlink_or_dir() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::set_permissions(tmp.path(), Permissions::from_mode(0o700)).unwrap();
        let dir = File::open(tmp.path()).unwrap();
        let owner = rustix::process::geteuid().as_raw();
        let target_name = "sealed.bin";
        let target_path = tmp.path().join(target_name);
        let good = b"good-sealed-bytes";

        // Fresh creation writes mode 0o400 with exact bytes.
        write_atomic_sealed_file(&dir, owner, target_name, good).unwrap();
        assert_eq!(std::fs::read(&target_path).unwrap(), good);
        assert_eq!(target_path.metadata().unwrap().mode() & 0o7777, 0o400);

        // Matching 0o400 file returns Ok and leaves no .tmp-* files.
        write_atomic_sealed_file(&dir, owner, target_name, good).unwrap();
        assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 1);

        // Corrupt bytes / wrong mode owned by same owner is atomically replaced.
        std::fs::set_permissions(&target_path, Permissions::from_mode(0o644)).unwrap();
        std::fs::write(&target_path, b"bad").unwrap();
        write_atomic_sealed_file(&dir, owner, target_name, good).unwrap();
        assert_eq!(std::fs::read(&target_path).unwrap(), good);
        assert_eq!(target_path.metadata().unwrap().mode() & 0o7777, 0o400);
        assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 1);

        // Existing wrong-owner expectation fails closed and cleans up tmp.
        std::fs::remove_file(&target_path).unwrap();
        std::fs::write(&target_path, b"other").unwrap();
        assert!(write_atomic_sealed_file(&dir, owner.wrapping_add(1), target_name, good).is_err());
        assert_eq!(std::fs::read(&target_path).unwrap(), b"other");
        assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 1);

        // Existing symlink fails closed without modifying symlink target and cleans tmp.
        std::fs::remove_file(&target_path).unwrap();
        let sentinel = tmp.path().join("sentinel");
        std::fs::write(&sentinel, b"keep").unwrap();
        std::os::unix::fs::symlink(&sentinel, &target_path).unwrap();
        assert!(write_atomic_sealed_file(&dir, owner, target_name, good).is_err());
        assert_eq!(std::fs::read(&sentinel).unwrap(), b"keep");
        assert!(target_path.is_symlink());
        assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 2);

        // Existing directory fails closed and cleans tmp.
        std::fs::remove_file(&target_path).unwrap();
        std::fs::create_dir(&target_path).unwrap();
        assert!(write_atomic_sealed_file(&dir, owner, target_name, good).is_err());
        assert!(target_path.is_dir());
        assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 2);
    }
}
