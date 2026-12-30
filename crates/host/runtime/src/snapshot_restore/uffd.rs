//! Firecracker 1.16.1 `MemBackend::{File, Uffd}` protocol, UFFD `SCM_RIGHTS`
//! socket handshake parsing, and pre-fault-free `File` lazy-paging helpers.
//! Pure safe Rust (`#![forbid(unsafe_code)]`).

use super::super::RuntimeError;
use rustix::fs::{Advice, fadvise};
use serde::{Deserialize, Serialize};
use std::{fs::File, num::NonZeroU64, path::Component};

const UNIX_PATH_MAX: usize = 108;

/// Firecracker 1.16.1 `/snapshot/load` `mem_backend` configuration.
///
/// Both variants serialize `backend_type` and `backend_path` per the fixed
/// Firecracker 1.16.1 `OpenAPI` schema (`"File"` points to the guest memory file;
/// `"Uffd"` points to the UFFD handler Unix domain socket inside the jail).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "backend_type")]
pub enum MemBackend {
    File {
        backend_path: String,
    },
    Uffd {
        #[serde(rename = "backend_path")]
        uds_path: String,
    },
}

impl MemBackend {
    /// Default Firecracker jail path for the File demand-paging backend.
    #[must_use]
    pub fn default_restore_file() -> Self {
        Self::File {
            backend_path: "/restore/restore-memory.bin".into(),
        }
    }

    /// Return the configured backend path (memory file or UFFD Unix socket).
    #[must_use]
    pub fn backend_path(&self) -> &str {
        match self {
            Self::File { backend_path } => backend_path,
            Self::Uffd { uds_path } => uds_path,
        }
    }

    /// Validate chroot-relative path safety and Unix socket length limits.
    ///
    /// # Errors
    /// Returns [`RuntimeError::InvalidConfiguration`] if the path is empty,
    /// relative, contains `..` / NUL bytes, or (for `Uffd`) exceeds the Linux
    /// `sun_path` limit.
    pub fn validate(&self) -> Result<(), RuntimeError> {
        let path = self.backend_path();
        if path.is_empty() || !path.starts_with('/') || path.as_bytes().contains(&0) {
            return Err(RuntimeError::InvalidConfiguration(
                "mem_backend path must be a non-empty jail-absolute path",
            ));
        }
        if std::path::Path::new(path)
            .components()
            .any(|component| matches!(component, Component::ParentDir))
        {
            return Err(RuntimeError::InvalidConfiguration(
                "mem_backend path must not contain parent traversal",
            ));
        }
        if matches!(self, Self::Uffd { .. }) && path.len() >= UNIX_PATH_MAX {
            return Err(RuntimeError::InvalidConfiguration(
                "UFFD uds_path exceeds Linux Unix socket limit",
            ));
        }
        Ok(())
    }
}

/// Complete Firecracker 1.16.1 `PUT /snapshot/load` request payload.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SnapshotLoadRequest {
    pub snapshot_path: String,
    pub mem_backend: MemBackend,
    pub track_dirty_pages: bool,
    pub resume_vm: bool,
    #[serde(default)]
    pub network_overrides: Vec<serde_json::Value>,
    #[serde(default)]
    pub clock_realtime: bool,
}

impl SnapshotLoadRequest {
    /// Construct and validate a Firecracker 1.16.1 `/snapshot/load` request.
    ///
    /// # Errors
    /// Returns [`RuntimeError::InvalidConfiguration`] if `snapshot_path` or
    /// `mem_backend` fails jail-path validation.
    pub fn new(
        snapshot_path: impl Into<String>,
        mem_backend: MemBackend,
        track_dirty_pages: bool,
        resume_vm: bool,
    ) -> Result<Self, RuntimeError> {
        let snapshot_path = snapshot_path.into();
        if snapshot_path.is_empty()
            || !snapshot_path.starts_with('/')
            || snapshot_path.as_bytes().contains(&0)
            || std::path::Path::new(&snapshot_path)
                .components()
                .any(|component| matches!(component, Component::ParentDir))
        {
            return Err(RuntimeError::InvalidConfiguration(
                "snapshot_path must be a non-empty jail-absolute path",
            ));
        }
        mem_backend.validate()?;
        Ok(Self {
            snapshot_path,
            mem_backend,
            track_dirty_pages,
            resume_vm,
            network_overrides: Vec::new(),
            clock_realtime: false,
        })
    }

    /// Standard `/snapshot/load` payload for `/restore/restore-state.bin` using
    /// the `File` backend with `resume_vm: false`.
    #[cfg(test)]
    #[must_use]
    pub fn default_paused_file(track_dirty_pages: bool) -> Self {
        Self {
            snapshot_path: "/restore/restore-state.bin".into(),
            mem_backend: MemBackend::default_restore_file(),
            track_dirty_pages,
            resume_vm: false,
            network_overrides: Vec::new(),
            clock_realtime: false,
        }
    }

    /// Serialize this request into a `serde_json::Value`.
    ///
    /// # Errors
    /// Returns [`RuntimeError::Json`] if serialization fails.
    #[cfg(test)]
    pub fn to_json_value(&self) -> Result<serde_json::Value, RuntimeError> {
        Ok(serde_json::to_value(self)?)
    }

    /// Serialize this request into JSON bytes ready for `PUT /snapshot/load`.
    ///
    /// # Errors
    /// Returns [`RuntimeError::Json`] if serialization fails.
    pub fn to_json_bytes(&self) -> Result<Vec<u8>, RuntimeError> {
        Ok(serde_json::to_vec(self)?)
    }
}

/// Hint the Linux page cache for demand-paged `File` snapshot backing without
/// eagerly reading `memory.bin` upfront.
///
/// Setting `POSIX_FADV_RANDOM` suppresses sequential kernel readahead on random
/// guest memory faults during Firecracker's `mmap`-based `File` restore.
///
/// # Errors
/// Returns [`RuntimeError::Io`] if `posix_fadvise` fails.
pub(crate) fn advise_lazy_file_backing(memory_file: &File) -> Result<(), RuntimeError> {
    fadvise(memory_file, 0, None, Advice::Random).map_err(std::io::Error::from)?;
    Ok(())
}

/// Clamp a requested working-set prefetch window to the backing file length.
/// Returns `None` when either `file_len` or `window_bytes` is zero.
pub(crate) fn clamp_prefetch_window(file_len: u64, window_bytes: u64) -> Option<NonZeroU64> {
    NonZeroU64::new(file_len.min(window_bytes))
}

/// Issue `POSIX_FADV_WILLNEED` for `min(file_len, window_bytes)` unless
/// `low_memory` is `true` or the clamped length is zero.
///
/// # Errors
/// Returns [`RuntimeError::Io`] if metadata inspection or `posix_fadvise` fails.
pub(crate) fn advise_restore_working_set_willneed_with(
    file: &File,
    window_bytes: u64,
    low_memory: bool,
) -> Result<bool, RuntimeError> {
    if low_memory {
        return Ok(false);
    }
    let file_len = file.metadata()?.len();
    let Some(nonzero_len) = clamp_prefetch_window(file_len, window_bytes) else {
        return Ok(false);
    };
    fadvise(file, 0, Some(nonzero_len), Advice::WillNeed).map_err(std::io::Error::from)?;
    Ok(true)
}

/// Hint the Linux page cache to asynchronously readahead a bounded working-set
/// prefix (`min(file_len, window_bytes)`) via `POSIX_FADV_WILLNEED`, skipping
/// when host `/proc/meminfo` reports `MemAvailable < 20% MemTotal`.
///
/// # Errors
/// Returns [`RuntimeError::Io`] if metadata inspection or `posix_fadvise` fails.
pub(crate) fn advise_restore_working_set_willneed(
    file: &File,
    window_bytes: u64,
) -> Result<bool, RuntimeError> {
    advise_restore_working_set_willneed_with(
        file,
        window_bytes,
        crate::snapshot_store::host_memory_low(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::MetadataExt as _;

    #[test]
    fn mem_backend_file_and_uffd_serialize_and_validate() {
        let file_req = SnapshotLoadRequest::new(
            "/restore/restore-state.bin",
            MemBackend::File {
                backend_path: "/restore/restore-memory.bin".into(),
            },
            true,
            false,
        )
        .unwrap();
        let file_json = file_req.to_json_value().unwrap();
        assert_eq!(file_json["mem_backend"]["backend_type"], "File");
        assert_eq!(
            file_json["mem_backend"]["backend_path"],
            "/restore/restore-memory.bin"
        );
        assert_eq!(file_json["track_dirty_pages"], true);
        assert_eq!(file_json["resume_vm"], false);

        let uffd_req = SnapshotLoadRequest::new(
            "/restore/restore-state.bin",
            MemBackend::Uffd {
                uds_path: "/restore/uffd.sock".into(),
            },
            true,
            false,
        )
        .unwrap();
        let uffd_json = uffd_req.to_json_value().unwrap();
        assert_eq!(uffd_json["mem_backend"]["backend_type"], "Uffd");
        assert_eq!(
            uffd_json["mem_backend"]["backend_path"],
            "/restore/uffd.sock"
        );
        assert_eq!(uffd_json["track_dirty_pages"], true);

        let decoded: SnapshotLoadRequest =
            serde_json::from_slice(&uffd_req.to_json_bytes().unwrap()).unwrap();
        assert_eq!(decoded, uffd_req);

        for bad in [
            MemBackend::File {
                backend_path: "relative.bin".into(),
            },
            MemBackend::File {
                backend_path: "/restore/../escape.bin".into(),
            },
            MemBackend::Uffd {
                uds_path: format!("/{}", "a".repeat(108)),
            },
        ] {
            assert!(bad.validate().is_err());
        }
    }

    #[test]
    fn lazy_file_advise_does_not_prefault_sparse_memory_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("restore-memory.bin");
        let file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        file.set_len(2 * 1024 * 1024 * 1024).unwrap();
        advise_lazy_file_backing(&file).unwrap();
        // Sparse file keeps zero allocated blocks after fadvise(RANDOM).
        assert_eq!(file.metadata().unwrap().blocks(), 0);
    }

    #[test]
    fn willneed_prefetch_clamps_bounds_skips_empty_and_preserves_sparse_blocks() {
        assert_eq!(clamp_prefetch_window(0, 128 * 1024 * 1024), None);
        assert_eq!(clamp_prefetch_window(4096, 0), None);
        assert_eq!(
            clamp_prefetch_window(4096, 128 * 1024 * 1024),
            NonZeroU64::new(4096)
        );
        assert_eq!(
            clamp_prefetch_window(256 * 1024 * 1024, 128 * 1024 * 1024),
            NonZeroU64::new(128 * 1024 * 1024)
        );

        let dir = tempfile::tempdir().unwrap();
        let empty_path = dir.path().join("empty.bin");
        let empty_file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&empty_path)
            .unwrap();
        assert!(
            !advise_restore_working_set_willneed_with(&empty_file, 128 * 1024 * 1024, false)
                .unwrap()
        );
        assert!(!advise_restore_working_set_willneed(&empty_file, 128 * 1024 * 1024).unwrap());

        let sparse_path = dir.path().join("sparse-restore-memory.bin");
        let sparse_file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&sparse_path)
            .unwrap();
        sparse_file.set_len(2 * 1024 * 1024 * 1024).unwrap();
        advise_lazy_file_backing(&sparse_file).unwrap();
        assert!(
            advise_restore_working_set_willneed_with(&sparse_file, 128 * 1024 * 1024, false)
                .unwrap()
        );
        assert_eq!(sparse_file.metadata().unwrap().blocks(), 0);

        let small_path = dir.path().join("small.bin");
        let small_file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&small_path)
            .unwrap();
        small_file.set_len(4096).unwrap();
        // Window larger than file length is clamped to file length without error.
        assert!(advise_restore_working_set_willneed_with(&small_file, u64::MAX, false).unwrap());
        assert_eq!(small_file.metadata().unwrap().blocks(), 0);

        // Simulated low-memory watermark skips fadvise(WillNeed).
        assert!(
            !advise_restore_working_set_willneed_with(&sparse_file, 128 * 1024 * 1024, true)
                .unwrap()
        );
        assert!(!advise_restore_working_set_willneed_with(&small_file, 4096, true).unwrap());
    }
}
