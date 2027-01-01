//! Persistent per-VM netns `relay-mux` child pool (Contract A).
//!
//! Spawns at most one `sandproof-host relay-mux <sock_path>` child per active
//! `(sandbox, vm, generation)` inside the VM network namespace via
//! `guard.spawn_route`. Steady-state requests hit the in-memory pool, verify
//! `(sandbox, vm, generation)` + live child (`try_wait() == Ok(None)`), and
//! return `UnixStream::connect(&sock_path)` with zero `fork/execve`, zero disk
//! `fsync`, and zero main-process `setns` sockets.

use std::collections::BTreeMap;
use std::fs::{self, DirBuilder};
use std::io::{BufRead, BufReader};
use std::os::unix::fs::DirBuilderExt;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::Child;
use std::sync::{Mutex, mpsc};
use std::time::Duration;

use super::{NodeResult, core};

const READY_TIMEOUT: Duration = Duration::from_secs(2);
const MAX_SOCKET_PATH_BYTES: usize = 104;
const PROD_SOCKET_DIR: &str = "/run/sandproof-rmux";

struct RelayMuxEntry {
    vm: core::VmId,
    generation: core::Generation,
    sock_path: PathBuf,
    sock_identity: Option<(u64, u64)>,
    child: Child,
}

fn socket_identity(path: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt as _;

    fs::symlink_metadata(path)
        .ok()
        .map(|meta| (meta.dev(), meta.ino()))
}

fn unlink_if_same_socket(path: &Path, expected: Option<(u64, u64)>) {
    if let Some(expected_id) = expected
        && socket_identity(path) == Some(expected_id)
    {
        let _ = fs::remove_file(path);
    }
}

impl RelayMuxEntry {
    fn is_alive(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(None))
    }

    fn terminate(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        unlink_if_same_socket(&self.sock_path, self.sock_identity);
    }
}

#[derive(Default)]
pub(crate) struct RelayMuxPool {
    entries: Mutex<BTreeMap<core::SandboxId, RelayMuxEntry>>,
}

impl Drop for RelayMuxPool {
    fn drop(&mut self) {
        if let Ok(mut entries) = self.entries.lock() {
            for (_, entry) in std::mem::take(&mut *entries) {
                entry.terminate();
            }
        }
    }
}

pub(crate) fn socket_dir() -> PathBuf {
    #[cfg(target_os = "linux")]
    let is_root = rustix::process::geteuid().as_raw() == 0;
    #[cfg(not(target_os = "linux"))]
    let is_root = false;
    if is_root {
        PathBuf::from(PROD_SOCKET_DIR)
    } else {
        let uid = rustix::process::geteuid().as_raw();
        PathBuf::from(format!("/tmp/sp-rmux-{uid}"))
    }
}

pub(crate) fn sock_path_in(
    dir: &Path,
    vm: core::VmId,
    generation: core::Generation,
) -> NodeResult<PathBuf> {
    let path = dir.join(format!("v{:x}-g{:x}.s", vm.0, generation));
    let raw = path.to_str().ok_or("relay-mux socket path is not UTF-8")?;
    if raw.len() > MAX_SOCKET_PATH_BYTES {
        return Err("relay-mux socket path exceeds 60-byte budget".into());
    }
    Ok(path)
}

pub(crate) fn ensure_socket_dir(dir: &Path) -> NodeResult<()> {
    use std::os::unix::fs::MetadataExt as _;

    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if !meta.is_dir() {
                return Err("relay-mux socket dir is not a directory".into());
            }
            let expected_uid = rustix::process::geteuid().as_raw();
            if meta.uid() != expected_uid || (meta.mode() & 0o077) != 0 {
                return Err("relay-mux socket dir has untrusted owner or permissions".into());
            }
            Ok(())
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            DirBuilder::new().recursive(true).mode(0o700).create(dir)?;
            Ok(())
        }
        Err(err) => Err(err.into()),
    }
}

fn wait_for_ready_line(child: &mut Child, timeout: Duration) -> NodeResult<()> {
    let stdout = child
        .stdout
        .take()
        .ok_or("relay-mux child stdout pipe missing")?;
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut reader = BufReader::new(stdout);
        let mut line = String::new();
        let res = reader.read_line(&mut line).map(|n| (n, line));
        let _ = tx.send(res);
    });
    match rx.recv_timeout(timeout) {
        Ok(Ok((n, line))) if n > 0 && line.trim_end() == "READY" => Ok(()),
        Ok(Ok(_)) => Err("relay-mux exited before READY handshake".into()),
        Ok(Err(err)) => Err(format!("relay-mux READY read failed: {err}").into()),
        Err(_) => Err("relay-mux READY handshake timed out".into()),
    }
}

impl RelayMuxPool {
    /// Fast path: connect to an existing live mux matching `(sandbox, vm, generation)`.
    /// Performs zero `fork/execve`, zero disk `fsync`, and zero main-process `setns`.
    pub(crate) fn try_connect_existing(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        generation: core::Generation,
    ) -> Option<UnixStream> {
        let mut stale = None;
        let sock_path = {
            let mut entries = self.entries.lock().ok()?;
            let entry = entries.get_mut(&sandbox)?;
            if entry.vm != vm || entry.generation != generation || !entry.is_alive() {
                stale = entries.remove(&sandbox);
                None
            } else {
                Some(entry.sock_path.clone())
            }
        };
        if let Some(entry) = stale {
            entry.terminate();
            return None;
        }
        let path = sock_path?;
        if let Ok(stream) = UnixStream::connect(&path) {
            Some(stream)
        } else {
            // Socket vanished or child died concurrently; tear down so caller respawns.
            self.teardown(sandbox);
            None
        }
    }

    /// Spawn a new `relay-mux` child via the caller-supplied closure, wait for
    /// `READY\n`, register it in the pool (killing any stale entry for `sandbox`),
    /// and return a connected `UnixStream`.
    pub(crate) fn spawn_and_connect(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        generation: core::Generation,
        spawn: impl FnOnce(&Path) -> NodeResult<Child>,
    ) -> NodeResult<UnixStream> {
        let dir = socket_dir();
        ensure_socket_dir(&dir)?;
        let sock_path = sock_path_in(&dir, vm, generation)?;
        // Terminate any prior incarnation entry for this sandbox before spawning.
        self.teardown(sandbox);
        let mut child = spawn(&sock_path)?;
        if let Err(err) = wait_for_ready_line(&mut child, READY_TIMEOUT) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(err);
        }
        let sock_identity = socket_identity(&sock_path);
        let stream = match UnixStream::connect(&sock_path) {
            Ok(stream) => stream,
            Err(err) => {
                let _ = child.kill();
                let _ = child.wait();
                unlink_if_same_socket(&sock_path, sock_identity);
                return Err(err.into());
            }
        };
        let replaced = {
            let mut entries = self
                .entries
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            entries.insert(
                sandbox,
                RelayMuxEntry {
                    vm,
                    generation,
                    sock_path,
                    sock_identity,
                    child,
                },
            )
        };
        if let Some(old) = replaced {
            old.terminate();
        }
        Ok(stream)
    }

    /// Kill + reap any persistent `relay-mux` child for `sandbox` and unlink its socket.
    pub(crate) fn teardown(&self, sandbox: core::SandboxId) {
        let removed = self
            .entries
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .remove(&sandbox);
        if let Some(entry) = removed {
            entry.terminate();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn socket_path_fits_within_60_byte_budget() {
        let path =
            sock_path_in(Path::new(PROD_SOCKET_DIR), core::VmId(u64::MAX), u64::MAX).unwrap();
        assert!(path.to_str().unwrap().len() <= MAX_SOCKET_PATH_BYTES);
    }

    #[test]
    fn pool_teardown_is_idempotent_when_absent() {
        let pool = RelayMuxPool::default();
        pool.teardown(core::SandboxId(42));
        assert!(
            pool.try_connect_existing(core::SandboxId(42), core::VmId(1), 1)
                .is_none()
        );
    }

    #[test]
    fn unlink_if_same_socket_preserves_replaced_inode() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("mux.s");
        fs::write(&path, b"first").unwrap();
        let first_id = socket_identity(&path);
        assert!(first_id.is_some());

        unlink_if_same_socket(&path, None);
        assert!(path.exists(), "None identity must not unlink socket");

        unlink_if_same_socket(&path, first_id);
        assert!(!path.exists(), "matching identity must unlink socket");

        fs::write(&path, b"old").unwrap();
        let old_id = socket_identity(&path);
        let replacement = dir.path().join("new.s");
        fs::write(&replacement, b"new").unwrap();
        fs::rename(&replacement, &path).unwrap();

        unlink_if_same_socket(&path, old_id);
        assert!(
            path.exists(),
            "replaced inode at same path must not be unlinked"
        );
        assert_eq!(fs::read(&path).unwrap(), b"new");
    }
}
