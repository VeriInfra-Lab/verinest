//! Synchronous guest transports with exact-child ownership.
use super::{ENVD_URL, LinuxWorker, NodeResult, Process, Stdio, core};
use sandbox_runtime::HelperLimits;
use std::sync::{Arc, Condvar, Mutex};

/// Safe, `'static`, zero-`unsafe` per-slot binary mutex backed by `Condvar`.
#[derive(Default)]
pub(super) struct SlotNamespaceLock {
    held: Mutex<bool>,
    released: Condvar,
}

impl SlotNamespaceLock {
    fn acquire(self: &Arc<Self>) -> NodeResult<SlotNamespacePermit> {
        let mut held = self
            .held
            .lock()
            .map_err(|_| "slot namespace lock poisoned")?;
        while *held {
            held = self
                .released
                .wait(held)
                .map_err(|_| "slot namespace lock poisoned")?;
        }
        *held = true;
        Ok(SlotNamespacePermit(Arc::clone(self)))
    }
}

struct SlotNamespacePermit(Arc<SlotNamespaceLock>);

impl Drop for SlotNamespacePermit {
    fn drop(&mut self) {
        if let Ok(mut held) = self.0.held.lock() {
            *held = false;
            self.0.released.notify_one();
        }
    }
}

/// Holds the shared `RuntimeHelperGuard` alongside an in-process per-slot
/// namespace permit so concurrent `observe_lifecycle_*` RPCs on the same
/// physical slot serialize cleanly instead of colliding on the singleton
/// `inflight` marker file and triggering `DataGateBusy` retry storms.
///
/// Field declaration order ensures `gate` is dropped BEFORE `_permit` releases
/// the slot lock.
pub(super) struct NamespaceGuard {
    gate: sandbox_runtime::RuntimeHelperGuard,
    _permit: SlotNamespacePermit,
}

impl std::ops::Deref for NamespaceGuard {
    type Target = sandbox_runtime::RuntimeHelperGuard;

    fn deref(&self) -> &Self::Target {
        &self.gate
    }
}

impl LinuxWorker {
    fn slot_namespace_lock(&self, slot_index: u64) -> NodeResult<Arc<SlotNamespaceLock>> {
        let mut map = self
            .slot_namespace_locks
            .lock()
            .map_err(|_| "slot namespace lock table poisoned")?;
        Ok(Arc::clone(
            map.entry(slot_index)
                .or_insert_with(|| Arc::new(SlotNamespaceLock::default())),
        ))
    }

    pub(super) fn namespace_command(&self, name: &str) -> NodeResult<(NamespaceGuard, Process)> {
        let number = name
            .strip_prefix(&format!("vm-{}-", self.config.namespace))
            .ok_or("namespace helper identity")?
            .parse::<u64>()?;
        let vm = core::VmId(number);
        if self.vm_name(vm) != name {
            return Err("namespace helper identity not canonical".into());
        }
        let position = self.physical_slot_for_vm(vm)?;
        let permit = self.slot_namespace_lock(position.0)?.acquire()?;
        let context = self.runtime_host_slot(position, vm)?;
        let guard = context.helper_gate.try_acquire_shared(Some(&context))?;
        let mut command = Process::new("/usr/bin/ip");
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        Ok((
            NamespaceGuard {
                gate: guard,
                _permit: permit,
            },
            command,
        ))
    }

    pub(super) fn spawn_namespace_command(
        &self,
        name: &str,
        guard: &sandbox_runtime::RuntimeHelperGuard,
        command: &mut Process,
    ) -> NodeResult<sandbox_runtime::OwnedChild> {
        let vm = core::VmId(
            name.strip_prefix(&format!("vm-{}-", self.config.namespace))
                .ok_or("namespace helper identity")?
                .parse::<u64>()?,
        );
        let context = self.runtime_host_slot(self.physical_slot_for_vm(vm)?, vm)?;
        let args = command
            .get_args()
            .map(|arg| arg.to_str().ok_or("non-UTF8 namespace helper argument"))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(guard.spawn_tracked(&context, "/usr/bin/ip", &args)?)
    }

    pub(super) fn guest_status(
        &self,
        name: &str,
        method: &str,
        path: &str,
        input: Option<&[u8]>,
    ) -> NodeResult<String> {
        let (gate, mut command) = self.namespace_command(name)?;
        command.args([
            "netns",
            "exec",
            name,
            "/usr/bin/curl",
            "-q",
            "--noproxy",
            "*",
            "-s",
            "-o",
            "/dev/null",
            "-w",
            "%{http_code}",
            "--max-time",
            "5",
            "-X",
            method,
        ]);
        if input.is_some() {
            command.args([
                "-H",
                "Content-Type: application/json",
                "--data-binary",
                "@-",
            ]);
        }
        command.arg(format!("{ENVD_URL}{path}"));
        command.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = self.spawn_namespace_command(name, &gate, &mut command)?;
        let output = child.exchange(input.unwrap_or_default(), HelperLimits::CONTROL)?;
        gate.finish_tracked()?;
        if !output.status.success() {
            return Ok(String::new());
        }
        Ok(String::from_utf8(output.stdout)?.trim().to_owned())
    }

    pub(super) fn guest_file_status(&self, name: &str, token: &str) -> NodeResult<String> {
        self.guest_file_status_at(name, ENVD_URL, token)
    }

    pub(super) fn guest_file_status_on(
        &self,
        name: &str,
        port: u16,
        token: &str,
    ) -> NodeResult<String> {
        let (host, _) = ENVD_URL
            .rsplit_once(':')
            .ok_or("invalid trusted guest address")?;
        self.guest_file_status_at(name, &format!("{host}:{port}"), token)
    }

    fn guest_file_status_at(&self, name: &str, url: &str, token: &str) -> NodeResult<String> {
        let (gate, mut command) = self.namespace_command(name)?;
        command
            .args([
                "netns",
                "exec",
                name,
                "/usr/bin/curl",
                "-q",
                "--noproxy",
                "*",
                "-s",
                "-o",
                "/dev/null",
                "-w",
                "%{http_code}",
                "--max-time",
                "5",
                "-K",
                "-",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped());
        let mut child = self.spawn_namespace_command(name, &gate, &mut command)?;
        let config = format!(
            "url = \"{url}/files?path=%2Fetc%2Fpasswd\"\nheader = \"X-Access-Token: {token}\"\n"
        );
        let output = child.exchange(config.as_bytes(), HelperLimits::CONTROL)?;
        gate.finish_tracked()?;
        if !output.status.success() {
            return Err("envd file observation failed".into());
        }
        Ok(String::from_utf8(output.stdout)?.trim().to_owned())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;
    use std::time::Duration;

    #[test]
    fn slot_namespace_lock_serializes_same_slot_and_allows_parallel_distinct_slots() {
        let slot0 = Arc::new(SlotNamespaceLock::default());
        let slot1 = Arc::new(SlotNamespaceLock::default());
        let active0 = Arc::new(AtomicUsize::new(0));
        let max_active0 = Arc::new(AtomicUsize::new(0));

        let mut handles = Vec::new();
        for _ in 0..4 {
            let lock = Arc::clone(&slot0);
            let active = Arc::clone(&active0);
            let max_active = Arc::clone(&max_active0);
            handles.push(thread::spawn(move || {
                let _permit = lock.acquire().unwrap();
                let now = active.fetch_add(1, Ordering::SeqCst) + 1;
                max_active.fetch_max(now, Ordering::SeqCst);
                thread::sleep(Duration::from_millis(15));
                active.fetch_sub(1, Ordering::SeqCst);
            }));
        }
        // Distinct slot acquires concurrently without blocking on slot0.
        let p1 = slot1.acquire().unwrap();
        drop(p1);
        for handle in handles {
            handle.join().unwrap();
        }
        assert_eq!(max_active0.load(Ordering::SeqCst), 1);
    }
}
