//! Fixed ownership queue: waiting for exit never creates another OS thread.
use std::{
    io,
    process::Child,
    sync::{
        Arc, Condvar, Mutex, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
    time::Duration,
};
pub const DEFAULT_MIN_HELPERS: usize = 128;

/// Derive the global helper reaper capacity from host slot count:
/// `(slots * 4).max(128)`.
#[must_use]
pub const fn derive_max_helpers(slots: usize) -> usize {
    let scaled = slots.saturating_mul(4);
    if scaled > DEFAULT_MIN_HELPERS {
        scaled
    } else {
        DEFAULT_MIN_HELPERS
    }
}

static REAPER_MAX_HELPERS: AtomicUsize = AtomicUsize::new(DEFAULT_MIN_HELPERS);

/// Monotonically scale the global helper reaper capacity for `slots` host slots.
/// Never shrinks below `DEFAULT_MIN_HELPERS` (128) or a previously configured value.
pub fn configure_reaper_capacity_for_slots(slots: usize) -> usize {
    let target = derive_max_helpers(slots);
    let prev = REAPER_MAX_HELPERS.fetch_max(target, Ordering::AcqRel);
    prev.max(target)
}

#[cfg(test)]
fn current_max_helpers() -> usize {
    REAPER_MAX_HELPERS.load(Ordering::Acquire)
}

struct Reaper {
    active: AtomicUsize,
    max_helpers: AtomicUsize,
    pending: Mutex<Vec<(Child, Slot)>>,
    wake: Condvar,
}
pub(super) struct Slot(Arc<Reaper>);
impl Slot {
    pub fn acquire() -> io::Result<Self> {
        static REAPER: OnceLock<Result<Arc<Reaper>, io::Error>> = OnceLock::new();
        let reaper = REAPER
            .get_or_init(|| {
                let initial_cap = REAPER_MAX_HELPERS.load(Ordering::Acquire);
                let reaper = Arc::new(Reaper {
                    active: AtomicUsize::new(0),
                    max_helpers: AtomicUsize::new(initial_cap),
                    pending: Mutex::new(Vec::with_capacity(initial_cap)),
                    wake: Condvar::new(),
                });
                let worker = Arc::clone(&reaper);
                thread::Builder::new()
                    .name("host-helper-reaper".into())
                    .spawn(move || worker.run())?;
                Ok(reaper)
            })
            .as_ref()
            .map_err(|error| io::Error::new(error.kind(), "cannot start host helper reaper"))?;
        reaper
            .max_helpers
            .fetch_max(REAPER_MAX_HELPERS.load(Ordering::Acquire), Ordering::AcqRel);
        Self::reserve(reaper)
    }
    fn reserve(reaper: &Arc<Reaper>) -> io::Result<Self> {
        let limit = reaper.max_helpers.load(Ordering::Acquire);
        reaper
            .active
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                (n < limit).then(|| n + 1)
            })
            .map_err(|_| {
                io::Error::new(io::ErrorKind::WouldBlock, "host helper capacity exhausted")
            })?;
        Ok(Self(Arc::clone(reaper)))
    }
    pub fn retain(self, child: Child) {
        let reaper = Arc::clone(&self.0);
        // Every entry owns a pre-spawn slot, so length is at most max_helpers.
        reaper
            .pending
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push((child, self));
        reaper.wake.notify_one();
    }
}
impl Drop for Slot {
    fn drop(&mut self) {
        self.0.active.fetch_sub(1, Ordering::AcqRel);
    }
}
impl Reaper {
    fn reap_ready(pending: &mut Vec<(Child, Slot)>) {
        let mut i = 0;
        while i < pending.len() {
            if matches!(pending[i].0.try_wait(), Ok(Some(_))) {
                pending.swap_remove(i);
            } else {
                i += 1;
            }
        }
    }
    fn run(&self) {
        let mut pending = self
            .pending
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        loop {
            Self::reap_ready(&mut pending);
            if pending.is_empty() {
                pending = self
                    .wake
                    .wait(pending)
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
            } else {
                pending = self
                    .wake
                    .wait_timeout(pending, Duration::from_millis(10))
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .0;
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::process::{Command, Stdio};
    #[test]
    fn unknown_child_retains_capacity_until_exact_exit_is_reaped() {
        let _serial = crate::linux::PROCESS_TEST_LOCK.lock().unwrap();
        let cap = derive_max_helpers(16);
        let reaper = Arc::new(Reaper {
            active: AtomicUsize::new(0),
            max_helpers: AtomicUsize::new(cap),
            pending: Mutex::new(Vec::with_capacity(cap)),
            wake: Condvar::new(),
        });
        let mut slots: Vec<_> = (0..cap)
            .map(|_| Slot::reserve(&reaper).unwrap())
            .collect();
        assert!(Slot::reserve(&reaper).is_err());
        let child = Command::new("/bin/sh")
            .args(["-c", "IFS= read -r line"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        slots.pop().unwrap().retain(child);
        let mut pending = reaper.pending.lock().unwrap();
        Reaper::reap_ready(&mut pending);
        assert_eq!(pending.len(), 1);
        assert!(Slot::reserve(&reaper).is_err());
        pending[0].0.kill().unwrap();
        pending[0].0.wait().unwrap();
        Reaper::reap_ready(&mut pending);
        assert!(pending.is_empty());
        assert_eq!(reaper.active.load(Ordering::Acquire), cap - 1);
        assert!(Slot::reserve(&reaper).is_ok());
    }

    #[test]
    fn reaper_capacity_scales_with_host_slots_and_never_shrinks() {
        assert_eq!(derive_max_helpers(0), 128);
        assert_eq!(derive_max_helpers(16), 128);
        assert_eq!(derive_max_helpers(32), 128);
        assert_eq!(derive_max_helpers(64), 256);
        assert_eq!(derive_max_helpers(256), 1024);
        assert_eq!(derive_max_helpers(usize::MAX), usize::MAX);
        assert!(current_max_helpers() >= DEFAULT_MIN_HELPERS);
    }
}
