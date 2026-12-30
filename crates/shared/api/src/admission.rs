//! Bounded blocking-work admission, not lifecycle authority or a work queue.
use std::cell::RefCell;
use std::sync::{Arc, Condvar, Mutex};

use serde::Deserialize;
use tokio::sync::{OwnedSemaphorePermit, Semaphore};

/// Deployment-only limits. The control reserve is included in the request
/// maximum; lifecycle and material background slots are additional and private.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RequestAdmissionLimits {
    pub max_pending_requests: usize,
    pub control_reserve: usize,
}

impl Default for RequestAdmissionLimits {
    fn default() -> Self {
        Self {
            max_pending_requests: 64,
            control_reserve: 8,
        }
    }
}

impl RequestAdmissionLimits {
    /// Derive scaled admission limits from the deployment's `max_sandboxes`.
    #[must_use]
    pub fn for_max_sandboxes(max_sandboxes: u16) -> Self {
        let max_s = usize::from(max_sandboxes);
        let control_reserve = max_s.max(32);
        let max_pending_requests = (4 * max_s + control_reserve).clamp(256, 8192);
        Self {
            max_pending_requests,
            control_reserve: control_reserve.min(max_pending_requests.saturating_sub(1)),
        }
    }

    /// # Errors
    /// Rejects zero/absent reserve and an excessive blocking-task envelope.
    pub fn validate(self) -> Result<(), &'static str> {
        if self.control_reserve == 0
            || self.control_reserve >= self.max_pending_requests
            || self.max_pending_requests > 8192
        {
            return Err(
                "invalid request_admission limits (maximum 8192, positive control reserve)",
            );
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequestClass {
    Ordinary,
    Control,
    Background,
    Material,
}

/// A shared service-wide budget. All acquisition is non-waiting: overload
/// must not become another unbounded semaphore waiter queue.
pub struct RequestAdmission {
    ordinary: Arc<Semaphore>,
    control: Arc<Semaphore>,
    background: Arc<Semaphore>,
    material: Arc<Semaphore>,
    permit_released: Arc<(Mutex<u64>, Condvar)>,
}

/// Clone the Arc into blocking work before dispatch. Dropping an HTTP future
/// then cannot release the permit while physical work still runs/waits.
pub struct RequestLease {
    permit: Mutex<Option<OwnedSemaphorePermit>>,
    primary: Arc<Semaphore>,
    fallback: Option<Arc<Semaphore>>,
    permit_released: Arc<(Mutex<u64>, Condvar)>,
}

impl RequestLease {
    fn notify_released(&self) {
        if let Ok(mut seq) = self.permit_released.0.lock() {
            *seq = seq.wrapping_add(1);
            self.permit_released.1.notify_all();
        }
    }

    fn try_acquire_one(&self) -> Option<OwnedSemaphorePermit> {
        Arc::clone(&self.primary)
            .try_acquire_owned()
            .ok()
            .or_else(|| {
                self.fallback
                    .as_ref()
                    .and_then(|pool| Arc::clone(pool).try_acquire_owned().ok())
            })
    }
}

impl Drop for RequestLease {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.permit.lock() {
            let released = guard.take().is_some();
            drop(guard);
            if released {
                self.notify_released();
            }
        }
    }
}

thread_local! {
    static CURRENT_LEASE: RefCell<Option<Arc<RequestLease>>> = const { RefCell::new(None) };
}

pub struct CurrentLeaseGuard {
    previous: Option<Arc<RequestLease>>,
}

impl Drop for CurrentLeaseGuard {
    fn drop(&mut self) {
        let prev = self.previous.take();
        CURRENT_LEASE.with(|slot| {
            *slot.borrow_mut() = prev;
        });
    }
}

/// Bind `lease` as the current blocking thread's active admission lease so
/// pure sleep/wait loops may temporarily release its semaphore permit.
#[must_use]
pub fn enter_request_lease(lease: Arc<RequestLease>) -> CurrentLeaseGuard {
    let previous = CURRENT_LEASE.with(|slot| slot.borrow_mut().replace(lease));
    CurrentLeaseGuard { previous }
}

/// Temporarily drop the current thread's `RequestAdmission` permit while
/// executing a pure wait/sleep closure (no locks held, no Host I/O running),
/// and strictly re-acquire a permit before returning so downstream blocking
/// Authority/Host work never executes uncounted.
pub fn without_current_request_permit<R>(work: impl FnOnce() -> R) -> R {
    struct ReacquireGuard {
        lease: Option<Arc<RequestLease>>,
    }
    impl Drop for ReacquireGuard {
        fn drop(&mut self) {
            let Some(lease) = self.lease.take() else {
                return;
            };
            loop {
                let seq = lease.permit_released.0.lock().map_or(0, |s| *s);
                if let Some(permit) = lease.try_acquire_one() {
                    if let Ok(mut guard) = lease.permit.lock()
                        && guard.is_none()
                    {
                        *guard = Some(permit);
                    }
                    return;
                }
                if let Ok(guard) = lease.permit_released.0.lock() {
                    let _ = lease
                        .permit_released
                        .1
                        .wait_timeout_while(guard, std::time::Duration::from_millis(25), |cur| {
                            *cur == seq
                        });
                } else {
                    std::thread::yield_now();
                }
            }
        }
    }
    let lease = CURRENT_LEASE.with(|slot| slot.borrow().clone());
    let guard = lease.and_then(|lease| {
        let dropped = lease
            .permit
            .lock()
            .ok()
            .and_then(|mut permit| permit.take())?;
        drop(dropped);
        lease.notify_released();
        Some(ReacquireGuard { lease: Some(lease) })
    });
    let result = work();
    drop(guard);
    result
}

impl Default for RequestAdmission {
    fn default() -> Self {
        Self::from_valid_limits(RequestAdmissionLimits::default())
    }
}

impl RequestAdmission {
    /// # Errors
    /// Rejects invalid deployment limits before allocating the budget.
    pub fn new(limits: RequestAdmissionLimits) -> Result<Arc<Self>, &'static str> {
        limits.validate()?;
        Ok(Arc::new(Self::from_valid_limits(limits)))
    }

    fn from_valid_limits(limits: RequestAdmissionLimits) -> Self {
        Self {
            ordinary: Arc::new(Semaphore::new(
                limits.max_pending_requests - limits.control_reserve,
            )),
            control: Arc::new(Semaphore::new(limits.control_reserve)),
            background: Arc::new(Semaphore::new(1)),
            material: Arc::new(Semaphore::new(1)),
            permit_released: Arc::new((Mutex::new(0), Condvar::new())),
        }
    }

    fn try_acquire_permit(&self, class: RequestClass) -> Option<OwnedSemaphorePermit> {
        let acquire = |pool: &Arc<Semaphore>| Arc::clone(pool).try_acquire_owned().ok();
        match class {
            RequestClass::Ordinary => acquire(&self.ordinary),
            RequestClass::Control => acquire(&self.ordinary).or_else(|| acquire(&self.control)),
            RequestClass::Background => acquire(&self.background),
            RequestClass::Material => acquire(&self.material),
        }
    }

    /// No task or waiter is created on rejection. Ordinary requests cannot
    /// consume control slots; no public request can consume the background slot.
    #[must_use]
    pub fn try_acquire(&self, class: RequestClass) -> Option<Arc<RequestLease>> {
        let permit = self.try_acquire_permit(class)?;
        let (primary, fallback) = match class {
            RequestClass::Ordinary => (Arc::clone(&self.ordinary), None),
            RequestClass::Control => (Arc::clone(&self.ordinary), Some(Arc::clone(&self.control))),
            RequestClass::Background => (Arc::clone(&self.background), None),
            RequestClass::Material => (Arc::clone(&self.material), None),
        };
        Some(Arc::new(RequestLease {
            permit: Mutex::new(Some(permit)),
            primary,
            fallback,
            permit_released: Arc::clone(&self.permit_released),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_shared_pools_preserve_control_and_background_capacity() {
        let budget = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 3,
            control_reserve: 1,
        })
        .unwrap();
        let a = budget.try_acquire(RequestClass::Ordinary).unwrap();
        let b = budget.try_acquire(RequestClass::Ordinary).unwrap();
        for _ in 0..100 {
            assert!(budget.try_acquire(RequestClass::Ordinary).is_none());
        }
        let control = budget.try_acquire(RequestClass::Control).unwrap();
        assert!(budget.try_acquire(RequestClass::Control).is_none());
        let background = budget.try_acquire(RequestClass::Background).unwrap();
        let material = budget.try_acquire(RequestClass::Material).unwrap();
        assert!(budget.try_acquire(RequestClass::Material).is_none());
        assert!(budget.try_acquire(RequestClass::Background).is_none());
        let worker = Arc::clone(&a);
        drop(a);
        assert!(budget.try_acquire(RequestClass::Ordinary).is_none());
        drop(worker);
        assert!(budget.try_acquire(RequestClass::Ordinary).is_some());
        drop((b, control, background, material));
    }

    #[test]
    fn invalid_limits_are_rejected() {
        for (maximum, reserve) in [(0, 0), (1, 0), (1, 1), (3, 4), (8193, 1)] {
            assert!(
                RequestAdmission::new(RequestAdmissionLimits {
                    max_pending_requests: maximum,
                    control_reserve: reserve,
                })
                .is_err()
            );
        }
    }

    #[test]
    fn for_max_sandboxes_scales_control_and_pending_budgets() {
        let small = RequestAdmissionLimits::for_max_sandboxes(8);
        assert!(small.validate().is_ok());
        assert!(small.control_reserve >= 32);
        assert!(small.max_pending_requests >= 256);

        let large = RequestAdmissionLimits::for_max_sandboxes(64);
        assert!(large.validate().is_ok());
        assert!(large.control_reserve >= 64);
        assert!(large.max_pending_requests >= 4 * 64 + large.control_reserve);

        let xlarge = RequestAdmissionLimits::for_max_sandboxes(256);
        assert!(xlarge.validate().is_ok());
        assert!(xlarge.control_reserve >= 256);
        assert!(xlarge.max_pending_requests >= 4 * 256 + xlarge.control_reserve);
    }

    #[test]
    fn without_current_request_permit_releases_slot_during_wait() {
        let budget = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let lease = budget.try_acquire(RequestClass::Ordinary).unwrap();
        assert!(budget.try_acquire(RequestClass::Ordinary).is_none());
        let lease_guard = enter_request_lease(Arc::clone(&lease));
        let acquired_during_wait = without_current_request_permit(|| {
            let sibling = budget.try_acquire(RequestClass::Ordinary);
            assert!(sibling.is_some(), "permit must be free while waiting");
            sibling.is_some()
        });
        assert!(acquired_during_wait);
        drop(lease_guard);
        drop(lease);
        // After both release, the single Ordinary permit is available again.
        assert!(budget.try_acquire(RequestClass::Ordinary).is_some());
    }

    #[test]
    fn without_current_request_permit_blocks_until_permit_is_reacquired() {
        let budget = RequestAdmission::new(RequestAdmissionLimits {
            max_pending_requests: 2,
            control_reserve: 1,
        })
        .unwrap();
        let lease = budget.try_acquire(RequestClass::Ordinary).unwrap();
        let lease_guard = enter_request_lease(Arc::clone(&lease));
        let budget_bg = Arc::clone(&budget);
        let returned = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let returned_bg = Arc::clone(&returned);
        let (held_tx, held_rx) = std::sync::mpsc::channel();
        let holder = std::thread::spawn(move || {
            let sibling = budget_bg.try_acquire(RequestClass::Ordinary).unwrap();
            held_tx.send(()).unwrap();
            std::thread::sleep(std::time::Duration::from_millis(40));
            assert!(
                !returned_bg.load(std::sync::atomic::Ordering::Acquire),
                "waiter must not proceed uncounted while sibling holds the permit"
            );
            drop(sibling);
        });
        without_current_request_permit(|| {
            held_rx.recv().unwrap();
        });
        returned.store(true, std::sync::atomic::Ordering::Release);
        holder.join().unwrap();
        assert!(
            budget.try_acquire(RequestClass::Ordinary).is_none(),
            "permit must be re-acquired before returning from without_current_request_permit"
        );
        drop(lease_guard);
        drop(lease);
        assert!(budget.try_acquire(RequestClass::Ordinary).is_some());
    }
}
