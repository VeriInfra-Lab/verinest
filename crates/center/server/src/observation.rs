//! Registered physical/time observations are admission vetoes. All state is
//! refreshed in the original business CAS; no status cache or release decision.
mod diagnostics;

use sandproof_api::PortError;
use sandproof_center_core::NodeRegistration;
use sandproof_center_service::{
    CenterApplication, NodeObservationPolicy, RegisteredHosts, TemplateProvider,
    business::SharedBusinessAuthority,
};
use sandproof_controller_service::application::{Clock, SystemClock};
use sandproof_internal::status::{HostIdleCandidate, HostStatus};
use sandproof_protocol::internal::{NodeIdentity, lifecycle::Resources};
use std::{
    sync::{
        Arc, OnceLock,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};
use tokio::runtime::Handle;

static IDLE_DISPATCH_INFLIGHT: OnceLock<Arc<AtomicBool>> = OnceLock::new();

fn idle_dispatch_inflight() -> &'static Arc<AtomicBool> {
    IDLE_DISPATCH_INFLIGHT.get_or_init(|| Arc::new(AtomicBool::new(false)))
}

struct InflightGuard(Arc<AtomicBool>);

impl Drop for InflightGuard {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

fn idle_round_budget(policy: NodeObservationPolicy) -> Duration {
    Duration::from_millis((policy.health_window_ms / 3).max(200))
}

fn dispatch_idle_batches_with<F>(
    idle_batches: Vec<(NodeIdentity, Vec<HostIdleCandidate>)>,
    policy: NodeObservationPolicy,
    runtime: &Handle,
    inflight: &Arc<AtomicBool>,
    process_candidate: F,
) -> bool
where
    F: Fn(&NodeIdentity, &HostIdleCandidate) + Send + Sync + 'static,
{
    if idle_batches.is_empty() {
        return false;
    }
    if inflight
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .is_err()
    {
        return false;
    }
    let guard = InflightGuard(Arc::clone(inflight));
    let budget = idle_round_budget(policy);
    runtime.spawn_blocking(move || {
        let _guard = guard;
        let started = Instant::now();
        'outer: for (node_identity, candidates) in idle_batches {
            for candidate in candidates {
                if started.elapsed() >= budget {
                    break 'outer;
                }
                process_candidate(&node_identity, &candidate);
            }
        }
    });
    true
}

pub fn refresh<T: TemplateProvider>(
    application: &Arc<CenterApplication<SharedBusinessAuthority, RegisteredHosts, T>>,
    authority: &SharedBusinessAuthority,
    hosts: &RegisteredHosts,
    policy: NodeObservationPolicy,
    runtime: &Handle,
) -> Result<(), PortError> {
    // The fresh bounded authority supplies the exact registered generations;
    // HTTP never supplies a destination or a replacement node list.
    let nodes = authority.snapshot()?.center.nodes().to_vec();
    refresh_with(
        nodes,
        policy,
        |node_identity| runtime.block_on(hosts.status(node_identity)),
        |node_identity, healthy_until, free, free_execution_slots| {
            authority.refresh_node_capacity(
                node_identity,
                healthy_until,
                free,
                free_execution_slots,
            )
        },
        |idle_batches| {
            let app = Arc::clone(application);
            dispatch_idle_batches_with(
                idle_batches,
                policy,
                runtime,
                idle_dispatch_inflight(),
                move |node_identity, candidate| {
                    app.process_idle_candidates(node_identity, std::slice::from_ref(candidate));
                },
            );
        },
    )
}

fn refresh_with<S, U, D>(
    nodes: Vec<NodeRegistration>,
    policy: NodeObservationPolicy,
    fetch_status: S,
    mut update_capacity: U,
    dispatch_idle: D,
) -> Result<(), PortError>
where
    S: Fn(&NodeIdentity) -> Result<HostStatus, PortError>,
    U: FnMut(&NodeIdentity, u64, Resources, Option<u64>) -> Result<(), PortError>,
    D: FnOnce(Vec<(NodeIdentity, Vec<HostIdleCandidate>)>),
{
    let mut idle_batches = Vec::new();
    for (index, node) in nodes.into_iter().enumerate() {
        let before = now()?;
        let observation = fetch_status(&node.identity);
        let after = now()?;
        let Ok(status) = observation else {
            // A busy original host work slot or lost read-only reply cannot
            // extend the previous finite freshness lease. Let it expire;
            // do not manufacture a physical failure or release responsibility.
            diagnostics::emit(index, &node, None, policy, before, after, false);
            continue;
        };
        let accepted = accepted_observation(&node, &status, policy, before, after);
        diagnostics::emit(
            index,
            &node,
            Some(&status),
            policy,
            before,
            after,
            accepted.is_some(),
        );
        let (healthy_until, free, free_execution_slots) =
            accepted.unwrap_or((0, Resources::ZERO, None));
        // An unavailable host affects its veto only; a shared commit fault
        // aborts the scan so no old observation can authorize later admission.
        update_capacity(&node.identity, healthy_until, free, free_execution_slots)?;
        if accepted.is_some() && !status.idle_candidates.is_empty() {
            idle_batches.push((node.identity, status.idle_candidates));
        }
    }
    // Dispatch idle candidates asynchronously strictly AFTER capacity refresh
    // across all nodes so slow idle RPCs never stall node health freshness.
    if !idle_batches.is_empty() {
        dispatch_idle(idle_batches);
    }
    Ok(())
}

fn accepted_observation(
    node: &NodeRegistration,
    status: &HostStatus,
    policy: NodeObservationPolicy,
    before: u64,
    after: u64,
) -> Option<(u64, Resources, Option<u64>)> {
    policy
        .healthy_until(before, after, status.observed_at_ms)
        .filter(|_| {
            status.node == node.identity
                && status.retention_slots == node.retention_slots
                && status.free.fits(node.limit)
                && status.free_execution_slots.is_none_or(|slots| {
                    status.free.instances <= slots && slots <= node.limit.instances
                })
        })
        .map(|healthy_until| (healthy_until, status.free, status.free_execution_slots))
}

fn now() -> Result<u64, PortError> {
    u64::try_from(SystemClock.now_ms()?).map_err(|_| PortError::Busy)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sandproof_center_core::{NodeMode, NodeRole};
    use sandproof_protocol::internal::INTERNAL_PROTOCOL_VERSION;

    #[test]
    fn authenticated_status_cannot_change_protected_inbox_capacity() {
        let identity = sandproof_protocol::internal::NodeIdentity {
            deployment_id: "fixture-deployment".try_into().unwrap(),
            node_id: "fixture-host".try_into().unwrap(),
            node_generation: 1.try_into().unwrap(),
        };
        let limit = Resources {
            instances: 2,
            cpu: 2,
            memory_bytes: 4096,
            disk_bytes: 8192,
        };
        let node = NodeRegistration {
            identity: identity.clone(),
            retention_slots: 2,
            role: NodeRole::Runtime,
            limit,
            mode: NodeMode::Accepting,
            healthy_until_ms: 0,
            free: Resources::ZERO,
            free_execution_slots: None,
            templates: vec![],
            protocol_version: INTERNAL_PROTOCOL_VERSION,
        };
        let mut status = HostStatus {
            node: identity,
            retention_slots: 2,
            observed_at_ms: 150,
            free: limit,
            free_execution_slots: Some(limit.instances),
            idle_candidates: Vec::new(),
        };
        let policy = NodeObservationPolicy {
            health_window_ms: 1000,
            max_clock_skew_ms: 10,
        };
        assert_eq!(
            accepted_observation(&node, &status, policy, 100, 200),
            Some((1100, limit, Some(2)))
        );
        // Full retention lanes (free.instances = 0) with available physical execution slot
        // must be accepted and propagated for Resume admission.
        let paused_full_lane = HostStatus {
            free: Resources {
                instances: 0,
                ..limit
            },
            free_execution_slots: Some(1),
            ..status.clone()
        };
        assert_eq!(
            accepted_observation(&node, &paused_full_lane, policy, 100, 200),
            Some((
                1100,
                Resources {
                    instances: 0,
                    ..limit
                },
                Some(1)
            ))
        );
        // Contradictory execution-slot claims (below free.instances or above limit.instances) reject.
        for bad_exec in [Some(1), Some(3)] {
            let mut invalid = status.clone();
            invalid.free_execution_slots = bad_exec;
            assert_eq!(
                accepted_observation(&node, &invalid, policy, 100, 200),
                None
            );
        }
        for slots in [0, 1, 3] {
            status.retention_slots = slots;
            assert_eq!(accepted_observation(&node, &status, policy, 100, 200), None);
        }
    }

    #[test]
    fn refresh_returns_promptly_while_slow_idle_batch_runs_and_continues_capacity_refresh() {
        use sandproof_protocol::lifecycle::{SessionId, TimeoutAction};
        use std::sync::{Condvar, Mutex, atomic::AtomicUsize};

        let rt = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()
            .unwrap();
        let identity = NodeIdentity {
            deployment_id: "fixture-deployment".try_into().unwrap(),
            node_id: "fixture-host".try_into().unwrap(),
            node_generation: 1.try_into().unwrap(),
        };
        let limit = Resources {
            instances: 4,
            cpu: 4,
            memory_bytes: 4096,
            disk_bytes: 8192,
        };
        let node = NodeRegistration {
            identity: identity.clone(),
            retention_slots: 4,
            role: NodeRole::Runtime,
            limit,
            mode: NodeMode::Accepting,
            healthy_until_ms: 0,
            free: Resources::ZERO,
            free_execution_slots: None,
            templates: vec![],
            protocol_version: INTERNAL_PROTOCOL_VERSION,
        };
        let policy = NodeObservationPolicy {
            health_window_ms: 600,
            max_clock_skew_ms: 600,
        };
        let candidates = vec![
            HostIdleCandidate {
                session: SessionId::try_from("sandbox-slow-1").unwrap(),
                action: TimeoutAction::Pause,
                last_activity_ms: 1,
                active_user_leases: 0,
            },
            HostIdleCandidate {
                session: SessionId::try_from("sandbox-slow-2").unwrap(),
                action: TimeoutAction::Pause,
                last_activity_ms: 1,
                active_user_leases: 0,
            },
        ];

        let inflight = Arc::new(AtomicBool::new(false));
        let worker_entered = Arc::new((Mutex::new(false), Condvar::new()));
        let worker_release = Arc::new((Mutex::new(false), Condvar::new()));
        let processed = Arc::new(AtomicUsize::new(0));
        let dispatch_count = Arc::new(AtomicUsize::new(0));

        // Round 1: capacity refreshes promptly while first idle candidate blocks.
        let mut refreshed_round1 = Vec::new();
        let t0 = Instant::now();
        refresh_with(
            vec![node.clone()],
            policy,
            |id| {
                Ok(HostStatus {
                    node: id.clone(),
                    retention_slots: 4,
                    observed_at_ms: now().unwrap(),
                    free: limit,
                    free_execution_slots: Some(limit.instances),
                    idle_candidates: candidates.clone(),
                })
            },
            |id, healthy_until, _, _| {
                refreshed_round1.push((id.clone(), healthy_until));
                Ok(())
            },
            |batches| {
                let entered = Arc::clone(&worker_entered);
                let release = Arc::clone(&worker_release);
                let processed = Arc::clone(&processed);
                let dispatch_count = Arc::clone(&dispatch_count);
                if dispatch_idle_batches_with(
                    batches,
                    policy,
                    rt.handle(),
                    &inflight,
                    move |_, _| {
                        let count = processed.fetch_add(1, Ordering::SeqCst);
                        if count == 0 {
                            {
                                let mut guard = entered.0.lock().unwrap();
                                *guard = true;
                                entered.1.notify_all();
                            }
                            let mut rel = release.0.lock().unwrap();
                            while !*rel {
                                rel = release.1.wait(rel).unwrap();
                            }
                        }
                    },
                ) {
                    dispatch_count.fetch_add(1, Ordering::SeqCst);
                }
            },
        )
        .unwrap();
        assert!(
            t0.elapsed() < Duration::from_millis(100),
            "refresh_with blocked on slow idle batch"
        );
        assert_eq!(refreshed_round1.len(), 1);
        assert!(refreshed_round1[0].1 > 0);
        assert_eq!(dispatch_count.load(Ordering::SeqCst), 1);

        // Wait until the background worker is actively blocked inside candidate 1.
        {
            let mut entered = worker_entered.0.lock().unwrap();
            while !*entered {
                entered = worker_entered.1.wait(entered).unwrap();
            }
        }

        // Round 2 while worker is still blocked: node health refreshes again and
        // overlapping idle batch coalesces under the single-flight AtomicBool.
        let mut refreshed_round2 = Vec::new();
        let t1 = Instant::now();
        refresh_with(
            vec![node.clone()],
            policy,
            |id| {
                Ok(HostStatus {
                    node: id.clone(),
                    retention_slots: 4,
                    observed_at_ms: now().unwrap(),
                    free: limit,
                    free_execution_slots: Some(limit.instances),
                    idle_candidates: candidates.clone(),
                })
            },
            |id, healthy_until, _, _| {
                refreshed_round2.push((id.clone(), healthy_until));
                Ok(())
            },
            |batches| {
                if dispatch_idle_batches_with(batches, policy, rt.handle(), &inflight, |_, _| {
                    unreachable!("coalesced round must not spawn a second worker")
                }) {
                    dispatch_count.fetch_add(1, Ordering::SeqCst);
                }
            },
        )
        .unwrap();
        assert!(t1.elapsed() < Duration::from_millis(100));
        assert_eq!(refreshed_round2.len(), 1);
        assert!(refreshed_round2[0].1 >= refreshed_round1[0].1);
        assert_eq!(dispatch_count.load(Ordering::SeqCst), 1);

        // Hold beyond the 200ms per-round wall-clock budget, then release worker:
        // candidate 2 must be skipped by the budget check and inflight must clear.
        std::thread::sleep(Duration::from_millis(230));
        {
            let mut rel = worker_release.0.lock().unwrap();
            *rel = true;
            worker_release.1.notify_all();
        }
        let wait_start = Instant::now();
        while inflight.load(Ordering::Acquire) {
            assert!(wait_start.elapsed() < Duration::from_secs(2));
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(processed.load(Ordering::SeqCst), 1);

        // Round 3 after previous worker finished: new idle dispatch is admitted again.
        let processed_round3 = Arc::new(AtomicUsize::new(0));
        refresh_with(
            vec![node],
            policy,
            |id| {
                Ok(HostStatus {
                    node: id.clone(),
                    retention_slots: 4,
                    observed_at_ms: now().unwrap(),
                    free: limit,
                    free_execution_slots: Some(limit.instances),
                    idle_candidates: vec![candidates[0].clone()],
                })
            },
            |_, _, _, _| Ok(()),
            |batches| {
                let processed_round3 = Arc::clone(&processed_round3);
                if dispatch_idle_batches_with(
                    batches,
                    policy,
                    rt.handle(),
                    &inflight,
                    move |_, _| {
                        processed_round3.fetch_add(1, Ordering::SeqCst);
                    },
                ) {
                    dispatch_count.fetch_add(1, Ordering::SeqCst);
                }
            },
        )
        .unwrap();
        let wait_start = Instant::now();
        while inflight.load(Ordering::Acquire) || processed_round3.load(Ordering::SeqCst) == 0 {
            assert!(wait_start.elapsed() < Duration::from_secs(2));
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(dispatch_count.load(Ordering::SeqCst), 2);
    }
}
