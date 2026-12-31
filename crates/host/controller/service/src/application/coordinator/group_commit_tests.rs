//! Dedicated unit and concurrency tests for `GroupCommitJournal` (Flat-Combining
//! Leader-Follower with `SAVEPOINT sp_part` isolation, multi-participant crash
//! hooks, pre-commit validation fallback), `WalReadService` (zero-SQL `!Running`
//! reads, WAL read pool without WAL pinning, `PRAGMA data_version` external
//! tamper detection), and 64-way concurrent Fork launches (`<= 25` physical
//! `SQLite` `fdatasync` commits).

use super::{ApplicationConfig, ControllerApplication};
use crate::capture::{FullCaptureWorkRequest, RawSourceObservation, SourceProcessIdentity};
use crate::controller::tests_support::lifecycle_application as fixture;
use crate::{ControllerJournal, CrashPoint, JournalError, NeverCrash};
use fixture::fixture::{State, TestClock, TestEpoch, TestHost, complete_fixture};
use sandbox_controller_core as core;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, ContentDigest, CreateRefusalReason, ExpectedSession,
    ForkSnapshotSource, IncarnationId, LifecycleOperation, VmCompatibility, WritableDrive,
};
use std::path::Path;
use std::sync::{
    Arc, Barrier, Mutex,
    atomic::{AtomicBool, AtomicI64, AtomicUsize, Ordering},
};

const NS: &str = "0123456789abcdef";

fn make_create_intent(slot: u16, session: &str, owner: &str) -> AcceptedLifecycleIntent {
    let mut req = fixture::request();
    req.retention.slot = slot;
    req.retention.window = 1.try_into().unwrap();
    req.accepted_version = 1;
    req.request.binding.session = session.try_into().unwrap();
    req.request.binding.key.owner = owner.try_into().unwrap();
    req.request.binding.key.window = u64::from(slot).try_into().unwrap();
    req.request.binding.key.sequence = 1.try_into().unwrap();
    req.request.binding.expected = ExpectedSession::Absent;
    req
}

fn open_sized_app_with_host<H: crate::application::ControllerHost>(
    path: &Path,
    host: H,
    max_sessions: u16,
    init_inbox: bool,
) -> ControllerApplication<H> {
    let max_slots = u64::from(max_sessions);
    let mut maint = fixture::maintenance();
    maint.max_operations_per_sandbox = 8;
    maint.max_records = 131_072;
    maint.max_references = 4 * 1024 * 1024;
    maint.max_tail_inputs = 8192;
    maint.max_tail_bytes = 32 * 1024 * 1024;
    maint.max_checkpoint_bytes = 512 * 1024 * 1024;
    let cap = maint.capacity.as_mut().unwrap();
    cap.max_live_sandboxes = max_slots;
    cap.max_sql_rows = 200_000;
    cap.max_sql_bytes = 2 * 1024 * 1024 * 1024;
    cap.max_sql_value_bytes = 16 * 1024 * 1024;
    cap.max_transaction_inputs = 16;
    cap.max_transaction_bytes = 131_072;
    let page_size = 4096_u64;
    let logical = cap.max_sql_bytes + 2 * maint.max_checkpoint_bytes + 2 * maint.max_tail_bytes;
    let total_rows = cap.max_sql_rows + 2 * maint.max_tail_inputs + 2;
    let min_db = 8 * logical + (8 * total_rows + 64) * page_size;
    let db_bytes = min_db.div_ceil(1024 * 1024) * 1024 * 1024 + 64 * 1024 * 1024;
    let pages = db_bytes / page_size;
    let frame = page_size + 24;
    let min_wal = 32 + pages * frame + 65_536 + frame;
    let wal_bytes = min_wal.div_ceil(1024 * 1024) * 1024 * 1024 + 64 * 1024 * 1024;
    let frames = wal_bytes.div_ceil(frame);
    let shm_bytes = (frames.div_ceil(4062).max(1) * 32_768).max(4 * 1024 * 1024);
    cap.max_database_bytes = db_bytes;
    cap.max_wal_bytes = wal_bytes;
    cap.max_shm_bytes = shm_bytes;
    cap.checkpoint_scratch_bytes = 2 * maint.max_checkpoint_bytes;
    cap.max_online_storage_bytes = cap.max_database_bytes
        + cap.max_wal_bytes
        + cap.max_shm_bytes
        + cap.checkpoint_scratch_bytes;
    let cleanup_bytes = cap.max_online_storage_bytes;
    let reserve = cleanup_bytes + 1000;
    let mut host_cfg = complete_fixture::host(path, NS, max_slots, 2 * 1024 * 1024, reserve);
    host_cfg.maintenance.max_retained_results = max_slots * maint.max_operations_per_sandbox + 64;
    let mut journal = ControllerJournal::open_complete(path, NS, host_cfg, maint, 0).unwrap();
    if init_inbox {
        let mut cfg = fixture::config();
        cfg.max_sessions = max_sessions;
        journal
            .initialize_lifecycle_inbox(cfg, fixture::source_limits(), &mut NeverCrash)
            .unwrap();
    }
    let mut limits = fixture::limits();
    limits.max_active_global = max_slots;
    limits.max_active_per_tenant = max_slots;
    limits.cleanup_reserve_bytes = reserve;
    limits.max_disk_bytes_global = reserve + 2 * 1024 * 1024;
    limits.max_disk_bytes_per_tenant = 2 * 1024 * 1024;
    ControllerApplication::new(
        journal,
        host,
        ApplicationConfig {
            public_ipv4_enabled: false,
            limits,
            disk_bytes: 4096,
            file_policy_digest: core::PolicyDigest(1),
            cpu_count: 1,
            memory_mb: 128,
            disk_size_mb: 1,
            envd_version: "0.1.0".into(),
            domain: "localhost".into(),
        },
    )
    .with_clock(Arc::new(TestClock(AtomicI64::new(10))))
}

fn open_sized_app(
    path: &Path,
    state: Arc<Mutex<State>>,
    max_sessions: u16,
    init_inbox: bool,
) -> ControllerApplication<TestHost> {
    open_sized_app_with_host(path, TestHost(state), max_sessions, init_inbox)
}

#[test]
fn group_commit_savepoint_isolates_business_error_and_budget_overflow_in_single_fdatasync() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    let ctx = fixture::context();

    // Seed slot 3 so a conflicting version-1 replay with different content fails with Conflict.
    let existing = make_create_intent(3, "session-existing", "account-alpha");
    app.record_lifecycle_intent(&existing, &ctx).unwrap();

    // Force all 4 concurrent participants into ONE group-commit batch.
    app.writer.set_test_batch_bounds(Some(4), Some(32));
    let before_commits = app.physical_sqlite_commits();

    let barrier = Arc::new(Barrier::new(4));

    // Participant 1: healthy record on slot 1.
    let app1 = Arc::clone(&app);
    let b1 = Arc::clone(&barrier);
    let ctx1 = ctx.clone();
    let healthy1 = make_create_intent(1, "session-healthy-1", "account-alpha");
    let h1_clone = healthy1.clone();
    let t1 = std::thread::spawn(move || {
        b1.wait();
        app1.record_lifecycle_intent(&h1_clone, &ctx1)
    });

    // Participant 2: business error (conflicting intent on already-occupied slot 3).
    let app2 = Arc::clone(&app);
    let b2 = Arc::clone(&barrier);
    let ctx2 = ctx.clone();
    let mut bad_business = make_create_intent(3, "session-existing", "account-alpha");
    bad_business.request.binding.key.sequence = 99.try_into().unwrap();
    let t2 = std::thread::spawn(move || {
        b2.wait();
        app2.record_lifecycle_intent(&bad_business, &ctx2)
    });

    // Participant 3: per-participant budget overflow (> max_transaction_inputs = 16).
    let app3 = Arc::clone(&app);
    let b3 = Arc::clone(&barrier);
    let t3 = std::thread::spawn(move || {
        b3.wait();
        app3.writer.submit_test_op(|tx| {
            let start_hw: i64 = tx
                .query_row(
                    "SELECT CAST(high_water AS INTEGER) FROM controller_id_highwaters WHERE kind='input' AND scope=''",
                    [],
                    |row| row.get(0),
                )
                .unwrap();
            // Insert 17 inputs (> cap.max_transaction_inputs = 16) to trigger
            // per-participant budget overflow inside `SAVEPOINT sp_part`.
            for offset in 1..=17_i64 {
                tx.execute(
                    "INSERT INTO controller_inputs(sequence, input_json) VALUES(?1, ?2)",
                    rusqlite::params![start_hw + offset, b"{}".as_slice()],
                )?;
            }
            Ok((true, Vec::new()))
        })
    });

    // Participant 4: healthy record on slot 2.
    let app4 = Arc::clone(&app);
    let b4 = Arc::clone(&barrier);
    let ctx4 = ctx.clone();
    let healthy2 = make_create_intent(2, "session-healthy-2", "account-alpha");
    let h2_clone = healthy2.clone();
    let t4 = std::thread::spawn(move || {
        b4.wait();
        app4.record_lifecycle_intent(&h2_clone, &ctx4)
    });

    let r1 = t1.join().unwrap();
    let r2 = t2.join().unwrap();
    let r3 = t3.join().unwrap();
    let r4 = t4.join().unwrap();

    assert!(r1.is_ok(), "healthy peer 1 must commit: {r1:?}");
    assert!(
        matches!(r2, Err(JournalError::Conflict)),
        "business error peer must fail with Conflict: {r2:?}"
    );
    assert!(
        matches!(r3, Err(JournalError::MaintenanceCapacity)),
        "budget overflow peer must roll back with MaintenanceCapacity: {r3:?}"
    );
    assert!(r4.is_ok(), "healthy peer 2 must commit: {r4:?}");

    let after_commits = app.physical_sqlite_commits();
    assert_eq!(
        after_commits - before_commits,
        1,
        "all 4 concurrent participants must share exactly 1 physical SQLite commit"
    );

    // Verify healthy peers persisted durably while rolled-back overflow rows left 0 residue.
    assert!(app.lifecycle_work_state(&healthy1, &ctx).unwrap().current);
    assert!(app.lifecycle_work_state(&healthy2, &ctx).unwrap().current);
    assert!(app.lifecycle_work_state(&existing, &ctx).unwrap().current);
    let input_count: i64 = app
        .lock_exclusive()
        .unwrap()
        .journal
        .test_connection()
        .query_row("SELECT count(*) FROM controller_inputs", [], |r| r.get(0))
        .unwrap();
    assert_eq!(
        input_count, 0,
        "overflowed participant inputs must be rolled back"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn group_commit_multi_participant_before_commit_after_commit_and_uncertain_crashes() {
    let ctx = fixture::context();

    // 1. Multi-participant BeforeCommit crash: 0 of 3 durable on reopen.
    {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("before_commit.db");
        let state = Arc::new(Mutex::new(State {
            epoch: TestEpoch::Matching,
            ..State::default()
        }));
        let fired = Arc::new(AtomicBool::new(false));
        let fired_hook = Arc::clone(&fired);
        let app = Arc::new(
            open_sized_app(&db, Arc::clone(&state), 8, true).with_crash_hook(Arc::new(move |pt| {
                if pt == CrashPoint::BeforeCommit && !fired_hook.swap(true, Ordering::SeqCst) {
                    Err(JournalError::InjectedCrash(pt))
                } else {
                    Ok(())
                }
            })),
        );
        app.writer.set_test_batch_bounds(Some(3), Some(32));
        let before_commits = app.physical_sqlite_commits();
        let barrier = Arc::new(Barrier::new(3));
        let intents: Vec<_> = (1..=3_u16)
            .map(|slot| make_create_intent(slot, &format!("bc-sess-{slot}"), "account-alpha"))
            .collect();
        let handles: Vec<_> = intents
            .iter()
            .cloned()
            .map(|intent| {
                let app = Arc::clone(&app);
                let b = Arc::clone(&barrier);
                let ctx = ctx.clone();
                std::thread::spawn(move || {
                    b.wait();
                    app.record_lifecycle_intent(&intent, &ctx)
                })
            })
            .collect();
        for h in handles {
            let res = h.join().unwrap();
            assert!(
                matches!(
                    res,
                    Err(JournalError::InjectedCrash(CrashPoint::BeforeCommit))
                ),
                "BeforeCommit must fail all batch participants cleanly: {res:?}"
            );
        }
        assert_eq!(app.physical_sqlite_commits(), before_commits);
        drop(app);

        let reopened = open_sized_app(&db, state, 8, false);
        for intent in &intents {
            assert!(
                matches!(
                    reopened.lifecycle_work_state(intent, &ctx),
                    Err(JournalError::Conflict)
                ),
                "BeforeCommit crash must leave zero uncommitted intents durable"
            );
        }
    }

    // 2. Multi-participant AfterCommit crash: ALL 3 durable on reopen after 1 commit.
    {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join("after_commit.db");
        let state = Arc::new(Mutex::new(State {
            epoch: TestEpoch::Matching,
            ..State::default()
        }));
        let fired = Arc::new(AtomicBool::new(false));
        let fired_hook = Arc::clone(&fired);
        let app = Arc::new(
            open_sized_app(&db, Arc::clone(&state), 8, true).with_crash_hook(Arc::new(move |pt| {
                if pt == CrashPoint::AfterCommit && !fired_hook.swap(true, Ordering::SeqCst) {
                    Err(JournalError::InjectedCrash(pt))
                } else {
                    Ok(())
                }
            })),
        );
        app.writer.set_test_batch_bounds(Some(3), Some(32));
        let before_commits = app.physical_sqlite_commits();
        let barrier = Arc::new(Barrier::new(3));
        let intents: Vec<_> = (1..=3_u16)
            .map(|slot| make_create_intent(slot, &format!("ac-sess-{slot}"), "account-alpha"))
            .collect();
        let handles: Vec<_> = intents
            .iter()
            .cloned()
            .map(|intent| {
                let app = Arc::clone(&app);
                let b = Arc::clone(&barrier);
                let ctx = ctx.clone();
                std::thread::spawn(move || {
                    b.wait();
                    app.record_lifecycle_intent(&intent, &ctx)
                })
            })
            .collect();
        for h in handles {
            let res = h.join().unwrap();
            assert!(
                matches!(
                    res,
                    Err(JournalError::InjectedCrash(CrashPoint::AfterCommit))
                ),
                "AfterCommit crash must report injected crash to batch callers: {res:?}"
            );
        }
        assert_eq!(app.physical_sqlite_commits() - before_commits, 1);
        drop(app);

        let reopened = open_sized_app(&db, state, 8, false);
        for intent in &intents {
            assert!(
                reopened.lifecycle_work_state(intent, &ctx).unwrap().current,
                "AfterCommit crash must preserve all 3 committed batch intents durably"
            );
        }
    }

    // 3. Multi-participant CommitUncertain (both durable=false and durable=true).
    for durable in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let db = dir.path().join(format!("uncertain_{durable}.db"));
        let state = Arc::new(Mutex::new(State {
            epoch: TestEpoch::Matching,
            ..State::default()
        }));
        let app = Arc::new(open_sized_app(&db, Arc::clone(&state), 8, true));
        app.writer.set_test_batch_bounds(Some(3), Some(32));
        let injected = Arc::new(AtomicBool::new(false));
        let barrier = Arc::new(Barrier::new(3));
        let intents: Vec<_> = (1..=3_u16)
            .map(|slot| make_create_intent(slot, &format!("uc-sess-{slot}"), "account-alpha"))
            .collect();
        // Inject COMMIT_FAILURE on the leader thread via a tiny test op inside the batch.
        let handles: Vec<_> = intents
            .iter()
            .cloned()
            .enumerate()
            .map(|(idx, intent)| {
                let app = Arc::clone(&app);
                let b = Arc::clone(&barrier);
                let ctx = ctx.clone();
                let inj = Arc::clone(&injected);
                std::thread::spawn(move || {
                    b.wait();
                    if idx == 0 {
                        // First participant also arms the thread-local commit
                        // failure on the leader executing the batch!
                        app.writer.submit_test_op(move |_tx| {
                            if !inj.swap(true, Ordering::SeqCst) {
                                ControllerJournal::fail_next_lifecycle_commit(durable);
                            }
                            Ok((true, Vec::new()))
                        })
                    } else {
                        app.record_lifecycle_intent(&intent, &ctx).map(|_| ())
                    }
                })
            })
            .collect();
        for h in handles {
            let res = h.join().unwrap();
            assert!(
                matches!(res, Err(JournalError::CommitUncertain(_))),
                "CommitUncertain(durable={durable}) must surface to all mutating batch peers: {res:?}"
            );
        }
        // Live `CommittedProjection` MUST already reconcile to the true durable state.
        for intent in &intents[1..] {
            let live = app.lifecycle_work_state(intent, &ctx);
            if durable {
                assert!(live.unwrap().current, "durable=true must be visible live");
            } else {
                assert!(
                    matches!(live, Err(JournalError::Conflict)),
                    "durable=false must not leak into CommittedProjection: {live:?}"
                );
            }
        }
        drop(app);
        let reopened = open_sized_app(&db, state, 8, false);
        for intent in &intents[1..] {
            let re = reopened.lifecycle_work_state(intent, &ctx);
            if durable {
                assert!(re.unwrap().current, "durable=true must persist on reopen");
            } else {
                assert!(
                    matches!(re, Err(JournalError::Conflict)),
                    "durable=false must remain absent on reopen: {re:?}"
                );
            }
        }
    }
}

#[test]
fn group_commit_pre_commit_validation_failure_falls_back_to_individual_isolation() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("fallback.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    let ctx = fixture::context();
    app.writer.set_test_batch_bounds(Some(3), Some(32));

    let barrier = Arc::new(Barrier::new(3));
    let good1 = make_create_intent(1, "fb-good-1", "account-alpha");
    let good2 = make_create_intent(2, "fb-good-2", "account-alpha");

    let app1 = Arc::clone(&app);
    let b1 = Arc::clone(&barrier);
    let g1 = good1.clone();
    let c1 = ctx.clone();
    let t1 = std::thread::spawn(move || {
        b1.wait();
        app1.record_lifecycle_intent(&g1, &c1)
    });

    // Faulty participant: creates a benign test table row whose blob exceeds
    // `max_sql_value_bytes` (16 MiB) inside `sp_part`. `sp_part` succeeds
    // (0 inputs appended), then outer `tx.commit()` fails `validate_capacity`
    // with `Err(JournalError::MaintenanceCapacity)`. The Leader must roll back
    // cleanly before `finish_commit` and re-run each succeeded participant
    // individually so healthy peers `good1` and `good2` commit cleanly while
    // ONLY this participant receives `Err(JournalError::MaintenanceCapacity)`!
    let app2 = Arc::clone(&app);
    let b2 = Arc::clone(&barrier);
    let t2 = std::thread::spawn(move || {
        b2.wait();
        app2.writer.submit_test_op(|tx| {
            // `controller_release_witnesses` isn't FK-checked until commit?
            // Use `admitted_templates` (no FK, checked for <= max_sql_value_bytes
            // by `validate_capacity`!).
            tx.execute_batch(
                "CREATE TABLE IF NOT EXISTS admitted_templates (template_id TEXT PRIMARY KEY, binding_json BLOB NOT NULL)",
            )?;
            let oversized = vec![b'x'; 16 * 1024 * 1024 + 64];
            tx.execute(
                "INSERT INTO admitted_templates(template_id, binding_json) VALUES('oversized-fallback-test', ?1)",
                [oversized],
            )?;
            Ok((true, Vec::new()))
        })
    });
    let app3 = Arc::clone(&app);
    let b3 = Arc::clone(&barrier);
    let g2 = good2.clone();
    let c3 = ctx.clone();
    let t3 = std::thread::spawn(move || {
        b3.wait();
        app3.record_lifecycle_intent(&g2, &c3)
    });

    let r1 = t1.join().unwrap();
    let r2 = t2.join().unwrap();
    let r3 = t3.join().unwrap();
    assert!(
        r1.is_ok(),
        "healthy peer 1 must commit via fallback: {r1:?}"
    );
    assert!(
        matches!(r2, Err(JournalError::MaintenanceCapacity)),
        "oversized peer must fail with MaintenanceCapacity: {r2:?}"
    );
    assert!(
        r3.is_ok(),
        "healthy peer 2 must commit via fallback: {r3:?}"
    );
    assert!(app.lifecycle_work_state(&good1, &ctx).unwrap().current);
    assert!(app.lifecycle_work_state(&good2, &ctx).unwrap().current);
}

#[test]
fn wal_read_service_zero_sql_non_running_no_wal_pin_and_external_tamper_corrupt_store() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("wal_reads.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let app = open_sized_app(&db, Arc::clone(&state), 4, true);
    let ctx = fixture::context();
    let create = make_create_intent(1, "wal-sess-1", "account-alpha");

    app.record_lifecycle_intent(&create, &ctx).unwrap();
    app.establish_lifecycle_host_epoch().unwrap();

    // 1. `!Running` observation must be served from `CommittedProjection` with 0 SQL queries.
    let pre_obs = app.observe_lifecycle_create(&create, &ctx).unwrap();
    assert_eq!(
        pre_obs.readiness,
        crate::CreateReadiness::Pending(crate::CreateReadinessPending::NoLocalMapping)
    );

    // 2. Advance to `Running` and observe live via the WAL read pool.
    let advanced = app
        .advance_lifecycle_create_with_verification(
            &create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap();
    assert!(advanced.local.is_some());
    let live_obs = app.observe_lifecycle_create(&create, &ctx).unwrap();
    assert!(
        matches!(live_obs.readiness, crate::CreateReadiness::Observed(_)),
        "Running observation via WAL read pool must succeed: {:?}",
        live_obs.readiness
    );

    // 3. Verify read pool closed its read transaction strictly before returning
    // (no pinned WAL frames): a passive/truncate checkpoint must complete cleanly.
    {
        let inner = app.lock_exclusive().unwrap();
        let (busy, _, _): (i64, i64, i64) = inner
            .journal
            .test_connection()
            .query_row("PRAGMA wal_checkpoint(PASSIVE)", [], |r| {
                Ok((r.get(0)?, r.get(1)?, r.get(2)?))
            })
            .unwrap();
        assert_eq!(
            busy, 0,
            "WAL read pool must never pin WAL frames after read returns"
        );
    }

    // 4. External tamper from a second raw SQLite connection MUST be detected via
    // `PRAGMA data_version` on `WalReadService` and fail closed with `CorruptStore`.
    {
        let rogue = rusqlite::Connection::open(&db).unwrap();
        rogue
            .execute(
                "UPDATE controller_meta SET version=version+1 WHERE id=1",
                [],
            )
            .unwrap();
    }
    let tampered = app.observe_lifecycle_create(&create, &ctx);
    assert!(
        matches!(tampered, Err(JournalError::CorruptStore)),
        "external SQLite modification must be detected via PRAGMA data_version: {tampered:?}"
    );
    // Subsequent zero-SQL projection reads must ALSO fail closed once poisoned.
    assert!(matches!(
        app.lifecycle_work_state(&create, &ctx),
        Err(JournalError::CorruptStore)
    ));
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct ForkEvidence {
    resource: sandproof_protocol::ResourceRef,
    command: core::Command,
    source: Option<SourceProcessIdentity>,
}

impl sandproof_protocol::ResourceEvidence for ForkEvidence {
    fn resource(&self) -> &sandproof_protocol::ResourceRef {
        &self.resource
    }
}

impl crate::HostEvidence for ForkEvidence {
    fn validates(&self, command: &core::Command) -> bool {
        &self.command == command
    }

    fn source_process_identity(
        &self,
        command: &core::Command,
        resource: &sandproof_protocol::ResourceRef,
    ) -> Option<SourceProcessIdentity> {
        (self.command == *command
            && self.resource == *resource
            && matches!(
                command,
                core::Command::PrepareVm { .. } | core::Command::ActivateVm { .. }
            ))
        .then(|| self.source.clone())
        .flatten()
    }

    fn capture_manifest_digest(&self, command: &core::Command) -> Option<ContentDigest> {
        (self.command == *command
            && matches!(
                command,
                core::Command::SealSnapshot { .. } | core::Command::CommitSnapshot { .. }
            ))
        .then_some(ContentDigest::from_sha256([88; 32]))
    }

    fn capture_material_bytes(&self, command: &core::Command) -> Option<u64> {
        self.capture_manifest_digest(command).map(|_| 12_288)
    }
}

struct ForkPreparedCapture {
    action: sandproof_protocol::WorkAction<core::EffectId>,
    binding: crate::capture::CaptureWorkerBinding,
}

impl crate::capture::PreparedFullCapture<ForkEvidence> for ForkPreparedCapture {
    fn binding(&self) -> crate::capture::CaptureWorkerBinding {
        self.binding.clone()
    }

    fn release(
        self: Box<Self>,
        _permit: crate::capture::FullCaptureLaunchPermit,
    ) -> crate::capture::FullCaptureResult<ForkEvidence> {
        crate::capture::FullCaptureResult::Captured(sandproof_protocol::WorkReceipt {
            identity: self.action.identity.clone(),
            outcome: sandproof_protocol::WorkOutcome::ObservedSuccess(ForkEvidence {
                resource: self.action.identity.resource.clone(),
                command: self.action.command.command().clone(),
                source: None,
            }),
        })
    }
}

struct ForkTestHost {
    base: TestHost,
    executed: Mutex<Vec<sandproof_protocol::WorkAction<core::EffectId>>>,
}

impl ForkTestHost {
    fn receipt(
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        source: Option<SourceProcessIdentity>,
    ) -> sandproof_protocol::WorkReceipt<ForkEvidence> {
        sandproof_protocol::WorkReceipt {
            identity: action.identity.clone(),
            outcome: sandproof_protocol::WorkOutcome::ObservedSuccess(ForkEvidence {
                resource: action.identity.resource.clone(),
                command: action.command.command().clone(),
                source,
            }),
        }
    }
}

impl crate::application::WorkEvidence for ForkTestHost {
    type Evidence = ForkEvidence;
}

impl crate::application::WorkExecution for ForkTestHost {
    fn propose_lifecycle_full(
        &self,
        pause: &crate::capture::PauseWorkRequest,
        source: &crate::capture::SourceObservationRequirement,
        has_frozen_roster: bool,
    ) -> Result<FullCaptureWorkRequest, crate::application::ApplicationError> {
        self.base
            .propose_lifecycle_full(pause, source, has_frozen_roster)
    }

    fn prepare_lifecycle_capture_worker(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &crate::capture::SourceObservationRequirement,
    ) -> Result<
        Box<dyn crate::capture::PreparedFullCapture<Self::Evidence>>,
        crate::application::ApplicationError,
    > {
        let binding = crate::capture::CaptureWorkerBinding::new(
            SourceProcessIdentity {
                pid: 2235,
                start_time_ticks: 6679,
                boot_id: "fixture-boot".into(),
            },
            ContentDigest::from_sha256([5; 32]),
        )
        .map_err(|_| crate::application::ApplicationError::Busy)?;
        Ok(Box::new(ForkPreparedCapture {
            action: action.clone(),
            binding,
        }))
    }

    fn execute_lifecycle_capture_action(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &crate::capture::SourceObservationRequirement,
        _worker: Option<&crate::capture::CaptureWorkerBinding>,
        _committed: Option<&crate::capture::CommittedCaptureExpectation>,
    ) -> Result<sandproof_protocol::WorkReceipt<Self::Evidence>, crate::WorkerTransportError> {
        self.executed.lock().unwrap().push(action.clone());
        Ok(Self::receipt(action, None))
    }

    fn execute(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
    ) -> Result<sandproof_protocol::WorkReceipt<Self::Evidence>, crate::WorkerTransportError> {
        self.executed.lock().unwrap().push(action.clone());
        let source = self.base.0.lock().unwrap().source.clone();
        Ok(Self::receipt(action, source))
    }
}

impl crate::application::WorkRecovery for ForkTestHost {
    fn observe_lifecycle_original_continue_exit(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        work: &crate::capture::OriginalContinueWorkRequest,
    ) -> Option<crate::capture::OriginalContinueExitObservation> {
        self.base
            .observe_lifecycle_original_continue_exit(action, work)
    }

    fn observe_lifecycle_restore_exit(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        work: &crate::capture::RestoreWorkRequest,
    ) -> Option<crate::capture::RestoreCandidateExitObservation> {
        self.base.observe_lifecycle_restore_exit(action, work)
    }

    fn observe_lifecycle_capture_request_end(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        full: &FullCaptureWorkRequest,
        source: &crate::capture::SourceObservationRequirement,
        worker: &crate::capture::CaptureWorkerBinding,
    ) -> Option<crate::capture::CaptureRequestEndObservation> {
        Some(crate::capture::CaptureRequestEndObservation {
            action: action.clone(),
            full_work_binding: full.binding_digest().ok()?,
            worker: worker.clone(),
            source: source.source.clone(),
            outcome: crate::capture::CaptureRequestEndOutcome::Returned { http_status: 204 },
        })
    }

    fn observe_lifecycle_capture_action(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
        _full: &FullCaptureWorkRequest,
        _source: &crate::capture::SourceObservationRequirement,
        _worker: Option<&crate::capture::CaptureWorkerBinding>,
        _committed: Option<&crate::capture::CommittedCaptureExpectation>,
    ) -> Option<sandproof_protocol::WorkReceipt<Self::Evidence>> {
        let has_cmd = self
            .executed
            .lock()
            .unwrap()
            .iter()
            .any(|done| done.command == action.command);
        has_cmd.then(|| Self::receipt(action, None))
    }

    fn observe(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
    ) -> Option<sandproof_protocol::WorkReceipt<Self::Evidence>> {
        let source = self.base.0.lock().unwrap().source.clone();
        let has_cmd = self
            .executed
            .lock()
            .unwrap()
            .iter()
            .any(|done| done.command == action.command);
        has_cmd.then(|| Self::receipt(action, source))
    }

    fn reclaim_incomplete_prepare(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.reclaim_incomplete_prepare(action)
    }

    fn reclaim_incomplete_activation(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.reclaim_incomplete_activation(action)
    }

    fn reclaim_incomplete_cleanup(
        &self,
        action: &sandproof_protocol::WorkAction<core::EffectId>,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.reclaim_incomplete_cleanup(action)
    }
}

impl crate::application::HostSlots for ForkTestHost {
    fn bind_host_slot(
        &self,
        context: &crate::HostSlotContext,
        public_ipv4: bool,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.bind_host_slot(context, public_ipv4)
    }

    fn release_host_slot(
        &self,
        context: &crate::HostSlotContext,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.release_host_slot(context)
    }

    fn release_lifecycle_host_slot(
        &self,
        context: &crate::HostSlotContext,
        _full: &FullCaptureWorkRequest,
        _source: &crate::capture::SourceObservationRequirement,
        _committed: &crate::capture::CommittedCaptureExpectation,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.release_host_slot(context)
    }
}

impl crate::application::DataRelay for ForkTestHost {
    fn acquire_data_gate(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        generation: core::Generation,
    ) -> Result<Option<std::fs::File>, crate::application::ApplicationError> {
        self.base.acquire_data_gate(sandbox, vm, generation)
    }

    fn acquire_checkpoint_gate(
        &self,
        sandbox: core::SandboxId,
        vm: core::VmId,
        generation: core::Generation,
    ) -> Result<Option<std::fs::File>, crate::application::ApplicationError> {
        self.base.acquire_checkpoint_gate(sandbox, vm, generation)
    }

    fn data_gate_drained(
        &self,
        context: &crate::HostSlotContext,
    ) -> Result<bool, crate::application::ApplicationError> {
        self.base.data_gate_drained(context)
    }
}

impl crate::application::HostCapacity for ForkTestHost {
    fn observe_lifecycle_source(
        &self,
        requirement: &crate::capture::SourceObservationRequirement,
    ) -> Result<RawSourceObservation, crate::WorkerTransportError> {
        self.base.observe_lifecycle_source(requirement)
    }

    fn observe_host_epoch(
        &self,
        requirement: &crate::capture::HostEpochRequirement,
    ) -> Result<crate::capture::HostEpochObservation, crate::WorkerTransportError> {
        self.base.observe_host_epoch(requirement)
    }

    fn available_disk_bytes(&self) -> Result<u64, crate::application::ApplicationError> {
        self.base.available_disk_bytes()
    }

    fn available_compute(&self) -> Result<(u64, u64), crate::application::ApplicationError> {
        Ok((256, 256 * 1024 * 1024 * 1024))
    }

    fn validate_physical_storage(
        &self,
        profile: &crate::physical_storage::PhysicalStorageProfile,
        pool: &crate::physical_storage::PhysicalPool,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.validate_physical_storage(profile, pool)
    }
}

impl crate::application::LaunchConfiguration for ForkTestHost {
    fn put_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        token: &str,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.put_secret(sandbox, generation, token)
    }

    fn has_secret(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> Result<bool, crate::application::ApplicationError> {
        self.base.has_secret(sandbox, generation)
    }

    fn put_bound_launch_config(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        token: &str,
        options: &crate::CreateOptions,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base
            .put_bound_launch_config(sandbox, generation, token, options)
    }

    fn has_bound_launch_config(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
        options: &crate::CreateOptions,
    ) -> Result<bool, crate::application::ApplicationError> {
        self.base
            .has_bound_launch_config(sandbox, generation, options)
    }

    fn token_for(
        &self,
        sandbox: core::SandboxId,
        generation: core::Generation,
    ) -> Result<String, crate::application::ApplicationError> {
        self.base.token_for(sandbox, generation)
    }
}

impl crate::application::TemplateArtifacts for ForkTestHost {
    fn validate_template(
        &self,
        template: &crate::templates::TemplateBinding,
    ) -> Result<(), crate::application::ApplicationError> {
        self.base.validate_template(template)
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn sixty_four_concurrent_fork_launches_stay_within_25_physical_sqlite_commits() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("fork_64.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    // 65 sessions/slots: 1 parent + 64 concurrent Fork children.
    let app = Arc::new(open_sized_app_with_host(
        &db,
        ForkTestHost {
            base: TestHost(Arc::clone(&state)),
            executed: Mutex::new(Vec::new()),
        },
        65,
        true,
    ));
    let ctx = fixture::context();
    app.establish_lifecycle_host_epoch().unwrap();

    // Launch 1 parent sandbox and Unload/Pause it to produce a real ForkSnapshotSource.
    let parent_create = make_create_intent(1, "parent-session", "account-alpha");
    app.record_lifecycle_intent(&parent_create, &ctx).unwrap();
    let parent_local = app
        .advance_lifecycle_create_with_verification(
            &parent_create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap();
    let mut parent_unload = parent_create.clone();
    parent_unload.accepted_version = 2;
    parent_unload.request.binding.expected = ExpectedSession::Version(1);
    parent_unload.request.binding.key.sequence = 2.try_into().unwrap();
    parent_unload.request.operation = LifecycleOperation::Unload {
        source_incarnation: IncarnationId::try_from(101).unwrap(),
        capture: 1.try_into().unwrap(),
    };
    app.record_lifecycle_intent(&parent_unload, &ctx).unwrap();
    let question = app
        .prepare_lifecycle_source_work(&parent_unload, &ctx)
        .unwrap();
    state.lock().unwrap().source_probe = Some(Box::new(|r| {
        Ok(RawSourceObservation {
            work_binding: r.work_binding,
            resource: r.resource.clone(),
            source: r.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 100,
            disk_bytes: 4096,
        })
    }));
    let source = app
        .observe_lifecycle_source_work(&question.work, &ctx)
        .unwrap();
    state.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
        pause: source.work.pause_request().unwrap(),
        compatibility: VmCompatibility {
            snapshot_format: 1,
            tool: ContentDigest::from_sha256([1; 32]),
            cpu: ContentDigest::from_sha256([2; 32]),
            devices: ContentDigest::from_sha256([3; 32]),
            image_configuration: ContentDigest::from_sha256([4; 32]),
            writable_drives: vec![WritableDrive {
                drive_id: "rootfs".try_into().unwrap(),
                jail_relative_path: "rootfs.ext4".into(),
            }],
        },
        state_bytes: 4096,
        memory_bytes: 4096,
        disk_bytes: 4096,
        api_timeout_ms: 1000,
        worker_timeout_ms: 1000,
    });
    assert!(
        app.advance_recorded_lifecycle_unload(&parent_unload, &parent_unload.request.binding.node)
            .unwrap()
    );
    // Finish parent's background reclaim if any so slot 0 is free and parent is cleanly Paused.
    app.advance_current_workflow(parent_local.sandbox).unwrap();

    let fork_source = {
        let inner = app.lock_exclusive().unwrap();
        let record = inner
            .journal
            .lifecycle_source_work(&fixture::config().node)
            .unwrap()
            .into_iter()
            .find(|r| r.source_sandbox() == parent_local.sandbox)
            .expect("parent source work record");
        let manifest_digest = record
            .captured_manifest()
            .expect("parent captured manifest");
        ForkSnapshotSource {
            parent_session: parent_create.request.binding.session.clone(),
            parent_incarnation: IncarnationId::try_from(101).unwrap(),
            capture: 1.try_into().unwrap(),
            manifest_digest,
        }
    };

    let fork_intents: Vec<AcceptedLifecycleIntent> = (0..64_u16)
        .map(|i| {
            let slot = i + 2;
            let mut req = make_create_intent(slot, &format!("fork-child-{i}"), "account-alpha");
            let LifecycleOperation::Create { create, .. } = req.request.operation else {
                panic!("create intent");
            };
            req.request.operation = LifecycleOperation::Create {
                create,
                target_incarnation: IncarnationId::try_from(200 + u64::from(i)).unwrap(),
                fork_source: Some(fork_source.clone()),
            };
            req
        })
        .collect();

    let compute = crate::templates::ComputeLimits {
        max_vcpus_global: 128,
        max_vcpus_per_tenant: 128,
        max_memory_bytes_global: 64 * 1024 * 1024 * 1024,
        max_memory_bytes_per_tenant: 64 * 1024 * 1024 * 1024,
    };

    let before_commits = app.physical_sqlite_commits();
    let wave_barrier = Arc::new(Barrier::new(64));
    let observed_ok = Arc::new(AtomicUsize::new(0));

    let handles: Vec<_> = fork_intents
        .into_iter()
        .map(|intent| {
            let app = Arc::clone(&app);
            let ctx = ctx.clone();
            let b = Arc::clone(&wave_barrier);
            let ok_count = Arc::clone(&observed_ok);
            let tpl = fixture::fixture::template();
            std::thread::spawn(move || {
                b.wait();
                let rec = app.record_lifecycle_intent(&intent, &ctx).unwrap();
                assert!(rec.current && !rec.terminal);
                b.wait();
                let st = app
                    .advance_lifecycle_create_with_verification(
                        &intent,
                        &ctx,
                        Some(tpl),
                        compute,
                        None,
                    )
                    .unwrap();
                assert!(
                    st.local.is_some()
                        && !matches!(st.refusal, Some(CreateRefusalReason::Capacity)),
                    "fork child must be admitted cleanly: {st:?}"
                );
                let obs = app.observe_lifecycle_create(&intent, &ctx).unwrap();
                assert!(
                    matches!(obs.readiness, crate::CreateReadiness::Observed(_)),
                    "fork child must reach Observed Running: {:?}",
                    obs.readiness
                );
                ok_count.fetch_add(1, Ordering::Relaxed);
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }

    let delta_commits = app.physical_sqlite_commits() - before_commits;
    assert_eq!(observed_ok.load(Ordering::Relaxed), 64);
    eprintln!(
        "[pr16-w2] 64 concurrent Fork launches completed in {delta_commits} physical SQLite fdatasync commits"
    );
    assert!(
        delta_commits <= 25,
        "64 concurrent Fork launches must coalesce into <= 25 physical SQLite commits, got {delta_commits}"
    );
}

#[test]
fn group_commit_leader_panic_wakes_all_followers_fail_closed_without_deadlock() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    app.establish_lifecycle_host_epoch().unwrap();

    // Force a 3-participant wave where participant #2 panics inside the tx.
    app.writer.set_test_batch_bounds(Some(3), Some(32));
    let barrier = Arc::new(Barrier::new(3));

    let mut handles = Vec::new();
    for idx in 0..3_usize {
        let app = Arc::clone(&app);
        let b = Arc::clone(&barrier);
        handles.push(std::thread::spawn(move || {
            b.wait();
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                app.writer.submit_test_op(move |_tx| {
                    assert!(
                        idx != 1,
                        "simulated participant panic inside group-commit wave"
                    );
                    Ok((false, Vec::new()))
                })
            }))
        }));
    }

    let mut panics = 0_usize;
    let mut fail_closed = 0_usize;
    for h in handles {
        match h.join().unwrap() {
            Err(_) => panics += 1,
            Ok(Err(JournalError::ControllerBusy)) => fail_closed += 1,
            Ok(other) => panic!("unexpected outcome after leader panic: {other:?}"),
        }
    }
    assert_eq!(panics, 1, "exactly one leader thread must catch the panic");
    assert_eq!(
        fail_closed, 2,
        "both followers must wake fail-closed with ControllerBusy instead of deadlocking"
    );
    assert!(
        matches!(app.readers.projection(), Err(JournalError::CorruptStore)),
        "readers must be marked poisoned after a leader panic"
    );
}

#[test]
fn wal_read_service_same_hw_sha_commit_overlap_never_false_poisons_and_keeps_tamper_detection() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    app.establish_lifecycle_host_epoch().unwrap();

    let ctx = fixture::context();
    let intent = make_create_intent(1, "same-hw-sha-sess", "account-alpha");
    app.record_lifecycle_intent(&intent, &ctx).unwrap();
    let work = app
        .advance_lifecycle_create_with_verification(
            &intent,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap();
    let local = work.local.expect("sandbox admitted and running");

    // Overlapping writer commits that update `controller_data_credentials`
    // (advancing SQLite `PRAGMA data_version` WITHOUT changing `input_high_water`
    // or `inbox_sha256`) alongside 4 concurrent WAL pool readers.
    let generation: core::Generation = 1;
    let done = Arc::new(AtomicBool::new(false));
    let start_barrier = Arc::new(Barrier::new(5));

    let writer_app = Arc::clone(&app);
    let writer_done = Arc::clone(&done);
    let writer_barrier = Arc::clone(&start_barrier);
    let writer = std::thread::spawn(move || {
        writer_barrier.wait();
        for round in 1_u8..=80 {
            writer_app
                .writer
                .submit_test_op(move |tx| {
                    tx.execute(
                        "UPDATE controller_data_credentials SET digest = ?1",
                        [[round; 32].as_slice()],
                    )?;
                    Ok((true, Vec::new()))
                })
                .unwrap();
        }
        writer_done.store(true, Ordering::Release);
    });

    let mut readers = Vec::new();
    for _ in 0..4 {
        let reader_app = Arc::clone(&app);
        let reader_done = Arc::clone(&done);
        let reader_barrier = Arc::clone(&start_barrier);
        readers.push(std::thread::spawn(move || {
            reader_barrier.wait();
            let mut reads = 0_usize;
            while !reader_done.load(Ordering::Acquire) || reads < 40 {
                let cred = reader_app
                    .readers
                    .check_original_observation_credential(local.sandbox, generation, true)
                    .expect(
                        "overlapping same-(hw, sha) commit must never false-poison with CorruptStore",
                    );
                assert!(cred.is_some());
                reads += 1;
            }
        }));
    }

    writer.join().unwrap();
    for r in readers {
        r.join().unwrap();
    }

    // Subsequent idle reads across the entire pool must observe the final
    // credential cleanly with zero false-positive `CorruptStore`.
    for _ in 0..16 {
        let cred = app
            .readers
            .check_original_observation_credential(local.sandbox, generation, true)
            .expect("idle reads after same-(hw, sha) commits must stay healthy");
        assert_eq!(cred, Some([80_u8; 32]));
    }

    // External tamper on a non-inbox, non-input table (`controller_data_credentials`)
    // MUST still be caught immediately via `PRAGMA data_version` -> `CorruptStore`.
    let external = rusqlite::Connection::open(&db).unwrap();
    external
        .execute(
            "UPDATE controller_data_credentials SET digest = ?1",
            [[0xEE_u8; 32].as_slice()],
        )
        .unwrap();
    drop(external);
    let err = app
        .readers
        .check_original_observation_credential(local.sandbox, generation, true)
        .unwrap_err();
    assert!(
        matches!(err, JournalError::CorruptStore),
        "external tamper after same-(hw, sha) commits must still trigger CorruptStore, got {err:?}"
    );
}

#[test]
fn group_commit_non_mutating_participant_after_rolled_back_mutation_never_returns_ok() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    app.establish_lifecycle_host_epoch().unwrap();

    // Part A: P1 mutates `controller_lifecycle_inbox` and P2 replays the EXACT
    // same intent (`mutated == false`) inside the same uncommitted wave;
    // `BeforeCommit` crash rolls back the wave -> BOTH must fail closed!
    app.writer.set_test_batch_bounds(Some(2), Some(32));
    app.writer.set_crash_hook(Some(Arc::new(|point| {
        if point == CrashPoint::BeforeCommit {
            Err(JournalError::InjectedCrash(CrashPoint::BeforeCommit))
        } else {
            Ok(())
        }
    })));

    let ctx = fixture::context();
    let dup_intent = make_create_intent(1, "dup-before-commit", "account-alpha");
    let barrier = Arc::new(Barrier::new(2));
    let mut handles = Vec::new();
    for _ in 0..2 {
        let app = Arc::clone(&app);
        let ctx = ctx.clone();
        let intent = dup_intent.clone();
        let b = Arc::clone(&barrier);
        handles.push(std::thread::spawn(move || {
            b.wait();
            app.writer.record_lifecycle_with_roster(intent, ctx, None)
        }));
    }
    for h in handles {
        let err = h.join().unwrap().unwrap_err();
        assert!(
            matches!(err, JournalError::InjectedCrash(CrashPoint::BeforeCommit)),
            "both mutating P1 and replaying P2 (mutated=false) must fail closed on BeforeCommit rollback, got {err:?}"
        );
    }

    app.writer.set_crash_hook(None);
    app.writer.set_test_batch_bounds(None, None);
    assert!(
        matches!(
            app.readers.lifecycle_work_state(&dup_intent, &ctx),
            Err(JournalError::Conflict)
        ),
        "rolled-back intent must not exist in committed projection"
    );

    // Part B: On `CorruptStore` during pre-commit validation, even a non-mutating
    // participant that ran BEFORE the corrupting mutation MUST fail closed with
    // `CorruptStore` (never returning `Ok`).
    app.writer.set_test_batch_bounds(Some(2), Some(32));
    let barrier_b = Arc::new(Barrier::new(2));
    let corrupt_order = Arc::new(AtomicUsize::new(0));
    let mut handles_b = Vec::new();
    for _ in 0..2 {
        let app = Arc::clone(&app);
        let b = Arc::clone(&barrier_b);
        let order = Arc::clone(&corrupt_order);
        handles_b.push(std::thread::spawn(move || {
            b.wait();
            app.writer.submit_test_op(move |tx| {
                let step = order.fetch_add(1, Ordering::SeqCst);
                if step == 0 {
                    // Pure read-only participant BEFORE any mutation.
                    Ok((false, Vec::new()))
                } else {
                    // Corrupt `controller_lifecycle_inbox` SHA-256 so pre-commit
                    // validation returns `JournalError::CorruptStore`.
                    tx.execute(
                        "UPDATE controller_lifecycle_inbox SET sha256 = ?1 WHERE id = 1",
                        [[0xEE_u8; 32].as_slice()],
                    )?;
                    Ok((true, Vec::new()))
                }
            })
        }));
    }
    for h in handles_b {
        let err = h.join().unwrap().unwrap_err();
        assert!(
            matches!(err, JournalError::CorruptStore),
            "ALL participants in a CorruptStore wave must fail closed, got {err:?}"
        );
    }
    assert!(
        matches!(app.readers.projection(), Err(JournalError::CorruptStore)),
        "readers must be poisoned after CorruptStore validation error"
    );
}

#[test]
fn group_commit_business_conflict_after_rolled_back_mutation_fails_closed_never_conflict() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    app.establish_lifecycle_host_epoch().unwrap();

    // Part A: Two conflicting Create intents for the SAME session at version 1
    // arrive in one wave hitting `BeforeCommit` crash. Whichever executes first
    // mutates `tx`; the second observes the uncommitted write and fails with
    // business `Conflict` (`failed_business` with `obs = true`). Because the
    // wave rolls back on `BeforeCommit`, BOTH must fail closed with
    // `InjectedCrash(BeforeCommit)` — NEVER a phantom permanent `Conflict`!
    app.writer.set_test_batch_bounds(Some(2), Some(32));
    app.writer.set_crash_hook(Some(Arc::new(|point| {
        if point == CrashPoint::BeforeCommit {
            Err(JournalError::InjectedCrash(CrashPoint::BeforeCommit))
        } else {
            Ok(())
        }
    })));

    let ctx = fixture::context();
    let intent_a = make_create_intent(1, "conflict-before-commit", "account-alpha");
    let mut intent_b = intent_a.clone();
    intent_b.request.binding.key.sequence = 99.try_into().unwrap();

    let barrier = Arc::new(Barrier::new(2));
    let mut handles = Vec::new();
    for intent in [intent_a.clone(), intent_b.clone()] {
        let app = Arc::clone(&app);
        let ctx = ctx.clone();
        let b = Arc::clone(&barrier);
        handles.push(std::thread::spawn(move || {
            b.wait();
            app.writer.record_lifecycle_with_roster(intent, ctx, None)
        }));
    }
    for h in handles {
        let err = h.join().unwrap().unwrap_err();
        assert!(
            matches!(err, JournalError::InjectedCrash(CrashPoint::BeforeCommit)),
            "conflicting peer after rolled-back mutation must receive BeforeCommit crash, never Conflict, got {err:?}"
        );
    }

    // Clear crash hook: neither intent was committed, so `intent_b` now succeeds cleanly.
    app.writer.set_crash_hook(None);
    app.writer.set_test_batch_bounds(None, None);
    let recorded = app
        .writer
        .record_lifecycle_with_roster(intent_b.clone(), ctx.clone(), None)
        .unwrap();
    assert!(recorded.current && !recorded.terminal);

    // Part B: On `ValidationErr(CorruptStore)`, even a `failed_business`
    // participant that ran BEFORE the corrupting mutation MUST fail closed with
    // `CorruptStore` rather than leaking its staged business error.
    app.writer.set_test_batch_bounds(Some(2), Some(32));
    let barrier_b = Arc::new(Barrier::new(2));
    let order = Arc::new(AtomicUsize::new(0));
    let mut handles_b = Vec::new();
    for _ in 0..2 {
        let app = Arc::clone(&app);
        let b = Arc::clone(&barrier_b);
        let order = Arc::clone(&order);
        handles_b.push(std::thread::spawn(move || {
            b.wait();
            app.writer.submit_test_op(move |tx| {
                let step = order.fetch_add(1, Ordering::SeqCst);
                if step == 0 {
                    Err(JournalError::Conflict)
                } else {
                    tx.execute(
                        "UPDATE controller_lifecycle_inbox SET sha256 = ?1 WHERE id = 1",
                        [[0xEE_u8; 32].as_slice()],
                    )?;
                    Ok((true, Vec::new()))
                }
            })
        }));
    }
    for h in handles_b {
        let err = h.join().unwrap().unwrap_err();
        assert!(
            matches!(err, JournalError::CorruptStore),
            "failed_business participant in a CorruptStore wave must receive CorruptStore, got {err:?}"
        );
    }
    assert!(
        matches!(app.readers.projection(), Err(JournalError::CorruptStore)),
        "readers must be poisoned after CorruptStore validation error"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn wal_read_service_maintain_restart_and_concurrent_commits_never_false_poison_and_detect_tamper() {
    use sandproof_protocol::lifecycle::{
        LifecycleWindowClose, TerminalLifecycleObservation, TerminalStatus,
    };

    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    app.establish_lifecycle_host_epoch().unwrap();

    let ctx = fixture::context();
    let create = make_create_intent(1, "redis-repro-sess", "account-alpha");
    app.record_lifecycle_intent(&create, &ctx).unwrap();
    let work = app
        .advance_lifecycle_create_with_verification(
            &create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap();
    let local = work.local.expect("sandbox admitted and running");

    for _ in 0..8 {
        let obs = app.observe_lifecycle_create(&create, &ctx).unwrap();
        assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
    }

    let done = Arc::new(AtomicBool::new(false));
    let start_barrier = Arc::new(Barrier::new(7));

    let writer_app = Arc::clone(&app);
    let writer_ctx = ctx.clone();
    let writer_done = Arc::clone(&done);
    let writer_barrier = Arc::clone(&start_barrier);
    let writer = std::thread::spawn(move || {
        writer_barrier.wait();
        for round in 0_u64..80 {
            writer_app.maintain().expect("idle maintain must succeed");
            let peer_session = format!("peer-churn-{round}");
            let mut peer = make_create_intent(2, &peer_session, "account-alpha");
            peer.request.binding.key.window = (round + 10).try_into().unwrap();
            peer.retention.window = (round + 1).try_into().unwrap();
            writer_app
                .record_lifecycle_intent(&peer, &writer_ctx)
                .expect("record peer create must succeed");
            let mut peer_destroy = peer.clone();
            peer_destroy.accepted_version = 2;
            peer_destroy.request.binding.expected = ExpectedSession::Version(1);
            peer_destroy.request.binding.key.sequence = 2.try_into().unwrap();
            peer_destroy.request.operation = LifecycleOperation::Destroy {};
            writer_app
                .record_lifecycle_intent(&peer_destroy, &writer_ctx)
                .expect("record peer destroy must succeed");
            let term = TerminalLifecycleObservation {
                request: peer_destroy,
                status: TerminalStatus::Cleaned,
            };
            writer_app
                .confirm_lifecycle_terminal(&term, &writer_ctx)
                .expect("confirm peer terminal must succeed");
            writer_app
                .close_lifecycle_window(&LifecycleWindowClose { terminal: term }, &writer_ctx)
                .expect("close peer window must succeed");
        }
        writer_done.store(true, Ordering::Release);
    });

    let mut readers = Vec::new();
    for _ in 0..6 {
        let reader_app = Arc::clone(&app);
        let reader_ctx = ctx.clone();
        let reader_create = create.clone();
        let reader_done = Arc::clone(&done);
        let reader_barrier = Arc::clone(&start_barrier);
        readers.push(std::thread::spawn(move || {
            reader_barrier.wait();
            let mut reads = 0_usize;
            while !reader_done.load(Ordering::Acquire) || reads < 40 {
                let obs = reader_app
                    .observe_lifecycle_create(&reader_create, &reader_ctx)
                    .expect("concurrent observe_lifecycle_create across maintain+commit must never CorruptStore");
                assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
                let cred = reader_app
                    .readers
                    .check_original_observation_credential(local.sandbox, 1, true)
                    .expect("concurrent credential read across maintain+commit must never CorruptStore");
                assert!(cred.is_some());
                reads += 1;
            }
        }));
    }

    writer.join().unwrap();
    for r in readers {
        r.join().unwrap();
    }

    app.maintain().unwrap();
    let mut destroy = create.clone();
    destroy.accepted_version = 2;
    destroy.request.binding.expected = ExpectedSession::Version(1);
    destroy.request.binding.key.sequence = 2.try_into().unwrap();
    destroy.request.operation = LifecycleOperation::Destroy {};
    app.record_lifecycle_intent(&destroy, &ctx).unwrap();
    app.advance_current_workflow(local.sandbox).unwrap();
    assert!(app.lifecycle_destroy_cleaned(&destroy, &ctx).unwrap());
    let term = TerminalLifecycleObservation {
        request: destroy,
        status: TerminalStatus::Cleaned,
    };
    app.confirm_lifecycle_terminal(&term, &ctx).unwrap();
    app.close_lifecycle_window(&LifecycleWindowClose { terminal: term }, &ctx)
        .unwrap();

    // Warm every connection in the WAL read pool at the final committed
    // generation so all pooled handles hold `last_writer_gen == Some(G_final)`.
    for _ in 0..16 {
        let _ = app
            .readers
            .check_original_observation_credential(local.sandbox, 1, true)
            .expect("idle post-close reads must remain healthy");
    }

    // Real external tamper while idle MUST still fail closed with `CorruptStore`.
    {
        let external = rusqlite::Connection::open(&db).unwrap();
        external
            .execute(
                "UPDATE controller_meta SET version = version + 1 WHERE id = 1",
                [],
            )
            .unwrap();
    }
    let err = app
        .readers
        .check_original_observation_credential(local.sandbox, 1, true)
        .unwrap_err();
    assert!(
        matches!(err, JournalError::CorruptStore),
        "real external tamper must still trigger CorruptStore, got {err:?}"
    );
    assert!(matches!(
        app.readers.projection(),
        Err(JournalError::CorruptStore)
    ));
}

#[test]
#[allow(clippy::too_many_lines)]
fn wal_read_service_checkpoint_rotation_housekeeping_overlap_never_false_poisons() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let mut maint = fixture::maintenance();
    maint.max_tail_inputs = 20;
    maint.prune_batch_rows = 4;
    let cap = maint.capacity.as_mut().unwrap();
    cap.max_transaction_inputs = 4;
    cap.max_transaction_bytes = 32_768;
    let reserve = fixture::CLEANUP_BYTES + 1000;
    let host_cfg = complete_fixture::host(&db, NS, 64, 2 * 1024 * 1024, reserve);
    let mut journal = ControllerJournal::open_complete(&db, NS, host_cfg, maint, 0).unwrap();
    journal
        .initialize_lifecycle_inbox(fixture::config(), fixture::source_limits(), &mut NeverCrash)
        .unwrap();
    let mut limits = fixture::limits();
    limits.cleanup_reserve_bytes = reserve;
    limits.max_disk_bytes_global = reserve + 2 * 1024 * 1024;
    limits.max_disk_bytes_per_tenant = 2 * 1024 * 1024;
    let app = Arc::new(
        ControllerApplication::new(
            journal,
            TestHost(state),
            ApplicationConfig {
                public_ipv4_enabled: false,
                limits,
                disk_bytes: 4096,
                file_policy_digest: core::PolicyDigest(1),
                cpu_count: 1,
                memory_mb: 128,
                disk_size_mb: 1,
                envd_version: "0.1.0".into(),
                domain: "localhost".into(),
            },
        )
        .with_clock(Arc::new(TestClock(AtomicI64::new(10)))),
    );
    app.establish_lifecycle_host_epoch().unwrap();

    let ctx = fixture::context();
    let create = make_create_intent(1, "ckpt-rot-sess", "account-alpha");
    app.record_lifecycle_intent(&create, &ctx).unwrap();
    let work = app
        .advance_lifecycle_create_with_verification(
            &create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap();
    let local = work.local.expect("sandbox admitted and running");

    let done = Arc::new(AtomicBool::new(false));
    let barrier = Arc::new(Barrier::new(5));

    let writer_app = Arc::clone(&app);
    let writer_ctx = ctx.clone();
    let writer_done = Arc::clone(&done);
    let writer_barrier = Arc::clone(&barrier);
    let writer = std::thread::spawn(move || {
        writer_barrier.wait();
        for round in 0_u64..12 {
            let mut peer = make_create_intent(2, &format!("rot-peer-{round}"), "account-alpha");
            peer.request.binding.key.window = (round + 10).try_into().unwrap();
            peer.retention.window = (round + 1).try_into().unwrap();
            writer_app
                .record_lifecycle_intent(&peer, &writer_ctx)
                .unwrap();
            let admitted = writer_app
                .advance_lifecycle_create_with_verification(
                    &peer,
                    &writer_ctx,
                    Some(fixture::fixture::template()),
                    fixture::fixture::compute(),
                    None,
                )
                .unwrap();
            let peer_local = admitted.local.unwrap();
            let mut peer_destroy = peer.clone();
            peer_destroy.accepted_version = 2;
            peer_destroy.request.binding.expected = ExpectedSession::Version(1);
            peer_destroy.request.binding.key.sequence = 2.try_into().unwrap();
            peer_destroy.request.operation = LifecycleOperation::Destroy {};
            writer_app
                .record_lifecycle_intent(&peer_destroy, &writer_ctx)
                .unwrap();
            writer_app
                .advance_current_workflow(peer_local.sandbox)
                .unwrap();
            let term = sandproof_protocol::lifecycle::TerminalLifecycleObservation {
                request: peer_destroy,
                status: sandproof_protocol::lifecycle::TerminalStatus::Cleaned,
            };
            writer_app
                .confirm_lifecycle_terminal(&term, &writer_ctx)
                .unwrap();
            writer_app
                .close_lifecycle_window(
                    &sandproof_protocol::lifecycle::LifecycleWindowClose { terminal: term },
                    &writer_ctx,
                )
                .unwrap();
            writer_app.maintain().unwrap();
        }
        writer_done.store(true, Ordering::Release);
    });

    let mut readers = Vec::new();
    for _ in 0..4 {
        let reader_app = Arc::clone(&app);
        let reader_ctx = ctx.clone();
        let reader_create = create.clone();
        let reader_done = Arc::clone(&done);
        let reader_barrier = Arc::clone(&barrier);
        readers.push(std::thread::spawn(move || {
            reader_barrier.wait();
            let mut reads = 0_usize;
            while !reader_done.load(Ordering::Acquire) || reads < 40 {
                let obs = reader_app
                    .observe_lifecycle_create(&reader_create, &reader_ctx)
                    .expect("checkpoint rotation housekeeping must never false-poison readers");
                assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
                let cred = reader_app
                    .readers
                    .check_original_observation_credential(local.sandbox, 1, true)
                    .expect("credential read across checkpoint rotation must never CorruptStore");
                assert!(cred.is_some());
                reads += 1;
            }
        }));
    }

    writer.join().unwrap();
    for r in readers {
        r.join().unwrap();
    }

    let progress = {
        let inner = app.lock_exclusive().unwrap();
        inner.journal.checkpoint_progress().unwrap().unwrap()
    };
    assert!(
        progress.input_cut > 0 && progress.deleted_through > 0,
        "expected checkpoint rotation & pruning during test, got {progress:?}"
    );

    for _ in 0..16 {
        let cred = app
            .readers
            .check_original_observation_credential(local.sandbox, 1, true)
            .expect("idle post-rotation reads must remain healthy");
        assert!(cred.is_some());
    }

    {
        let external = rusqlite::Connection::open(&db).unwrap();
        external
            .execute(
                "UPDATE controller_meta SET version = version + 1 WHERE id = 1",
                [],
            )
            .unwrap();
    }
    let err = app
        .readers
        .check_original_observation_credential(local.sandbox, 1, true)
        .unwrap_err();
    assert!(
        matches!(err, JournalError::CorruptStore),
        "external tamper after checkpoint rotation must still trigger CorruptStore, got {err:?}"
    );
}

#[test]
fn wal_read_service_idle_truncate_checkpoint_never_false_poisons_and_keeps_tamper_detection() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("controller.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 4, true));
    app.establish_lifecycle_host_epoch().unwrap();

    let ctx = fixture::context();
    let create = make_create_intent(1, "truncate-sess", "account-alpha");
    app.record_lifecycle_intent(&create, &ctx).unwrap();
    let work = app
        .advance_lifecycle_create_with_verification(
            &create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap();
    let local = work.local.expect("sandbox admitted and running");

    // Warm all 4 pooled WAL read connections at the current `writer_commit_gen`.
    for _ in 0..8 {
        let obs = app.observe_lifecycle_create(&create, &ctx).unwrap();
        assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
    }

    // Trigger `PRAGMA wal_checkpoint(TRUNCATE)` on our own writer inside
    // `ExclusiveJournalGuard` with 0 SQL row changes (exact mechanism of
    // `checkpoint_wal_idle()` when `-wal` reaches `max_wal_bytes / 2`).
    let commits_before = app.writer.physical_commit_count();
    {
        let mut inner = app.lock_exclusive().unwrap();
        inner.journal.truncate_wal_tracked_for_test().unwrap();
    }
    assert_eq!(
        app.writer.physical_commit_count(),
        commits_before,
        "idle TRUNCATE checkpoint must not inflate physical_commit_count"
    );

    // Every subsequent pooled read must stay healthy (0 false-positive CorruptStore).
    for _ in 0..16 {
        let obs = app
            .observe_lifecycle_create(&create, &ctx)
            .expect("idle TRUNCATE checkpoint must never false-poison WalReadService");
        assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
        let cred = app
            .readers
            .check_original_observation_credential(local.sandbox, 1, true)
            .expect("credential read after idle TRUNCATE must stay healthy");
        assert!(cred.is_some());
    }

    // External tamper MUST still be detected immediately via `PRAGMA data_version`.
    {
        let external = rusqlite::Connection::open(&db).unwrap();
        external
            .execute(
                "UPDATE controller_data_credentials SET digest = ?1",
                [[0xAB_u8; 32].as_slice()],
            )
            .unwrap();
    }
    let err = app
        .readers
        .check_original_observation_credential(local.sandbox, 1, true)
        .unwrap_err();
    assert!(
        matches!(err, JournalError::CorruptStore),
        "external tamper after TRUNCATE must still trigger CorruptStore, got {err:?}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn sixty_four_concurrent_fork_launches_under_maintain_and_readers_stress_gate2() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("fork_64_gate2.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    // 65 sessions/slots: 1 paused Fork parent + 64 concurrent Fork children.
    let app = Arc::new(open_sized_app_with_host(
        &db,
        ForkTestHost {
            base: TestHost(Arc::clone(&state)),
            executed: Mutex::new(Vec::new()),
        },
        65,
        true,
    ));
    let ctx = fixture::context();
    let node = fixture::config().node;
    app.establish_lifecycle_host_epoch().unwrap();

    // Launch + pause parent sandbox so `controller_source_work_records` carries
    // the parent Fork snapshot record (exact Gate 2 `K=64` topology).
    let parent_create = make_create_intent(1, "gate2-parent", "account-alpha");
    app.record_lifecycle_intent(&parent_create, &ctx).unwrap();
    let parent_local = app
        .advance_lifecycle_create_with_verification(
            &parent_create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap();
    let mut parent_unload = parent_create.clone();
    parent_unload.accepted_version = 2;
    parent_unload.request.binding.expected = ExpectedSession::Version(1);
    parent_unload.request.binding.key.sequence = 2.try_into().unwrap();
    parent_unload.request.operation = LifecycleOperation::Unload {
        source_incarnation: IncarnationId::try_from(101).unwrap(),
        capture: 1.try_into().unwrap(),
    };
    app.record_lifecycle_intent(&parent_unload, &ctx).unwrap();
    let question = app
        .prepare_lifecycle_source_work(&parent_unload, &ctx)
        .unwrap();
    state.lock().unwrap().source_probe = Some(Box::new(|r| {
        Ok(RawSourceObservation {
            work_binding: r.work_binding,
            resource: r.resource.clone(),
            source: r.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 100,
            disk_bytes: 4096,
        })
    }));
    let source = app
        .observe_lifecycle_source_work(&question.work, &ctx)
        .unwrap();
    state.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
        pause: source.work.pause_request().unwrap(),
        compatibility: VmCompatibility {
            snapshot_format: 1,
            tool: ContentDigest::from_sha256([1; 32]),
            cpu: ContentDigest::from_sha256([2; 32]),
            devices: ContentDigest::from_sha256([3; 32]),
            image_configuration: ContentDigest::from_sha256([4; 32]),
            writable_drives: vec![WritableDrive {
                drive_id: "rootfs".try_into().unwrap(),
                jail_relative_path: "rootfs.ext4".into(),
            }],
        },
        state_bytes: 4096,
        memory_bytes: 4096,
        disk_bytes: 4096,
        api_timeout_ms: 1000,
        worker_timeout_ms: 1000,
    });
    assert!(
        app.advance_recorded_lifecycle_unload(&parent_unload, &node)
            .unwrap()
    );
    app.advance_current_workflow(parent_local.sandbox).unwrap();
    // Run one initial maintain pass to record parent capture end (steady state before Fork wave).
    app.maintain().unwrap();

    let fork_source = {
        let inner = app.lock_exclusive().unwrap();
        let record = inner
            .journal
            .lifecycle_source_work(&node)
            .unwrap()
            .into_iter()
            .find(|r| r.source_sandbox() == parent_local.sandbox)
            .expect("parent source work record");
        let manifest_digest = record
            .captured_manifest()
            .expect("parent captured manifest");
        ForkSnapshotSource {
            parent_session: parent_create.request.binding.session.clone(),
            parent_incarnation: IncarnationId::try_from(101).unwrap(),
            capture: 1.try_into().unwrap(),
            manifest_digest,
        }
    };

    let fork_intents: Vec<AcceptedLifecycleIntent> = (0..64_u16)
        .map(|i| {
            let slot = i + 2;
            let mut req = make_create_intent(slot, &format!("g2-fork-{i}"), "account-alpha");
            let LifecycleOperation::Create { create, .. } = req.request.operation else {
                panic!("create intent");
            };
            req.request.operation = LifecycleOperation::Create {
                create,
                target_incarnation: IncarnationId::try_from(300 + u64::from(i)).unwrap(),
                fork_source: Some(fork_source.clone()),
            };
            req
        })
        .collect();

    let compute = crate::templates::ComputeLimits {
        max_vcpus_global: 128,
        max_vcpus_per_tenant: 128,
        max_memory_bytes_global: 64 * 1024 * 1024 * 1024,
        max_memory_bytes_per_tenant: 64 * 1024 * 1024 * 1024,
    };

    let before_commits = app.physical_sqlite_commits();
    let done = Arc::new(AtomicBool::new(false));
    let observed_ok = Arc::new(AtomicUsize::new(0));
    let busy_errors = Arc::new(AtomicUsize::new(0));
    let capacity_errors = Arc::new(AtomicUsize::new(0));
    let corrupt_errors = Arc::new(AtomicUsize::new(0));
    let reader_polls = Arc::new(AtomicUsize::new(0));
    let maintain_ticks = Arc::new(AtomicUsize::new(0));

    let wave_barrier = Arc::new(Barrier::new(64));
    let start_bg = Arc::new(Barrier::new(11));

    // 2 background maintenance + scheduler-scan + health-capacity hammer threads.
    let mut bg_handles = Vec::new();
    for _ in 0..2 {
        let app = Arc::clone(&app);
        let node = node.clone();
        let done = Arc::clone(&done);
        let b = Arc::clone(&start_bg);
        let ticks = Arc::clone(&maintain_ticks);
        let busy = Arc::clone(&busy_errors);
        let cap = Arc::clone(&capacity_errors);
        let corrupt = Arc::clone(&corrupt_errors);
        bg_handles.push(std::thread::spawn(move || {
            b.wait();
            while !done.load(Ordering::Acquire) {
                if let Err(err) = app.maintain() {
                    panic!("concurrent maintain() must never fail during K=64 fork wave: {err:?}");
                }
                if let Err(err) = app.check_internal_authority(&node) {
                    match err {
                        JournalError::ControllerBusy => {
                            busy.fetch_add(1, Ordering::Relaxed);
                        }
                        JournalError::MaintenanceCapacity => {
                            cap.fetch_add(1, Ordering::Relaxed);
                        }
                        JournalError::CorruptStore => {
                            corrupt.fetch_add(1, Ordering::Relaxed);
                        }
                        other => panic!("unexpected check_internal_authority error: {other:?}"),
                    }
                }
                app.accept_due_work()
                    .expect("accept_due_work must succeed during K=64 fork wave");
                let _ = app.lifecycle_pending_creates(&node).unwrap();
                let _ = app.lifecycle_pending_renewals(&node).unwrap();
                let _ = app.lifecycle_pending_unloads(&node).unwrap();
                let _ = app.lifecycle_pending_resumes(&node).unwrap();
                let _ = app.pending_workflows().unwrap();
                let _ = app.cleanup_sandboxes().unwrap();
                let _ = app.lifecycle_running_idle_policies(&node).unwrap();
                let _ = app.internal_free_capacity(&node, compute).unwrap();
                ticks.fetch_add(1, Ordering::Relaxed);
                std::thread::yield_now();
            }
        }));
    }

    // 8 concurrent `observe_lifecycle_create` reader threads polling live intents.
    let shared_intents = Arc::new(fork_intents.clone());
    for reader_idx in 0..8_usize {
        let app = Arc::clone(&app);
        let ctx = ctx.clone();
        let intents = Arc::clone(&shared_intents);
        let done = Arc::clone(&done);
        let b = Arc::clone(&start_bg);
        let polls = Arc::clone(&reader_polls);
        let busy = Arc::clone(&busy_errors);
        let cap = Arc::clone(&capacity_errors);
        let corrupt = Arc::clone(&corrupt_errors);
        bg_handles.push(std::thread::spawn(move || {
            b.wait();
            let mut cursor = reader_idx * 8;
            while !done.load(Ordering::Acquire) {
                let intent = &intents[cursor % intents.len()];
                cursor = cursor.wrapping_add(1);
                match app.observe_lifecycle_create(intent, &ctx) {
                    Ok(_) | Err(JournalError::Conflict) => {
                        // `Conflict` is expected before that slot's intent is recorded.
                    }
                    Err(JournalError::ControllerBusy) => {
                        busy.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(JournalError::MaintenanceCapacity) => {
                        cap.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(JournalError::CorruptStore) => {
                        corrupt.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(other) => {
                        panic!("unexpected concurrent observe_lifecycle_create error: {other:?}")
                    }
                }
                polls.fetch_add(1, Ordering::Relaxed);
                std::thread::yield_now();
            }
        }));
    }

    // Release background hammer threads right as the 64-way Fork wave begins.
    start_bg.wait();

    let handles: Vec<_> = fork_intents
        .into_iter()
        .map(|intent| {
            let app = Arc::clone(&app);
            let ctx = ctx.clone();
            let b = Arc::clone(&wave_barrier);
            let ok_count = Arc::clone(&observed_ok);
            let busy = Arc::clone(&busy_errors);
            let cap = Arc::clone(&capacity_errors);
            let corrupt = Arc::clone(&corrupt_errors);
            let tpl = fixture::fixture::template();
            std::thread::spawn(move || {
                b.wait();
                let rec = match app.record_lifecycle_intent(&intent, &ctx) {
                    Ok(v) => v,
                    Err(JournalError::ControllerBusy) => {
                        busy.fetch_add(1, Ordering::Relaxed);
                        panic!("record_lifecycle_intent hit ControllerBusy");
                    }
                    Err(JournalError::MaintenanceCapacity) => {
                        cap.fetch_add(1, Ordering::Relaxed);
                        panic!("record_lifecycle_intent hit MaintenanceCapacity");
                    }
                    Err(JournalError::CorruptStore) => {
                        corrupt.fetch_add(1, Ordering::Relaxed);
                        panic!("record_lifecycle_intent hit CorruptStore");
                    }
                    Err(other) => panic!("record_lifecycle_intent failed: {other:?}"),
                };
                assert!(rec.current && !rec.terminal);
                b.wait();
                let st = app
                    .advance_lifecycle_create_with_verification(
                        &intent,
                        &ctx,
                        Some(tpl),
                        compute,
                        None,
                    )
                    .expect("advance_lifecycle_create_with_verification must succeed");
                assert!(
                    st.local.is_some()
                        && !matches!(st.refusal, Some(CreateRefusalReason::Capacity)),
                    "fork child must be admitted cleanly: {st:?}"
                );
                let obs = app
                    .observe_lifecycle_create(&intent, &ctx)
                    .expect("observe_lifecycle_create must succeed after advance");
                assert!(
                    matches!(obs.readiness, crate::CreateReadiness::Observed(_)),
                    "fork child must reach Observed Running: {:?}",
                    obs.readiness
                );
                ok_count.fetch_add(1, Ordering::Relaxed);
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }
    done.store(true, Ordering::Release);
    for h in bg_handles {
        h.join().unwrap();
    }

    let delta_commits = app.physical_sqlite_commits() - before_commits;
    let total_busy = busy_errors.load(Ordering::Relaxed);
    let total_cap = capacity_errors.load(Ordering::Relaxed);
    let total_corrupt = corrupt_errors.load(Ordering::Relaxed);
    let total_polls = reader_polls.load(Ordering::Relaxed);
    let total_maint = maintain_ticks.load(Ordering::Relaxed);
    eprintln!(
        "[pr16-w2-g2] K=64 Fork + concurrent maintain({total_maint}) + readers({total_polls}): commits={delta_commits}, busy={total_busy}, capacity={total_cap}, corrupt={total_corrupt}"
    );
    assert_eq!(observed_ok.load(Ordering::Relaxed), 64);
    assert_eq!(total_busy, 0, "K=64 stress must produce 0 ControllerBusy");
    assert_eq!(
        total_cap, 0,
        "K=64 stress must produce 0 MaintenanceCapacity"
    );
    assert_eq!(total_corrupt, 0, "K=64 stress must produce 0 CorruptStore");
    assert!(
        delta_commits <= 30,
        "K=64 Fork under concurrent maintain + readers must coalesce into <= 30 physical SQLite commits, got {delta_commits}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn group_commit_defers_mid_batch_tail_overflow_across_checkpoint_rotation_zero_maintenance_capacity()
 {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("tail_defer.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));

    // Tight tail budget (`max_tail_inputs = 28`, `max_transaction_inputs = 16`,
    // `prune_batch_rows = 8`) so 16 concurrent Create launches MUST cross the
    // checkpoint tail limit mid-batch and trigger automatic deferral + rotation
    // without surfacing a single spurious `MaintenanceCapacity` error.
    let max_slots = 16_u64;
    let mut maint = fixture::maintenance();
    maint.max_operations_per_sandbox = 8;
    maint.max_records = 131_072;
    maint.max_references = 4 * 1024 * 1024;
    maint.max_tail_inputs = 28;
    maint.max_tail_bytes = 32 * 1024 * 1024;
    maint.max_checkpoint_bytes = 512 * 1024 * 1024;
    maint.prune_batch_rows = 8;
    let cap = maint.capacity.as_mut().unwrap();
    cap.max_live_sandboxes = max_slots;
    cap.max_sql_rows = 200_000;
    cap.max_sql_bytes = 2 * 1024 * 1024 * 1024;
    cap.max_sql_value_bytes = 16 * 1024 * 1024;
    cap.max_transaction_inputs = 16;
    cap.max_transaction_bytes = 131_072;
    let page_size = 4096_u64;
    let logical = cap.max_sql_bytes + 2 * maint.max_checkpoint_bytes + 2 * maint.max_tail_bytes;
    let total_rows = cap.max_sql_rows + 2 * maint.max_tail_inputs + 2;
    let min_db = 8 * logical + (8 * total_rows + 64) * page_size;
    let db_bytes = min_db.div_ceil(1024 * 1024) * 1024 * 1024 + 64 * 1024 * 1024;
    let pages = db_bytes / page_size;
    let frame = page_size + 24;
    let min_wal = 32 + pages * frame + 65_536 + frame;
    let wal_bytes = min_wal.div_ceil(1024 * 1024) * 1024 * 1024 + 64 * 1024 * 1024;
    let frames = wal_bytes.div_ceil(frame);
    let shm_bytes = (frames.div_ceil(4062).max(1) * 32_768).max(4 * 1024 * 1024);
    cap.max_database_bytes = db_bytes;
    cap.max_wal_bytes = wal_bytes;
    cap.max_shm_bytes = shm_bytes;
    cap.checkpoint_scratch_bytes = 2 * maint.max_checkpoint_bytes;
    cap.max_online_storage_bytes = cap.max_database_bytes
        + cap.max_wal_bytes
        + cap.max_shm_bytes
        + cap.checkpoint_scratch_bytes;
    let reserve = cap.max_online_storage_bytes + 1000;
    let mut host_cfg = complete_fixture::host(&db, NS, max_slots, 2 * 1024 * 1024, reserve);
    host_cfg.maintenance.max_retained_results = max_slots * maint.max_operations_per_sandbox + 64;
    let mut journal = ControllerJournal::open_complete(&db, NS, host_cfg, maint, 0).unwrap();
    let mut cfg = fixture::config();
    cfg.max_sessions = 16;
    journal
        .initialize_lifecycle_inbox(cfg, fixture::source_limits(), &mut NeverCrash)
        .unwrap();
    let mut limits = fixture::limits();
    limits.max_active_global = max_slots;
    limits.max_active_per_tenant = max_slots;
    limits.cleanup_reserve_bytes = reserve;
    limits.max_disk_bytes_global = reserve + 2 * 1024 * 1024;
    limits.max_disk_bytes_per_tenant = 2 * 1024 * 1024;
    let app = Arc::new(
        ControllerApplication::new(
            journal,
            TestHost(state),
            ApplicationConfig {
                public_ipv4_enabled: false,
                limits,
                disk_bytes: 4096,
                file_policy_digest: core::PolicyDigest(1),
                cpu_count: 1,
                memory_mb: 128,
                disk_size_mb: 1,
                envd_version: "0.1.0".into(),
                domain: "localhost".into(),
            },
        )
        .with_clock(Arc::new(TestClock(AtomicI64::new(10)))),
    );
    app.establish_lifecycle_host_epoch().unwrap();

    let ctx = fixture::context();
    let compute = crate::templates::ComputeLimits {
        max_vcpus_global: 64,
        max_vcpus_per_tenant: 64,
        max_memory_bytes_global: 32 * 1024 * 1024 * 1024,
        max_memory_bytes_per_tenant: 32 * 1024 * 1024 * 1024,
    };

    let barrier = Arc::new(Barrier::new(16));
    let handles: Vec<_> = (1..=16_u16)
        .map(|slot| {
            let app = Arc::clone(&app);
            let ctx = ctx.clone();
            let b = Arc::clone(&barrier);
            let tpl = fixture::fixture::template();
            let intent = make_create_intent(slot, &format!("tail-defer-{slot}"), "account-alpha");
            std::thread::spawn(move || {
                b.wait();
                app.record_lifecycle_intent(&intent, &ctx).unwrap();
                b.wait();
                let st = app
                    .advance_lifecycle_create_with_verification(
                        &intent,
                        &ctx,
                        Some(tpl),
                        compute,
                        None,
                    )
                    .expect("mid-batch tail overflow must defer and rotate cleanly, never fail");
                assert!(st.local.is_some());
                let obs = app.observe_lifecycle_create(&intent, &ctx).unwrap();
                assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }

    let progress = {
        let inner = app.lock_exclusive().unwrap();
        inner.journal.checkpoint_progress().unwrap().unwrap()
    };
    assert!(
        progress.input_cut > 0 && progress.deleted_through > 0,
        "expected automatic checkpoint rotation and input pruning across mid-batch deferral, got {progress:?}"
    );
}

#[test]
fn idle_maintain_and_scheduler_scans_acquire_zero_exclusive_locks_and_keep_tamper_detection() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("idle_zero_excl.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let app = Arc::new(open_sized_app(&db, state, 8, true));
    app.establish_lifecycle_host_epoch().unwrap();

    let ctx = fixture::context();
    let node = fixture::config().node;
    let create = make_create_intent(1, "idle-running-sess", "account-alpha");
    app.record_lifecycle_intent(&create, &ctx).unwrap();
    app.advance_lifecycle_create_with_verification(
        &create,
        &ctx,
        Some(fixture::fixture::template()),
        fixture::fixture::compute(),
        None,
    )
    .unwrap();

    // One initial idle maintain pass drains `wal_bytes_since_checkpoint` to 0.
    app.maintain().unwrap();
    let before_excl = app.writer.exclusive_acquire_count();

    for _ in 0..20 {
        app.maintain().unwrap();
        app.check_internal_authority(&node).unwrap();
        app.accept_due_work().unwrap();
        assert!(app.lifecycle_pending_creates(&node).unwrap().is_empty());
        assert!(app.lifecycle_pending_renewals(&node).unwrap().is_empty());
        assert!(app.lifecycle_pending_unloads(&node).unwrap().is_empty());
        assert!(app.lifecycle_pending_resumes(&node).unwrap().is_empty());
        assert!(app.pending_workflows().unwrap().is_empty());
        assert!(app.cleanup_sandboxes().unwrap().is_empty());
        let _ = app.lifecycle_running_idle_policies(&node).unwrap();
        let _ = app
            .internal_free_capacity(&node, fixture::fixture::compute())
            .unwrap();
    }

    assert_eq!(
        app.writer.exclusive_acquire_count(),
        before_excl,
        "quiescent maintain + scheduler scans + free_capacity must take 0 exclusive writer locks"
    );

    // Real external SQLite tamper MUST still be caught immediately via PRAGMA data_version.
    {
        let external = rusqlite::Connection::open(&db).unwrap();
        external
            .execute(
                "UPDATE controller_meta SET version = version + 1 WHERE id = 1",
                [],
            )
            .unwrap();
    }
    let err = app
        .internal_free_capacity(&node, fixture::fixture::compute())
        .unwrap_err();
    assert!(
        matches!(err, crate::application::ApplicationError::Busy),
        "external tamper must fail closed on internal_free_capacity, got {err:?}"
    );
    assert!(
        matches!(app.readers.projection(), Err(JournalError::CorruptStore)),
        "external tamper must poison WalReadService"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn maintain_handles_non_free_reclaimed_paused_and_pinned_slots_then_takes_zero_exclusive_locks_once_free()
 {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("non_free_slot_maintain.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let app = Arc::new(open_sized_app_with_host(
        &db,
        ForkTestHost {
            base: TestHost(Arc::clone(&state)),
            executed: Mutex::new(Vec::new()),
        },
        8,
        true,
    ));
    let ctx = fixture::context();
    let node = fixture::config().node;
    app.establish_lifecycle_host_epoch().unwrap();

    // Part A: Paused (!terminal) sandbox with reclaimed VM/net while host slot
    // is still non-Free (before `advance_current_workflow` releases the slot).
    let paused_create = make_create_intent(1, "paused-slot-sess", "account-alpha");
    app.record_lifecycle_intent(&paused_create, &ctx).unwrap();
    let paused_local = app
        .advance_lifecycle_create_with_verification(
            &paused_create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap();
    let mut paused_unload = paused_create.clone();
    paused_unload.accepted_version = 2;
    paused_unload.request.binding.expected = ExpectedSession::Version(1);
    paused_unload.request.binding.key.sequence = 2.try_into().unwrap();
    paused_unload.request.operation = LifecycleOperation::Unload {
        source_incarnation: IncarnationId::try_from(101).unwrap(),
        capture: 1.try_into().unwrap(),
    };
    app.record_lifecycle_intent(&paused_unload, &ctx).unwrap();
    let question = app
        .prepare_lifecycle_source_work(&paused_unload, &ctx)
        .unwrap();
    state.lock().unwrap().source_probe = Some(Box::new(|r| {
        Ok(RawSourceObservation {
            work_binding: r.work_binding,
            resource: r.resource.clone(),
            source: r.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 100,
            disk_bytes: 4096,
        })
    }));
    let source = app
        .observe_lifecycle_source_work(&question.work, &ctx)
        .unwrap();
    state.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
        pause: source.work.pause_request().unwrap(),
        compatibility: VmCompatibility {
            snapshot_format: 1,
            tool: ContentDigest::from_sha256([1; 32]),
            cpu: ContentDigest::from_sha256([2; 32]),
            devices: ContentDigest::from_sha256([3; 32]),
            image_configuration: ContentDigest::from_sha256([4; 32]),
            writable_drives: vec![WritableDrive {
                drive_id: "rootfs".try_into().unwrap(),
                jail_relative_path: "rootfs.ext4".into(),
            }],
        },
        state_bytes: 4096,
        memory_bytes: 4096,
        disk_bytes: 4096,
        api_timeout_ms: 1000,
        worker_timeout_ms: 1000,
    });
    assert!(
        app.advance_recorded_lifecycle_unload(&paused_unload, &node)
            .unwrap()
    );

    // Hold a data-gate veto (`data_gate_drained = false`) so the Paused
    // sandbox's VM/slot cleanup completes (`runtime_resources_reclaimed == true`)
    // while its physical host slot stays non-Free (`Occupied`).
    state.lock().unwrap().data_gate_drained_result = Some(false);
    let _ = app.advance_current_workflow(paused_local.sandbox);

    {
        let proj = app.readers.projection().unwrap();
        let row = proj.world.sandbox_record(paused_local.sandbox).unwrap();
        assert!(!row.terminal && row.phase == core::Phase::Paused);
        assert!(
            super::execution::runtime_resources_reclaimed(&proj.world, paused_local.sandbox),
            "Paused sandbox VM/net resources must be reclaimed"
        );
        assert!(
            proj.host_slots.iter().any(|(c, phase)| {
                c.binding.sandbox == paused_local.sandbox
                    && *phase != core::maintenance::slots::HostSlotPhase::Free
            }),
            "Paused sandbox host slot must still be non-Free while data pin blocks release"
        );
        assert!(
            ControllerApplication::<ForkTestHost>::projection_needs_maintenance(&proj, 10),
            "projection_needs_maintenance must return true for a Paused (!terminal) sandbox holding a non-Free reclaimed host slot"
        );
    }

    // Clear data pin, finish releasing the Paused sandbox's slot, and drain WAL.
    state.lock().unwrap().data_gate_drained_result = None;
    app.advance_current_workflow(paused_local.sandbox).unwrap();
    app.maintain().unwrap();
    {
        let proj = app.readers.projection().unwrap();
        assert!(
            proj.host_slots.iter().all(|(c, phase)| {
                c.binding.sandbox != paused_local.sandbox
                    || *phase == core::maintenance::slots::HostSlotPhase::Free
            }),
            "Paused sandbox host slot must be Free after release"
        );
        assert!(
            !ControllerApplication::<ForkTestHost>::projection_needs_maintenance(&proj, 10),
            "projection_needs_maintenance must return false once Paused host slot is Free"
        );
    }
    let before_excl = app.writer.exclusive_acquire_count();
    for _ in 0..5 {
        app.maintain().unwrap();
    }
    assert_eq!(
        app.writer.exclusive_acquire_count(),
        before_excl,
        "settled Paused sandbox with Free host slot must take 0 exclusive locks on idle maintain()"
    );

    // Part B: Destroyed sandbox whose slot release is blocked by a live data
    // permit until dropped: `maintain()` must release the slot and retire once
    // the permit clears, then take 0 exclusive locks afterward.
    let pinned_create = make_create_intent(2, "pinned-destroy-sess", "account-alpha");
    app.record_lifecycle_intent(&pinned_create, &ctx).unwrap();
    let pinned_local = app
        .advance_lifecycle_create_with_verification(
            &pinned_create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap();
    let token = state
        .lock()
        .unwrap()
        .configurations
        .get(&(pinned_local.sandbox.0, 1))
        .unwrap()
        .0
        .clone();
    let permit = app
        .data_permit(&token, crate::application::DataKind::Exec)
        .unwrap();

    let mut pinned_destroy = pinned_create.clone();
    pinned_destroy.accepted_version = 2;
    pinned_destroy.request.binding.expected = ExpectedSession::Version(1);
    pinned_destroy.request.binding.key.sequence = 2.try_into().unwrap();
    pinned_destroy.request.operation = LifecycleOperation::Destroy {};
    app.record_lifecycle_intent(&pinned_destroy, &ctx).unwrap();
    app.advance_current_workflow(pinned_local.sandbox).unwrap();

    // While `permit` is held, slot stays non-Free and maintain cannot retire it.
    assert_eq!(app.maintain().unwrap().retired_sandboxes, 0);
    assert!(
        app.readers
            .projection()
            .unwrap()
            .host_slots
            .iter()
            .any(|(c, phase)| {
                c.binding.sandbox == pinned_local.sandbox
                    && *phase != core::maintenance::slots::HostSlotPhase::Free
            }),
        "destroyed sandbox slot must remain non-Free while DataPermit is held"
    );

    // Dropping the data pin lets `maintain()` release the slot and retire cleanly.
    drop(permit);
    let report = app.maintain().unwrap();
    assert_eq!(
        report.retired_sandboxes, 1,
        "maintain() must release the slot and retire once data pin drops"
    );
    assert!(
        app.readers
            .projection()
            .unwrap()
            .host_slots
            .iter()
            .all(|(c, phase)| {
                c.binding.sandbox != pinned_local.sandbox
                    || *phase == core::maintenance::slots::HostSlotPhase::Free
            }),
        "destroyed sandbox slot must be Free after maintain()"
    );
    // One idle maintain drains WAL bytes written by retirement; subsequent calls take 0 exclusive locks.
    app.maintain().unwrap();
    let after_retire_excl = app.writer.exclusive_acquire_count();
    for _ in 0..5 {
        app.maintain().unwrap();
    }
    assert_eq!(
        app.writer.exclusive_acquire_count(),
        after_retire_excl,
        "after slot is Free and sandbox retired, idle maintain() must take 0 exclusive locks"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn group_commit_adaptive_linger_has_zero_wait_on_n1_and_coalesces_64_staggered_forks() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("adaptive_linger.db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        source: Some(SourceProcessIdentity {
            pid: 1234,
            start_time_ticks: 5678,
            boot_id: "fixture-boot".into(),
        }),
        ..State::default()
    }));
    let app = Arc::new(open_sized_app_with_host(
        &db,
        ForkTestHost {
            base: TestHost(Arc::clone(&state)),
            executed: Mutex::new(Vec::new()),
        },
        66,
        true,
    ));
    let ctx = fixture::context();
    let node = fixture::config().node;
    app.establish_lifecycle_host_epoch().unwrap();

    // Part A: Pure N=1 sequential Create + Pause must trigger ZERO adaptive
    // linger waits (strictly 0ms added latency on Gate 1 N=1 workloads).
    let parent_create = make_create_intent(1, "linger-n1-parent", "account-alpha");
    app.record_lifecycle_intent(&parent_create, &ctx).unwrap();
    let parent_local = app
        .advance_lifecycle_create_with_verification(
            &parent_create,
            &ctx,
            Some(fixture::fixture::template()),
            fixture::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap();
    assert_eq!(
        app.writer.adaptive_linger_wait_count(),
        0,
        "N=1 Create must incur 0 adaptive linger waits"
    );

    let mut parent_unload = parent_create.clone();
    parent_unload.accepted_version = 2;
    parent_unload.request.binding.expected = ExpectedSession::Version(1);
    parent_unload.request.binding.key.sequence = 2.try_into().unwrap();
    parent_unload.request.operation = LifecycleOperation::Unload {
        source_incarnation: IncarnationId::try_from(101).unwrap(),
        capture: 1.try_into().unwrap(),
    };
    app.record_lifecycle_intent(&parent_unload, &ctx).unwrap();
    let question = app
        .prepare_lifecycle_source_work(&parent_unload, &ctx)
        .unwrap();
    state.lock().unwrap().source_probe = Some(Box::new(|r| {
        Ok(RawSourceObservation {
            work_binding: r.work_binding,
            resource: r.resource.clone(),
            source: r.source.clone(),
            configuration: br#"{"vcpu_count":1}"#.to_vec(),
            executable_sha256: [11; 32],
            kernel_sha256: [12; 32],
            kernel_bytes: 100,
            disk_bytes: 4096,
        })
    }));
    let source = app
        .observe_lifecycle_source_work(&question.work, &ctx)
        .unwrap();
    state.lock().unwrap().full_proposal = Some(FullCaptureWorkRequest {
        pause: source.work.pause_request().unwrap(),
        compatibility: VmCompatibility {
            snapshot_format: 1,
            tool: ContentDigest::from_sha256([1; 32]),
            cpu: ContentDigest::from_sha256([2; 32]),
            devices: ContentDigest::from_sha256([3; 32]),
            image_configuration: ContentDigest::from_sha256([4; 32]),
            writable_drives: vec![WritableDrive {
                drive_id: "rootfs".try_into().unwrap(),
                jail_relative_path: "rootfs.ext4".into(),
            }],
        },
        state_bytes: 4096,
        memory_bytes: 4096,
        disk_bytes: 4096,
        api_timeout_ms: 1000,
        worker_timeout_ms: 1000,
    });
    assert!(
        app.advance_recorded_lifecycle_unload(&parent_unload, &node)
            .unwrap()
    );
    app.advance_current_workflow(parent_local.sandbox).unwrap();
    assert_eq!(
        app.writer.adaptive_linger_wait_count(),
        0,
        "N=1 Create + Unload must incur strictly 0 adaptive linger waits"
    );

    let fork_source = {
        let inner = app.lock_exclusive().unwrap();
        let record = inner
            .journal
            .lifecycle_source_work(&node)
            .unwrap()
            .into_iter()
            .find(|r| r.source_sandbox() == parent_local.sandbox)
            .expect("parent source work record");
        let manifest_digest = record
            .captured_manifest()
            .expect("parent captured manifest");
        ForkSnapshotSource {
            parent_session: parent_create.request.binding.session.clone(),
            parent_incarnation: IncarnationId::try_from(101).unwrap(),
            capture: 1.try_into().unwrap(),
            manifest_digest,
        }
    };

    // Part B: 64-way staggered concurrent Fork arrivals (1–2ms jitter across
    // threads without any post-record barrier) must coalesce into <= 25
    // physical SQLite commits via concurrency-gated adaptive linger.
    let fork_intents: Vec<AcceptedLifecycleIntent> = (0..64_u16)
        .map(|i| {
            let slot = i + 2;
            let mut req = make_create_intent(slot, &format!("stagger-fork-{i}"), "account-alpha");
            let LifecycleOperation::Create { create, .. } = req.request.operation else {
                panic!("create intent");
            };
            req.request.operation = LifecycleOperation::Create {
                create,
                target_incarnation: IncarnationId::try_from(500 + u64::from(i)).unwrap(),
                fork_source: Some(fork_source.clone()),
            };
            req
        })
        .collect();

    let compute = crate::templates::ComputeLimits {
        max_vcpus_global: 128,
        max_vcpus_per_tenant: 128,
        max_memory_bytes_global: 64 * 1024 * 1024 * 1024,
        max_memory_bytes_per_tenant: 64 * 1024 * 1024 * 1024,
    };

    let before_commits = app.physical_sqlite_commits();
    let start_barrier = Arc::new(Barrier::new(64));
    let observed_ok = Arc::new(AtomicUsize::new(0));

    let handles: Vec<_> = fork_intents
        .into_iter()
        .enumerate()
        .map(|(idx, intent)| {
            let app = Arc::clone(&app);
            let ctx = ctx.clone();
            let b = Arc::clone(&start_barrier);
            let ok_count = Arc::clone(&observed_ok);
            let tpl = fixture::fixture::template();
            std::thread::spawn(move || {
                b.wait();
                // Deterministic 1–2ms arrival jitter across concurrent Fork requests
                // (spread over ~32ms total, simulating Center staggered dispatch).
                let jitter_us = ((idx as u64 % 16) + 1) * 1_500;
                std::thread::sleep(std::time::Duration::from_micros(jitter_us));
                let rec = app.record_lifecycle_intent(&intent, &ctx).unwrap();
                assert!(rec.current && !rec.terminal);
                // Small per-worker stagger between record and advance.
                std::thread::sleep(std::time::Duration::from_micros((idx as u64 % 4) * 500));
                let st = app
                    .advance_lifecycle_create_with_verification(
                        &intent,
                        &ctx,
                        Some(tpl),
                        compute,
                        None,
                    )
                    .unwrap();
                assert!(st.local.is_some());
                let obs = app.observe_lifecycle_create(&intent, &ctx).unwrap();
                assert!(matches!(obs.readiness, crate::CreateReadiness::Observed(_)));
                ok_count.fetch_add(1, Ordering::Relaxed);
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }

    let delta_commits = app.physical_sqlite_commits() - before_commits;
    let linger_waits = app.writer.adaptive_linger_wait_count();
    eprintln!(
        "[pr16.2-w2] 64 staggered Fork launches: commits={delta_commits}, adaptive_linger_waits={linger_waits}"
    );
    assert_eq!(observed_ok.load(Ordering::Relaxed), 64);
    assert!(
        linger_waits > 0,
        "staggered 64-way Fork wave must activate concurrency-gated adaptive linger"
    );
    assert!(
        delta_commits <= 25,
        "64 staggered concurrent Fork launches must coalesce into <= 25 physical SQLite commits, got {delta_commits}"
    );
}
