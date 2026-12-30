//! Real flock, inode replacement and durable Releasing replay. No VM is booted.
use super::*;
use crate::linux::{Fence, test_support::root_layout_fixture};
use std::{
    os::unix::{fs::PermissionsExt, process::CommandExt},
    process::Command,
};

struct Release {
    worker: LinuxWorker,
    occupied: HostPosition,
    releasing: HostPosition,
}

impl Release {
    fn prepare(config: NodeConfig) -> Self {
        let worker = LinuxWorker::new(config).unwrap();
        let ctx = super::tests::context(1, None);
        worker.bind_host_slot(&ctx, true).unwrap();
        worker
            .replace_node_json(
                &worker.fence_path(ctx.binding.sandbox),
                &Fence {
                    epoch: 1,
                    terminal: false,
                },
            )
            .unwrap();
        let occupied = worker.read_host_positions().unwrap().pop().unwrap();
        let mut releasing = occupied.clone();
        releasing.retirement = Some(worker.capture_retirement(&ctx, Some(1)).unwrap());
        releasing.phase = HostSlotPhase::Releasing;
        Self {
            worker,
            occupied,
            releasing,
        }
    }

    fn check(&self, f: impl FnOnce(&NodeRetirement) -> NodeResult<()>) -> NodeResult<()> {
        self.worker
            .finish_fresh_unload(&self.occupied, &self.releasing, f)
            .map(|_| ())
    }

    fn assert_releasing(&self) {
        assert_eq!(
            self.worker.read_host_positions().unwrap(),
            std::slice::from_ref(&self.releasing)
        );
    }

    fn replay(&self) -> NodeResult<()> {
        let backing = self
            .worker
            .release_host_slot_mode(&self.occupied.context, Some(1))?;
        assert!(backing.is_none());
        Ok(())
    }
}

#[test]
#[ignore = "requires isolated root Linux and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn never_bound_position_resumes_after_owned_staging_obstruction_is_removed() {
    let (_dir, config) = root_layout_fixture();
    let worker = LinuxWorker::new(config.clone()).unwrap();
    let original = super::tests::context(1, None);
    let position = worker.host_position_path(original.position);
    let initial = fs::read(&position).unwrap();
    let secret = worker
        .retirement_paths(original.binding)
        .into_iter()
        .find(|path| {
            path.parent()
                .is_some_and(|parent| parent.ends_with("secrets"))
        })
        .unwrap();
    let marker = secret.with_file_name(".unknown-stage-marker");
    let bytes = b"isolated original pre-dispatch staging refusal\n";
    fs::write(&marker, bytes).unwrap();
    fs::set_permissions(&marker, fs::Permissions::from_mode(0o600)).unwrap();
    assert_eq!(
        worker
            .bind_host_slot(&original, true)
            .unwrap_err()
            .to_string(),
        "unknown node-state entry blocks bounded reuse"
    );
    assert_eq!(fs::read(&position).unwrap(), initial);
    assert_eq!(fs::read(&marker).unwrap(), bytes);
    assert!(!secret.exists());

    // The owner removes only the file it introduced. The same durable
    // position and unchanged controller authority must still govern reentry.
    drop(worker);
    assert_eq!(
        LinuxWorker::new(config.clone()).err().unwrap().to_string(),
        "unknown node-state entry blocks bounded reuse"
    );
    assert_eq!(fs::read(&position).unwrap(), initial);
    fs::remove_file(&marker).unwrap();
    File::open(marker.parent().unwrap())
        .unwrap()
        .sync_all()
        .unwrap();
    let reopened = LinuxWorker::new(config).unwrap();
    assert!(reopened.bind_host_slot(&original, false).is_err());
    assert_eq!(fs::read(&position).unwrap(), initial);
    reopened.bind_host_slot(&original, true).unwrap();
    assert_eq!(
        reopened.host_slot_inventory().unwrap(),
        vec![(original, HostSlotPhase::Occupied)]
    );
    assert!(!secret.exists());

    // Once bound, an obstacle at the same path is recognized as a staging
    // location but its foreign file type still cannot be admitted or removed.
    fs::write(&marker, bytes).unwrap();
    fs::set_permissions(&marker, fs::Permissions::from_mode(0o600)).unwrap();
    assert_eq!(
        reopened
            .bind_host_slot(&original, false)
            .unwrap_err()
            .to_string(),
        "untrusted deterministic stage directory"
    );
    assert_eq!(fs::read(&marker).unwrap(), bytes);
}

#[test]
#[ignore = "requires isolated root Linux/KVM and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn restarted_release_uses_the_saved_manifest() {
    const CONFIG: &str = "SANDPROOF_TEST_CRASH_RELEASE_CONFIG";
    if let Some(path) = std::env::var_os(CONFIG) {
        let config = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        let state = Release::prepare(config);
        state.check(|_| std::process::exit(73)).unwrap();
        panic!("interrupted callback must never publish Free");
    }
    let (dir, config) = root_layout_fixture();
    let path = dir.path().join("fixture.json");
    fs::write(&path, serde_json::to_vec(&config).unwrap()).unwrap();
    let child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "linux::host_slots::unload_tests::restarted_release_uses_the_saved_manifest",
            "--ignored",
        ])
        .env(CONFIG, &path)
        .status()
        .unwrap();
    assert_eq!(child.code(), Some(73));

    let worker = LinuxWorker::new(config).unwrap();
    let saved = worker.read_host_positions().unwrap().pop().unwrap();
    assert_eq!(saved.phase, HostSlotPhase::Releasing);
    let retired = saved.retirement.as_ref().unwrap();
    let (file, _) = retired
        .files
        .iter()
        .find(|(_, stamp)| stamp.is_some())
        .unwrap();
    // Recovery accepts exact partial deletion. Re-creating a fresh manifest or
    // taking the fresh-only cleanup path would lose this original distinction.
    fs::remove_file(file).unwrap();
    // A new holder at the original UID must be detected by a fresh host scan.
    let mut holder = Command::new("/usr/bin/sleep")
        .arg("60")
        .uid(retired.runtime.vm_uid)
        .gid(retired.runtime.vm_gid)
        .spawn()
        .unwrap();
    let result = worker.release_host_slot_mode(&saved.context, Some(1));
    holder.kill().unwrap();
    holder.wait().unwrap();
    assert!(result.is_err());
    assert_eq!(
        worker.read_host_positions().unwrap(),
        std::slice::from_ref(&saved)
    );
    worker
        .release_host_slot_mode(&saved.context, Some(1))
        .unwrap();
    assert_eq!(
        worker.read_host_positions().unwrap()[0].phase,
        HostSlotPhase::Free
    );
}

#[test]
#[ignore = "requires isolated root Linux/KVM and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn changed_exclusive_gate_prevents_free_and_replay_reacquires_it() {
    let (dir, config) = root_layout_fixture();
    let state = Release::prepare(config);
    let slot = state
        .releasing
        .retirement
        .as_ref()
        .unwrap()
        .runtime
        .host_slot
        .clone()
        .unwrap();
    let path = &slot.helper_gate.path;
    let original = dir.path().join("original.lock");
    let result = state.check(|retired| {
        assert!(matches!(
            slot.helper_gate.try_acquire(Some(&slot)),
            Err(RuntimeError::HelperGateBusy)
        ));
        retired.remove_original_files()?;
        fs::rename(path, &original)?;
        fs::copy(&original, path)?;
        Ok(())
    });
    assert!(result.is_err());
    assert_ne!(
        fs::metadata(path).unwrap().ino(),
        fs::metadata(&original).unwrap().ino()
    );
    fs::rename(&original, path).unwrap();
    state.assert_releasing();
    let competitor = slot.helper_gate.try_acquire(Some(&slot)).unwrap();
    assert!(state.replay().is_err());
    state.assert_releasing();
    drop(competitor);
    state.replay().unwrap();
    assert_eq!(
        state.worker.read_host_positions().unwrap()[0].phase,
        HostSlotPhase::Free
    );
}

#[test]
#[ignore = "requires isolated root Linux/KVM and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn identical_bytes_on_a_different_inode_block_fresh_and_replayed_release() {
    let (dir, config) = root_layout_fixture();
    let state = Release::prepare(config);
    let path = state
        .worker
        .fence_path(state.occupied.context.binding.sandbox);
    let original = dir.path().join("original.fence");
    let result = state.check(|retired| {
        fs::rename(&path, &original)?;
        fs::copy(&original, &path)?;
        retired.remove_original_files()
    });
    assert!(result.is_err());
    state.assert_releasing();
    let foreign = fs::metadata(&path).unwrap().ino();
    assert_ne!(fs::metadata(&original).unwrap().ino(), foreign);
    assert!(state.replay().is_err());
    state.assert_releasing();
    assert_eq!(fs::metadata(&path).unwrap().ino(), foreign);
    fs::rename(original, path).unwrap();
    state.replay().unwrap();
    assert_eq!(
        state.worker.read_host_positions().unwrap()[0].phase,
        HostSlotPhase::Free
    );
}

#[test]
#[ignore = "requires isolated root Linux/KVM and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn exclusive_gate_survives_the_durable_free_write() {
    let (_dir, config) = root_layout_fixture();
    let state = Release::prepare(config);
    let retired = state.releasing.retirement.as_ref().unwrap();
    let slot = retired.runtime.host_slot.as_ref().unwrap();
    let assert_locked = || {
        assert!(matches!(
            slot.helper_gate.try_acquire(Some(slot)),
            Err(RuntimeError::HelperGateBusy)
        ));
    };
    let runtime = Runtime::for_existing(retired.runtime.clone()).unwrap();
    let id = state.worker.vm_name(state.occupied.context.binding.vm);
    runtime
        .with_slot_retirement(
            &id,
            &retired.manifest,
            || state.worker.store_release_position(&state.releasing),
            || {
                assert_locked();
                retired.remove_original_files()
            },
            || {
                assert_locked();
                state.worker.publish_free(&state.releasing)?;
                assert_locked();
                Ok::<_, Box<dyn std::error::Error>>(())
            },
        )
        .unwrap();
    assert_eq!(
        state.worker.read_host_positions().unwrap()[0].phase,
        HostSlotPhase::Free
    );
    assert!(slot.helper_gate.try_acquire(Some(slot)).is_ok());
    let failed = runtime.with_released_slot(&id, &retired.manifest, || {
        assert_locked();
        Err::<u32, Box<dyn std::error::Error>>("injected protected record read failure".into())
    });
    assert!(failed.is_err());
    assert_eq!(
        state.worker.read_host_positions().unwrap()[0].phase,
        HostSlotPhase::Free
    );
    let replay = runtime
        .with_released_slot(&id, &retired.manifest, || {
            assert_locked();
            Ok::<_, Box<dyn std::error::Error>>(17)
        })
        .unwrap();
    assert_eq!(replay, 17);
}

#[test]
#[allow(clippy::too_many_lines)]
#[ignore = "requires isolated root Linux and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn slot_position_hint_hits_validates_gate_and_falls_back_after_release_and_reuse() {
    let (_dir, config) = root_layout_fixture();
    let state = Release::prepare(config);
    let original = state.occupied.context;
    let orig_key = (original.binding.sandbox.0, original.binding.generation);

    // Fast path hits for an occupied incarnation and serves credential/data gate paths.
    let fast = state
        .worker
        .read_occupied_position_fast(
            original.binding.sandbox,
            original.binding.generation,
            Some(original.binding.vm),
        )
        .unwrap()
        .expect("occupied hint should hit");
    assert_eq!(fast.context, original);
    assert_eq!(
        state
            .worker
            .credential_context(original.binding.sandbox, original.binding.generation)
            .unwrap(),
        original
    );
    drop(
        state
            .worker
            .acquire_data_gate(
                original.binding.sandbox,
                original.binding.vm,
                original.binding.generation,
            )
            .unwrap(),
    );

    // Tampered helper gate bytes reject fast path, evict hint, and fail closed via full scan.
    let gate_path = state.worker.gate_path(original.position);
    let original_gate_bytes = fs::read(&gate_path).unwrap();
    let mut tampered = original_gate_bytes.clone();
    tampered.push(b'!');
    fs::write(&gate_path, &tampered).unwrap();
    assert!(
        state
            .worker
            .read_occupied_position_fast(
                original.binding.sandbox,
                original.binding.generation,
                Some(original.binding.vm),
            )
            .unwrap()
            .is_none()
    );
    assert!(
        !state
            .worker
            .slot_position_hints
            .lock()
            .unwrap()
            .contains_key(&orig_key)
    );
    assert!(
        state
            .worker
            .credential_context(original.binding.sandbox, original.binding.generation)
            .is_err()
    );
    assert!(
        state
            .worker
            .acquire_data_gate(
                original.binding.sandbox,
                original.binding.vm,
                original.binding.generation,
            )
            .is_err()
    );

    // Restore original gate bytes in place (same dev/inode/mode) and repopulate hint.
    fs::write(&gate_path, &original_gate_bytes).unwrap();
    assert_eq!(
        state
            .worker
            .credential_context(original.binding.sandbox, original.binding.generation)
            .unwrap(),
        original
    );

    // Release evicts hint; reusing the same position must reject a stale hint and hit the successor.
    state.check(NodeRetirement::remove_original_files).unwrap();
    assert!(
        !state
            .worker
            .slot_position_hints
            .lock()
            .unwrap()
            .contains_key(&orig_key)
    );
    assert!(
        state
            .worker
            .read_occupied_position_fast(
                original.binding.sandbox,
                original.binding.generation,
                Some(original.binding.vm),
            )
            .unwrap()
            .is_none()
    );
    let successor = super::tests::context(2, Some(1));
    state.worker.bind_host_slot(&successor, true).unwrap();
    assert_eq!(
        state
            .worker
            .read_occupied_position_fast(
                successor.binding.sandbox,
                successor.binding.generation,
                Some(successor.binding.vm),
            )
            .unwrap()
            .expect("successor hint should hit")
            .context,
        successor
    );
    // Manually inject a stale hint for the released generation pointing at the reused slot.
    state
        .worker
        .slot_position_hints
        .lock()
        .unwrap()
        .insert(orig_key, successor.position);
    assert!(
        state
            .worker
            .read_occupied_position_fast(
                original.binding.sandbox,
                original.binding.generation,
                Some(original.binding.vm),
            )
            .unwrap()
            .is_none()
    );
    assert!(
        !state
            .worker
            .slot_position_hints
            .lock()
            .unwrap()
            .contains_key(&orig_key)
    );
    assert!(
        state
            .worker
            .credential_context(original.binding.sandbox, original.binding.generation)
            .is_err()
    );
}

#[test]
#[ignore = "requires isolated root Linux and SANDPROOF_NODE_AUDIT_TEST_PARENT"]
fn concurrent_real_worker_state_lock_and_retirement_prevent_not_found() {
    let (_dir, config) = root_layout_fixture();
    let state = Release::prepare(config);
    let worker = &state.worker;
    let fence_path = worker.fence_path(state.occupied.context.binding.sandbox);
    let original_fence = stamp(&fence_path).unwrap();
    assert!(original_fence.is_some());
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for epoch in 1..=20_u64 {
                let _guard = worker
                    .node_state_lock
                    .write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if let Some(expected) = stamp(&fence_path).unwrap() {
                    remove_exact_batch(std::iter::once((fence_path.as_path(), Some(&expected))))
                        .unwrap();
                }
                let bytes = serde_json::to_vec(&Fence {
                    epoch,
                    terminal: false,
                })
                .unwrap();
                node_staging::write_with_lock(
                    &worker.config,
                    &fence_path,
                    &bytes,
                    false,
                    Some(&worker.node_state_lock),
                )
                .unwrap();
                check_trusted_path(&fence_path).unwrap();
            }
        });
        for _ in 0..3 {
            scope.spawn(|| {
                for _ in 0..30 {
                    let rows = worker.read_host_positions().unwrap();
                    assert_eq!(rows.len(), 1);
                    assert_eq!(rows[0].context, state.occupied.context);
                }
            });
        }
    });
}
