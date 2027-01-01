use sandproof_center_core::{
    Bounds, CenterState, CreateParameters, DecisionError, ForkSnapshotPin, LifecycleSubmission,
    LifecycleWindow, NodeMode, NodeRegistration, NodeRole, SessionPhase, TenantBudget,
    permits_fork_snapshot_admission,
};
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CenterIdentity, ContentDigest, CreateObservation,
    CurrentCreateReadiness, CurrentReadyFacts, LifecycleOperation, OperationKey,
    TerminalLifecycleObservation, TerminalStatus, UnloadObservation, UnloadOutcome, UnloadedFacts,
};

#[path = "../../../shared/protocol/tests/support/lifecycle.rs"]
mod fixture;
use fixture::*;

fn make_state(max_sandboxes: u16, free_instances: u64, healthy_until_ms: u64) -> CenterState {
    let tenant_ids: Vec<&str> = if max_sandboxes == 1 {
        vec!["1"]
    } else {
        vec!["1", "2"]
    };
    CenterState::new(
        node("host-a").deployment_id,
        Bounds {
            max_nodes: 1,
            max_templates_per_node: 2,
            max_sandboxes,
            operations_per_sandbox: 8,
            max_options_bytes: 256,
            result_retention_ms: 100,
            platform: resources(u64::from(max_sandboxes)),
        },
        vec![NodeRegistration {
            identity: node("host-a"),
            retention_slots: max_sandboxes,
            role: NodeRole::Runtime,
            limit: resources(u64::from(max_sandboxes)),
            mode: NodeMode::Accepting,
            healthy_until_ms,
            free: resources(free_instances),
            free_execution_slots: free_instances,
            templates: vec![sandproof_center_core::AvailableTemplate {
                revision: binding().template_revision,
                digest: binding().template_digest,
            }],
            protocol_version: 2,
        }],
        tenant_ids
            .iter()
            .copied()
            .map(|id| TenantBudget {
                tenant: id.try_into().unwrap(),
                limit: resources(u64::from(max_sandboxes)),
            })
            .collect(),
        CenterIdentity {
            deployment: node("host-a").deployment_id,
            center: "center".try_into().unwrap(),
        },
        tenant_ids
            .into_iter()
            .map(|id| LifecycleWindow {
                owner: id.try_into().unwrap(),
                window: 9.try_into().unwrap(),
            })
            .collect(),
    )
    .unwrap()
}

fn default_params() -> CreateParameters {
    let b = binding();
    CreateParameters {
        template_revision: b.template_revision,
        template_digest: b.template_digest,
        resources: b.resources,
        options: b.options,
        startup_timeout_ms: 1000,
        timeout_ms: 500,
        max_lifetime_ms: 2000,
    }
}

fn op_key(owner: &str, sequence: u64) -> OperationKey {
    OperationKey {
        deployment: node("host-a").deployment_id,
        owner: owner.try_into().unwrap(),
        window: 9.try_into().unwrap(),
        sequence: sequence.try_into().unwrap(),
    }
}

fn create_sub(owner: &str, sequence: u64) -> LifecycleSubmission {
    LifecycleSubmission::Create {
        key: op_key(owner, sequence),
        parameters: default_params(),
    }
}

fn ready_obs(
    original: &AcceptedLifecycleIntent,
    current: &AcceptedLifecycleIntent,
    observed_at_ms: u64,
) -> CreateObservation {
    let LifecycleOperation::Create { create, .. } = &original.request.operation else {
        panic!("expected Create");
    };
    CreateObservation {
        request: original.clone(),
        current_request: current.clone(),
        historical_create_succeeded: true,
        readiness: CurrentCreateReadiness::Observed {
            facts: CurrentReadyFacts {
                started_at_ms: 10,
                end_at_ms: 10 + create.timeout_ms,
                max_end_at_ms: 10 + create.max_lifetime_ms,
                startup_deadline_ms: create.startup_deadline_ms,
                observed_at_ms,
            },
        },
    }
}

fn unloaded_parent(
    max_sandboxes: u16,
) -> (
    CenterState,
    AcceptedLifecycleIntent,
    AcceptedLifecycleIntent,
) {
    let owner = "1".try_into().unwrap();
    let s0 = make_state(max_sandboxes, u64::from(max_sandboxes), 5000);
    let (s1, create_intent) = s0
        .accept_lifecycle(&owner, &create_sub("1", 1), 10)
        .unwrap();
    let s2 = s1
        .accept_lifecycle_create_observation(&ready_obs(&create_intent, &create_intent, 20))
        .unwrap();
    let unload_sub = LifecycleSubmission::Unload {
        key: op_key("1", 2),
        session: create_intent.request.binding.session.clone(),
        expected_version: 1,
    };
    let (s3, unload_intent) = s2.accept_lifecycle(&owner, &unload_sub, 30).unwrap();
    let unload_obs = UnloadObservation {
        request: unload_intent.clone(),
        outcome: UnloadOutcome::Unloaded {
            facts: UnloadedFacts {
                source_incarnation: 1.try_into().unwrap(),
                capture: 1.try_into().unwrap(),
                manifest_digest: ContentDigest::from_sha256([0xAB; 32]),
                material_bytes: 4096,
                started_at_ms: 10,
                end_at_ms: 510,
                max_end_at_ms: 2010,
                startup_deadline_ms: 1010,
            },
        },
    };
    let s4 = s3
        .accept_lifecycle_unload_observation(&unload_obs, 40)
        .unwrap();
    assert_eq!(
        s4.lifecycle_session(&owner, &create_intent.request.binding.session)
            .unwrap()
            .phase(),
        SessionPhase::Unloaded
    );
    (s4, create_intent, unload_intent)
}

#[test]
#[allow(clippy::too_many_lines)]
fn guard_enforces_exact_rejection_order() {
    assert_eq!(
        permits_fork_snapshot_admission(
            false,
            SessionPhase::Running,
            true,
            false,
            false,
            false,
            false,
            false
        ),
        Err(DecisionError::NotFound)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Running,
            true,
            false,
            false,
            false,
            false,
            false
        ),
        Err(DecisionError::Stale)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Running,
            false,
            true,
            true,
            false,
            false,
            false
        ),
        Err(DecisionError::Conflict)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Unloaded,
            true,
            true,
            true,
            false,
            false,
            false
        ),
        Err(DecisionError::Conflict)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Unloaded,
            false,
            false,
            true,
            false,
            false,
            false
        ),
        Err(DecisionError::Conflict)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Unloaded,
            false,
            true,
            true,
            false,
            false,
            false
        ),
        Err(DecisionError::Unavailable)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Unloaded,
            false,
            true,
            true,
            true,
            false,
            true
        ),
        Err(DecisionError::Capacity)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Unloaded,
            false,
            true,
            true,
            true,
            true,
            false
        ),
        Err(DecisionError::Capacity)
    );
    assert_eq!(
        permits_fork_snapshot_admission(
            true,
            SessionPhase::Unloaded,
            false,
            true,
            true,
            true,
            true,
            true
        ),
        Ok(())
    );
}

#[test]
fn fork_happy_path_keeps_parent_unloaded_pins_and_releases_on_running() {
    let owner = "1".try_into().unwrap();
    let (s4, parent_create, _) = unloaded_parent(2);
    let parent_session = parent_create.request.binding.session.clone();
    let parent_before = s4
        .lifecycle_session(&owner, &parent_session)
        .unwrap()
        .clone();

    let fork_sub = LifecycleSubmission::Fork {
        key: op_key("1", 3),
        parent_session: parent_session.clone(),
        expected_parent_version: Some(2),
        parameters: default_params(),
        request_digest: None,
    };
    let (s5, child_intent) = s4.accept_lifecycle(&owner, &fork_sub, 50).unwrap();
    assert!(s5.is_valid());
    let child_session = child_intent.request.binding.session.clone();
    assert_ne!(child_session, parent_session);

    // Parent row must remain 100% unchanged in Unloaded.
    assert_eq!(
        s5.lifecycle_session(&owner, &parent_session).unwrap(),
        &parent_before
    );
    // Child carries fork_source pointing to parent's committed snapshot.
    match &child_intent.request.operation {
        LifecycleOperation::Create {
            fork_source: Some(src),
            target_incarnation,
            ..
        } => {
            assert_eq!(src.parent_session, parent_session);
            assert_eq!(src.parent_incarnation.get(), 1);
            assert_eq!(src.capture.get(), 1);
            assert_eq!(src.manifest_digest, ContentDigest::from_sha256([0xAB; 32]));
            assert_eq!(target_incarnation.get(), 1);
        }
        other => panic!("expected forked Create, got {other:?}"),
    }
    // Pin is recorded durably.
    assert_eq!(
        s5.fork_snapshot_pins(),
        &[ForkSnapshotPin {
            parent_session: parent_session.clone(),
            parent_incarnation: 1.try_into().unwrap(),
            capture: 1.try_into().unwrap(),
            child_session: child_session.clone(),
        }]
    );
    assert!(s5.has_active_fork_pins_for(&parent_session));

    // Replay is idempotent even if clock advances.
    assert_eq!(
        s5.accept_lifecycle(&owner, &fork_sub, 9999).unwrap(),
        (s5.clone(), child_intent.clone())
    );

    // Round-trip serialization preserves pins and fork_source cleanly.
    let encoded = serde_json::to_vec(&s5).unwrap();
    let decoded: CenterState = serde_json::from_slice(&encoded).unwrap();
    assert_eq!(decoded, s5);
    assert!(decoded.is_valid());

    // Recording Running for child atomically releases the pin.
    let s6 = s5
        .accept_lifecycle_create_observation(&ready_obs(&child_intent, &child_intent, 60))
        .unwrap();
    assert!(s6.is_valid());
    assert!(s6.fork_snapshot_pins().is_empty());
    assert!(!s6.has_active_fork_pins_for(&parent_session));
    assert_eq!(
        s6.lifecycle_session(&owner, &child_session)
            .unwrap()
            .phase(),
        SessionPhase::Running
    );
    assert_eq!(
        s6.lifecycle_session(&owner, &parent_session)
            .unwrap()
            .phase(),
        SessionPhase::Unloaded
    );
}

#[test]
fn fork_rejections_cover_owner_stale_phase_node_and_capacity() {
    let owner1 = "1".try_into().unwrap();
    let owner2 = "2".try_into().unwrap();
    let (s4, parent_create, _) = unloaded_parent(2);
    let parent_session = parent_create.request.binding.session.clone();

    // Cross-owner -> NotFound.
    let cross_owner = LifecycleSubmission::Fork {
        key: op_key("2", 1),
        parent_session: parent_session.clone(),
        expected_parent_version: Some(2),
        parameters: default_params(),
        request_digest: None,
    };
    assert_eq!(
        s4.accept_lifecycle(&owner2, &cross_owner, 50),
        Err(DecisionError::NotFound)
    );

    // Stale expected_parent_version -> Stale.
    let stale_sub = LifecycleSubmission::Fork {
        key: op_key("1", 3),
        parent_session: parent_session.clone(),
        expected_parent_version: Some(1),
        parameters: default_params(),
        request_digest: None,
    };
    assert_eq!(
        s4.accept_lifecycle(&owner1, &stale_sub, 50),
        Err(DecisionError::Stale)
    );

    // Non-Unloaded (Running) parent -> Conflict.
    let s0 = make_state(2, 2, 5000);
    let (s1, running_create) = s0
        .accept_lifecycle(&owner1, &create_sub("1", 1), 10)
        .unwrap();
    let s2 = s1
        .accept_lifecycle_create_observation(&ready_obs(&running_create, &running_create, 20))
        .unwrap();
    let fork_running = LifecycleSubmission::Fork {
        key: op_key("1", 2),
        parent_session: running_create.request.binding.session.clone(),
        expected_parent_version: Some(1),
        parameters: default_params(),
        request_digest: None,
    };
    assert_eq!(
        s2.accept_lifecycle(&owner1, &fork_running, 30),
        Err(DecisionError::Conflict)
    );

    // Unreachable node -> Unavailable.
    let fork_ok = LifecycleSubmission::Fork {
        key: op_key("1", 3),
        parent_session: parent_session.clone(),
        expected_parent_version: Some(2),
        parameters: default_params(),
        request_digest: None,
    };
    assert_eq!(
        s4.accept_lifecycle(&owner1, &fork_ok, 5000),
        Err(DecisionError::Unavailable)
    );

    // Capacity full (only 1 sandbox slot, occupied by unloaded parent) -> Capacity.
    let (full, full_parent, _) = unloaded_parent(1);
    let fork_full = LifecycleSubmission::Fork {
        key: op_key("1", 3),
        parent_session: full_parent.request.binding.session.clone(),
        expected_parent_version: Some(2),
        parameters: default_params(),
        request_digest: None,
    };
    assert_eq!(
        full.accept_lifecycle(&owner1, &fork_full, 50),
        Err(DecisionError::Capacity)
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn fork_pin_blocks_parent_cleaned_orders_pending_and_releases_on_refusal_or_child_cleaned() {
    let owner = "1".try_into().unwrap();
    let (s4, parent_create, _) = unloaded_parent(2);
    let parent_session = parent_create.request.binding.session.clone();

    let fork_sub = LifecycleSubmission::Fork {
        key: op_key("1", 3),
        parent_session: parent_session.clone(),
        expected_parent_version: Some(2),
        parameters: default_params(),
        request_digest: None,
    };
    let (s5, child_intent) = s4.accept_lifecycle(&owner, &fork_sub, 50).unwrap();
    let child_session = child_intent.request.binding.session.clone();

    // Concurrent destroy(parent) succeeds into Terminating while pin stays active.
    let destroy_parent = LifecycleSubmission::Destroy {
        key: op_key("1", 4),
        session: parent_session.clone(),
        expected_version: 2,
    };
    let (s6, destroy_parent_intent) = s5.accept_lifecycle(&owner, &destroy_parent, 55).unwrap();
    assert!(s6.is_valid());
    assert_eq!(
        s6.lifecycle_session(&owner, &parent_session)
            .unwrap()
            .phase(),
        SessionPhase::Terminating
    );

    // pending_lifecycle() must defer Destroy(parent) while the fork pin is active,
    // emitting only the forked Create until the child releases the pin.
    let pending = s6.pending_lifecycle();
    assert_eq!(pending.len(), 1);
    assert!(matches!(
        pending[0].request.operation,
        LifecycleOperation::Create {
            fork_source: Some(_),
            ..
        }
    ));

    // Parent cannot finalize Cleaned while pinned by child.
    let parent_cleaned = TerminalLifecycleObservation {
        request: destroy_parent_intent.clone(),
        status: TerminalStatus::Cleaned,
    };
    assert_eq!(
        s6.accept_lifecycle_terminal_observation(&parent_cleaned, 60),
        Err(DecisionError::Conflict)
    );
    // Destroy(parent) MUST be deferred in pending_lifecycle() while the fork pin is active.
    assert!(
        !s6.pending_lifecycle()
            .iter()
            .any(|intent| intent == &destroy_parent_intent),
        "Destroy(parent) must not be dispatched while an active fork pin references parent"
    );

    // Path A: Child records CreateRefusal -> pin releases -> parent Destroy emits and finalizes Cleaned.
    let refusal = CreateObservation {
        request: child_intent.clone(),
        current_request: child_intent.clone(),
        historical_create_succeeded: false,
        readiness: CurrentCreateReadiness::Refused {
            reason: sandproof_protocol::lifecycle::CreateRefusalReason::Capacity,
        },
    };
    let (s7_refused, _) = s6.accept_lifecycle_create_refusal(&refusal).unwrap();
    assert!(s7_refused.is_valid());
    assert!(s7_refused.fork_snapshot_pins().is_empty());
    assert!(
        s7_refused
            .pending_lifecycle()
            .iter()
            .any(|intent| intent == &destroy_parent_intent),
        "Destroy(parent) must be emitted once fork pins are released"
    );
    let s8_parent_done = s7_refused
        .accept_lifecycle_terminal_observation(&parent_cleaned, 70)
        .unwrap();
    assert_eq!(
        s8_parent_done
            .lifecycle_session(&owner, &parent_session)
            .unwrap()
            .phase(),
        SessionPhase::Cleaned
    );

    // Path B: Child is destroyed while Creating -> pin stays until child Cleaned.
    let destroy_child = LifecycleSubmission::Destroy {
        key: op_key("1", 5),
        session: child_session.clone(),
        expected_version: 1,
    };
    let (s7_child_term, destroy_child_intent) =
        s6.accept_lifecycle(&owner, &destroy_child, 65).unwrap();
    assert!(s7_child_term.has_active_fork_pins_for(&parent_session));
    assert_eq!(
        s7_child_term.accept_lifecycle_terminal_observation(&parent_cleaned, 70),
        Err(DecisionError::Conflict)
    );
    let child_cleaned = TerminalLifecycleObservation {
        request: destroy_child_intent,
        status: TerminalStatus::Cleaned,
    };
    let s8_child_done = s7_child_term
        .accept_lifecycle_terminal_observation(&child_cleaned, 75)
        .unwrap();
    assert!(s8_child_done.is_valid());
    assert!(s8_child_done.fork_snapshot_pins().is_empty());
    let s9_parent_done = s8_child_done
        .accept_lifecycle_terminal_observation(&parent_cleaned, 80)
        .unwrap();
    assert_eq!(
        s9_parent_done
            .lifecycle_session(&owner, &parent_session)
            .unwrap()
            .phase(),
        SessionPhase::Cleaned
    );

    // Replay of fork still succeeds even after parent is Cleaned!
    assert_eq!(
        s9_parent_done.accept_lifecycle(&owner, &fork_sub, 999),
        Ok((s9_parent_done.clone(), child_intent))
    );
}
