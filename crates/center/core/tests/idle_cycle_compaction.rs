//! Integration tests for settled-cycle rolling compaction across long
//! `Unload <-> Resume` idle-pause lifetimes.
#[path = "../../../shared/protocol/tests/support/lifecycle.rs"]
mod fixture;

use fixture::{binding, node, resources};
use sandproof_center_core::{
    AvailableTemplate, Bounds, CenterState, CreateParameters, DecisionError, LifecycleSubmission,
    LifecycleWindow, NodeMode, NodeRegistration, NodeRole, TenantBudget,
};
use sandproof_protocol::TenantId;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CenterIdentity, ConfirmedRenewal, ContentDigest, CreateObservation,
    CurrentCreateReadiness, CurrentReadyFacts, CurrentResumeReadiness, LifecycleOperation,
    OperationKey, ResumeObservation, TerminalLifecycleObservation, TerminalStatus,
    UnloadObservation, UnloadOutcome, UnloadedFacts,
};

fn base_state(operations_per_sandbox: u16) -> CenterState {
    let host = node("host-a");
    let deployment = host.deployment_id.clone();
    CenterState::new(
        deployment.clone(),
        Bounds {
            max_nodes: 1,
            max_templates_per_node: 2,
            max_sandboxes: 2,
            operations_per_sandbox,
            max_options_bytes: 128,
            result_retention_ms: 100,
            platform: resources(2),
        },
        vec![NodeRegistration {
            identity: host,
            retention_slots: 2,
            role: NodeRole::Runtime,
            limit: resources(2),
            mode: NodeMode::Accepting,
            healthy_until_ms: 1_000_000,
            free: resources(2),
            free_execution_slots: None,
            templates: vec![AvailableTemplate {
                revision: binding().template_revision,
                digest: binding().template_digest,
            }],
            protocol_version: sandproof_protocol::internal::INTERNAL_PROTOCOL_VERSION,
        }],
        vec![TenantBudget {
            tenant: "1".try_into().unwrap(),
            limit: resources(2),
        }],
        CenterIdentity {
            deployment,
            center: "center-1".try_into().unwrap(),
        },
        vec![LifecycleWindow {
            owner: "1".try_into().unwrap(),
            window: 1.try_into().unwrap(),
        }],
    )
    .unwrap()
}

fn public_key(seq: u64) -> OperationKey {
    OperationKey {
        deployment: node("host-a").deployment_id,
        owner: "1".try_into().unwrap(),
        window: 1.try_into().unwrap(),
        sequence: seq.try_into().unwrap(),
    }
}

fn running_sandbox(operations_per_sandbox: u16) -> (CenterState, AcceptedLifecycleIntent) {
    running_sandbox_with_compaction(operations_per_sandbox, false)
}

fn running_sandbox_with_compaction(
    operations_per_sandbox: u16,
    host_supports_compaction: bool,
) -> (CenterState, AcceptedLifecycleIntent) {
    let owner: TenantId = "1".try_into().unwrap();
    let initial =
        base_state(operations_per_sandbox).with_host_cycle_compaction(host_supports_compaction);
    let (creating, original) = initial
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Create {
                key: public_key(1),
                parameters: CreateParameters {
                    template_revision: binding().template_revision,
                    template_digest: binding().template_digest,
                    resources: resources(1),
                    options: br#"{"env_vars":{},"metadata":{}}"#.to_vec(),
                    startup_timeout_ms: 50,
                    timeout_ms: 100_000,
                    max_lifetime_ms: 500_000,
                },
            },
            100,
        )
        .unwrap();
    let running = creating
        .accept_lifecycle_create_observation(&CreateObservation {
            request: original.clone(),
            current_request: original.clone(),
            historical_create_succeeded: true,
            readiness: CurrentCreateReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: 100,
                    end_at_ms: 100_100,
                    max_end_at_ms: 500_100,
                    startup_deadline_ms: 150,
                    observed_at_ms: 110,
                },
            },
        })
        .unwrap();
    assert!(running.is_valid());
    (running, original)
}

struct RoundCursor {
    owner: TenantId,
    session: sandproof_protocol::lifecycle::SessionId,
    operations_per_sandbox: u16,
    seq: u64,
    prev_version: u64,
    prev_incarnation: u64,
    prev_capture: u64,
    now_ms: u64,
}

fn step_unload(state: &CenterState, cursor: &mut RoundCursor, round: u64) -> CenterState {
    let expected_version = state.sandboxes()[0].current_version().unwrap();
    let (unloading, unload_intent) = state
        .accept_lifecycle(
            &cursor.owner,
            &LifecycleSubmission::Unload {
                key: public_key(cursor.seq),
                session: cursor.session.clone(),
                expected_version,
            },
            cursor.now_ms,
        )
        .unwrap();
    cursor.seq += 1;
    assert!(
        unloading.is_valid(),
        "invalid after unload in round {round}"
    );
    assert!(
        unloading.sandboxes()[0].operations().len() < usize::from(cursor.operations_per_sandbox),
        "exceeded non-destroy cap after unload in round {round}"
    );
    assert!(unload_intent.accepted_version > cursor.prev_version);
    cursor.prev_version = unload_intent.accepted_version;

    let LifecycleOperation::Unload {
        source_incarnation,
        capture,
    } = unload_intent.request.operation
    else {
        panic!("expected Unload operation");
    };
    assert_eq!(source_incarnation.get(), cursor.prev_incarnation);
    assert_eq!(capture.get(), cursor.prev_capture + 1);
    cursor.prev_capture = capture.get();

    let prior = unloading.sandboxes()[0].last_running().unwrap().clone();
    let byte = u8::try_from(round % 256).unwrap();
    let unloaded = unloading
        .accept_lifecycle_unload_observation(
            &UnloadObservation {
                request: unload_intent,
                outcome: UnloadOutcome::Unloaded {
                    facts: UnloadedFacts {
                        source_incarnation,
                        capture,
                        manifest_digest: ContentDigest::from_sha256([byte; 32]),
                        material_bytes: 4096,
                        started_at_ms: prior.started_at_ms,
                        end_at_ms: prior.end_at_ms,
                        max_end_at_ms: prior.max_end_at_ms,
                        startup_deadline_ms: prior.startup_deadline_ms,
                    },
                },
            },
            cursor.now_ms + 5,
        )
        .unwrap();
    assert!(
        unloaded.is_valid(),
        "invalid after unload obs in round {round}"
    );
    unloaded
}

fn step_resume(state: &CenterState, cursor: &mut RoundCursor, round: u64) -> CenterState {
    let prior = state.sandboxes()[0].last_running().unwrap().clone();
    let expected_version = state.sandboxes()[0].current_version().unwrap();
    let (resuming, resume_intent) = state
        .accept_lifecycle(
            &cursor.owner,
            &LifecycleSubmission::Resume {
                key: public_key(cursor.seq),
                session: cursor.session.clone(),
                expected_version,
            },
            cursor.now_ms + 10,
        )
        .unwrap();
    cursor.seq += 1;
    assert!(resuming.is_valid(), "invalid after resume in round {round}");
    assert!(
        resuming.sandboxes()[0].operations().len() < usize::from(cursor.operations_per_sandbox),
        "exceeded non-destroy cap after resume in round {round}"
    );
    assert!(resume_intent.accepted_version > cursor.prev_version);
    cursor.prev_version = resume_intent.accepted_version;

    let LifecycleOperation::Resume {
        source_incarnation: res_src,
        capture: res_cap,
        target_incarnation,
        ..
    } = resume_intent.request.operation
    else {
        panic!("expected Resume operation");
    };
    assert_eq!(res_src.get(), cursor.prev_incarnation);
    assert_eq!(res_cap.get(), cursor.prev_capture);
    assert_eq!(target_incarnation.get(), cursor.prev_incarnation + 1);
    cursor.prev_incarnation = target_incarnation.get();

    let next = resuming
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: resume_intent.clone(),
            current_request: resume_intent,
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: prior.started_at_ms,
                    end_at_ms: prior.end_at_ms,
                    max_end_at_ms: prior.max_end_at_ms,
                    startup_deadline_ms: prior.startup_deadline_ms,
                    observed_at_ms: cursor.now_ms + 15,
                },
            },
        })
        .unwrap();
    assert!(next.is_valid(), "invalid after resume obs in round {round}");
    next
}

fn run_unload_resume_rounds(
    operations_per_sandbox: u16,
    rounds: u64,
) -> (CenterState, AcceptedLifecycleIntent) {
    let owner: TenantId = "1".try_into().unwrap();
    let (mut state, original) = running_sandbox_with_compaction(operations_per_sandbox, true);
    let session = original.request.binding.session.clone();
    let mut cursor = RoundCursor {
        owner: owner.clone(),
        session: session.clone(),
        operations_per_sandbox,
        seq: 2,
        prev_version: 1,
        prev_incarnation: 1,
        prev_capture: 0,
        now_ms: 200,
    };

    for round in 1..=rounds {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
    }

    assert_eq!(cursor.prev_incarnation, rounds + 1);
    assert_eq!(cursor.prev_capture, rounds);
    assert!(state.sandboxes()[0].compacted_cycle_through.is_some());
    assert!(state.sandboxes()[0].compacted_capture_highwater.is_some());
    assert!(
        state.sandboxes()[0]
            .compacted_cycle_sampled_max_ms
            .is_some()
    );

    // Roundtrip through JSON to verify serde persistence after compaction.
    let restored: CenterState =
        serde_json::from_slice(&serde_json::to_vec(&state).unwrap()).unwrap();
    assert_eq!(restored, state);
    assert!(restored.is_valid());

    // Destroy must succeed right after round 60 using the reserved slot.
    let (terminating, destroy_intent) = restored
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: public_key(cursor.seq),
                session,
                expected_version: restored.sandboxes()[0].current_version().unwrap(),
            },
            cursor.now_ms,
        )
        .unwrap();
    assert!(terminating.is_valid());
    let cleaned = terminating
        .accept_lifecycle_terminal_observation(
            &TerminalLifecycleObservation {
                request: destroy_intent,
                status: TerminalStatus::Cleaned,
            },
            cursor.now_ms + 10,
        )
        .unwrap();
    assert!(cleaned.is_valid());
    assert!(cleaned.sandboxes()[0].released());

    (state, original)
}

#[test]
fn sixty_unload_resume_rounds_with_capacity_eight_and_destroy() {
    let (state, _) = run_unload_resume_rounds(8, 60);
    assert_eq!(state.sandboxes()[0].current_version(), Some(121));
}

#[test]
fn sixty_unload_resume_rounds_with_capacity_five_and_destroy() {
    let (state, _) = run_unload_resume_rounds(5, 60);
    assert_eq!(state.sandboxes()[0].current_version(), Some(121));
}

fn setup_renew_and_continued_cycle(
    operations_per_sandbox: u16,
    owner: &TenantId,
    session: &sandproof_protocol::lifecycle::SessionId,
) -> (CenterState, AcceptedLifecycleIntent, CurrentReadyFacts) {
    let mut cursor = RoundCursor {
        owner: owner.clone(),
        session: session.clone(),
        operations_per_sandbox,
        seq: 2,
        prev_version: 1,
        prev_incarnation: 1,
        prev_capture: 0,
        now_ms: 200,
    };
    let (state, _) = running_sandbox_with_compaction(operations_per_sandbox, true);
    let unloaded = step_unload(&state, &mut cursor, 1);
    let s = step_resume(&unloaded, &mut cursor, 1);
    let r1 = s.sandboxes()[0]
        .operations()
        .last()
        .unwrap()
        .intent()
        .clone();
    let prior = s.sandboxes()[0].last_running().unwrap().clone();

    let (s, ren) = s
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Renew {
                key: public_key(4),
                session: session.clone(),
                expected_version: r1.accepted_version,
                timeout_secs: 200,
                extend_only: true,
            },
            220,
        )
        .unwrap();
    let s = s
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: r1,
            current_request: ren.clone(),
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: prior.started_at_ms,
                    end_at_ms: 200_220,
                    max_end_at_ms: prior.max_end_at_ms,
                    startup_deadline_ms: prior.startup_deadline_ms,
                    observed_at_ms: 225,
                },
            },
        })
        .unwrap();

    let (s, u2_cont) = s
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Unload {
                key: public_key(5),
                session: session.clone(),
                expected_version: ren.accepted_version,
            },
            230,
        )
        .unwrap();
    let s = s
        .accept_lifecycle_unload_observation(
            &UnloadObservation {
                request: u2_cont.clone(),
                outcome: UnloadOutcome::OriginalContinued {
                    facts: CurrentReadyFacts {
                        started_at_ms: prior.started_at_ms,
                        end_at_ms: 200_220,
                        max_end_at_ms: prior.max_end_at_ms,
                        startup_deadline_ms: prior.startup_deadline_ms,
                        observed_at_ms: 235,
                    },
                },
            },
            235,
        )
        .unwrap();
    (s, u2_cont, prior)
}

fn confirm_sdk_renewal_after_resume(
    state: &CenterState,
    owner: &TenantId,
    session: &sandproof_protocol::lifecycle::SessionId,
    r2: &AcceptedLifecycleIntent,
    prior: &CurrentReadyFacts,
) -> (CenterState, ConfirmedRenewal) {
    let sdk_key = state.next_sdk_operation_key(owner).unwrap();
    let (next, sdk_ren) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Renew {
                key: sdk_key,
                session: session.clone(),
                expected_version: r2.accepted_version,
                timeout_secs: 300,
                extend_only: true,
            },
            260,
        )
        .unwrap();
    let next = next
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: r2.clone(),
            current_request: sdk_ren.clone(),
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: prior.started_at_ms,
                    end_at_ms: 300_260,
                    max_end_at_ms: prior.max_end_at_ms,
                    startup_deadline_ms: prior.startup_deadline_ms,
                    observed_at_ms: 265,
                },
            },
        })
        .unwrap();
    let confirmed = ConfirmedRenewal {
        result: next.lifecycle_renewal_confirmation(&sdk_ren).unwrap(),
    };
    let next = next.confirm_lifecycle_renewal(&confirmed).unwrap();
    (next, confirmed)
}

#[test]
fn cycle_compaction_handles_renew_and_continued_unload_while_preserving_sdk_checkpoint() {
    let owner: TenantId = "1".try_into().unwrap();
    let (_, original) = running_sandbox(6);
    let session = original.request.binding.session;
    let (s, u2_cont, _) = setup_renew_and_continued_cycle(6, &owner, &session);
    assert_eq!(s.sandboxes()[0].operations().len(), 5);

    assert_eq!(
        s.accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: public_key(6),
                session: session.clone(),
                expected_version: u2_cont.accepted_version,
            },
            240,
        ),
        Err(DecisionError::Capacity)
    );

    let (s7, u2_cont, prior) = setup_renew_and_continued_cycle(7, &owner, &session);
    let (s7, u3) = s7
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: public_key(6),
                session: session.clone(),
                expected_version: u2_cont.accepted_version,
            },
            240,
        )
        .unwrap();
    let LifecycleOperation::Unload {
        source_incarnation: inc3,
        capture: cap3,
    } = u3.request.operation
    else {
        unreachable!();
    };
    assert_eq!(cap3.get(), 3);
    let s7 = s7
        .accept_lifecycle_unload_observation(
            &UnloadObservation {
                request: u3.clone(),
                outcome: UnloadOutcome::Unloaded {
                    facts: UnloadedFacts {
                        source_incarnation: inc3,
                        capture: cap3,
                        manifest_digest: ContentDigest::from_sha256([2; 32]),
                        material_bytes: 2048,
                        started_at_ms: prior.started_at_ms,
                        end_at_ms: 200_220,
                        max_end_at_ms: prior.max_end_at_ms,
                        startup_deadline_ms: prior.startup_deadline_ms,
                    },
                },
            },
            245,
        )
        .unwrap();
    let (s7, r2) = s7
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Resume {
                key: public_key(7),
                session: session.clone(),
                expected_version: u3.accepted_version,
            },
            250,
        )
        .unwrap();
    assert!(s7.is_valid());
    assert_eq!(s7.sandboxes()[0].operations().len(), 3);
    assert_eq!(s7.sandboxes()[0].compacted_cycle_through, Some(5));
    assert_eq!(s7.sandboxes()[0].compacted_capture_highwater, Some(2));
    assert_eq!(s7.sandboxes()[0].compacted_cycle_sampled_max_ms, Some(230));

    let s7 = s7
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: r2.clone(),
            current_request: r2.clone(),
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: prior.started_at_ms,
                    end_at_ms: 200_220,
                    max_end_at_ms: prior.max_end_at_ms,
                    startup_deadline_ms: prior.startup_deadline_ms,
                    observed_at_ms: 255,
                },
            },
        })
        .unwrap();

    let (s7, confirmed) = confirm_sdk_renewal_after_resume(&s7, &owner, &session, &r2, &prior);
    assert!(s7.is_valid());
    assert_eq!(s7.sandboxes()[0].confirmed_renewal, Some(confirmed.result));
}

#[test]
fn capacity_four_rejects_second_unload_and_retains_destroy_slot() {
    let owner: TenantId = "1".try_into().unwrap();
    let (s, original) = running_sandbox(4);
    let session = original.request.binding.session.clone();
    let (s, u1) = s
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: public_key(2),
                session: session.clone(),
                expected_version: 1,
            },
            200,
        )
        .unwrap();
    let LifecycleOperation::Unload {
        source_incarnation,
        capture,
    } = u1.request.operation
    else {
        unreachable!();
    };
    let prior = s.sandboxes()[0].last_running().unwrap().clone();
    let s = s
        .accept_lifecycle_unload_observation(
            &UnloadObservation {
                request: u1.clone(),
                outcome: UnloadOutcome::Unloaded {
                    facts: UnloadedFacts {
                        source_incarnation,
                        capture,
                        manifest_digest: ContentDigest::from_sha256([1; 32]),
                        material_bytes: 512,
                        started_at_ms: prior.started_at_ms,
                        end_at_ms: prior.end_at_ms,
                        max_end_at_ms: prior.max_end_at_ms,
                        startup_deadline_ms: prior.startup_deadline_ms,
                    },
                },
            },
            205,
        )
        .unwrap();
    let (s, r1) = s
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Resume {
                key: public_key(3),
                session: session.clone(),
                expected_version: u1.accepted_version,
            },
            210,
        )
        .unwrap();
    let s = s
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: r1.clone(),
            current_request: r1,
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: prior.started_at_ms,
                    end_at_ms: prior.end_at_ms,
                    max_end_at_ms: prior.max_end_at_ms,
                    startup_deadline_ms: prior.startup_deadline_ms,
                    observed_at_ms: 215,
                },
            },
        })
        .unwrap();
    assert_eq!(s.sandboxes()[0].operations().len(), 3);
    assert_eq!(
        s.accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: public_key(4),
                session: session.clone(),
                expected_version: s.sandboxes()[0].current_version().unwrap(),
            },
            220,
        ),
        Err(DecisionError::Capacity)
    );
    let (terminating, _) = s
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: public_key(4),
                session,
                expected_version: s.sandboxes()[0].current_version().unwrap(),
            },
            220,
        )
        .unwrap();
    assert!(terminating.is_valid());
}

#[test]
fn tampered_cycle_compaction_fields_fail_validation_and_block_early_retention() {
    let (compacted, original) = run_unload_resume_rounds(5, 3);
    let owner: TenantId = "1".try_into().unwrap();
    let session = original.request.binding.session.clone();
    assert!(compacted.is_valid());

    // 1. Missing compacted_cycle_through when a gap exists -> invalid.
    let mut tampered = compacted.clone();
    let mut json = serde_json::to_value(&tampered).unwrap();
    json["sandboxes"][0]["compacted_cycle_through"] = serde_json::Value::Null;
    tampered = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    // 2. compacted_cycle_through < 2 -> invalid.
    let mut json = serde_json::to_value(&compacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_through"] = 1.into();
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    // 3. compacted_cycle_through pointing to an existing version in operations -> invalid.
    let existing_v = compacted.sandboxes()[0].operations()[1]
        .intent()
        .accepted_version;
    let mut json = serde_json::to_value(&compacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_through"] = existing_v.into();
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    // 4. compacted_cycle_through >= last.accepted_version -> invalid.
    let last_v = compacted.sandboxes()[0].current_version().unwrap();
    let mut json = serde_json::to_value(&compacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_through"] = last_v.into();
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    // 5. compacted_capture_highwater missing, 0, or wrong -> invalid.
    for bad_capture in [serde_json::Value::Null, 0.into(), 99.into()] {
        let mut json = serde_json::to_value(&compacted).unwrap();
        json["sandboxes"][0]["compacted_capture_highwater"] = bad_capture;
        let tampered: CenterState = serde_json::from_value(json).unwrap();
        assert!(!tampered.is_valid());
    }

    // 6. compacted_cycle_sampled_max_ms missing -> invalid.
    let mut json = serde_json::to_value(&compacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_sampled_max_ms"] = serde_json::Value::Null;
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    // 7. Uncompacted state with stray compacted_capture_highwater or compacted_cycle_sampled_max_ms -> invalid.
    let (uncompacted, _) = running_sandbox(5);
    let mut json = serde_json::to_value(&uncompacted).unwrap();
    json["sandboxes"][0]["compacted_capture_highwater"] = 1.into();
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    let mut json = serde_json::to_value(&uncompacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_sampled_max_ms"] = 100.into();
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    // 8. Clock rollback below compacted_cycle_sampled_max_ms keeps Cleaned retained without starting retention.
    let sampled_max = compacted.sandboxes()[0]
        .compacted_cycle_sampled_max_ms
        .unwrap();
    let (terminating, destroy_intent) = compacted
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: public_key(100),
                session,
                expected_version: compacted.sandboxes()[0].current_version().unwrap(),
            },
            0,
        )
        .unwrap();
    let rollback_cleaned = terminating
        .accept_lifecycle_terminal_observation(
            &TerminalLifecycleObservation {
                request: destroy_intent,
                status: TerminalStatus::Cleaned,
            },
            sampled_max - 1,
        )
        .unwrap();
    assert!(rollback_cleaned.is_valid());
    assert!(!rollback_cleaned.sandboxes()[0].result_retention_elapsed(u64::MAX));

    // 9. Tampered compacted_cycle_spans (wrong end_incarnation, stray span, scalar mismatch) -> invalid.
    let mut json = serde_json::to_value(&compacted).unwrap();
    let end_inc = json["sandboxes"][0]["compacted_cycle_spans"][0]["end_incarnation"]
        .as_u64()
        .unwrap();
    json["sandboxes"][0]["compacted_cycle_spans"][0]["end_incarnation"] = (end_inc + 1).into();
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    let mut json = serde_json::to_value(&compacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_spans"] = serde_json::Value::Array(Vec::new());
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());

    let mut json = serde_json::to_value(&uncompacted).unwrap();
    json["sandboxes"][0]["compacted_cycle_spans"] = serde_json::json!([
        { "first_version": 2, "through_version": 3, "max_capture": 1, "end_incarnation": 2 }
    ]);
    let tampered: CenterState = serde_json::from_value(json).unwrap();
    assert!(!tampered.is_valid());
}

fn accept_sdk_renewal_at(
    state: &CenterState,
    owner: &TenantId,
    session: &sandproof_protocol::lifecycle::SessionId,
    resume_intent: &AcceptedLifecycleIntent,
    prior: &CurrentReadyFacts,
    now_ms: u64,
    confirm: bool,
) -> (CenterState, AcceptedLifecycleIntent) {
    let sdk_key = state.next_sdk_operation_key(owner).unwrap();
    let (next, sdk_ren) = state
        .accept_lifecycle(
            owner,
            &LifecycleSubmission::Renew {
                key: sdk_key,
                session: session.clone(),
                expected_version: resume_intent.accepted_version,
                timeout_secs: 300,
                extend_only: true,
            },
            now_ms,
        )
        .unwrap();
    let next = next
        .accept_lifecycle_resume_observation(&ResumeObservation {
            request: resume_intent.clone(),
            current_request: sdk_ren.clone(),
            readiness: CurrentResumeReadiness::Observed {
                facts: CurrentReadyFacts {
                    started_at_ms: prior.started_at_ms,
                    end_at_ms: now_ms + 300_000,
                    max_end_at_ms: prior.max_end_at_ms,
                    startup_deadline_ms: prior.startup_deadline_ms,
                    observed_at_ms: now_ms + 5,
                },
            },
        })
        .unwrap();
    if confirm {
        let confirmed = ConfirmedRenewal {
            result: next.lifecycle_renewal_confirmation(&sdk_ren).unwrap(),
        };
        let next = next.confirm_lifecycle_renewal(&confirmed).unwrap();
        assert!(next.is_valid());
        (next, sdk_ren)
    } else {
        assert!(next.is_valid());
        (next, sdk_ren)
    }
}

#[test]
fn two_disjoint_compacted_cycles_across_pinned_confirmed_renewal() {
    // Exact CR-M3-a trace with operations_per_sandbox = 8 and a pinned confirmed_renewal.
    let owner: TenantId = "1".try_into().unwrap();
    let (mut state, original) = running_sandbox_with_compaction(8, true);
    let session = original.request.binding.session;
    let mut cursor = RoundCursor {
        owner: owner.clone(),
        session: session.clone(),
        operations_per_sandbox: 8,
        seq: 2,
        prev_version: 1,
        prev_incarnation: 1,
        prev_capture: 0,
        now_ms: 200,
    };

    // Round 1 & 2: v2(U1), v3(R1), v4(U2), v5(R2)
    for round in 1..=2 {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
    }
    let r2 = state.sandboxes()[0]
        .operations()
        .last()
        .unwrap()
        .intent()
        .clone();
    let prior = state.sandboxes()[0].last_running().unwrap().clone();
    // v6: confirmed SDK renewal pinned in history.
    let (after_ren, _sdk1) =
        accept_sdk_renewal_at(&state, &owner, &session, &r2, &prior, cursor.now_ms, true);
    state = after_ren;
    cursor.prev_version = state.sandboxes()[0].current_version().unwrap();
    cursor.now_ms += 20;

    // v7(U3) -> len 7; v8(R3) compacts [v2, v3]; v9(U4) -> len 7; v10(R4) compacts [v7, v8] (second disjoint span!).
    for round in 3..=12 {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
        assert!(state.is_valid(), "state invalid after round {round}");
    }
    assert_eq!(state.sandboxes()[0].compacted_cycle_spans.len(), 2);
    assert_eq!(
        state.sandboxes()[0].compacted_cycle_spans[0].through_version,
        3
    );
    assert!(state.sandboxes()[0].compacted_cycle_spans[1].first_version > 6);

    // JSON roundtrip preserves multiple disjoint spans.
    let roundtripped: CenterState =
        serde_json::from_slice(&serde_json::to_vec(&state).unwrap()).unwrap();
    assert_eq!(roundtripped, state);
    assert!(roundtripped.is_valid());

    // Confirming a newer SDK renewal prunes v6, and the next compaction stays valid.
    let last_resume = state.sandboxes()[0]
        .operations()
        .last()
        .unwrap()
        .intent()
        .clone();
    let prior_after = state.sandboxes()[0].last_running().unwrap().clone();
    let (after_ren2, _) = accept_sdk_renewal_at(
        &state,
        &owner,
        &session,
        &last_resume,
        &prior_after,
        cursor.now_ms,
        true,
    );
    state = after_ren2;
    cursor.prev_version = state.sandboxes()[0].current_version().unwrap();
    cursor.now_ms += 20;
    for round in 13..=16 {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
        assert!(state.is_valid(), "state invalid after round {round}");
    }
}

#[test]
fn two_disjoint_compacted_cycles_across_unconfirmed_sdk_renewal() {
    let owner: TenantId = "1".try_into().unwrap();
    let (mut state, original) = running_sandbox_with_compaction(8, true);
    let session = original.request.binding.session;
    let mut cursor = RoundCursor {
        owner: owner.clone(),
        session: session.clone(),
        operations_per_sandbox: 8,
        seq: 2,
        prev_version: 1,
        prev_incarnation: 1,
        prev_capture: 0,
        now_ms: 200,
    };
    for round in 1..=2 {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
    }
    let r2 = state.sandboxes()[0]
        .operations()
        .last()
        .unwrap()
        .intent()
        .clone();
    let prior = state.sandboxes()[0].last_running().unwrap().clone();
    let (after_unconf, _) =
        accept_sdk_renewal_at(&state, &owner, &session, &r2, &prior, cursor.now_ms, false);
    state = after_unconf;
    cursor.prev_version = state.sandboxes()[0].current_version().unwrap();
    cursor.now_ms += 20;
    for round in 3..=6 {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
        assert!(state.is_valid(), "unconfirmed invalid after round {round}");
    }
    assert_eq!(state.sandboxes()[0].compacted_cycle_spans.len(), 2);
}

#[test]
fn default_gate_rejects_round_four_unload_at_ops_eight_while_allowing_destroy() {
    let owner: TenantId = "1".try_into().unwrap();
    let (mut state, original) = running_sandbox(8);
    assert!(!state.host_supports_cycle_compaction());
    let serialized: serde_json::Value = serde_json::to_value(&state).unwrap();
    assert!(serialized.get("host_supports_cycle_compaction").is_none());

    let session = original.request.binding.session;
    let mut cursor = RoundCursor {
        owner: owner.clone(),
        session: session.clone(),
        operations_per_sandbox: 8,
        seq: 2,
        prev_version: 1,
        prev_incarnation: 1,
        prev_capture: 0,
        now_ms: 200,
    };
    for round in 1..=3 {
        let unloaded = step_unload(&state, &mut cursor, round);
        state = step_resume(&unloaded, &mut cursor, round);
        cursor.now_ms += 20;
    }
    assert_eq!(state.sandboxes()[0].operations().len(), 7);
    assert_eq!(state.sandboxes()[0].current_version(), Some(7));
    assert_eq!(
        state.accept_lifecycle(
            &owner,
            &LifecycleSubmission::Unload {
                key: public_key(cursor.seq),
                session: session.clone(),
                expected_version: 7,
            },
            cursor.now_ms,
        ),
        Err(DecisionError::Capacity)
    );
    let (terminating, destroy_intent) = state
        .accept_lifecycle(
            &owner,
            &LifecycleSubmission::Destroy {
                key: public_key(cursor.seq),
                session,
                expected_version: 7,
            },
            cursor.now_ms,
        )
        .unwrap();
    assert!(terminating.is_valid());
    let cleaned = terminating
        .accept_lifecycle_terminal_observation(
            &TerminalLifecycleObservation {
                request: destroy_intent,
                status: TerminalStatus::Cleaned,
            },
            cursor.now_ms + 5,
        )
        .unwrap();
    assert!(cleaned.is_valid());
    assert!(cleaned.sandboxes()[0].released());
}
