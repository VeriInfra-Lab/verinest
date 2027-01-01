//! Integration tests for Mode 1 fork snapshot pinning on a real
//! `ControllerJournal` with `SQLite`, `WorldTransaction`, and `capacity::validate`.

use super::*;
use crate::application::LifecycleLaunchTarget;
use crate::capture::{MaterialRetirementObservation, MaterialRetirementPermit};
use crate::controller::checkpoint;
use crate::controller::lifecycle_inbox::fork_pins;
use crate::{AdmissionError, InternalAdmission};
use sandbox_controller_core::workflow::{self, WorkflowStep};
use sandproof_protocol::{
    FailureCode, UnknownReason, WorkOutcome, WorkReceipt,
    lifecycle::{CreateRefusalReason, ExpectedSession, ForkSnapshotSource, LifecycleOperation},
};

fn child_admission() -> InternalAdmission {
    let template = v3::fixture::template();
    InternalAdmission {
        now_ms: 10,
        limits: v3::limits(),
        compute: crate::templates::ComputeLimits {
            max_vcpus_global: 8,
            max_vcpus_per_tenant: 8,
            max_memory_bytes_global: 4 * 1024 * 1024 * 1024,
            max_memory_bytes_per_tenant: 4 * 1024 * 1024 * 1024,
        },
        template,
        file_policy_digest: core::PolicyDigest(1),
    }
}

fn saved_parent(journal: &ControllerJournal, parent: &SourceWorkRecord) -> SourceWorkRecord {
    journal
        .lifecycle_source_work(&v3::config().node)
        .unwrap()
        .into_iter()
        .find(|r| r.work == parent.work)
        .unwrap()
}

fn fork_source_for(journal: &ControllerJournal, parent: &SourceWorkRecord) -> ForkSnapshotSource {
    let saved = saved_parent(journal, parent);
    let LifecycleOperation::Unload {
        source_incarnation,
        capture,
    } = saved.work.request().request.operation
    else {
        panic!("parent source work must originate from Unload");
    };
    ForkSnapshotSource {
        parent_session: saved.work.request().request.binding.session.clone(),
        parent_incarnation: source_incarnation,
        capture,
        manifest_digest: saved.captured_manifest().unwrap(),
    }
}

fn fork_create_intent(
    journal: &ControllerJournal,
    parent: &SourceWorkRecord,
    owner: &str,
    session: &str,
    slot: u16,
    window: u64,
    sequence: u64,
) -> AcceptedLifecycleIntent {
    let mut intent = v3::request();
    intent.retention = sandproof_protocol::lifecycle::RetentionBinding {
        slot,
        window: 1.try_into().unwrap(),
    };
    intent.accepted_version = 1;
    intent.request.binding.session = session.try_into().unwrap();
    intent.request.binding.key.owner = owner.try_into().unwrap();
    intent.request.binding.key.window = window.try_into().unwrap();
    intent.request.binding.key.sequence = sequence.try_into().unwrap();
    intent.request.binding.expected = ExpectedSession::Absent;
    let LifecycleOperation::Create { create, .. } = intent.request.operation else {
        panic!("v3::request must be Create");
    };
    intent.request.operation = LifecycleOperation::Create {
        create,
        target_incarnation: IncarnationId::try_from(201).unwrap(),
        fork_source: Some(fork_source_for(journal, parent)),
    };
    intent
}

fn destroy_parent(
    journal: &mut ControllerJournal,
    parent: &SourceWorkRecord,
    last_intent: &AcceptedLifecycleIntent,
) -> AcceptedLifecycleIntent {
    let sandbox = parent.work.anchor.local.sandbox;
    let saved = journal
        .lifecycle_source_work(&v3::config().node)
        .unwrap()
        .into_iter()
        .find(|r| r.work == parent.work)
        .unwrap();
    if !saved.capture_has_end() {
        journal
            .record_lifecycle_capture_request_end(
                &parent.work,
                &v3::context(),
                actual_api_end(&saved),
                &mut NeverCrash,
            )
            .unwrap();
    }
    let mut destroy = last_intent.clone();
    destroy.accepted_version += 1;
    destroy.request.binding.expected = ExpectedSession::Version(last_intent.accepted_version);
    destroy.request.binding.key.sequence = destroy.accepted_version.try_into().unwrap();
    destroy.request.operation = LifecycleOperation::Destroy {};
    journal
        .record_lifecycle_intent(&destroy, &v3::context(), &mut NeverCrash)
        .unwrap();
    for _ in 0..64 {
        match workflow::next_step(&journal.world().unwrap(), sandbox) {
            WorkflowStep::Apply(input) => {
                journal.apply(*input, &mut NeverCrash).unwrap();
            }
            WorkflowStep::Claim => {
                let action = journal
                    .claim_next(Some(sandbox), &mut NeverCrash)
                    .unwrap()
                    .unwrap();
                journal
                    .complete(
                        &WorkReceipt {
                            identity: action.identity.clone(),
                            outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                                resource: action.identity.resource.clone(),
                                command: action.command.command().clone(),
                            }),
                        },
                        &mut NeverCrash,
                    )
                    .unwrap();
            }
            WorkflowStep::Complete => return destroy,
            other => panic!("unexpected terminal workflow step: {other:?}"),
        }
    }
    panic!("parent destroy did not complete");
}

fn pin_flag(journal: &ControllerJournal, child_sandbox: core::SandboxId) -> Option<i64> {
    let exists: bool = journal
        .journal
        .connection
        .query_row(
            "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type='table' AND name='controller_fork_snapshot_pins')",
            [],
            |row| row.get(0),
        )
        .unwrap();
    if !exists {
        return None;
    }
    let child_id =
        crate::controller::identity::sandbox_id(&journal.namespace, child_sandbox).unwrap();
    journal
        .journal
        .connection
        .query_row(
            "SELECT pinned FROM controller_fork_snapshot_pins WHERE sandbox_id = ?1",
            [child_id.as_str()],
            |row| row.get(0),
        )
        .ok()
}

fn claim_until_prepare_vm(
    journal: &mut ControllerJournal,
    sandbox: core::SandboxId,
) -> sandproof_protocol::WorkAction<core::EffectId> {
    for _ in 0..32 {
        match workflow::next_step(&journal.world().unwrap(), sandbox) {
            WorkflowStep::Apply(input) => {
                journal.apply(*input, &mut NeverCrash).unwrap();
            }
            WorkflowStep::Claim => {
                let action = journal
                    .claim_next(Some(sandbox), &mut NeverCrash)
                    .unwrap()
                    .unwrap();
                if matches!(action.command.command(), core::Command::PrepareVm { .. }) {
                    return action;
                }
                journal
                    .complete(
                        &WorkReceipt {
                            identity: action.identity.clone(),
                            outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                                resource: action.identity.resource.clone(),
                                command: action.command.command().clone(),
                            }),
                        },
                        &mut NeverCrash,
                    )
                    .unwrap();
            }
            other => panic!("expected PrepareVm, got {other:?}"),
        }
    }
    panic!("did not reach PrepareVm");
}

fn claim_until_abort_prepare(
    journal: &mut ControllerJournal,
    sandbox: core::SandboxId,
) -> sandproof_protocol::WorkAction<core::EffectId> {
    for _ in 0..32 {
        match workflow::next_step(&journal.world().unwrap(), sandbox) {
            WorkflowStep::Apply(input) => {
                journal.apply(*input, &mut NeverCrash).unwrap();
            }
            WorkflowStep::Claim => {
                let action = journal
                    .claim_next(Some(sandbox), &mut NeverCrash)
                    .unwrap()
                    .unwrap();
                if matches!(action.command.command(), core::Command::AbortPrepare { .. }) {
                    return action;
                }
                journal
                    .complete(
                        &WorkReceipt {
                            identity: action.identity.clone(),
                            outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                                resource: action.identity.resource.clone(),
                                command: action.command.command().clone(),
                            }),
                        },
                        &mut NeverCrash,
                    )
                    .unwrap();
            }
            other => panic!("expected AbortPrepare, got {other:?}"),
        }
    }
    panic!("did not reach AbortPrepare");
}

fn settle_parent_retirement(journal: &mut ControllerJournal, parent_sandbox: core::SandboxId) {
    let question = journal
        .lifecycle_material_retirement_questions(parent_sandbox)
        .unwrap()
        .remove(0);
    let permit: MaterialRetirementPermit = journal
        .prepare_lifecycle_material_retirement(&question, b"parent mode1 files", &mut NeverCrash)
        .unwrap();
    journal
        .settle_lifecycle_material_retirement(
            &question,
            &MaterialRetirementObservation {
                work_binding: permit.work_binding(),
                plan_binding: permit.plan_binding(),
            },
            &mut NeverCrash,
        )
        .unwrap();
}

fn capture_next_parent(
    journal: &mut ControllerJournal,
    resume: &AcceptedLifecycleIntent,
    number: u64,
) -> SourceWorkRecord {
    let LifecycleOperation::Resume {
        target_incarnation, ..
    } = resume.request.operation
    else {
        panic!("expected Resume");
    };
    let mut request = resume.clone();
    request.accepted_version += 1;
    request.request.binding.expected = ExpectedSession::Version(resume.accepted_version);
    request.request.binding.key.sequence = request.accepted_version.try_into().unwrap();
    request.request.operation = LifecycleOperation::Unload {
        source_incarnation: target_incarnation,
        capture: number.try_into().unwrap(),
    };
    journal
        .record_lifecycle_intent(&request, &v3::context(), &mut NeverCrash)
        .unwrap();
    let source = journal
        .prepare_lifecycle_source_work::<FullEvidence>(
            &request,
            &v3::context(),
            10,
            &mut NeverCrash,
        )
        .unwrap();
    journal
        .save_source_observation::<FullEvidence>(
            &source.work,
            &v3::context(),
            observation(source.work.requirement()),
            10,
            &mut NeverCrash,
        )
        .unwrap();
    journal
        .admit_lifecycle_full_capture::<FullEvidence>(
            &source.work,
            &v3::context(),
            &full_request(&source),
            10,
            &mut NeverCrash,
        )
        .unwrap()
}

fn release_parent_slot(journal: &mut ControllerJournal, parent: &SourceWorkRecord) {
    let ctx = journal
        .host_slot_context(parent.work.anchor.local.sandbox)
        .unwrap()
        .unwrap();
    journal
        .release_host_slot(ctx, |_| Ok(()), &mut NeverCrash)
        .unwrap();
}

fn assert_parent_terminal_blocked(
    journal: &ControllerJournal,
    parent_sandbox: core::SandboxId,
    destroy: &AcceptedLifecycleIntent,
) {
    assert!(matches!(
        journal.lifecycle_material_retirement_questions(parent_sandbox),
        Err(JournalError::UnresolvedAction)
    ));
    assert!(
        !journal
            .lifecycle_destroy_cleaned(destroy, &v3::context())
            .unwrap()
    );
    assert!(
        !checkpoint::material_retirement_pins_closed(
            &journal.journal.connection,
            &journal.world().unwrap(),
            parent_sandbox
        )
        .unwrap()
    );
    assert!(matches!(
        super::retirement::validate_terminal_sources(
            &journal.journal.connection,
            &journal.world().unwrap(),
            parent_sandbox
        ),
        Err(JournalError::UnresolvedAction)
    ));
}

#[test]
fn fork_pin_blocks_terminal_retirement_across_record_admit_prepare_and_reopen_then_unblocks() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db");
    let (mut journal, parent) = unloaded_resume_source(&path);
    let parent_sandbox = parent.work.anchor.local.sandbox;
    let destroy = destroy_parent(&mut journal, &parent, parent.work.request());

    // Parent is Destroyed & released, but not yet retired. Record child Fork-Create.
    let child_intent =
        fork_create_intent(&journal, &parent, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();

    // 1) Recorded-only (before admit) blocks parent retirement!
    assert_parent_terminal_blocked(&journal, parent_sandbox, &destroy);

    // 2) Admit child Fork-Create -> acquires durable pin (pinned = 1) and ForkLaunchTarget.
    let child_state = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap();
    let child_local = child_state.local.unwrap();
    let child_key = core::OperationKey {
        sandbox: child_local.sandbox,
        operation: child_local.operation,
    };
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));
    let launch = journal.lifecycle_launch_target(child_key).unwrap();
    let LifecycleLaunchTarget::Fork(target) = launch else {
        panic!("expected LifecycleLaunchTarget::Fork");
    };
    assert_eq!(target.parent_sandbox, parent_sandbox);
    assert_eq!(
        target.parent_session,
        parent.work.request().request.binding.session
    );
    assert_eq!(target.work_binding, parent.work.requirement().work_binding);
    assert_eq!(
        target.manifest_digest,
        saved_parent(&journal, &parent).captured_manifest().unwrap()
    );
    assert!(target.committed().branch_freeze().is_none());

    // Still blocked while admitted (before PrepareVm).
    assert_parent_terminal_blocked(&journal, parent_sandbox, &destroy);

    // 3) Mid-PrepareVm (Dispatched + Unknown receipt) + crash/reopen!
    let prepare = claim_until_prepare_vm(&mut journal, child_local.sandbox);
    journal
        .complete(
            &WorkReceipt::<FullEvidence> {
                identity: prepare.identity.clone(),
                outcome: WorkOutcome::Unknown {
                    reason: UnknownReason::ObservationUnavailable,
                    last_observation: None,
                },
            },
            &mut NeverCrash,
        )
        .unwrap();
    drop(journal);

    let mut journal = v3::open(&path);
    bootstrap(&mut journal);
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));
    assert_parent_terminal_blocked(&journal, parent_sandbox, &destroy);

    // 4) PrepareVm ObservedSuccess commits -> pinned becomes 0, ForkLaunchTarget stays readable!
    journal
        .complete(
            &WorkReceipt {
                identity: prepare.identity.clone(),
                outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                    resource: prepare.identity.resource.clone(),
                    command: prepare.command.command().clone(),
                }),
            },
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(0));
    assert_eq!(
        journal
            .world()
            .unwrap()
            .sandbox_record(child_local.sandbox)
            .unwrap()
            .phase,
        core::Phase::Starting
    );
    assert!(matches!(
        journal.lifecycle_launch_target(child_key).unwrap(),
        LifecycleLaunchTarget::Fork(_)
    ));

    // 5) Parent material retirement immediately becomes eligible and settles!
    settle_parent_retirement(&mut journal, parent_sandbox);

    // Child launch target STILL resolves cleanly after parent settlement!
    assert!(matches!(
        journal.lifecycle_launch_target(child_key).unwrap(),
        LifecycleLaunchTarget::Fork(_)
    ));

    // Child row persists until delete_child_row_tx during retirement.
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(0));
    let tx = journal.journal.connection.transaction().unwrap();
    fork_pins::delete_child_row_tx(&tx, &journal.namespace, child_local.sandbox).unwrap();
    tx.commit().unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), None);
}

#[test]
fn fork_pin_blocks_superseded_retirement_until_prepare_vm_succeeds() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db");
    let (mut journal, first, resume) = running_successor(&path);
    let parent_sandbox = first.work.anchor.local.sandbox;
    let second = capture_next_parent(&mut journal, &resume, 2);
    finish_full_component(&mut journal, &second);
    release_parent_slot(&mut journal, &second);

    // Without fork pin, first is superseded and eligible.
    assert_eq!(
        journal
            .lifecycle_material_retirement_questions(parent_sandbox)
            .unwrap()
            .len(),
        1
    );

    // Record fork child pointing to first capture -> Superseded blocked!
    let child_intent = fork_create_intent(&journal, &first, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();
    assert!(
        journal
            .lifecycle_material_retirement_questions(parent_sandbox)
            .unwrap()
            .is_empty()
    );

    // Admit fork child -> pinned = 1, still blocked!
    let child_state = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap();
    let child_local = child_state.local.unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));
    assert!(
        journal
            .lifecycle_material_retirement_questions(parent_sandbox)
            .unwrap()
            .is_empty()
    );

    // PrepareVm ObservedSuccess -> pinned = 0, Superseded immediately eligible!
    let prepare = claim_until_prepare_vm(&mut journal, child_local.sandbox);
    journal
        .complete(
            &WorkReceipt {
                identity: prepare.identity.clone(),
                outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                    resource: prepare.identity.resource.clone(),
                    command: prepare.command.command().clone(),
                }),
            },
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(0));
    let questions = journal
        .lifecycle_material_retirement_questions(parent_sandbox)
        .unwrap();
    assert_eq!(questions.len(), 1);
    assert_eq!(questions[0].source, first.work);
}

#[test]
fn abort_prepare_releases_fork_pin_and_unblocks_parent_retirement() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db");
    let (mut journal, parent) = unloaded_resume_source(&path);
    let parent_sandbox = parent.work.anchor.local.sandbox;
    destroy_parent(&mut journal, &parent, parent.work.request());

    let child_intent =
        fork_create_intent(&journal, &parent, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();
    let child_local = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap()
        .local
        .unwrap();

    // PrepareVm fails with partial: Some(_) -> stays pinned until AbortPrepare succeeds!
    let prepare = claim_until_prepare_vm(&mut journal, child_local.sandbox);
    journal
        .complete(
            &WorkReceipt::<FullEvidence> {
                identity: prepare.identity.clone(),
                outcome: WorkOutcome::DefinitiveFailure {
                    code: FailureCode::ExternalFailure,
                    retryable: true,
                    partial: Some(FullEvidence {
                        resource: prepare.identity.resource.clone(),
                        command: prepare.command.command().clone(),
                    }),
                },
            },
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));
    assert!(matches!(
        journal.lifecycle_material_retirement_questions(parent_sandbox),
        Err(JournalError::UnresolvedAction)
    ));

    // Destroy child while Starting -> AbortPrepare dispatched and completes.
    let mut destroy_child = child_intent.clone();
    destroy_child.accepted_version = 2;
    destroy_child.request.binding.expected = ExpectedSession::Version(1);
    destroy_child.request.binding.key.sequence = 11.try_into().unwrap();
    destroy_child.request.operation = LifecycleOperation::Destroy {};
    journal
        .record_lifecycle_intent(&destroy_child, &v3::context(), &mut NeverCrash)
        .unwrap();

    let abort = claim_until_abort_prepare(&mut journal, child_local.sandbox);
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));
    journal
        .complete(
            &WorkReceipt {
                identity: abort.identity.clone(),
                outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                    resource: abort.identity.resource.clone(),
                    command: abort.command.command().clone(),
                }),
            },
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(0));
    settle_parent_retirement(&mut journal, parent_sandbox);
}

#[test]
fn retryable_prepare_failure_keeps_pin_while_non_retryable_releases_pin() {
    // 1) Retryable failure (partial: None, retryable: true) keeps pin = 1.
    let dir1 = tempfile::tempdir().unwrap();
    let (mut journal, parent) = unloaded_resume_source(&dir1.path().join("db"));
    let child_intent =
        fork_create_intent(&journal, &parent, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();
    let child_local = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap()
        .local
        .unwrap();
    let prepare = claim_until_prepare_vm(&mut journal, child_local.sandbox);
    journal
        .complete(
            &WorkReceipt::<FullEvidence> {
                identity: prepare.identity.clone(),
                outcome: WorkOutcome::DefinitiveFailure {
                    code: FailureCode::ResourceUnavailable,
                    retryable: true,
                    partial: None,
                },
            },
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));

    // 2) Non-retryable failure (partial: None, retryable: false) releases pin = 0.
    let dir2 = tempfile::tempdir().unwrap();
    let (mut journal, parent) = unloaded_resume_source(&dir2.path().join("db"));
    let parent_sandbox = parent.work.anchor.local.sandbox;
    destroy_parent(&mut journal, &parent, parent.work.request());
    let child_intent =
        fork_create_intent(&journal, &parent, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();
    let child_local = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap()
        .local
        .unwrap();
    let prepare = claim_until_prepare_vm(&mut journal, child_local.sandbox);
    journal
        .complete(
            &WorkReceipt::<FullEvidence> {
                identity: prepare.identity.clone(),
                outcome: WorkOutcome::DefinitiveFailure {
                    code: FailureCode::PolicyRejected,
                    retryable: false,
                    partial: None,
                },
            },
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(0));
    settle_parent_retirement(&mut journal, parent_sandbox);
}

#[test]
fn cross_owner_fork_is_rejected_fail_closed_and_does_not_pin_parent() {
    let dir = tempfile::tempdir().unwrap();
    let (mut journal, parent) = unloaded_resume_source(&dir.path().join("db"));
    let parent_sandbox = parent.work.anchor.local.sandbox;
    destroy_parent(&mut journal, &parent, parent.work.request());

    let foreign_child = fork_create_intent(&journal, &parent, "account-beta", "session-b", 2, 1, 1);
    journal
        .record_lifecycle_intent(&foreign_child, &v3::context(), &mut NeverCrash)
        .unwrap();

    // Cross-owner pending Create must NOT pin parent's snapshot.
    assert_eq!(
        journal
            .lifecycle_material_retirement_questions(parent_sandbox)
            .unwrap()
            .len(),
        1
    );
    // Admission must fail closed with Conflict (NOT Capacity refusal).
    let err = journal
        .admit_lifecycle_create(
            &foreign_child,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap_err();
    assert!(matches!(
        err,
        AdmissionError::Journal(JournalError::Conflict)
    ));
    assert_eq!(
        journal
            .lifecycle_work_state(&foreign_child, &v3::context())
            .unwrap()
            .refusal,
        None
    );
}

#[test]
fn retiring_parent_refuses_new_fork_cleanly_and_blocks_direct_pin_acquire() {
    let dir = tempfile::tempdir().unwrap();
    let (mut journal, parent) = unloaded_resume_source(&dir.path().join("db"));
    let parent_sandbox = parent.work.anchor.local.sandbox;
    destroy_parent(&mut journal, &parent, parent.work.request());

    let question = journal
        .lifecycle_material_retirement_questions(parent_sandbox)
        .unwrap()
        .remove(0);
    journal
        .prepare_lifecycle_material_retirement(&question, b"parent retiring", &mut NeverCrash)
        .unwrap();

    // Fork arrives after parent entered Retiring.
    let child_intent =
        fork_create_intent(&journal, &parent, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();
    let refused = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap();
    assert_eq!(refused.refusal, Some(CreateRefusalReason::Capacity));
    assert_eq!(refused.local, None);
    assert_eq!(
        fork_pins::active_pins_for_parent_sandbox(
            &journal.journal.connection,
            &journal.namespace,
            parent_sandbox
        )
        .unwrap(),
        0
    );
}

#[test]
fn terminal_destruction_before_prepare_vm_releases_fork_pin() {
    let dir = tempfile::tempdir().unwrap();
    let (mut journal, parent) = unloaded_resume_source(&dir.path().join("db"));
    let parent_sandbox = parent.work.anchor.local.sandbox;
    destroy_parent(&mut journal, &parent, parent.work.request());

    let child_intent =
        fork_create_intent(&journal, &parent, "account-alpha", "session-b", 2, 1, 10);
    journal
        .record_lifecycle_intent(&child_intent, &v3::context(), &mut NeverCrash)
        .unwrap();
    let child_local = journal
        .admit_lifecycle_create(
            &child_intent,
            &v3::context(),
            child_admission(),
            &mut NeverCrash,
        )
        .unwrap()
        .local
        .unwrap();
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(1));

    // Destroy child immediately before PrepareVm is ever dispatched.
    let mut destroy_child = child_intent.clone();
    destroy_child.accepted_version = 2;
    destroy_child.request.binding.expected = ExpectedSession::Version(1);
    destroy_child.request.binding.key.sequence = 11.try_into().unwrap();
    destroy_child.request.operation = LifecycleOperation::Destroy {};
    journal
        .record_lifecycle_intent(&destroy_child, &v3::context(), &mut NeverCrash)
        .unwrap();
    for _ in 0..64 {
        match workflow::next_step(&journal.world().unwrap(), child_local.sandbox) {
            WorkflowStep::Apply(input) => {
                journal.apply(*input, &mut NeverCrash).unwrap();
            }
            WorkflowStep::Claim => {
                let action = journal
                    .claim_next(Some(child_local.sandbox), &mut NeverCrash)
                    .unwrap()
                    .unwrap();
                journal
                    .complete(
                        &WorkReceipt {
                            identity: action.identity.clone(),
                            outcome: WorkOutcome::ObservedSuccess(FullEvidence {
                                resource: action.identity.resource.clone(),
                                command: action.command.command().clone(),
                            }),
                        },
                        &mut NeverCrash,
                    )
                    .unwrap();
            }
            WorkflowStep::Complete => break,
            other => panic!("unexpected child destroy step: {other:?}"),
        }
    }
    assert_eq!(pin_flag(&journal, child_local.sandbox), Some(0));
    settle_parent_retirement(&mut journal, parent_sandbox);
}
