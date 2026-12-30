use super::super::{
    config::{NativeSettings, application_config},
    test_support::{resolve, settings},
};
use super::*;
use sandbox_controller_core::maintenance::slots::{HostBinding, HostSlotId};
use sandproof_controller_service::WorkerTransportError;
use sandproof_controller_service::application::host_slot_requires_launch_options;
use sandproof_node::HostObservation;
use std::{fs, path::PathBuf};

struct CredentialScratch(PathBuf);

impl Drop for CredentialScratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn credential_scratch() -> CredentialScratch {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = std::env::temp_dir().join(format!(
        "sandproof-credential-restart-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir(&directory).unwrap();
    CredentialScratch(directory)
}

fn context(vm: u64, previous: Option<u64>) -> HostSlotContext {
    HostSlotContext {
        position: HostSlotId(0),
        expected_previous: previous.map(core::VmId),
        binding: HostBinding {
            owner: core::TenantId(1),
            sandbox: core::SandboxId(vm),
            generation: 1,
            vm: core::VmId(vm),
            network: core::NetSlotId(vm),
        },
    }
}

fn audit(
    durable: &[(HostSlotContext, HostSlotPhase)],
    observed: &[(HostSlotContext, HostSlotPhase)],
) -> Result<(), Box<dyn Error>> {
    audit_host_slot_contexts(durable, observed, |_| true)
}

fn finish_admitted_create<E, W>(
    journal: &mut ControllerJournal,
    sandbox: core::SandboxId,
    id: core::OperationId,
    worker: &mut W,
) -> Result<core::World, sandproof_controller_service::JournalError>
where
    E: sandproof_controller_service::HostEvidence
        + serde::Serialize
        + serde::de::DeserializeOwned
        + PartialEq,
    W: FnMut(
        &WorkAction<core::EffectId>,
    ) -> Result<sandproof_protocol::WorkReceipt<E>, WorkerTransportError>,
{
    use sandproof_controller_service::{DispatchResult, JournalError, NeverCrash};
    let world = journal.world()?;
    let current = world
        .sandbox_record(sandbox)
        .filter(|row| !row.terminal)
        .and_then(|row| row.current_operation)
        .ok_or(JournalError::UnsupportedInput)?;
    if current.id != id || current.kind != core::OperationKind::Create {
        return Err(JournalError::UnsupportedInput);
    }
    loop {
        let world = journal.world()?;
        match core::workflow::next_step(&world, sandbox) {
            core::workflow::WorkflowStep::Apply(input) => {
                journal.apply(*input, &mut NeverCrash)?;
            }
            core::workflow::WorkflowStep::Claim => {
                match journal.dispatch_next_for(sandbox, worker, &mut NeverCrash)? {
                    DispatchResult::ReceiptRecorded(_) => {}
                    DispatchResult::NoReadyAction | DispatchResult::OutcomeUnknown { .. } => {
                        return Err(JournalError::UnresolvedAction);
                    }
                }
            }
            core::workflow::WorkflowStep::PublishRunning => {
                let next = journal
                    .apply(
                        core::ControllerInput::Publication(core::PublicationInput::Running(
                            sandbox,
                        )),
                        &mut NeverCrash,
                    )?
                    .next;
                if next
                    .sandbox_record(sandbox)
                    .is_some_and(|row| row.phase == core::Phase::Destroyed)
                {
                    return Err(JournalError::OperationFailed);
                }
                return Ok(next);
            }
            core::workflow::WorkflowStep::Complete => {
                let next = journal.world()?;
                if next
                    .sandbox_record(sandbox)
                    .is_some_and(|row| row.phase == core::Phase::Destroyed)
                {
                    return Err(JournalError::OperationFailed);
                }
                return Ok(next);
            }
            core::workflow::WorkflowStep::Blocked => return Err(JournalError::UnresolvedAction),
        }
    }
}

fn kill<E, W>(
    journal: &mut ControllerJournal,
    request: core::KillRequest,
    worker: &mut W,
) -> Result<core::World, sandproof_controller_service::JournalError>
where
    E: sandproof_controller_service::HostEvidence
        + serde::Serialize
        + serde::de::DeserializeOwned
        + PartialEq,
    W: FnMut(
        &WorkAction<core::EffectId>,
    ) -> Result<sandproof_protocol::WorkReceipt<E>, WorkerTransportError>,
{
    use sandproof_controller_service::{NeverCrash, finish_accepted_kill};
    let sandbox = request.sandbox;
    let id = request.operation;
    journal.apply(
        core::ControllerInput::Request(core::Request::Kill(request)),
        &mut NeverCrash,
    )?;
    finish_accepted_kill(journal, sandbox, id, worker)
}

#[test]
fn startup_reopens_only_terminal_fence_without_any_launch_dispatch() {
    use sandproof_controller_service::NeverCrash;
    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = std::env::temp_dir().join(format!(
        "sandproof-cancel-binding-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir(&directory).unwrap();
    let scratch = Scratch(directory);
    let config: NativeSettings = serde_json::from_value(settings()).unwrap();
    let bounded = resolve(settings());
    for claimed_opening_fence in [false, true] {
        let database = scratch.0.join(format!("{claimed_opening_fence}.db"));
        let mut journal = ControllerJournal::open_complete(
            &database,
            &config.namespace,
            bounded.clone(),
            config.maintenance.clone().unwrap(),
            0,
        )
        .unwrap();
        journal
            .admit_create(
                core::CreateRequest {
                    actor: core::Actor::Tenant(core::TenantId(1)),
                    owner: core::TenantId(1),
                    sandbox: core::SandboxId(1),
                    workspace: core::FsId(1),
                    file_policy: core::FilePolicyRef {
                        digest: core::PolicyDigest(1),
                    },
                    policy: core::NetworkPolicy::DenyAll,
                    operation: core::OperationId(1),
                },
                0,
                60,
                1024,
                application_config(&config, 1024).unwrap().limits,
                &mut NeverCrash,
            )
            .unwrap();
        if claimed_opening_fence {
            assert!(matches!(
                journal
                    .dispatch_next::<HostObservation, _>(
                        &mut |_| Err(WorkerTransportError::ConnectionLost),
                        &mut NeverCrash
                    )
                    .unwrap(),
                sandproof_controller_service::DispatchResult::OutcomeUnknown { .. }
            ));
        }
        assert!(
            kill::<HostObservation, _>(
                &mut journal,
                core::KillRequest {
                    actor: core::Actor::Tenant(core::TenantId(1)),
                    sandbox: core::SandboxId(1),
                    operation: core::OperationId(2),
                },
                &mut |_| Err(WorkerTransportError::ConnectionLost)
            )
            .is_err()
        );
        drop(journal);
        let journal = ControllerJournal::open_complete(
            &database,
            &config.namespace,
            bounded.clone(),
            config.maintenance.clone().unwrap(),
            1,
        )
        .unwrap();
        let world = journal.world().unwrap();
        let durable = journal.host_slot_inventory().unwrap();
        assert_eq!(durable.len(), 1);
        let audit = audit_host_slot_contexts(&durable, &[], |context| {
            can_install_host_slot_binding(&world, context.binding.sandbox)
        });
        assert_eq!(audit.is_ok(), !claimed_opening_fence);
        assert_eq!(journal.next_sandbox_id().unwrap().0, 2);
        let record = world.sandbox_record(core::SandboxId(1)).unwrap();
        assert!(record.current_vm.is_none());
        if !claimed_opening_fence {
            assert!(record.terminal);
            assert_eq!(record.phase, core::Phase::Revoking);
        }
    }
}

#[test]
fn startup_never_reconstructs_a_binding_after_host_work_was_claimed() {
    use HostSlotPhase::{Free, Occupied};
    let first = context(0, None);
    let second = context(1, Some(0));
    assert!(audit_host_slot_contexts(&[(first, Occupied)], &[], |_| false).is_err());
    assert!(audit_host_slot_contexts(&[(second, Occupied)], &[(first, Free)], |_| false).is_err());
    assert!(
        audit_host_slot_contexts(&[(second, Occupied)], &[(second, Occupied)], |_| false).is_ok()
    );
}

#[test]
fn startup_accepts_only_precise_bind_and_release_transaction_lag() {
    use HostSlotPhase::{Free, Occupied, Releasing};
    let first = context(0, None);
    assert!(audit(&[(first, Occupied)], &[]).is_ok());
    for phase in [Occupied, Releasing, Free] {
        assert!(audit(&[(first, phase)], &[(first, phase)]).is_ok());
    }
    for phase in [Occupied, Releasing, Free] {
        assert!(audit(&[(first, Releasing)], &[(first, phase)]).is_ok());
    }
    let second = context(1, Some(0));
    assert!(audit(&[(second, Occupied)], &[(first, Free)]).is_ok());
    assert!(audit(&[(second, Occupied)], &[]).is_err());
    assert!(audit(&[(second, Occupied)], &[(first, Occupied)]).is_err());
    assert!(audit(&[(second, Occupied)], &[(first, Releasing)]).is_err());
    assert!(audit(&[(second, Free)], &[(second, Releasing)]).is_err());
    assert!(audit(&[(second, Free)], &[]).is_err());
    assert!(audit(&[(second, Releasing)], &[]).is_err());
    assert!(audit(&[(second, Occupied)], &[(second, Releasing)]).is_err());
    assert!(audit(&[], &[(first, Free)]).is_err());
}

#[test]
fn startup_rejects_context_corruption_duplicates_and_stale_rebinding() {
    use HostSlotPhase::{Free, Occupied, Releasing};
    let old = context(1, None);
    let fresh = context(2, Some(1));
    for altered in [
        HostSlotContext {
            expected_previous: Some(core::VmId(99)),
            ..fresh
        },
        HostSlotContext {
            binding: HostBinding {
                owner: core::TenantId(2),
                ..fresh.binding
            },
            ..fresh
        },
        HostSlotContext {
            binding: HostBinding {
                network: core::NetSlotId(99),
                ..fresh.binding
            },
            ..fresh
        },
    ] {
        for phase in [Occupied, Releasing, Free] {
            assert!(audit(&[(fresh, phase)], &[(altered, phase)]).is_err());
        }
    }
    assert!(audit(&[(context(0, Some(1)), Occupied)], &[(old, Free)]).is_err());
    assert!(audit(&[(context(1, Some(1)), Occupied)], &[(old, Free)]).is_err());
    assert!(audit(&[(fresh, Occupied)], &[(fresh, Occupied); 2]).is_err());
    assert!(audit(&[(fresh, Occupied); 2], &[(fresh, Occupied)]).is_err());
    let same_vm = HostSlotContext {
        position: HostSlotId(1),
        ..fresh
    };
    assert!(audit(&[(fresh, Occupied), (same_vm, Occupied)], &[]).is_err());
}

#[test]
fn startup_only_isolates_typed_leaf_faults_with_the_original_generation() {
    for fault in [
        CredentialFault::Missing,
        CredentialFault::Unreadable,
        CredentialFault::Malformed,
        CredentialFault::TokenHashMismatch,
        CredentialFault::OriginalDigestMismatch,
    ] {
        assert_eq!(
            audit_launch_credential_binding(
                Some((7, [3; 32])),
                7,
                || panic!("original registration must not fall back to launch permission"),
                |digest| {
                    assert_eq!(digest, &[3; 32]);
                    Ok(LaunchCredentialStatus::Unavailable(fault))
                },
            )
            .unwrap(),
            Some(fault)
        );
    }
    assert!(
        audit_launch_credential_binding(
            Some((7, [3; 32])),
            8,
            || panic!("generation corruption must not fall back"),
            |_| panic!("generation corruption must be rejected before credential inspection"),
        )
        .is_err()
    );
}

#[test]
fn startup_credential_exceptions_never_swallow_authority_errors_or_missing_bindings() {
    assert!(
        audit_launch_credential_binding(
            Some((7, [3; 32])),
            7,
            || panic!("has original registration"),
            |_| Err("untrusted parent or changed launch configuration".into()),
        )
        .is_err()
    );
    for readable in [
        Ok(false),
        Err("malformed credential without original index".into()),
    ] {
        assert!(
            audit_launch_credential_binding(
                None,
                7,
                || readable,
                |_| panic!("missing original index cannot permit a local exception"),
            )
            .is_err()
        );
    }
    assert_eq!(
        audit_launch_credential_binding(
            None,
            7,
            || Ok(true),
            |_| panic!("no original digest exists"),
        )
        .unwrap(),
        None
    );
}

#[test]
fn a_bad_target_does_not_turn_an_intact_peer_into_a_startup_failure() {
    let statuses = [
        LaunchCredentialStatus::Unavailable(CredentialFault::Malformed),
        LaunchCredentialStatus::Intact,
    ];
    let faults = statuses
        .into_iter()
        .map(|status| {
            audit_launch_credential_binding(
                Some((1, [9; 32])),
                1,
                || panic!("original registration already available"),
                |_| Ok(status),
            )
        })
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(faults, [Some(CredentialFault::Malformed), None]);
}

fn settings_with_result_graphs(sandboxes: u64) -> serde_json::Value {
    let mut value = settings();
    let operations = value["maintenance"]["max_operations_per_sandbox"]
        .as_u64()
        .unwrap();
    // Each admitted instance reserves its entire N=8 result graph, even while
    // its original Create is pending/unknown: two instances need 16, not 10.
    value["bounded_host"]["maintenance"]["max_retained_results"] =
        serde_json::json!(sandboxes * operations);
    value
}

#[test]
fn reopening_with_a_local_credential_fault_preserves_the_original_unknown_occupancy() {
    use sandproof_controller_service::NeverCrash;
    const SANDBOXES: u64 = 2;
    let directory = credential_scratch();
    let database = directory.0.join("controller.db");
    let value = settings_with_result_graphs(SANDBOXES);
    let config: NativeSettings = serde_json::from_value(value.clone()).unwrap();
    let bounded = resolve(value);
    let mut journal = ControllerJournal::open_complete(
        &database,
        &config.namespace,
        bounded.clone(),
        config.maintenance.clone().unwrap(),
        0,
    )
    .unwrap();
    for id in 1..=SANDBOXES {
        journal
            .admit_create(
                core::CreateRequest {
                    actor: core::Actor::Tenant(core::TenantId(1)),
                    owner: core::TenantId(1),
                    sandbox: core::SandboxId(id),
                    workspace: core::FsId(id),
                    file_policy: core::FilePolicyRef {
                        digest: core::PolicyDigest(1),
                    },
                    policy: core::NetworkPolicy::DenyAll,
                    operation: core::OperationId(id),
                },
                0,
                60,
                1024,
                application_config(&config, 1024).unwrap().limits,
                &mut NeverCrash,
            )
            .unwrap();
        journal
            .register_data_credential(
                core::SandboxId(id),
                1,
                [u8::try_from(id).unwrap(); 32],
                &mut NeverCrash,
            )
            .unwrap();
    }
    assert!(matches!(
        journal
            .dispatch_next::<HostObservation, _>(
                &mut |_| Err(WorkerTransportError::ConnectionLost),
                &mut NeverCrash,
            )
            .unwrap(),
        sandproof_controller_service::DispatchResult::OutcomeUnknown { .. }
    ));
    let before = journal.world().unwrap();
    let slots = journal.host_slot_inventory().unwrap();
    let unknown = journal.uncertain_actions().unwrap();
    drop(journal);
    let journal = ControllerJournal::open_complete(
        &database,
        &config.namespace,
        bounded,
        config.maintenance.clone().unwrap(),
        1,
    )
    .unwrap();
    for (id, status, fault) in [
        (
            1,
            LaunchCredentialStatus::Unavailable(CredentialFault::Missing),
            Some(CredentialFault::Missing),
        ),
        (2, LaunchCredentialStatus::Intact, None),
    ] {
        assert_eq!(
            audit_launch_credential_binding(
                journal
                    .original_data_credential(core::SandboxId(id))
                    .unwrap(),
                1,
                || panic!("original credential remains registered after restart"),
                |_| Ok(status),
            )
            .unwrap(),
            fault
        );
        assert_eq!(
            journal
                .original_data_credential(core::SandboxId(id))
                .unwrap(),
            Some((1, [u8::try_from(id).unwrap(); 32]))
        );
    }
    assert_eq!(journal.world().unwrap(), before);
    assert_eq!(journal.host_slot_inventory().unwrap(), slots);
    assert_eq!(journal.uncertain_actions().unwrap(), unknown);
}

#[test]
#[allow(clippy::too_many_lines, reason = "end-to-end reopen regression test")]
fn startup_launch_options_includes_releasing_durable_slot_while_physical_is_occupied() {
    use HostSlotPhase::{Free, Occupied, Releasing};
    use sandproof_controller_service::{HostEvidence, NeverCrash};
    use sandproof_protocol::{ResourceEvidence, ResourceRef, WorkOutcome, WorkReceipt};

    #[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    struct TestEvidence {
        resource: ResourceRef,
        command: core::Command,
    }
    impl ResourceEvidence for TestEvidence {
        fn resource(&self) -> &ResourceRef {
            &self.resource
        }
    }
    impl HostEvidence for TestEvidence {
        fn validates(&self, command: &core::Command) -> bool {
            &self.command == command
        }
    }
    let mut worker = |action: &WorkAction<core::EffectId>| -> Result<WorkReceipt<TestEvidence>, WorkerTransportError> {
        Ok(WorkReceipt {
            identity: action.identity.clone(),
            outcome: WorkOutcome::ObservedSuccess(TestEvidence {
                resource: action.identity.resource.clone(),
                command: action.command.command().clone(),
            }),
        })
    };

    // 1. Exhaustive truth table for pure guard `host_slot_requires_launch_options`.
    for durable in [Occupied, Releasing, Free] {
        for observed in [None, Some(Occupied), Some(Releasing), Some(Free)] {
            let expected =
                matches!(durable, Occupied | Releasing) && matches!(observed, Some(Occupied));
            assert_eq!(
                host_slot_requires_launch_options(durable, observed),
                expected,
                "durable={durable:?} observed={observed:?}"
            );
        }
    }

    // 2. Real SQLite reopen crash scenario: durable committed `Releasing` via
    //    `release_host_slot` (`BeginRelease`) before SIGKILL, while physical host
    //    slot is still `Occupied` (`t = 5.40 s` mid-pause crash window).
    let directory = credential_scratch();
    let database = directory.0.join("releasing-restart.db");
    let value = settings();
    let config: NativeSettings = serde_json::from_value(value.clone()).unwrap();
    let bounded = resolve(value);
    let sandbox = core::SandboxId(1);
    let slot_context = {
        let mut journal = ControllerJournal::open_complete(
            &database,
            &config.namespace,
            bounded.clone(),
            config.maintenance.clone().unwrap(),
            0,
        )
        .unwrap();
        journal
            .admit_create(
                core::CreateRequest {
                    actor: core::Actor::Tenant(core::TenantId(1)),
                    owner: core::TenantId(1),
                    sandbox,
                    workspace: core::FsId(1),
                    file_policy: core::FilePolicyRef {
                        digest: core::PolicyDigest(1),
                    },
                    policy: core::NetworkPolicy::DenyAll,
                    operation: core::OperationId(1),
                },
                0,
                60,
                1024,
                application_config(&config, 1024).unwrap().limits,
                &mut NeverCrash,
            )
            .unwrap();
        finish_admitted_create(&mut journal, sandbox, core::OperationId(1), &mut worker).unwrap();
        kill(
            &mut journal,
            core::KillRequest {
                actor: core::Actor::Tenant(core::TenantId(1)),
                sandbox,
                operation: core::OperationId(2),
            },
            &mut worker,
        )
        .unwrap();
        let (slot_context, phase) = journal.host_slot_inventory().unwrap()[0];
        assert_eq!(phase, Occupied);
        // Simulate SIGKILL right after durable `BeginRelease` commits and before
        // physical host-slot release finishes.
        assert!(
            journal
                .release_host_slot(
                    slot_context,
                    |_| Err(WorkerTransportError::ConnectionLost),
                    &mut NeverCrash,
                )
                .is_err()
        );
        slot_context
    };

    // Reopen fresh journal from disk and verify cold-start audit + launch options.
    let reopened = ControllerJournal::open_complete(
        &database,
        &config.namespace,
        bounded,
        config.maintenance.unwrap(),
        1,
    )
    .unwrap();
    let durable = reopened.host_slot_inventory().unwrap();
    assert_eq!(durable, vec![(slot_context, Releasing)]);

    let physical_occupied = vec![(slot_context, Occupied)];
    audit_host_slot_contexts(&durable, &physical_occupied, |_| false).unwrap();

    let launches = startup_launch_options(&durable, &physical_occupied, |id| {
        Ok(reopened.create_options(id)?)
    })
    .unwrap();
    assert_eq!(
        launches.len(),
        1,
        "(durable=Releasing, physical=Occupied) must supply launch options to inventory_with_launch_options"
    );
    let (launch_context, launch_options) = launches.get(&sandbox).unwrap();
    assert_eq!(*launch_context, slot_context);
    assert_eq!(*launch_options, reopened.create_options(sandbox).unwrap());

    // Once the physical host slot has moved to Releasing or Free, inventory_with
    // skips it via `retiring`, so startup_launch_options must omit it without
    // even querying create_options.
    for physical_phase in [Releasing, Free] {
        let observed = vec![(slot_context, physical_phase)];
        audit_host_slot_contexts(&durable, &observed, |_| false).unwrap();
        let launches = startup_launch_options(&durable, &observed, |_| {
            panic!("retired/free physical slot must not query create_options")
        })
        .unwrap();
        assert!(launches.is_empty());
    }
}

#[test]
fn startup_inventory_pure_decisions_cover_all_wal_lag_and_audit_branches() {
    use HostSlotPhase::{Free, Occupied, Releasing};
    let first = context(1, None);
    let second = context(2, Some(1));
    let other_pos = HostSlotContext {
        position: HostSlotId(1),
        ..second
    };

    // Uniqueness and ownership classifiers.
    assert_eq!(
        classify_slot_record_uniqueness(true, true),
        SlotRecordUniqueness::Unique
    );
    for (p, v) in [(false, true), (true, false), (false, false)] {
        assert_eq!(
            classify_slot_record_uniqueness(p, v),
            SlotRecordUniqueness::DuplicatePositionOrVmId
        );
    }
    assert_eq!(
        classify_observed_slot_ownership(true),
        ObservedSlotOwnership::MatchedDurable
    );
    assert_eq!(
        classify_observed_slot_ownership(false),
        ObservedSlotOwnership::OrphanObserved
    );

    // Context-pair admission across all 6 legal WAL lag pairs and rejections.
    assert_eq!(
        audit_host_slot_context_pair(first, Occupied, None, true),
        ContextPairAdmission::AdmitFreshInstall
    );
    assert_eq!(
        audit_host_slot_context_pair(first, Occupied, None, false),
        ContextPairAdmission::RejectInstallForbidden
    );
    assert_eq!(
        audit_host_slot_context_pair(second, Occupied, None, true),
        ContextPairAdmission::RejectBindingMismatch
    );
    assert_eq!(
        audit_host_slot_context_pair(second, Occupied, Some((first, Free)), true),
        ContextPairAdmission::AdmitRebindAfterFree
    );
    assert_eq!(
        audit_host_slot_context_pair(other_pos, Occupied, Some((first, Free)), true),
        ContextPairAdmission::RejectBindingMismatch
    );
    assert_eq!(
        audit_host_slot_context_pair(context(1, Some(1)), Occupied, Some((first, Free)), true),
        ContextPairAdmission::RejectNonMonotoneVmId
    );
    assert_eq!(
        audit_host_slot_context_pair(second, Occupied, Some((first, Free)), false),
        ContextPairAdmission::RejectInstallForbidden
    );
    assert_eq!(
        audit_host_slot_context_pair(first, Occupied, Some((first, Occupied)), false),
        ContextPairAdmission::AdmitExactMatch
    );
    assert_eq!(
        audit_host_slot_context_pair(first, Releasing, Some((first, Occupied)), false),
        ContextPairAdmission::AdmitReleaseLagOccupied
    );
    for retiring in [Releasing, Free] {
        assert_eq!(
            audit_host_slot_context_pair(first, Releasing, Some((first, retiring)), false),
            ContextPairAdmission::AdmitReleaseLagRetiring
        );
    }
    assert_eq!(
        audit_host_slot_context_pair(first, Free, Some((first, Free)), false),
        ContextPairAdmission::AdmitFreeTombstone
    );
    for (dp, op) in [
        (Occupied, Some(Releasing)),
        (Releasing, None),
        (Free, None),
        (Free, Some(Occupied)),
        (Free, Some(Releasing)),
    ] {
        assert_eq!(
            audit_host_slot_context_pair(first, dp, op.map(|p| (first, p)), true),
            ContextPairAdmission::RejectInvalidPhaseLag
        );
    }

    // Launch-option action agrees with `host_slot_requires_launch_options` everywhere.
    for durable in [Occupied, Releasing, Free] {
        for observed in [None, Some(Occupied), Some(Releasing), Some(Free)] {
            let expected = if host_slot_requires_launch_options(durable, observed) {
                StartupSlotLaunchAction::IncludeLaunchOptions
            } else {
                StartupSlotLaunchAction::SkipSlot
            };
            assert_eq!(startup_slot_launch_action(durable, observed), expected);
        }
    }
}

fn base_observed_slot_audit_input() -> ObservedSlotAuditInput {
    ObservedSlotAuditInput {
        sandbox_phase: core::Phase::Running,
        helper_pending: false,
        prepare_flags: ObservedPrepareFlags {
            aborted_unlaunched: false,
            failed_prepare_reclaimed: false,
        },
        claim_present: false,
        process_state: ObservedProcessState::Stopped,
        resources: ObservedPhysicalResources {
            has_network: false,
            has_disk: false,
            has_cgroup: false,
        },
        uncertain_prepare: UncertainPrepareStatus::NotQueried,
        vm_record: Some(ObservedVmRecordAudit {
            identity_matches: true,
            reclaimed: false,
        }),
        network_record: Some(ObservedNetworkRecordAudit {
            identity_matches: true,
            reclaimed: false,
        }),
    }
}

#[test]
fn audit_observed_slot_state_covers_all_audit_and_lazy_query_branches() {
    let base = base_observed_slot_audit_input();
    assert_eq!(
        audit_observed_slot_state(base),
        ObservedSlotAuditAction::Accept
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            helper_pending: true,
            process_state: ObservedProcessState::LiveOrUnknown,
            sandbox_phase: core::Phase::Destroyed,
            ..base
        }),
        ObservedSlotAuditAction::AcceptHelperPending
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            prepare_flags: ObservedPrepareFlags {
                aborted_unlaunched: true,
                failed_prepare_reclaimed: false,
            },
            process_state: ObservedProcessState::Stopped,
            ..base
        }),
        ObservedSlotAuditAction::RejectFailedPrepareResidue
    );
    let claim_missing_proc = ObservedSlotAuditInput {
        claim_present: true,
        process_state: ObservedProcessState::Absent,
        ..base
    };
    assert_eq!(
        audit_observed_slot_state(claim_missing_proc),
        ObservedSlotAuditAction::RequireCurrentUncertainPrepare
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            uncertain_prepare: UncertainPrepareStatus::Matched,
            ..claim_missing_proc
        }),
        ObservedSlotAuditAction::Accept
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            uncertain_prepare: UncertainPrepareStatus::Absent,
            ..claim_missing_proc
        }),
        ObservedSlotAuditAction::RejectClaimWithoutProcess
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            sandbox_phase: core::Phase::Destroyed,
            ..claim_missing_proc
        }),
        ObservedSlotAuditAction::RejectClaimWithoutProcess
    );
}

#[test]
fn audit_observed_slot_state_covers_vm_network_and_destroyed_branches() {
    let base = base_observed_slot_audit_input();
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            vm_record: Some(ObservedVmRecordAudit {
                identity_matches: false,
                reclaimed: false,
            }),
            ..base
        }),
        ObservedSlotAuditAction::RejectVmIdentityMismatch
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            vm_record: Some(ObservedVmRecordAudit {
                identity_matches: true,
                reclaimed: true,
            }),
            resources: ObservedPhysicalResources {
                has_disk: true,
                ..base.resources
            },
            ..base
        }),
        ObservedSlotAuditAction::RejectReclaimedVmResidue
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            network_record: Some(ObservedNetworkRecordAudit {
                identity_matches: false,
                reclaimed: false,
            }),
            ..base
        }),
        ObservedSlotAuditAction::RejectNetworkIdentityMismatch
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            network_record: Some(ObservedNetworkRecordAudit {
                identity_matches: true,
                reclaimed: true,
            }),
            resources: ObservedPhysicalResources {
                has_network: true,
                ..base.resources
            },
            ..base
        }),
        ObservedSlotAuditAction::RejectReclaimedNetworkResidue
    );
    assert_eq!(
        audit_observed_slot_state(ObservedSlotAuditInput {
            sandbox_phase: core::Phase::Destroyed,
            process_state: ObservedProcessState::LiveOrUnknown,
            ..base
        }),
        ObservedSlotAuditAction::RejectDestroyedLiveVm
    );
}

#[test]
#[allow(clippy::too_many_lines, reason = "end-to-end H-1 cold-boot audit test")]
fn h1_staging_record_unlaunched_crash_survives_audit_host_slot() {
    use sandproof_controller_service::{DispatchResult, HostEvidence, NeverCrash};
    use sandproof_protocol::{ResourceEvidence, ResourceRef, TenantId, WorkOutcome, WorkReceipt};
    use std::os::unix::fs::PermissionsExt;

    #[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    struct FenceOk {
        resource: ResourceRef,
        command: core::Command,
    }
    impl ResourceEvidence for FenceOk {
        fn resource(&self) -> &ResourceRef {
            &self.resource
        }
    }
    impl HostEvidence for FenceOk {
        fn validates(&self, command: &core::Command) -> bool {
            &self.command == command
        }
    }

    let scratch = credential_scratch();
    let database = scratch.0.join("h1-restart.db");
    let value = settings();
    let config: NativeSettings = serde_json::from_value(value.clone()).unwrap();
    let bounded = resolve(value);
    let mut journal = ControllerJournal::open_complete(
        &database,
        &config.namespace,
        bounded.clone(),
        config.maintenance.clone().unwrap(),
        0,
    )
    .unwrap();
    journal
        .admit_create(
            core::CreateRequest {
                actor: core::Actor::Tenant(core::TenantId(1)),
                owner: core::TenantId(1),
                sandbox: core::SandboxId(1),
                workspace: core::FsId(1),
                file_policy: core::FilePolicyRef {
                    digest: core::PolicyDigest(1),
                },
                policy: core::NetworkPolicy::DenyAll,
                operation: core::OperationId(1),
            },
            0,
            60,
            1024,
            application_config(&config, 1024).unwrap().limits,
            &mut NeverCrash,
        )
        .unwrap();
    // Complete opening fence, schedule PrepareVm, then simulate SIGKILL during
    // PrepareVm (leaving `.staging-record.json` without `record.json`).
    assert!(matches!(
        journal
            .dispatch_next::<FenceOk, _>(
                &mut |action| {
                    assert!(matches!(
                        action.command.command(),
                        core::Command::InstallFence { .. }
                    ));
                    Ok(WorkReceipt {
                        identity: action.identity.clone(),
                        outcome: WorkOutcome::ObservedSuccess(FenceOk {
                            resource: action.identity.resource.clone(),
                            command: action.command.command().clone(),
                        }),
                    })
                },
                &mut NeverCrash,
            )
            .unwrap(),
        DispatchResult::ReceiptRecorded(_)
    ));
    let (slot_ctx, _) = journal.host_slot_inventory().unwrap()[0];
    journal
        .apply(
            core::ControllerInput::Scheduler(core::SchedulerInput::DispatchPrepare(
                core::SandboxId(1),
                slot_ctx.binding.vm,
                slot_ctx.binding.network,
            )),
            &mut NeverCrash,
        )
        .unwrap();
    assert!(matches!(
        journal
            .dispatch_next::<FenceOk, _>(
                &mut |action| {
                    assert!(matches!(
                        action.command.command(),
                        core::Command::PrepareVm { .. }
                    ));
                    Err(WorkerTransportError::ConnectionLost)
                },
                &mut NeverCrash,
            )
            .unwrap(),
        DispatchResult::OutcomeUnknown { .. }
    ));
    drop(journal);

    let journal = ControllerJournal::open_complete(
        &database,
        &config.namespace,
        bounded,
        config.maintenance.unwrap(),
        1,
    )
    .unwrap();
    let world = journal.world().unwrap();
    let uncertain = journal.uncertain_actions().unwrap();
    let (slot_ctx, _) = journal.host_slot_inventory().unwrap()[0];

    let vm_name = format!("vm-{}-{}", config.namespace, slot_ctx.binding.vm.0);
    let claim_dir = scratch.0.join("claims").join(&vm_name);
    fs::create_dir_all(&claim_dir).unwrap();
    fs::set_permissions(&claim_dir, fs::Permissions::from_mode(0o700)).unwrap();
    let staging = claim_dir.join(".staging-record.json");
    fs::write(&staging, b"{\"partial\":true}").unwrap();
    fs::set_permissions(&staging, fs::Permissions::from_mode(0o600)).unwrap();
    assert_eq!(
        sandbox_runtime::read_unlaunched_prepare_intent_prewarm_shell_id(&claim_dir, &vm_name)
            .unwrap(),
        None
    );

    let observed = ObservedSlot {
        owner: TenantId::try_from("tenant-1").unwrap(),
        sandbox: slot_ctx.binding.sandbox,
        generation: slot_ctx.binding.generation,
        vm: slot_ctx.binding.vm,
        slot: slot_ctx.binding.network,
        claim_present: true,
        helper_pending: false,
        aborted_unlaunched: false,
        failed_prepare_reclaimed: false,
        process: None,
        network_inode: None,
        disk_inode: None,
        cgroup_inode: Some(77),
    };
    assert!(audit_host_slot(&journal, &world, &uncertain, &observed).is_ok());
    // Without the matched uncertain PrepareVm, the same claim MUST fail closed.
    assert!(audit_host_slot(&journal, &world, &[], &observed).is_err());
}

#[test]
#[allow(
    clippy::too_many_lines,
    reason = "end-to-end H-2 prewarm handoff reclaim test"
)]
fn h2_unlaunched_prepare_intent_prewarm_handoff_survives_reclaim() {
    use sandproof_node::{
        PrewarmPool, PrewarmSlotState, PrewarmStartupAction,
        decide_prewarm_startup_action_with_intent,
    };
    use std::collections::BTreeSet;
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    let scratch = credential_scratch();
    let ns = "0123456789abcdef";
    let shell_id = format!("{}{ns}-7", sandproof_node::PREWARM_PREFIX);
    let vm_name = format!("vm-{ns}-1");
    let chroot = scratch.0.join("chroot");
    let claim_dir = chroot.join(".claims").join(&vm_name);
    let prewarm_root = chroot.join(".prewarm");
    let shell_dir = prewarm_root.join(&shell_id);
    fs::create_dir_all(&claim_dir).unwrap();
    fs::create_dir_all(&shell_dir).unwrap();
    fs::set_permissions(&chroot, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&prewarm_root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&shell_dir, fs::Permissions::from_mode(0o700)).unwrap();

    let intent_path = claim_dir.join("prepare-intent.json");
    let intent_json = serde_json::json!({
        "version": 1,
        "resource_id": vm_name,
        "host_slot": null,
        "jail": {
            "version": 1,
            "resource_id": vm_name,
            "host_slot": null,
            "vm_uid": 60001,
            "vm_gid": 60001,
            "parent": {
                "device": 1,
                "inode": 42,
                "birth_seconds": 1,
                "birth_nanoseconds": 0
            }
        },
        "private_netns": true,
        "prewarm_shell_id": shell_id
    });
    fs::write(&intent_path, serde_json::to_vec(&intent_json).unwrap()).unwrap();
    fs::set_permissions(&intent_path, fs::Permissions::from_mode(0o600)).unwrap();

    assert_eq!(
        sandbox_runtime::read_unlaunched_prepare_intent_prewarm_shell_id(&claim_dir, &vm_name)
            .unwrap()
            .as_deref(),
        Some(shell_id.as_str())
    );
    assert_eq!(
        decide_prewarm_startup_action_with_intent(true, false, true, true),
        PrewarmStartupAction::ReclaimUnboundPrewarmed
    );
    assert_eq!(
        decide_prewarm_startup_action_with_intent(true, true, true, true),
        PrewarmStartupAction::RejectAmbiguousResource
    );

    // Wrong mode on prepare-intent.json must fail closed.
    fs::set_permissions(&intent_path, fs::Permissions::from_mode(0o644)).unwrap();
    assert!(
        sandbox_runtime::read_unlaunched_prepare_intent_prewarm_shell_id(&claim_dir, &vm_name)
            .is_err()
    );
    fs::set_permissions(&intent_path, fs::Permissions::from_mode(0o600)).unwrap();

    // Real /run/netns + /run/<trusted-root> + PrewarmPool::reclaim_unbound_prewarm_shells when root.
    if fs::metadata("/proc/self").unwrap().uid() == 0 {
        struct RootH2Guard {
            dir: PathBuf,
            netns: String,
        }
        impl Drop for RootH2Guard {
            fn drop(&mut self) {
                let _ = std::process::Command::new("/usr/bin/ip")
                    .args(["netns", "delete", &self.netns])
                    .status();
                let _ = fs::remove_dir_all(&self.dir);
            }
        }
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root_shell_id = format!(
            "{}{ns}-{}",
            sandproof_node::PREWARM_PREFIX,
            std::process::id()
        );
        let root_dir = PathBuf::from(format!(
            "/run/sandproof-test-h2-{}-{nonce}",
            std::process::id()
        ));
        let root_guard = RootH2Guard {
            dir: root_dir.clone(),
            netns: root_shell_id.clone(),
        };
        let status = std::process::Command::new("/usr/bin/ip")
            .args(["netns", "add", &root_shell_id])
            .status()
            .unwrap();
        assert!(status.success(), "ip netns add failed");
        let root_claim_dir = root_dir.join(".claims").join(&vm_name);
        let root_prewarm = root_dir.join(".prewarm");
        let root_shell_dir = root_prewarm.join(&root_shell_id);
        fs::create_dir_all(&root_claim_dir).unwrap();
        fs::create_dir_all(&root_shell_dir).unwrap();
        for dir in [&root_dir, &root_prewarm, &root_shell_dir] {
            fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).unwrap();
        }
        let mut root_intent_json = intent_json;
        root_intent_json["prewarm_shell_id"] = serde_json::json!(root_shell_id);
        let root_intent_path = root_claim_dir.join("prepare-intent.json");
        fs::write(
            &root_intent_path,
            serde_json::to_vec(&root_intent_json).unwrap(),
        )
        .unwrap();
        fs::set_permissions(&root_intent_path, fs::Permissions::from_mode(0o600)).unwrap();

        let netns_path = PathBuf::from("/run/netns").join(&root_shell_id);
        let meta_info = fs::symlink_metadata(&netns_path).unwrap();
        let meta_path = root_shell_dir.join("meta.json");
        let meta_json = serde_json::json!({
            "shell_id": root_shell_id,
            "netns_name": root_shell_id,
            "netns_inode": meta_info.ino(),
            "netns_device": meta_info.dev(),
            "pool_epoch": 1,
            "host_boot_id": "boot-h2",
            "ever_bound_to_tenant": true,
            "state": PrewarmSlotState::Claimed
        });
        fs::write(&meta_path, serde_json::to_vec(&meta_json).unwrap()).unwrap();
        fs::set_permissions(&meta_path, fs::Permissions::from_mode(0o600)).unwrap();
        let pool = PrewarmPool::new(
            ns.to_owned(),
            root_dir,
            2,
            sandproof_node::MAX_PREWARM_POOL_SIZE,
            1,
            "boot-h2".to_owned(),
        );
        let active_ids = BTreeSet::from([(meta_info.dev(), meta_info.ino())]);
        assert!(
            pool.reclaim_unbound_prewarm_shells(&BTreeSet::new(), &active_ids)
                .is_err()
        );
        let reclaimed = pool
            .reclaim_unbound_prewarm_shells(&BTreeSet::new(), &BTreeSet::new())
            .unwrap();
        assert_eq!(reclaimed, 1);
        assert!(!netns_path.exists());
        assert!(!root_shell_dir.exists());
        drop(root_guard);
    }
}

/// Top-level cold-boot integration test invoking `audit_host_inventory(&node, &journal)`.
/// Requires root on a Linux host with real trusted `/run` and KVM worker layout.
#[test]
#[ignore = "requires root Linux host layout for LinuxWorker::new"]
fn cold_boot_audit_host_inventory_accepts_clean_initialized_host() {
    let config_path = std::env::var_os("SANDPROOF_TEST_HOST_CONFIG")
        .expect("SANDPROOF_TEST_HOST_CONFIG must point to a root-owned host config");
    let raw = fs::read(config_path).unwrap();
    let native: NativeSettings = serde_json::from_slice(&raw).unwrap();
    let contract = super::super::config::DeploymentContract::validate(&native).unwrap();
    let node_config = super::super::config::node_configuration(&native, contract.bounded.clone());
    let journal = super::super::preflight::open_journal(
        native.database.clone(),
        &native.namespace,
        &contract,
    )
    .unwrap();
    let node = LinuxWorker::new(node_config).unwrap();
    audit_host_inventory(&node, &journal).unwrap();
}
