use super::*;
use sandproof_center_service::checkpoint::CheckpointPlan;
use sandproof_protocol::checkpoint::host::WHOLE_ROOT_SCOPE;

fn scoped_save(
    expected: &TargetPrecondition,
    sequence: u64,
    scope: &str,
    id: &str,
) -> (Request, Allocation, CheckpointId) {
    let (request, mut proposal, checkpoint) = save(expected, sequence, id);
    let Allocation::Save {
        scope: proposed, ..
    } = &mut proposal
    else {
        unreachable!();
    };
    *proposed = scope.try_into().unwrap();
    (request, proposal, checkpoint)
}

fn adopted(plan: CheckpointPlan) -> CheckpointReceipt {
    CheckpointReceipt {
        plan,
        disposition: HostDisposition::Adopted {
            manifest: digest(5),
            adoption: digest(11),
            reserved_bytes: 100,
            physical_parents: Vec::new(),
        },
    }
}

fn attach_without_expected_material(
    fixture: &Engine,
    proxy: &reply_loss::ReplyLoss,
    limit: usize,
) -> SharedBusinessAuthority {
    let (ledger, _) = RedisLedger::open(
        engine::endpoint(proxy.address),
        Engine::config(limit),
        fixture.lease(),
    )
    .unwrap();
    let mut original =
        CenterAuthority::<BusinessEnvelope<RegistryMetadata>>::attach(ledger).unwrap();
    original
        .decide(|old| {
            let mut stored = serde_json::to_value(old).unwrap();
            stored["metadata"]["checkpoints"]["records"][0]["expected_whole_root"] =
                serde_json::Value::Null;
            Ok((serde_json::from_value(stored).unwrap(), ()))
        })
        .unwrap();
    SharedBusinessAuthority::new(original)
}

#[test]
fn non_whole_root_scopes_are_rejected_and_unverified_material_cannot_publish() {
    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let (authority, limit, owner, expected) = running(&fixture, &proxy);
    for legacy_or_unknown in [
        "workspace",
        "training-workspace",
        "training-workspace-v1",
        "whole-root-v1",
        "whole-root",
    ] {
        let (request, rejected, _) = scoped_save(&expected, 1, legacy_or_unknown, "scope-test");
        assert_eq!(
            authority.accept_checkpoint_operation(&owner, &request, rejected, NOW),
            Err(PortError::Conflict)
        );
        assert_eq!(
            authority.query_checkpoint_operation(&owner, request.window, request.sequence, NOW),
            Err(PortError::NotFound)
        );
    }

    let (request, proposal, checkpoint) = scoped_save(&expected, 1, WHOLE_ROOT_SCOPE, "scope-test");
    let accepted = authority
        .accept_checkpoint_operation(&owner, &request, proposal, NOW)
        .unwrap();
    let plan = authority
        .claim_checkpoint_dispatch(&accepted.operation)
        .unwrap();
    // An adoption receipt without whole_root_material must be rejected even for WHOLE_ROOT_SCOPE.
    let receipt = adopted(plan);
    assert_eq!(
        authority.observe_checkpoint_operation(&receipt.plan.host, &receipt, NOW),
        Err(PortError::Conflict)
    );
    assert_eq!(
        authority.query_checkpoint(&owner, &checkpoint, NOW),
        Err(PortError::NotFound)
    );
    assert_eq!(
        authority
            .query_checkpoint_operation(&owner, request.window, request.sequence, NOW)
            .unwrap()
            .outcome,
        Outcome::Reconciling {}
    );
    drop(authority);

    // A record stripped of expected_whole_root cannot claim or publish.
    let authority = attach_without_expected_material(&fixture, &proxy, limit);
    assert_eq!(
        authority.observe_checkpoint_operation(&receipt.plan.host, &receipt, NOW),
        Err(PortError::Conflict)
    );
    assert_eq!(
        authority.query_checkpoint(&owner, &checkpoint, NOW),
        Err(PortError::NotFound)
    );
}

#[test]
fn unverified_save_missing_expected_material_cannot_claim_dispatch() {
    let fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let (authority, limit, owner, expected) = running(&fixture, &proxy);
    let (request, proposal, _) = scoped_save(&expected, 1, WHOLE_ROOT_SCOPE, "old-unclaimed");
    let accepted = authority
        .accept_checkpoint_operation(&owner, &request, proposal, NOW)
        .unwrap();
    drop(authority);

    let authority = attach_without_expected_material(&fixture, &proxy, limit);
    assert_eq!(
        authority
            .claim_checkpoint_dispatch(&accepted.operation)
            .unwrap_err(),
        PortError::Conflict
    );
    assert_eq!(
        authority
            .checkpoint_reconciliation(&accepted.operation)
            .unwrap_err(),
        PortError::NotFound
    );
}

fn assert_foreign_save_identity_rejected(
    authority: &SharedBusinessAuthority,
    plan: &CheckpointPlan,
) {
    let mut wrong = plan.clone();
    wrong.template_revision = "other-r2".try_into().unwrap();
    assert_eq!(
        observe_whole_root_save(
            authority,
            &wrong.host.clone(),
            wrong,
            WholeRootSaveEvidence {
                manifest: digest(5),
                adoption: digest(11),
                reserved_bytes: 100,
                physical_parents: Vec::new(),
            },
            NOW,
        ),
        Err(PortError::Conflict)
    );
    wrong = plan.clone();
    let Action::Checkpoint {
        expected: wrong_target,
        ..
    } = &mut wrong.request.action
    else {
        unreachable!();
    };
    wrong_target.execution.generation = 2.try_into().unwrap();
    assert_eq!(
        observe_whole_root_save(
            authority,
            &wrong.host.clone(),
            wrong,
            WholeRootSaveEvidence {
                manifest: digest(5),
                adoption: digest(11),
                reserved_bytes: 100,
                physical_parents: Vec::new(),
            },
            NOW,
        ),
        Err(PortError::Conflict)
    );
}

#[test]
fn lost_save_confirmation_and_restart_keep_original_whole_root_restore_identity() {
    use sandproof_protocol::checkpoint::Completion;
    let mut fixture = Engine::new();
    let proxy = reply_loss::ReplyLoss::new(fixture.address);
    let (authority, limit, owner, expected) = running(&fixture, &proxy);
    let (request, proposal, checkpoint) =
        scoped_save(&expected, 1, WHOLE_ROOT_SCOPE, "whole-root-b");
    let accepted = authority
        .accept_checkpoint_operation(&owner, &request, proposal, NOW)
        .unwrap();
    let plan = authority
        .claim_checkpoint_dispatch(&accepted.operation)
        .unwrap();
    assert_foreign_save_identity_rejected(&authority, &plan);
    proxy.lose_after(0);
    assert_eq!(
        observe_whole_root_save(
            &authority,
            &plan.host.clone(),
            plan.clone(),
            WholeRootSaveEvidence {
                manifest: digest(5),
                adoption: digest(11),
                reserved_bytes: 100,
                physical_parents: Vec::new(),
            },
            NOW,
        ),
        Err(PortError::OutcomeUnknown)
    );
    assert_eq!(
        authority.query_checkpoint(&owner, &checkpoint, NOW),
        Err(PortError::OutcomeUnknown)
    );
    drop(authority);
    fixture.stop();
    fixture.start();
    let (ledger, _) = RedisLedger::open(
        engine::endpoint(proxy.address),
        Engine::config(limit),
        fixture.lease(),
    )
    .unwrap();
    let authority = SharedBusinessAuthority::new(CenterAuthority::attach(ledger).unwrap());

    let (_, replay_proposal, _) = scoped_save(&expected, 1, WHOLE_ROOT_SCOPE, "whole-root-b");
    assert_eq!(
        authority.accept_checkpoint_operation(&owner, &request, replay_proposal, NOW),
        Ok(accepted)
    );
    let saved = authority
        .query_checkpoint(&owner, &checkpoint, NOW)
        .unwrap();
    assert_eq!(saved.scope.as_str(), WHOLE_ROOT_SCOPE);
    assert_eq!(saved.template_revision.as_str(), "base-r1");
    assert_eq!(
        authority
            .query_checkpoint_operation(&owner, request.window, request.sequence, NOW)
            .unwrap()
            .outcome,
        Outcome::Ready {
            completion: Completion::Saved { checkpoint: saved }
        }
    );
    let restore = Request {
        sequence: 2.try_into().unwrap(),
        action: Action::Restore {
            expected: expected.clone(),
            checkpoint: checkpoint.clone(),
        },
        ..request
    };
    let replacement = TargetExecution {
        generation: 2.try_into().unwrap(),
        ..expected.execution
    };
    let accepted = authority
        .accept_checkpoint_operation(
            &owner,
            &restore,
            Allocation::Restore {
                execution: replacement,
            },
            NOW,
        )
        .unwrap();
    let reader = authority
        .claim_checkpoint_dispatch(&accepted.operation)
        .unwrap();
    assert_eq!(reader.template_revision, plan.template_revision);
    assert_eq!(
        (reader.input_manifest, reader.input_adoption),
        (Some(digest(5)), Some(digest(11)))
    );
    assert!(
        authority
            .checkpoint_has_pending_readers(&owner, &checkpoint)
            .unwrap()
    );
}
