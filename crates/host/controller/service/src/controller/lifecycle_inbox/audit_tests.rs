use super::*;
use crate::{NeverCrash, controller::lifecycle_inbox::tests as fixture};
use sandproof_protocol::lifecycle::{
    AuthenticatedCenterContext, LifecycleWindowClose, TerminalLifecycleObservation, TerminalStatus,
};

fn context() -> AuthenticatedCenterContext {
    let create = fixture::create("alpha", "session-a");
    AuthenticatedCenterContext::from_verified_peer_registration(
        create.center,
        create.request.binding.node,
    )
}
fn terminal(journal: &mut ControllerJournal) -> LifecycleWindowClose {
    let create = fixture::create("alpha", "session-a");
    journal
        .record_lifecycle_intent(&create, &context(), &mut NeverCrash)
        .unwrap();
    let destroy = fixture::destroy(&create);
    journal
        .record_lifecycle_intent(&destroy, &context(), &mut NeverCrash)
        .unwrap();
    LifecycleWindowClose {
        terminal: TerminalLifecycleObservation {
            request: destroy,
            status: TerminalStatus::Cleaned,
        },
    }
}

#[test]
fn terminal_intent_does_not_invent_confirmation_and_projection_does_not_write() {
    let dir = tempfile::tempdir().unwrap();
    let mut journal = fixture::initialize(&dir.path().join("db"));
    let close = terminal(&mut journal);
    let expected = journal.lifecycle_inbox_configuration().unwrap().unwrap();
    let changes = journal.journal.connection.total_changes();
    let view = snapshot(
        &journal.journal.connection,
        &journal.world().unwrap(),
        &expected,
    )
    .unwrap();
    assert_eq!(view.operations.len(), 2);
    assert!(
        view.operations
            .iter()
            .all(|operation| operation.terminal && operation.confirmed_terminal.is_none())
    );
    let current = view
        .operations
        .iter()
        .find(|operation| operation.current)
        .unwrap();
    assert_eq!(current.binding, close.terminal.request.request.binding);
    assert_eq!(
        serde_json::to_value(current).unwrap()["confirmed_terminal"],
        serde_json::Value::Null
    );
    assert_eq!(journal.journal.connection.total_changes(), changes);
    assert!(journal.world().unwrap().sandbox_records().is_empty());
}

#[test]
fn only_current_operation_exports_the_original_exact_confirmation_then_recent_retired_stamp() {
    let dir = tempfile::tempdir().unwrap();
    let mut journal = fixture::initialize(&dir.path().join("db"));
    let close = terminal(&mut journal);
    journal
        .confirm_lifecycle_terminal(&close.terminal, &context(), &mut NeverCrash)
        .unwrap();
    let expected = journal.lifecycle_inbox_configuration().unwrap().unwrap();
    let changes = journal.journal.connection.total_changes();
    let view = snapshot(
        &journal.journal.connection,
        &journal.world().unwrap(),
        &expected,
    )
    .unwrap();
    for operation in &view.operations {
        if operation.current {
            assert_eq!(operation.confirmed_terminal.as_ref(), Some(&close.terminal));
            assert_eq!(operation.binding, close.terminal.request.request.binding);
            assert_eq!(
                operation.accepted_version,
                close.terminal.request.accepted_version
            );
        } else {
            assert!(operation.confirmed_terminal.is_none());
        }
    }
    let json = serde_json::to_string(&view).unwrap();
    assert!(
        !json.contains("options") && !json.contains("env_vars") && !json.contains("credential")
    );
    assert_eq!(journal.journal.connection.total_changes(), changes);
    journal
        .close_lifecycle_window(&close, &context(), &mut NeverCrash)
        .unwrap();
    let retired = snapshot(
        &journal.journal.connection,
        &journal.world().unwrap(),
        &expected,
    )
    .unwrap();
    assert!(retired.operations.is_empty());
    assert_eq!(
        retired.retention_lanes[0].last_retired.as_ref(),
        Some(&close.terminal)
    );
}

#[test]
fn corrupt_cached_confirmation_cannot_be_exported_as_a_cleaned_result() {
    use sha2::{Digest, Sha256};
    let dir = tempfile::tempdir().unwrap();
    let mut journal = fixture::initialize(&dir.path().join("db"));
    let close = terminal(&mut journal);
    journal
        .confirm_lifecycle_terminal(&close.terminal, &context(), &mut NeverCrash)
        .unwrap();
    let expected = journal.lifecycle_inbox_configuration().unwrap().unwrap();
    let world = journal.world().unwrap();
    let mut inbox = codec::load(&journal.journal.connection).unwrap().unwrap();
    inbox.sessions[0]
        .confirmed_terminal
        .as_mut()
        .unwrap()
        .request
        .accepted_version = 99;
    let bytes = serde_json::to_vec(&inbox).unwrap();
    journal
        .journal
        .connection
        .execute(
            "UPDATE controller_lifecycle_inbox SET state_json=?1,sha256=?2 WHERE id=1",
            rusqlite::params![bytes, Sha256::digest(&bytes).as_slice()],
        )
        .unwrap();
    assert!(matches!(
        snapshot(&journal.journal.connection, &world, &expected),
        Err(JournalError::CorruptStore)
    ));
}

#[test]
fn lifecycle_running_idle_policies_tracks_pending_completed_and_filtered_sessions() {
    use super::super::super::tests_support::lifecycle_application as app_fixture;
    use app_fixture::fixture::{State, TestEpoch};
    use sandproof_protocol::lifecycle::{IdlePolicy, SessionId, TimeoutAction};
    use std::sync::{Arc, Mutex};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db");
    let state = Arc::new(Mutex::new(State {
        epoch: TestEpoch::Matching,
        ..State::default()
    }));
    let app = app_fixture::application(&path, state, true);
    let mut create = app_fixture::request();
    let node = create.request.binding.node.clone();
    let policy = IdlePolicy {
        idle_timeout_ms: 5_000,
        on_timeout: TimeoutAction::Pause,
        auto_resume: true,
    };
    if let LifecycleOperation::Create { create: body, .. } = &mut create.request.operation {
        let mut options: crate::CreateOptions = serde_json::from_slice(&body.options).unwrap();
        options.idle_policy = Some(policy);
        body.options = serde_json::to_vec(&options).unwrap();
    }
    app.record_lifecycle_intent(&create, &app_fixture::context())
        .unwrap();
    // Before the sandbox reaches Running, it is not returned as an idle candidate.
    assert!(
        app.lifecycle_running_idle_policies(&node)
            .unwrap()
            .is_empty()
    );

    // Foreign node is rejected with Conflict.
    let mut foreign_node = node.clone();
    foreign_node.node_id = "other-node".try_into().unwrap();
    assert!(app.lifecycle_running_idle_policies(&foreign_node).is_err());

    app.establish_lifecycle_host_epoch().unwrap();
    let _local = app
        .advance_lifecycle_create_with_verification(
            &create,
            &app_fixture::context(),
            Some(app_fixture::fixture::template()),
            app_fixture::fixture::compute(),
            None,
        )
        .unwrap()
        .local
        .unwrap();
    let policies = app.lifecycle_running_idle_policies(&node).unwrap();
    assert_eq!(policies.len(), 1);
    assert_eq!(policies[0].session, create.request.binding.session);
    assert_eq!(policies[0].policy, policy);
    assert!(!policies[0].has_pending_intent);
    assert!(policies[0].phase_is_running);
    assert!(policies[0].generation >= 1);

    // Recording a pending Renew sets has_pending_intent = true.
    let mut renew = create.clone();
    renew.accepted_version = 2;
    renew.request.binding.expected = sandproof_protocol::lifecycle::ExpectedSession::Version(1);
    renew.request.binding.key.sequence = 2.try_into().unwrap();
    renew.request.operation = LifecycleOperation::Renew {
        incarnation: 101.try_into().unwrap(),
        end_at_ms: 200_000,
        extend_only: true,
    };
    app.record_lifecycle_intent(&renew, &app_fixture::context())
        .unwrap();
    let pending = app.lifecycle_running_idle_policies(&node).unwrap();
    assert_eq!(pending.len(), 1);
    assert!(pending[0].has_pending_intent);

    // Applying the Renew clears has_pending_intent back to false.
    let _ = app
        .apply_lifecycle_renew(&renew, &app_fixture::context())
        .unwrap();
    let cleared = app.lifecycle_running_idle_policies(&node).unwrap();
    assert_eq!(cleared.len(), 1);
    assert!(!cleared[0].has_pending_intent);

    // A Running session with idle_timeout_ms = 0 is filtered out.
    let mut disabled = app_fixture::request();
    disabled.request.binding.session = SessionId::try_from("session-disabled").unwrap();
    disabled.request.binding.key.sequence = 3.try_into().unwrap();
    disabled.retention.slot = 2;
    if let LifecycleOperation::Create { create: body, .. } = &mut disabled.request.operation {
        let mut disabled_options: crate::CreateOptions =
            serde_json::from_slice(&body.options).unwrap();
        disabled_options.idle_policy = Some(IdlePolicy {
            idle_timeout_ms: 0,
            on_timeout: TimeoutAction::Pause,
            auto_resume: false,
        });
        body.options = serde_json::to_vec(&disabled_options).unwrap();
    }
    app.record_lifecycle_intent(&disabled, &app_fixture::context())
        .unwrap();
    let _ = app
        .advance_lifecycle_create_with_verification(
            &disabled,
            &app_fixture::context(),
            Some(app_fixture::fixture::template()),
            app_fixture::fixture::compute(),
            None,
        )
        .unwrap();
    let after_disabled = app.lifecycle_running_idle_policies(&node).unwrap();
    assert_eq!(after_disabled.len(), 1);
    assert_eq!(after_disabled[0].session, create.request.binding.session);
}
