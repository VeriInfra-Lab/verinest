//! Deterministic crash-injection matrix for cross-layer Mode 2 -> Mode 1 winner
//! promotion with real `SQLite` WAL close/reopen, SHA-256 `PromoteDiffManifest`
//! verification, and pure admission/entry-decision guard coverage.
#[allow(
    dead_code,
    reason = "shared original application fixture serves several executables"
)]
#[path = "support/lifecycle_application.rs"]
mod local;

use local::fixture::{State, TestHost};
use sandbox_controller_core::promote::{
    PromoteRecord, PromoteRecoveryAction, PromoteState, promote_winner_recoverable,
};
use sandproof_controller_service::PromoteBindingMetadata;
use sandproof_controller_service::application::{ApplicationError, ControllerApplication};
use sandproof_protocol::lifecycle::{
    MAX_PROMOTE_DIFF_BYTES, PROMOTE_DIFF_FORMAT_VERSION, PromoteDiffEntryDecision,
    PromoteDiffManifest, PromoteDiffOp, PromoteRequestAdmission, decide_promote_diff_entry,
    inspect_promote_diff_path, validate_public_promote_request,
};
use sha2::{Digest, Sha256};
use std::{
    path::Path,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
};

const GOLDEN_CANONICAL_LEN: usize = 141;
const GOLDEN_CANONICAL_SHA256: [u8; 32] = [
    0xdd, 0x40, 0xf3, 0xe5, 0x81, 0x9b, 0x97, 0xd6, 0x82, 0x8e, 0xab, 0xf3, 0xb0, 0xf1, 0x29, 0x68,
    0x3b, 0x2b, 0xe5, 0xa9, 0x23, 0x9a, 0x2d, 0x00, 0xdc, 0x87, 0x60, 0x7a, 0xc2, 0x1a, 0xfd, 0xc0,
];

fn fresh_app(db_path: &Path) -> ControllerApplication<TestHost> {
    let state = Arc::new(Mutex::new(State::default()));
    local::application(db_path, state, true)
}

fn reopen_app(db_path: &Path) -> ControllerApplication<TestHost> {
    let state = Arc::new(Mutex::new(State::default()));
    local::application(db_path, state, false)
}

fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let digest = Sha256::digest(data);
    let mut out = [0_u8; 32];
    out.copy_from_slice(&digest);
    out
}

fn sample_diff_manifest() -> PromoteDiffManifest {
    PromoteDiffManifest {
        format_version: PROMOTE_DIFF_FORMAT_VERSION,
        ops: vec![
            PromoteDiffOp::CreateDir {
                path: "app".to_owned(),
                mode: 0o755,
            },
            PromoteDiffOp::UpsertFile {
                path: "app/hello.txt".to_owned(),
                mode: 0o644,
                sha256: sha256_bytes(b"hello\n"),
                bytes: b"hello\n".to_vec(),
            },
            PromoteDiffOp::DeletePath {
                path: "app/old.txt".to_owned(),
            },
        ],
    }
}

fn sample_manifest_digest_and_bytes() -> (PromoteDiffManifest, [u8; 32], u64) {
    let manifest = sample_diff_manifest();
    let canonical = manifest.canonical_bytes();
    assert_eq!(canonical.len(), GOLDEN_CANONICAL_LEN);
    let digest = sha256_bytes(&canonical);
    assert_eq!(digest, GOLDEN_CANONICAL_SHA256);
    let payload_bytes = manifest.payload_bytes().unwrap();
    (manifest, digest, payload_bytes)
}

fn check_public_admission(
    winner_branch_id: u64,
    winner_snapshot_id: u64,
    expected_accepted_version: u64,
    diff_bytes: u64,
    max_diff_bytes: u64,
    expected_version_matches: bool,
) -> Result<(), &'static str> {
    match validate_public_promote_request(
        winner_branch_id,
        winner_snapshot_id,
        expected_accepted_version,
        diff_bytes,
        max_diff_bytes,
        expected_version_matches,
    ) {
        PromoteRequestAdmission::Admit => Ok(()),
        PromoteRequestAdmission::RejectInvalidWinner => Err("invalid_winner"),
        PromoteRequestAdmission::RejectInvalidVersion => Err("invalid_version"),
        PromoteRequestAdmission::RejectDiffTooLarge => Err("diff_too_large"),
        PromoteRequestAdmission::RejectVersionMismatch => Err("version_mismatch"),
    }
}

fn assert_zero_loss_invariant(rec: PromoteRecord) {
    assert!(
        promote_winner_recoverable(rec),
        "crash zero-loss invariant violated: {rec:?}"
    );
}

fn assert_premature_commit_and_delete_rejected(
    app: &ControllerApplication<TestHost>,
    key: &str,
    mode1_version: u64,
    digest: [u8; 32],
    payload_bytes: u64,
    delete_calls: &AtomicUsize,
) {
    assert_eq!(
        app.promote_commit_verified_mode1(key, mode1_version, digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        app.promote_delete_mode2_winner(key, |_| {
            delete_calls.fetch_add(1, Ordering::SeqCst);
            Ok::<(), ()>(())
        }),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        app.promote_settle_with_metadata(key, |_| {
            delete_calls.fetch_add(1, Ordering::SeqCst);
            Ok::<(), ()>(())
        }),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(delete_calls.load(Ordering::SeqCst), 0);
}

fn assert_altered_metadata_rejected_at_pin(
    app: &ControllerApplication<TestHost>,
    key: &str,
    branch_id: u64,
    snapshot_id: u64,
    digest: [u8; 32],
    payload_bytes: u64,
) {
    let mut altered_digest = digest;
    altered_digest[0] ^= 0xff;
    assert_eq!(
        app.promote_pin_winner_with_digest(
            key,
            branch_id,
            snapshot_id,
            altered_digest,
            payload_bytes,
        ),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        app.promote_pin_winner_with_digest(key, branch_id, snapshot_id, digest, payload_bytes + 1,),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        app.promote_begin_mode1_apply_checked(key, altered_digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        app.promote_begin_mode1_apply_checked(key, digest, payload_bytes + 1),
        Err(ApplicationError::Conflict)
    );
}

#[allow(clippy::too_many_arguments)]
fn complete_mark_commit_and_settle(
    app: &ControllerApplication<TestHost>,
    key: &str,
    branch_id: u64,
    snapshot_id: u64,
    mode1_version: u64,
    digest: [u8; 32],
    payload_bytes: u64,
    delete_calls: &AtomicUsize,
) {
    let (marked, marked_meta) = app
        .promote_mark_diff_applied(key, digest, payload_bytes)
        .unwrap();
    assert_eq!(marked.state, PromoteState::Mode1Applying);
    assert!(marked_meta.diff_applied);

    let (committed, commit_meta) = app
        .promote_commit_verified_mode1(key, mode1_version, digest, payload_bytes)
        .unwrap();
    assert_eq!(committed.state, PromoteState::Mode1Committed);
    assert!(committed.mode1_durable);
    assert!(committed.winner_pinned_mode2);
    assert_eq!(committed.mode1_commit_version, mode1_version);
    assert!(commit_meta.diff_applied);
    assert_zero_loss_invariant(committed);

    let expected_calls = delete_calls.load(Ordering::SeqCst) + 1;
    let (settled, settle_meta) = app
        .promote_settle_with_metadata(key, |pinned_rec| {
            assert_eq!(pinned_rec.winner_branch_id, branch_id);
            assert_eq!(pinned_rec.winner_snapshot_id, snapshot_id);
            delete_calls.fetch_add(1, Ordering::SeqCst);
            Ok::<(), ()>(())
        })
        .unwrap();
    assert_eq!(settled.state, PromoteState::Settled);
    assert!(settled.mode1_durable);
    assert!(!settled.winner_pinned_mode2);
    assert_eq!(settled.mode1_commit_version, mode1_version);
    assert_eq!(delete_calls.load(Ordering::SeqCst), expected_calls);
    assert_eq!(
        settle_meta,
        Some(PromoteBindingMetadata {
            diff_digest: digest,
            diff_bytes: payload_bytes,
            diff_applied: true,
        })
    );
    assert_zero_loss_invariant(settled);
}

#[test]
fn after_promote_pin_winner() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("promote-pin.db");
    let key = "sess-promote-pin:1:1";

    let (_manifest, digest, payload_bytes) = sample_manifest_digest_and_bytes();
    check_public_admission(101, 202, 1, payload_bytes, MAX_PROMOTE_DIFF_BYTES, true).unwrap();

    let app = fresh_app(&db);
    let (pinned, pin_meta) = app
        .promote_pin_winner_with_digest(key, 101, 202, digest, payload_bytes)
        .unwrap();
    assert_eq!(pinned.state, PromoteState::WinnerPinned);
    assert!(pinned.winner_pinned_mode2);
    assert!(!pinned.mode1_durable);
    assert_eq!(
        pin_meta,
        PromoteBindingMetadata {
            diff_digest: digest,
            diff_bytes: payload_bytes,
            diff_applied: false,
        }
    );
    assert_zero_loss_invariant(pinned);
    drop(app); // Simulate crash right after pinning winner.

    let reopened = reopen_app(&db);
    let (rec, action) = reopened.promote_recover_after_crash(key).unwrap();
    assert_eq!(rec.state, PromoteState::WinnerPinned);
    assert_eq!(action, PromoteRecoveryAction::ResumeMode1Apply);
    assert_zero_loss_invariant(rec);
    assert_eq!(
        reopened.promote_record_with_metadata(key).unwrap(),
        (rec, Some(pin_meta))
    );

    let delete_calls = AtomicUsize::new(0);
    assert_premature_commit_and_delete_rejected(
        &reopened,
        key,
        12,
        digest,
        payload_bytes,
        &delete_calls,
    );
    assert_altered_metadata_rejected_at_pin(&reopened, key, 101, 202, digest, payload_bytes);

    let (applying, apply_meta) = reopened
        .promote_begin_mode1_apply_checked(key, digest, payload_bytes)
        .unwrap();
    assert_eq!(applying.state, PromoteState::Mode1Applying);
    assert!(!apply_meta.diff_applied);

    complete_mark_commit_and_settle(
        &reopened,
        key,
        101,
        202,
        12,
        digest,
        payload_bytes,
        &delete_calls,
    );
}

#[test]
fn mid_promote_mode1_apply() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("promote-mid-apply.db");
    let key = "sess-promote-apply:1:2";

    let (_manifest, digest, payload_bytes) = sample_manifest_digest_and_bytes();

    let app = fresh_app(&db);
    app.promote_pin_winner_with_digest(key, 303, 404, digest, payload_bytes)
        .unwrap();
    let (applying, apply_meta) = app
        .promote_begin_mode1_apply_checked(key, digest, payload_bytes)
        .unwrap();
    assert_eq!(applying.state, PromoteState::Mode1Applying);
    assert!(!apply_meta.diff_applied);
    drop(app); // Simulate crash mid Mode 1 apply before diff_applied is persisted.

    let reopened = reopen_app(&db);
    let (rec, action) = reopened.promote_recover_after_crash(key).unwrap();
    assert_eq!(rec.state, PromoteState::Mode1Applying);
    assert_eq!(action, PromoteRecoveryAction::ResumeMode1Apply);
    assert!(rec.winner_pinned_mode2);
    assert!(!rec.mode1_durable);
    assert_zero_loss_invariant(rec);

    let (loaded_rec, loaded_meta) = reopened.promote_record_with_metadata(key).unwrap();
    assert_eq!(loaded_rec, rec);
    assert_eq!(
        loaded_meta,
        Some(PromoteBindingMetadata {
            diff_digest: digest,
            diff_bytes: payload_bytes,
            diff_applied: false,
        })
    );

    let delete_calls = AtomicUsize::new(0);
    assert_premature_commit_and_delete_rejected(
        &reopened,
        key,
        15,
        digest,
        payload_bytes,
        &delete_calls,
    );

    let mut altered_digest = digest;
    altered_digest[31] ^= 0xff;
    assert_eq!(
        reopened.promote_pin_winner_with_digest(key, 303, 404, altered_digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        reopened.promote_pin_winner_with_digest(key, 303, 404, digest, payload_bytes + 1),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        reopened.promote_mark_diff_applied(key, altered_digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
    assert_eq!(
        reopened.promote_mark_diff_applied(key, digest, payload_bytes + 1),
        Err(ApplicationError::Conflict)
    );

    // Pinning again once in Mode1Applying must be rejected (InvalidState -> Conflict);
    // recovery resumes Mode1Applying via promote_begin_mode1_apply_checked without
    // losing diff_applied == false.
    assert_eq!(
        reopened.promote_pin_winner_with_digest(key, 303, 404, digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
    let (resumed_apply, resumed_meta) = reopened
        .promote_begin_mode1_apply_checked(key, digest, payload_bytes)
        .unwrap();
    assert_eq!(resumed_apply.state, PromoteState::Mode1Applying);
    assert!(!resumed_meta.diff_applied);

    complete_mark_commit_and_settle(
        &reopened,
        key,
        303,
        404,
        15,
        digest,
        payload_bytes,
        &delete_calls,
    );
}

#[test]
fn after_promote_mode1_commit() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("promote-commit.db");
    let key = "sess-promote-commit:1:3";

    let (_manifest, digest, payload_bytes) = sample_manifest_digest_and_bytes();

    let app = fresh_app(&db);
    app.promote_pin_winner_with_digest(key, 505, 606, digest, payload_bytes)
        .unwrap();
    app.promote_begin_mode1_apply_checked(key, digest, payload_bytes)
        .unwrap();
    app.promote_mark_diff_applied(key, digest, payload_bytes)
        .unwrap();
    let (committed, commit_meta) = app
        .promote_commit_verified_mode1(key, 17, digest, payload_bytes)
        .unwrap();
    assert_eq!(committed.state, PromoteState::Mode1Committed);
    assert_eq!(committed.mode1_commit_version, 17);
    assert!(committed.mode1_durable);
    assert!(committed.winner_pinned_mode2);
    assert!(commit_meta.diff_applied);
    drop(app); // Crash BEFORE Mode 2 winner delete.

    let reopened = reopen_app(&db);
    let (rec, action) = reopened.promote_recover_after_crash(key).unwrap();
    assert_eq!(rec.state, PromoteState::Mode1Committed);
    assert_eq!(action, PromoteRecoveryAction::ResumeDeleteMode2Winner);
    assert!(rec.mode1_durable);
    assert!(rec.winner_pinned_mode2);
    assert_eq!(rec.mode1_commit_version, 17);
    assert_zero_loss_invariant(rec);

    let (loaded_rec, loaded_meta) = reopened.promote_record_with_metadata(key).unwrap();
    assert_eq!(loaded_rec, rec);
    assert_eq!(
        loaded_meta,
        Some(PromoteBindingMetadata {
            diff_digest: digest,
            diff_bytes: payload_bytes,
            diff_applied: true,
        })
    );

    let delete_calls = AtomicUsize::new(0);
    let (settled, settle_meta) = reopened
        .promote_settle_with_metadata(key, |winner| {
            assert_eq!(winner.winner_branch_id, 505);
            assert_eq!(winner.winner_snapshot_id, 606);
            delete_calls.fetch_add(1, Ordering::SeqCst);
            Ok::<(), ()>(())
        })
        .unwrap();
    assert_eq!(settled.state, PromoteState::Settled);
    assert!(settled.mode1_durable);
    assert!(!settled.winner_pinned_mode2);
    assert_eq!(settled.mode1_commit_version, 17);
    assert_eq!(delete_calls.load(Ordering::SeqCst), 1);
    assert_eq!(settle_meta, loaded_meta);
    assert_zero_loss_invariant(settled);
}

#[test]
fn replay_after_settled_never_double_deletes() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("promote-settled.db");
    let key = "sess-promote-settled:1:4";

    let (_manifest, digest, payload_bytes) = sample_manifest_digest_and_bytes();

    let app = fresh_app(&db);
    app.promote_pin_winner_with_digest(key, 707, 808, digest, payload_bytes)
        .unwrap();
    app.promote_begin_mode1_apply_checked(key, digest, payload_bytes)
        .unwrap();
    app.promote_mark_diff_applied(key, digest, payload_bytes)
        .unwrap();
    app.promote_commit_verified_mode1(key, 19, digest, payload_bytes)
        .unwrap();

    let delete_calls = AtomicUsize::new(0);
    let (settled, settle_meta) = app
        .promote_settle_with_metadata(key, |_| {
            delete_calls.fetch_add(1, Ordering::SeqCst);
            Ok::<(), ()>(())
        })
        .unwrap();
    assert_eq!(settled.state, PromoteState::Settled);
    assert_eq!(delete_calls.load(Ordering::SeqCst), 1);
    assert!(settle_meta.unwrap().diff_applied);
    drop(app);

    let reopened = reopen_app(&db);
    let (rec, action) = reopened.promote_recover_after_crash(key).unwrap();
    assert_eq!(rec.state, PromoteState::Settled);
    assert_eq!(action, PromoteRecoveryAction::AlreadySettled);
    assert!(rec.mode1_durable);
    assert!(!rec.winner_pinned_mode2);
    assert_zero_loss_invariant(rec);

    let (replayed, replayed_meta) = reopened
        .promote_settle_with_metadata(key, |_| {
            delete_calls.fetch_add(1, Ordering::SeqCst);
            Ok::<(), ()>(())
        })
        .unwrap();
    assert_eq!(replayed, rec);
    assert_eq!(replayed_meta, settle_meta);
    assert_eq!(delete_calls.load(Ordering::SeqCst), 1);

    // Further pin/commit attempts after Settled are rejected cleanly.
    assert_eq!(
        reopened.promote_commit_verified_mode1(key, 20, digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
}

fn assert_public_promote_request_outcomes() {
    assert_eq!(
        check_public_admission(0, 1, 1, 0, MAX_PROMOTE_DIFF_BYTES, true),
        Err("invalid_winner")
    );
    assert_eq!(
        check_public_admission(1, 0, 1, 0, MAX_PROMOTE_DIFF_BYTES, true),
        Err("invalid_winner")
    );
    assert_eq!(
        check_public_admission(1, 2, 0, 0, MAX_PROMOTE_DIFF_BYTES, true),
        Err("invalid_version")
    );
    assert_eq!(
        check_public_admission(
            1,
            2,
            3,
            MAX_PROMOTE_DIFF_BYTES + 1,
            MAX_PROMOTE_DIFF_BYTES,
            true
        ),
        Err("diff_too_large")
    );
    assert_eq!(
        check_public_admission(1, 2, 3, 10, MAX_PROMOTE_DIFF_BYTES, false),
        Err("version_mismatch")
    );
    assert_eq!(
        check_public_admission(
            1,
            2,
            3,
            MAX_PROMOTE_DIFF_BYTES,
            MAX_PROMOTE_DIFF_BYTES,
            true
        ),
        Ok(())
    );
}

#[rustfmt::skip]
fn assert_diff_entry_decision_outcomes() {
    let abs_flags = inspect_promote_diff_path("/etc/passwd");
    assert!(abs_flags.is_absolute);
    let dotdot_flags = inspect_promote_diff_path("a/../escape");
    assert!(dotdot_flags.has_parent_dir);
    let valid_flags = inspect_promote_diff_path("app/hello.txt");
    assert!(!valid_flags.is_absolute && !valid_flags.has_parent_dir && !valid_flags.is_malformed);

    let cases = [
        (abs_flags.is_absolute, abs_flags.has_parent_dir, false, false, false, 0, 0, 100, 0, 10, PromoteDiffEntryDecision::RejectPathEscape),
        (dotdot_flags.is_absolute, dotdot_flags.has_parent_dir, false, false, false, 0, 0, 100, 0, 10, PromoteDiffEntryDecision::RejectPathEscape),
        (false, false, true, false, false, 0, 0, 100, 0, 10, PromoteDiffEntryDecision::RejectSymlinkOrHardlink),
        (false, false, false, true, false, 0, 0, 100, 0, 10, PromoteDiffEntryDecision::RejectSymlinkOrHardlink),
        (false, false, false, false, true, 0, 0, 100, 0, 10, PromoteDiffEntryDecision::RejectSpecialFile),
        (false, false, false, false, false, 1, u64::MAX, u64::MAX, 0, 10, PromoteDiffEntryDecision::RejectQuotaExceeded),
        (false, false, false, false, false, 0, 0, u64::MAX, u64::MAX, u64::MAX, PromoteDiffEntryDecision::RejectQuotaExceeded),
        (valid_flags.is_absolute, valid_flags.has_parent_dir, false, false, false, 4, 6, 10, 9, 10, PromoteDiffEntryDecision::ApplyRegularOrDir),
    ];

    for (is_abs, has_parent, is_sym, is_hard, is_spec, e_bytes, c_bytes, m_bytes, e_cnt, m_cnt, expected) in cases {
        let decision = decide_promote_diff_entry(
            is_abs, has_parent, is_sym, is_hard, is_spec, e_bytes, c_bytes, m_bytes, e_cnt, m_cnt,
        );
        match decision {
            PromoteDiffEntryDecision::ApplyRegularOrDir
            | PromoteDiffEntryDecision::RejectPathEscape
            | PromoteDiffEntryDecision::RejectSymlinkOrHardlink
            | PromoteDiffEntryDecision::RejectSpecialFile
            | PromoteDiffEntryDecision::RejectQuotaExceeded => assert_eq!(decision, expected),
        }
    }
}

#[test]
fn diff_manifest_validation_rejections() {
    assert_public_promote_request_outcomes();
    assert_diff_entry_decision_outcomes();
}

#[test]
fn b1_pin_winner_with_digest_rejects_mode1_applying_invalid_state() {
    let dir = tempfile::tempdir().unwrap();
    let db = dir.path().join("promote-b1-pin-bypass.db");
    let key = "sess-b1-pin:1:1";
    let (_, digest, payload_bytes) = sample_manifest_digest_and_bytes();

    let app = fresh_app(&db);
    let (pinned, _) = app
        .promote_pin_winner_with_digest(key, 10, 20, digest, payload_bytes)
        .unwrap();
    assert_eq!(pinned.state, PromoteState::WinnerPinned);

    // Matching replay in WinnerPinned is idempotent.
    let (replayed, _) = app
        .promote_pin_winner_with_digest(key, 10, 20, digest, payload_bytes)
        .unwrap();
    assert_eq!(replayed.state, PromoteState::WinnerPinned);

    let (applying, _) = app
        .promote_begin_mode1_apply_checked(key, digest, payload_bytes)
        .unwrap();
    assert_eq!(applying.state, PromoteState::Mode1Applying);

    // Even with exact matching winner & digest, Mode1Applying must NOT re-enter pin.
    assert_eq!(
        app.promote_pin_winner_with_digest(key, 10, 20, digest, payload_bytes),
        Err(ApplicationError::Conflict)
    );
}
