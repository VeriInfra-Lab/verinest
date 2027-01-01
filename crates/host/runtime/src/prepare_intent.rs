//! Consolidated pre-activation intent (`prepare-intent.json`) and pure crash
//! recovery classification helpers.

use super::{RuntimeError, cgroup, jail, snapshot_restore};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub(crate) const PREPARE_INTENT_FILE: &str = "prepare-intent.json";
pub(crate) const PREPARE_INTENT_VERSION: u32 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum PrepareCrashCleanupAction {
    CleanAbsentClaim,
    CleanUnlaunchedClaimOnly,
    CleanUnlaunchedPreparedResources,
    ReconcileLaunchedProcess,
    RejectInvalidOrLoaded,
}

#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
pub(crate) fn classify_prepare_crash_cleanup(
    has_claim_dir: bool,
    has_prepare_intent: bool,
    intent_valid: bool,
    has_record: bool,
    has_restore_loaded: bool,
    has_terminal_marker: bool,
    has_unknown_file: bool,
    any_physical_resource_present: bool,
) -> PrepareCrashCleanupAction {
    if !has_claim_dir {
        if has_prepare_intent
            || has_record
            || has_restore_loaded
            || has_terminal_marker
            || has_unknown_file
            || any_physical_resource_present
        {
            return PrepareCrashCleanupAction::RejectInvalidOrLoaded;
        }
        return PrepareCrashCleanupAction::CleanAbsentClaim;
    }
    if has_unknown_file || has_terminal_marker || has_restore_loaded {
        return PrepareCrashCleanupAction::RejectInvalidOrLoaded;
    }
    if !has_prepare_intent {
        if has_record || any_physical_resource_present {
            return PrepareCrashCleanupAction::RejectInvalidOrLoaded;
        }
        return PrepareCrashCleanupAction::CleanUnlaunchedClaimOnly;
    }
    if !intent_valid {
        return PrepareCrashCleanupAction::RejectInvalidOrLoaded;
    }
    if has_record {
        PrepareCrashCleanupAction::ReconcileLaunchedProcess
    } else {
        PrepareCrashCleanupAction::CleanUnlaunchedPreparedResources
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
#[allow(clippy::enum_variant_names)]
pub(crate) enum ClaimDeletionPhase {
    DeleteRecordFirst,
    DeleteOtherSecond,
    DeletePrepareIntentLast,
}

pub(crate) fn decide_claim_file_deletion_phase(
    is_record: bool,
    is_prepare_intent: bool,
) -> ClaimDeletionPhase {
    if is_record {
        ClaimDeletionPhase::DeleteRecordFirst
    } else if is_prepare_intent {
        ClaimDeletionPhase::DeletePrepareIntentLast
    } else {
        ClaimDeletionPhase::DeleteOtherSecond
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct PrepareIntent {
    pub(crate) version: u32,
    pub(crate) resource_id: String,
    pub(crate) host_slot: Option<[u64; 3]>,
    pub(super) jail: jail::JailIntent,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) cgroup: Option<cgroup::Intent>,
    pub(crate) private_netns: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) prewarm_shell_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) restore: Option<snapshot_restore::RestoreIntent>,
}

impl PrepareIntent {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn digest(&self) -> Result<[u8; 32], RuntimeError> {
        Ok(Sha256::digest(serde_json::to_vec(self)?).into())
    }

    pub(crate) fn validate_for_claim(
        &self,
        resource_id: &str,
        host_slot: Option<[u64; 3]>,
        private_netns: bool,
    ) -> Result<(), RuntimeError> {
        if self.version != PREPARE_INTENT_VERSION
            || self.resource_id != resource_id
            || self.host_slot != host_slot
            || self.private_netns != private_netns
        {
            return Err(RuntimeError::IdentityMismatch(
                "prepare intent header context",
            ));
        }
        if self.jail.version != 1
            || self.jail.resource_id != resource_id
            || self.jail.host_slot != host_slot
            || self.jail.vm_uid == 0
            || self.jail.vm_gid == 0
            || self.jail.parent.inode == 0
            || self.jail.parent.birth_nanoseconds >= 1_000_000_000
        {
            return Err(RuntimeError::IdentityMismatch(
                "prepare intent jail context",
            ));
        }
        if let Some(cg) = &self.cgroup
            && cg.resource_id != resource_id
        {
            return Err(RuntimeError::IdentityMismatch(
                "prepare intent cgroup context",
            ));
        }
        if let Some(shell) = &self.prewarm_shell_id
            && (!shell.starts_with("sp-prewarm-")
                || shell.len() <= "sp-prewarm-".len()
                || shell.len() > 255
                || !shell
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-'))
        {
            return Err(RuntimeError::IdentityMismatch(
                "prepare intent prewarm shell id",
            ));
        }
        if let Some(restore) = &self.restore
            && (restore.version != 1 || restore.resource_id != resource_id)
        {
            return Err(RuntimeError::IdentityMismatch(
                "prepare intent restore context",
            ));
        }
        Ok(())
    }
}

/// Read and strictly validate `prewarm_shell_id` from an unlaunched
/// `.claims/<resource_id>/prepare-intent.json` (where `record.json` is absent).
///
/// Fails closed on any `record.json` metadata error other than `NotFound`, on
/// symlinks, non-regular files, wrong owner/mode/nlink, oversized payloads, or
/// schema/context validation errors.
///
/// # Errors
/// Returns `RuntimeError` if `record.json` metadata cannot be checked, if the
/// prepare-intent file fails trust checks, or if decoding/validation fails.
pub fn read_unlaunched_prepare_intent_prewarm_shell_id(
    claim_dir: &std::path::Path,
    expected_resource_id: &str,
) -> Result<Option<String>, RuntimeError> {
    use rustix::fs::{Mode, OFlags};
    use std::io::Read as _;
    use std::os::unix::fs::MetadataExt as _;

    match std::fs::symlink_metadata(claim_dir.join("record.json")) {
        Ok(_) => return Ok(None),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
        Err(err) => return Err(err.into()),
    }
    let intent_path = claim_dir.join(PREPARE_INTENT_FILE);
    let fd = match rustix::fs::open(
        &intent_path,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK,
        Mode::empty(),
    ) {
        Ok(fd) => fd,
        Err(rustix::io::Errno::NOENT) => return Ok(None),
        Err(err) => return Err(super::errno_to_io(err).into()),
    };
    let file = std::fs::File::from(fd);
    let meta = file.metadata()?;
    let expected_uid = rustix::process::geteuid().as_raw();
    if !meta.is_file()
        || meta.uid() != expected_uid
        || (meta.mode() & 0o077) != 0
        || meta.nlink() != 1
        || meta.len() == 0
        || meta.len() > 64 * 1024
    {
        return Err(RuntimeError::IdentityMismatch(
            "prepare intent file trust metadata",
        ));
    }
    let mut bytes = Vec::new();
    file.take(64 * 1024 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > 64 * 1024 {
        return Err(RuntimeError::IdentityMismatch(
            "prepare intent exceeds 64 KiB budget",
        ));
    }
    let intent: PrepareIntent = serde_json::from_slice(&bytes)?;
    intent.validate_for_claim(expected_resource_id, intent.host_slot, intent.private_netns)?;
    Ok(intent.prewarm_shell_id)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_prepare_crash_cleanup_exhaustive_256_cases() {
        for mask in 0_u16..256_u16 {
            let has_claim_dir = (mask & 1) != 0;
            let has_prepare_intent = (mask & 2) != 0;
            let intent_valid = (mask & 4) != 0;
            let has_record = (mask & 8) != 0;
            let has_restore_loaded = (mask & 16) != 0;
            let has_terminal_marker = (mask & 32) != 0;
            let has_unknown_file = (mask & 64) != 0;
            let any_physical_resource_present = (mask & 128) != 0;

            let expected = if !has_claim_dir {
                if has_prepare_intent
                    || has_record
                    || has_restore_loaded
                    || has_terminal_marker
                    || has_unknown_file
                    || any_physical_resource_present
                {
                    PrepareCrashCleanupAction::RejectInvalidOrLoaded
                } else {
                    PrepareCrashCleanupAction::CleanAbsentClaim
                }
            } else if has_unknown_file || has_terminal_marker || has_restore_loaded {
                PrepareCrashCleanupAction::RejectInvalidOrLoaded
            } else if !has_prepare_intent {
                if has_record || any_physical_resource_present {
                    PrepareCrashCleanupAction::RejectInvalidOrLoaded
                } else {
                    PrepareCrashCleanupAction::CleanUnlaunchedClaimOnly
                }
            } else if !intent_valid {
                PrepareCrashCleanupAction::RejectInvalidOrLoaded
            } else if has_record {
                PrepareCrashCleanupAction::ReconcileLaunchedProcess
            } else {
                PrepareCrashCleanupAction::CleanUnlaunchedPreparedResources
            };

            assert_eq!(
                classify_prepare_crash_cleanup(
                    has_claim_dir,
                    has_prepare_intent,
                    intent_valid,
                    has_record,
                    has_restore_loaded,
                    has_terminal_marker,
                    has_unknown_file,
                    any_physical_resource_present,
                ),
                expected,
                "mismatch for mask {mask:08b}"
            );
        }
    }

    #[test]
    fn decide_claim_file_deletion_phase_exhaustive_4_cases() {
        assert_eq!(
            decide_claim_file_deletion_phase(true, false),
            ClaimDeletionPhase::DeleteRecordFirst
        );
        assert_eq!(
            decide_claim_file_deletion_phase(true, true),
            ClaimDeletionPhase::DeleteRecordFirst
        );
        assert_eq!(
            decide_claim_file_deletion_phase(false, true),
            ClaimDeletionPhase::DeletePrepareIntentLast
        );
        assert_eq!(
            decide_claim_file_deletion_phase(false, false),
            ClaimDeletionPhase::DeleteOtherSecond
        );
    }

    #[test]
    fn prepare_intent_digest_and_validation_reject_mismatches() {
        let intent = PrepareIntent {
            version: PREPARE_INTENT_VERSION,
            resource_id: "vm-intent-1".into(),
            host_slot: Some([1, 2, 3]),
            jail: jail::JailIntent {
                version: 1,
                resource_id: "vm-intent-1".into(),
                vm_uid: 10001,
                vm_gid: 10001,
                host_slot: Some([1, 2, 3]),
                parent: jail::DirectoryIdentity {
                    device: 1,
                    inode: 42,
                    birth_seconds: 10,
                    birth_nanoseconds: 20,
                },
            },
            cgroup: None,
            private_netns: true,
            prewarm_shell_id: Some("sp-prewarm-abc123".into()),
            restore: None,
        };
        assert!(
            intent
                .validate_for_claim("vm-intent-1", Some([1, 2, 3]), true)
                .is_ok()
        );
        assert!(
            intent
                .validate_for_claim("vm-other", Some([1, 2, 3]), true)
                .is_err()
        );
        assert!(
            intent
                .validate_for_claim("vm-intent-1", Some([1, 2, 4]), true)
                .is_err()
        );
        assert!(
            intent
                .validate_for_claim("vm-intent-1", Some([1, 2, 3]), false)
                .is_err()
        );
        assert_eq!(intent.digest().unwrap().len(), 32);
    }
}
