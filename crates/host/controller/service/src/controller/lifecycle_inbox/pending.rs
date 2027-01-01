//! Bounded original persisted inputs for the existing local work gate.
use super::{ControllerJournal, codec};
use crate::JournalError;
use sandbox_controller_core as core;
use sandproof_protocol::{
    internal::NodeIdentity,
    lifecycle::{AcceptedLifecycleIntent, LifecycleOperation},
};

impl ControllerJournal {
    /// Current, already received renewals without a committed application.
    /// Listing is not permission; apply rechecks the full original transaction.
    /// # Errors
    /// Wrong node and unreadable original authority refuse the scan.
    pub fn lifecycle_pending_renewals(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let world = self.world()?;
        let tx = self.journal.connection.unchecked_transaction()?;
        self.committed_world.check_identity(&tx)?;
        codec::validate(&tx, &world)?;
        let inbox = codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let pending = inbox
            .sessions
            .iter()
            .filter(|session| !session.terminal)
            .filter_map(|session| {
                session.entries.iter().find(|entry| {
                    entry.intent.accepted_version == session.current_version
                        && entry.applied_deadline.is_none()
                        && matches!(
                            entry.intent.request.operation,
                            LifecycleOperation::Renew { .. }
                        )
                })
            })
            .map(|entry| entry.intent.clone())
            .collect();
        self.committed_world.check_identity(&tx)?;
        tx.commit()?;
        Ok(pending)
    }

    pub(crate) fn recorded_lifecycle_context(
        &self,
        intent: &AcceptedLifecycleIntent,
        node: &NodeIdentity,
    ) -> Result<sandproof_protocol::lifecycle::AuthenticatedCenterContext, JournalError> {
        self.world()?;
        let tx = self.journal.connection.unchecked_transaction()?;
        self.committed_world.check_identity(&tx)?;
        let inbox = codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node || inbox.find(intent)?.is_none() {
            return Err(JournalError::Conflict);
        }
        // This reuses an already persisted, received full input. It does not
        // authenticate a new network sender or authorize an unrecorded request.
        let context = inbox.config.context();
        self.committed_world.check_identity(&tx)?;
        tx.commit()?;
        Ok(context)
    }

    /// Read current Create requests from the original finite inbox. Returned
    /// values authorize nothing: advance rechecks the same original request.
    /// This local worker reads its protected Node configuration, not new TLS.
    /// # Errors
    /// Missing/foreign configuration and corrupt mapped objects fail closed.
    pub fn lifecycle_pending_creates(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let world = self.world()?;
        let tx = self.journal.connection.unchecked_transaction()?;
        self.committed_world.check_identity(&tx)?;
        let inbox = codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let mut pending = Vec::new();
        for session in &inbox.sessions {
            if session.terminal || session.refusal.is_some() {
                continue;
            }
            let entry = session
                .entries
                .iter()
                .find(|entry| entry.intent.accepted_version == session.current_version)
                .ok_or(JournalError::CorruptStore)?;
            if !matches!(
                entry.intent.request.operation,
                LifecycleOperation::Create { .. }
            ) {
                continue;
            }
            let needs_advance = if let Some(local) = session.local {
                let record = world
                    .sandbox_record(local.sandbox)
                    .ok_or(JournalError::CorruptStore)?;
                if record.owner != local.owner {
                    return Err(JournalError::CorruptStore);
                }
                !record.terminal
                    && record.phase == core::Phase::Starting
                    && matches!(record.current_operation,Some(operation)
                        if operation.id==local.operation && operation.kind==core::OperationKind::Create)
            } else {
                true
            };
            if needs_advance {
                pending.push(entry.intent.clone());
            }
        }
        self.committed_world.check_identity(&tx)?;
        tx.commit()?;
        Ok(pending)
    }
}

/// Pure guard deciding whether a recorded `Unload` has already finished all
/// local workflow, VM/slot reclamation, and host-slot release steps so the
/// driver scheduler does not re-scan and spin on idle `Paused` sandboxes.
#[must_use]
#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
pub(crate) fn unload_completed_locally(
    terminal: bool,
    phase: core::Phase,
    has_current_vm: bool,
    has_net_slot: bool,
    has_durable_snapshot: bool,
    all_vms_reclaimed: bool,
    all_slots_reclaimed: bool,
    workflow_complete: bool,
    has_non_free_host_slot: bool,
) -> bool {
    !terminal
        && matches!(phase, core::Phase::Paused)
        && !has_current_vm
        && !has_net_slot
        && has_durable_snapshot
        && all_vms_reclaimed
        && all_slots_reclaimed
        && workflow_complete
        && !has_non_free_host_slot
}

/// Pure fast-commit guard deciding whether a recorded `Unload` has already
/// committed its execution unload (`Paused`, no live VM, durable snapshot present),
/// allowing foreground `Unload` polling to stop while background reclaim drains.
#[must_use]
pub(crate) fn unload_execution_committed_locally(
    terminal: bool,
    phase: core::Phase,
    has_current_vm: bool,
    has_durable_snapshot: bool,
) -> bool {
    !terminal && matches!(phase, core::Phase::Paused) && !has_current_vm && has_durable_snapshot
}

impl ControllerJournal {
    /// Bounded current Unload intents from the original durable inbox.
    /// Fast-committed Unloads (local `Paused`, no live VM, durable snapshot
    /// present) are excluded so foreground `Unload` polling stops while
    /// background reclaim drains.
    /// # Errors
    /// Missing/foreign protected registration or corrupted state refuses.
    pub fn lifecycle_pending_unloads(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let world = self.world()?;
        let tx = self.journal.connection.unchecked_transaction()?;
        self.committed_world.check_identity(&tx)?;
        codec::validate(&tx, &world)?;
        let inbox = codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let mut pending = Vec::new();
        for s in &inbox.sessions {
            if s.terminal {
                continue;
            }
            let Some(e) = s.entries.iter().find(|e| {
                e.intent.accepted_version == s.current_version
                    && matches!(
                        e.intent.request.operation,
                        LifecycleOperation::Unload { .. }
                    )
                    && e.unload_resolution
                        .as_ref()
                        .is_none_or(|r| r.result().is_none())
            }) else {
                continue;
            };
            if let Some(local) = s.local {
                let row = world
                    .sandbox_record(local.sandbox)
                    .ok_or(JournalError::CorruptStore)?;
                if row.owner != local.owner {
                    return Err(JournalError::CorruptStore);
                }
                if unload_execution_committed_locally(
                    row.terminal,
                    row.phase,
                    row.current_vm.is_some(),
                    row.durable_snapshot.is_some(),
                ) {
                    continue;
                }
            }
            pending.push(e.intent.clone());
        }
        self.committed_world.check_identity(&tx)?;
        tx.commit()?;
        Ok(pending)
    }
}

impl ControllerJournal {
    /// Current recorded Resume work from the bounded original inbox. Scanning
    /// grants no permission; admission and dispatch recheck the full request.
    /// # Errors
    /// A foreign node or inconsistent original durable state refuses the scan.
    pub fn lifecycle_pending_resumes(
        &self,
        node: &NodeIdentity,
    ) -> Result<Vec<AcceptedLifecycleIntent>, JournalError> {
        let world = self.world()?;
        let tx = self.journal.connection.unchecked_transaction()?;
        self.committed_world.check_identity(&tx)?;
        codec::validate(&tx, &world)?;
        let inbox = codec::load(&tx)?.ok_or(JournalError::UnsupportedStore)?;
        if &inbox.config.node != node {
            return Err(JournalError::Conflict);
        }
        let mut pending = Vec::new();
        for session in &inbox.sessions {
            if session.terminal || session.refusal.is_some() {
                continue;
            }
            let entry = session
                .entries
                .iter()
                .find(|entry| entry.intent.accepted_version == session.current_version)
                .ok_or(JournalError::CorruptStore)?;
            if !matches!(
                entry.intent.request.operation,
                LifecycleOperation::Resume { .. }
            ) {
                continue;
            }
            let local = session.local.ok_or(JournalError::CorruptStore)?;
            let row = world
                .sandbox_record(local.sandbox)
                .ok_or(JournalError::CorruptStore)?;
            if row.owner != local.owner {
                return Err(JournalError::CorruptStore);
            }
            // An admitted Resume remains this same request/candidate. Completed
            // Running and terminal work are not re-admitted by the scheduler.
            if !row.terminal
                && (entry.local_operation.is_none()
                    || (row.phase == core::Phase::Starting
                        && row.current_operation.is_some_and(|operation| {
                            operation.kind == core::OperationKind::Resume
                                && Some(operation.id) == entry.local_operation
                        })))
            {
                pending.push(entry.intent.clone());
            }
        }
        self.committed_world.check_identity(&tx)?;
        tx.commit()?;
        Ok(pending)
    }

    /// Resolve the recorded lifecycle session ID mapped to `sandbox`, if any.
    /// Uses the cached validated inbox inside `CommittedWorld` so steady-state
    /// scheduler notifications avoid redundant SQL reads/JSON parses.
    /// # Errors
    /// External writer drift or corrupt inbox storage fails closed.
    pub fn lifecycle_session_for_sandbox(
        &self,
        sandbox: core::SandboxId,
    ) -> Result<Option<String>, JournalError> {
        let world = self.world()?;
        let Some(inbox) = self
            .committed_world
            .verified_inbox(&self.journal.connection, &world)?
        else {
            return Ok(None);
        };
        Ok(inbox
            .sessions
            .iter()
            .find(|session| session.local.is_some_and(|local| local.sandbox == sandbox))
            .map(|session| session.id.as_protocol_id().as_str().to_owned()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unload_execution_committed_locally_exhaustive() {
        let phases = [
            core::Phase::Starting,
            core::Phase::Running,
            core::Phase::Pausing,
            core::Phase::Paused,
            core::Phase::Revoking,
            core::Phase::Destroyed,
        ];
        for terminal in [false, true] {
            for phase in phases {
                for has_current_vm in [false, true] {
                    for has_durable_snapshot in [false, true] {
                        let expected = !terminal
                            && phase == core::Phase::Paused
                            && !has_current_vm
                            && has_durable_snapshot;
                        assert_eq!(
                            unload_execution_committed_locally(
                                terminal,
                                phase,
                                has_current_vm,
                                has_durable_snapshot,
                            ),
                            expected
                        );
                    }
                }
            }
        }
    }
}
