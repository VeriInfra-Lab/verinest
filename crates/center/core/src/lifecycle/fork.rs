//! Pure Mode 1 snapshot-fork admission guard and durable pin tracking.
use crate::{CenterState, DecisionError, NodeRole, Sandbox, SessionPhase};
use sandproof_protocol::TenantId;
use sandproof_protocol::lifecycle::{
    AcceptedLifecycleIntent, CaptureId, ExpectedSession, ForkSnapshotSource, IncarnationId,
    LifecycleOperation, LifecycleRequest, OperationBinding, SessionId,
};
use serde::{Deserialize, Serialize};

use super::{AcceptanceTime, CreateParameters, LifecycleOperationRecord, LifecycleSubmission};

/// Pure Aeneas-extractable guard for admitting a single-layer Mode 1 fork from
/// a committed `Unloaded` parent snapshot. Zero I/O, zero heap allocation.
///
/// # Errors
/// Returns the first failing gate in order: `NotFound`, `Stale`, `Conflict`,
/// `Unavailable`, or `Capacity`.
#[allow(clippy::fn_params_excessive_bools, clippy::too_many_arguments)]
pub fn permits_fork_snapshot_admission(
    owner_matches: bool,
    parent_phase: SessionPhase,
    parent_terminating: bool,
    has_committed_snapshot: bool,
    expected_parent_version_matches: bool,
    node_reachable: bool,
    node_fits_child: bool,
    child_is_fresh_session: bool,
) -> Result<(), DecisionError> {
    if !owner_matches {
        return Err(DecisionError::NotFound);
    }
    if !expected_parent_version_matches {
        return Err(DecisionError::Stale);
    }
    if parent_phase != SessionPhase::Unloaded || parent_terminating || !has_committed_snapshot {
        return Err(DecisionError::Conflict);
    }
    if !node_reachable {
        return Err(DecisionError::Unavailable);
    }
    if !node_fits_child || !child_is_fresh_session {
        return Err(DecisionError::Capacity);
    }
    Ok(())
}

/// Center-side pin holding a parent's committed snapshot until the forked child
/// reaches `Running`, records a `CreateRefusal`, or finalizes `Cleaned`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForkSnapshotPin {
    pub parent_session: SessionId,
    pub parent_incarnation: IncarnationId,
    pub capture: CaptureId,
    pub child_session: SessionId,
}

impl CenterState {
    #[must_use]
    pub fn fork_snapshot_pins(&self) -> &[ForkSnapshotPin] {
        &self.fork_snapshot_pins
    }

    #[must_use]
    pub fn has_active_fork_pins_for(&self, parent_session: &SessionId) -> bool {
        self.fork_snapshot_pins
            .iter()
            .any(|pin| pin.parent_session == *parent_session)
    }

    pub(super) fn release_fork_pins_for_child(&mut self, child_session: &SessionId) {
        self.fork_snapshot_pins
            .retain(|pin| pin.child_session != *child_session);
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn accept_lifecycle_fork(
        &self,
        owner: &TenantId,
        submission: &LifecycleSubmission,
        parent_session: &SessionId,
        expected_parent_version: Option<u64>,
        parameters: &CreateParameters,
        now_ms: u64,
    ) -> Result<(Self, AcceptedLifecycleIntent), DecisionError> {
        if parameters.startup_timeout_ms == 0 {
            return Err(DecisionError::Invalid);
        }
        let create = parameters
            .binding_at(now_ms)
            .ok_or(DecisionError::Exhausted)?;
        if !create.is_valid() || create.options.len() > self.bounds.max_options_bytes as usize {
            return Err(DecisionError::Invalid);
        }
        let Some(parent) = self.lifecycle_session(owner, parent_session) else {
            return permits_fork_snapshot_admission(
                false,
                SessionPhase::Cleaned,
                false,
                false,
                false,
                false,
                false,
                false,
            )
            .and(Err(DecisionError::NotFound));
        };
        let (parent_phase, parent_terminating, unloaded_source, version_ok, parent_node) =
            parent_fork_facts(parent, expected_parent_version)?;
        let node_reachable = self.node_is_reachable(&parent_node, now_ms);
        let probe = self.allocate_session(
            owner,
            &create,
            now_ms,
            NodeRole::Runtime,
            Some(&parent_node),
        );
        let (node_fits_child, child_is_fresh_session) = match &probe {
            Ok(alloc) => (true, alloc.session != *parent_session),
            Err(DecisionError::Capacity) => (false, true),
            Err(_) => (true, true),
        };
        permits_fork_snapshot_admission(
            true,
            parent_phase,
            parent_terminating,
            unloaded_source.is_some(),
            version_ok,
            node_reachable,
            node_fits_child,
            child_is_fresh_session,
        )?;
        let allocation = probe?;
        let source = unloaded_source.ok_or(DecisionError::Conflict)?;
        let fork_source = ForkSnapshotSource {
            parent_session: parent_session.clone(),
            parent_incarnation: source.source_incarnation,
            capture: source.capture,
            manifest_digest: source.manifest_digest,
        };
        let child_session = allocation.session;
        let intent = build_fork_intent(
            self,
            submission,
            allocation.node,
            allocation.retention,
            child_session.clone(),
            create,
            fork_source,
        )?;
        let mut next = self.clone();
        next.sandbox_highwater = allocation.sandbox_number;
        next.operation_highwater = allocation.operation_number;
        next.sandboxes.push(build_forked_sandbox(
            submission,
            intent.clone(),
            allocation.operation_number,
            now_ms,
        ));
        next.fork_snapshot_pins.push(ForkSnapshotPin {
            parent_session: parent_session.clone(),
            parent_incarnation: source.source_incarnation,
            capture: source.capture,
            child_session,
        });
        if !next.is_valid() {
            return Err(DecisionError::Invalid);
        }
        Ok((next, intent))
    }
}

fn parent_fork_facts(
    parent: &Sandbox,
    expected_parent_version: Option<u64>,
) -> Result<
    (
        SessionPhase,
        bool,
        Option<&sandproof_protocol::lifecycle::UnloadedFacts>,
        bool,
        sandproof_protocol::internal::NodeIdentity,
    ),
    DecisionError,
> {
    let parent_phase = parent.phase();
    let parent_terminating = parent.terminating();
    let unloaded_source = if parent_phase == SessionPhase::Unloaded {
        parent
            .operations
            .last()
            .and_then(|op| op.unloaded.as_ref())
            .and_then(|obs| obs.outcome.unloaded())
    } else {
        None
    };
    let expected_parent_version_matches =
        expected_parent_version.is_none_or(|v| parent.current_version() == Some(v));
    let parent_node = parent
        .operations
        .first()
        .ok_or(DecisionError::Invalid)?
        .intent
        .request
        .binding
        .node
        .clone();
    Ok((
        parent_phase,
        parent_terminating,
        unloaded_source,
        expected_parent_version_matches,
        parent_node,
    ))
}

fn build_forked_sandbox(
    submission: &LifecycleSubmission,
    intent: AcceptedLifecycleIntent,
    allocation_number: u64,
    now_ms: u64,
) -> Sandbox {
    Sandbox {
        operations: vec![LifecycleOperationRecord {
            submission: submission.clone(),
            intent,
            allocation_number,
            acceptance_time: AcceptanceTime::Sampled { at_ms: now_ms },
            running: None,
            unloaded: None,
            previous_effective_end_at_ms: None,
            create_refusal: None,
            resume_state_lost: false,
            terminal: None,
        }],
        terminal_confirmation: None,
        confirmed_renewal: None,
        compacted_sdk_through: None,
        compacted_sampled_acceptance_max_ms: None,
        compacted_cycle_spans: Vec::new(),
        compacted_cycle_through: None,
        compacted_capture_highwater: None,
        compacted_cycle_sampled_max_ms: None,
    }
}

fn build_fork_intent(
    state: &CenterState,
    submission: &LifecycleSubmission,
    node: sandproof_protocol::internal::NodeIdentity,
    retention: sandproof_protocol::lifecycle::RetentionBinding,
    child_session: SessionId,
    create: sandproof_protocol::internal::lifecycle::CreateBinding,
    fork_source: ForkSnapshotSource,
) -> Result<AcceptedLifecycleIntent, DecisionError> {
    Ok(AcceptedLifecycleIntent {
        retention,
        center: state.lifecycle.center.clone(),
        accepted_version: 1,
        request: LifecycleRequest {
            binding: OperationBinding {
                protocol_version: sandproof_protocol::lifecycle::PROTOCOL_VERSION,
                node,
                session: child_session,
                key: submission.key().clone(),
                expected: ExpectedSession::Absent,
            },
            operation: LifecycleOperation::Create {
                create,
                target_incarnation: IncarnationId::try_from(1)
                    .map_err(|_| DecisionError::Invalid)?,
                fork_source: Some(fork_source),
            },
        },
    })
}
