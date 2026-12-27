//! Authenticated physical/time veto, not lifecycle success or quota release.
use crate::{ReceiveError, TransportError};
use sandproof_protocol::internal::{NodeIdentity, lifecycle::Resources};
use serde::{Deserialize, Serialize};

pub const STATUS_PATH: &str = "/internal/node-status";
pub const STATUS_REQUEST_BYTES: usize = 1024;
pub const STATUS_RESPONSE_BYTES: usize = 64 * 1024;
pub const MAX_IDLE_CANDIDATES_PER_STATUS: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatusRequest {
    pub node: NodeIdentity,
}
impl StatusRequest {
    /// # Errors
    /// The authenticated endpoint cannot query a different node or generation.
    pub fn validate(&self, node: &NodeIdentity) -> Result<(), TransportError> {
        if self.node != *node {
            return Err(TransportError::Rejected);
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostIdleCandidate {
    pub session: sandproof_protocol::lifecycle::SessionId,
    pub action: sandproof_protocol::lifecycle::TimeoutAction,
    pub last_activity_ms: u64,
    pub active_user_leases: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HostStatus {
    pub node: NodeIdentity,
    /// Protected inbox capacity, not inferred from native IDs or physical slots.
    pub retention_slots: u16,
    pub observed_at_ms: u64,
    /// Conservative physical/local free capacity for new `Create` sessions. It
    /// can only veto admission; center reservations are still counted separately
    /// by the pure core.
    pub free: Resources,
    /// Conservative physical execution slots available for existing sessions
    /// (such as `Resume`) that already hold a retention lane. When absent from
    /// legacy payloads, callers fall back to `free.instances`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub free_execution_slots: Option<u64>,
    /// Running sandboxes whose configured idle timeout has elapsed with zero active user leases.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub idle_candidates: Vec<HostIdleCandidate>,
}
impl HostStatus {
    /// Physical execution slots available for resuming existing sessions.
    #[must_use]
    pub fn effective_free_execution_slots(&self) -> u64 {
        self.free_execution_slots.unwrap_or(self.free.instances)
    }

    /// # Errors
    /// Responses for a different node or generation cannot refresh registration.
    pub fn validate_for(&self, request: &StatusRequest) -> Result<(), TransportError> {
        let mut seen_sessions = std::collections::BTreeSet::new();
        if self.node != request.node
            || self.retention_slots == 0
            || self.retention_slots > 4096
            || self
                .free_execution_slots
                .is_some_and(|slots| slots < self.free.instances)
            || self.idle_candidates.len()
                > usize::from(self.retention_slots).min(MAX_IDLE_CANDIDATES_PER_STATUS)
            || self.idle_candidates.iter().any(|candidate| {
                candidate.active_user_leases != 0
                    || candidate.last_activity_ms == 0
                    || !seen_sessions.insert(candidate.session.as_protocol_id().as_str())
            })
        {
            return Err(TransportError::InvalidResponse);
        }
        Ok(())
    }
}

pub trait StatusReceiver: Send + Sync + 'static {
    fn status(
        &self,
        request: StatusRequest,
    ) -> impl std::future::Future<Output = Result<HostStatus, ReceiveError>> + Send;
}

#[cfg(test)]
mod tests {
    use super::*;
    use sandproof_protocol::lifecycle::{SessionId, TimeoutAction};

    fn test_node() -> NodeIdentity {
        NodeIdentity {
            deployment_id: "deployment".try_into().unwrap(),
            node_id: "host-1".try_into().unwrap(),
            node_generation: 1.try_into().unwrap(),
        }
    }

    fn base_status(node: NodeIdentity) -> HostStatus {
        HostStatus {
            node,
            retention_slots: 2,
            observed_at_ms: 5_000,
            free: Resources::ZERO,
            free_execution_slots: Some(1),
            idle_candidates: Vec::new(),
        }
    }

    #[test]
    fn status_response_limit_is_64_kib_and_idle_candidates_roundtrip() {
        assert_eq!(STATUS_RESPONSE_BYTES, 64 * 1024);
        let node = test_node();
        let request = StatusRequest { node: node.clone() };
        let empty = base_status(node.clone());
        let json = serde_json::to_value(&empty).unwrap();
        assert!(json.get("idle_candidates").is_none());
        assert!(empty.validate_for(&request).is_ok());

        let mut with_candidate = empty;
        with_candidate.idle_candidates.push(HostIdleCandidate {
            session: SessionId::try_from("sb-1").unwrap(),
            action: TimeoutAction::Pause,
            last_activity_ms: 1_000,
            active_user_leases: 0,
        });
        assert!(with_candidate.validate_for(&request).is_ok());
        let roundtrip: HostStatus =
            serde_json::from_slice(&serde_json::to_vec(&with_candidate).unwrap()).unwrap();
        assert_eq!(roundtrip, with_candidate);
    }

    #[test]
    fn status_validation_rejects_invalid_idle_candidates() {
        let node = test_node();
        let request = StatusRequest { node: node.clone() };

        let mut active_lease = base_status(node.clone());
        active_lease.idle_candidates.push(HostIdleCandidate {
            session: SessionId::try_from("sb-1").unwrap(),
            action: TimeoutAction::Destroy,
            last_activity_ms: 1_000,
            active_user_leases: 1,
        });
        assert!(active_lease.validate_for(&request).is_err());

        let mut zero_activity = base_status(node.clone());
        zero_activity.idle_candidates.push(HostIdleCandidate {
            session: SessionId::try_from("sb-1").unwrap(),
            action: TimeoutAction::Pause,
            last_activity_ms: 0,
            active_user_leases: 0,
        });
        assert!(zero_activity.validate_for(&request).is_err());

        let mut too_many = base_status(node.clone());
        too_many.retention_slots = 1;
        too_many.idle_candidates = vec![
            HostIdleCandidate {
                session: SessionId::try_from("sb-1").unwrap(),
                action: TimeoutAction::Pause,
                last_activity_ms: 1_000,
                active_user_leases: 0,
            },
            HostIdleCandidate {
                session: SessionId::try_from("sb-2").unwrap(),
                action: TimeoutAction::Destroy,
                last_activity_ms: 1_000,
                active_user_leases: 0,
            },
        ];
        assert!(too_many.validate_for(&request).is_err());

        let mut duplicate = base_status(node.clone());
        duplicate.retention_slots = 4;
        duplicate.idle_candidates = vec![
            HostIdleCandidate {
                session: SessionId::try_from("sb-dup").unwrap(),
                action: TimeoutAction::Pause,
                last_activity_ms: 1_000,
                active_user_leases: 0,
            },
            HostIdleCandidate {
                session: SessionId::try_from("sb-dup").unwrap(),
                action: TimeoutAction::Pause,
                last_activity_ms: 1_000,
                active_user_leases: 0,
            },
        ];
        assert!(duplicate.validate_for(&request).is_err());

        let mut over_batch_cap = base_status(node);
        over_batch_cap.retention_slots = 512;
        over_batch_cap.idle_candidates = (0..=MAX_IDLE_CANDIDATES_PER_STATUS)
            .map(|idx| HostIdleCandidate {
                session: SessionId::try_from(format!("sb-{idx}").as_str()).unwrap(),
                action: TimeoutAction::Pause,
                last_activity_ms: 1_000,
                active_user_leases: 0,
            })
            .collect();
        assert!(over_batch_cap.validate_for(&request).is_err());
    }
}
