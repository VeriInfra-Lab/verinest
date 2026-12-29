#![forbid(unsafe_code)]
//! Pure global intent decisions. No Redis, HTTP, `SQLite`, clock or VM effects.
//! Time and trusted static registration are explicit inputs. This is NOT a
//! copy of the local VM lifecycle reducer. No public service is enabled here.
mod cache;
mod decision;
mod lifecycle;
mod model;
mod validation;
mod window;
pub use lifecycle::{
    AcceptanceTime, CreateParameters, CycleCompactionDecision, ForkSnapshotPin,
    LIFECYCLE_PROFILE_VERSION, LifecycleOperationRecord, LifecycleProfile, LifecycleSubmission,
    LifecycleWindow, SessionPhase, decide_settled_cycle_compaction, next_capture_with_highwater,
    next_lifecycle_version, permits_fork_snapshot_admission, valid_compacted_version_link,
};
pub use model::*;
/// Pure syntax/frontier check used by recovery; it grants no authority.
pub use validation::number as parse_allocated_number;
#[cfg(test)]
mod tests;
