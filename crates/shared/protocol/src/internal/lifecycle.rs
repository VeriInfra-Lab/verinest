//! Shared resource shapes and immutable create bindings.
use crate::ResourceId;
use serde::{Deserialize, Serialize};

pub const MAX_OPTIONS_BYTES: usize = 65_536;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Resources {
    pub instances: u64,
    pub cpu: u64,
    pub memory_bytes: u64,
    pub disk_bytes: u64,
}
impl Resources {
    #[must_use]
    pub const fn values(self) -> [u64; 4] {
        [self.instances, self.cpu, self.memory_bytes, self.disk_bytes]
    }
    #[must_use]
    pub fn positive(self) -> bool {
        self.instances > 0 && self.cpu > 0 && self.memory_bytes > 0 && self.disk_bytes > 0
    }
    #[must_use]
    pub fn checked_add(self, other: Self) -> Option<Self> {
        Some(Self {
            instances: self.instances.checked_add(other.instances)?,
            cpu: self.cpu.checked_add(other.cpu)?,
            memory_bytes: self.memory_bytes.checked_add(other.memory_bytes)?,
            disk_bytes: self.disk_bytes.checked_add(other.disk_bytes)?,
        })
    }
    #[must_use]
    pub fn fits(self, limit: Self) -> bool {
        self.instances <= limit.instances
            && self.cpu <= limit.cpu
            && self.memory_bytes <= limit.memory_bytes
            && self.disk_bytes <= limit.disk_bytes
    }
    pub const ZERO: Self = Self {
        instances: 0,
        cpu: 0,
        memory_bytes: 0,
        disk_bytes: 0,
    };
}

/// Immutable template revision and the ENTIRE normalized local `CreateOptions`.
/// Options are canonical bytes supplied by trusted assembly, not a new public
/// parameter or an arbitrary host-command endpoint. The host adapter must
/// decode the existing `CreateOptions` and check shape/template before admission.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CreateBinding {
    pub template_revision: ResourceId,
    pub template_digest: [u8; 32],
    pub resources: Resources,
    pub options: Vec<u8>,
    pub startup_deadline_ms: u64,
    pub timeout_ms: u64,
    pub max_lifetime_ms: u64,
}
impl CreateBinding {
    #[must_use]
    pub fn is_valid(&self) -> bool {
        self.resources.positive()
            && self.resources.instances == 1
            && !self.options.is_empty()
            && self.options.len() <= MAX_OPTIONS_BYTES
            && self.startup_deadline_ms > 0
            && self.timeout_ms > 0
            && self.timeout_ms <= self.max_lifetime_ms
            && self
                .startup_deadline_ms
                .checked_add(self.max_lifetime_ms)
                .is_some()
    }
}
