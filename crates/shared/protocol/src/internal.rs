//! Center/host wire identity. No local VM algorithm or transport is defined here.

use crate::{DeploymentId, NodeId};
use serde::{Deserialize, Serialize};
use std::{error::Error, fmt};

pub const INTERNAL_PROTOCOL_VERSION: u16 = 2;
/// Formats deployed by the sole center/host products. Kept alongside the wire
/// contract so the host does not link the Redis adapter to report compatibility.
pub const CENTER_STORE_FORMAT_VERSION: u32 = 11;
pub const HOST_STORE_FORMAT_VERSION: i64 = 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct ContractVersions {
    pub internal_protocol: u16,
    pub center_store: u32,
    pub host_store: i64,
}
impl ContractVersions {
    #[must_use]
    pub const fn current() -> Self {
        Self {
            internal_protocol: INTERNAL_PROTOCOL_VERSION,
            center_store: CENTER_STORE_FORMAT_VERSION,
            host_store: HOST_STORE_FORMAT_VERSION,
        }
    }
}
/// Namespace-specific data requests use the original envd URI after this prefix.
/// The only routable destination is the node's original, authorized namespace.
pub const DATA_PATH_PREFIX: &str = "/internal/data";
pub const DATA_IDENTITY_HEADER: &str = "x-sandproof-control-identity";
pub const DATA_IDENTITY_BYTES: usize = 2048;

pub mod lifecycle;

/// Independent of the local core's epoch/generation and Redis revision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(into = "u64")]
// The field remains private: every public construction and deserialization
// goes through TryFrom. A plain integer avoids the fixed extractor's unsupported
// NonZero associated-type representation without changing the wire contract.
pub struct PositiveCounter(u64);

impl<'de> Deserialize<'de> for PositiveCounter {
    #[expect(
        clippy::redundant_closure,
        reason = "The fixed Aeneas translator cannot represent Error::custom as a trait-method function value"
    )]
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let value = <u64 as Deserialize>::deserialize(deserializer)?;
        Self::try_from(value).map_err(|error| serde::de::Error::custom(error))
    }
}

impl PositiveCounter {
    #[must_use]
    pub const fn get(self) -> u64 {
        self.0
    }

    /// Never wrap an exhausted identity or version back to an old value.
    /// # Errors
    /// Returns `InvalidCounter` at exhaustion.
    pub fn checked_next(self) -> Result<Self, InternalError> {
        match self.get().checked_add(1) {
            Some(value) => Self::try_from(value),
            None => Err(InternalError::InvalidCounter),
        }
    }
}

impl TryFrom<u64> for PositiveCounter {
    type Error = InternalError;

    fn try_from(value: u64) -> Result<Self, Self::Error> {
        if value == 0 {
            Err(InternalError::InvalidCounter)
        } else {
            Ok(Self(value))
        }
    }
}

impl From<PositiveCounter> for u64 {
    fn from(value: PositiveCounter) -> Self {
        value.get()
    }
}

/// Taken from protected deployment registration, not a self-reported address.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NodeIdentity {
    pub deployment_id: DeploymentId,
    pub node_id: NodeId,
    pub node_generation: PositiveCounter,
}

/// Fixed diagnostic classes; never echo private certificate/body details.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InternalError {
    InvalidCounter,
    UnsupportedVersion,
    BindingMismatch,
}

impl fmt::Display for InternalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidCounter => "invalid or exhausted internal counter",
            Self::UnsupportedVersion => "unsupported internal protocol",
            Self::BindingMismatch => "internal binding mismatch",
        })
    }
}

impl Error for InternalError {}
