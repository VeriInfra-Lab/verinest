#![forbid(unsafe_code)]

//! Center authority-block storage, NOT a second local lifecycle controller.
//!
//! The sole center entry uses this component to connect the pure center type
//! and durable detached dispatch boundary. Storage never decides VM success.
//! The generic primitive returns only `Observed` from reads, including restart:
//! seeing a value is not evidence of an earlier unknown write's durability.
//! Redis is co-located with the single center writer, on literal loopback with
//! ACL. There is no remote Redis, DNS, automatic reconnect, or cache fallback.

#[cfg(unix)]
pub mod authority;
pub mod business;
mod codec;
mod scripts;
#[cfg(unix)]
mod store;
#[cfg(unix)]
mod writer;

pub use sandproof_protocol::internal::PositiveCounter as Revision;
#[cfg(unix)]
pub use store::diagnostics::{
    DiagnosticContext, DiagnosticFlow, DiagnosticScope, DiagnosticStep, diagnostic_context,
};
#[cfg(unix)]
pub use store::{
    Committed, DEFAULT_HEALTH_CHECK_TTL, Observed, RedisEndpoint, RedisLedger, StoreConfig,
};
#[cfg(unix)]
pub use writer::WriterLease;

use serde::{Serialize, de::DeserializeOwned};
use std::{error::Error, fmt};

pub const REDIS_VERSION: &str = "7.2.16";
/// Minimum supported Redis server version `(major, minor, patch)`.
pub const MIN_REDIS_VERSION: (u32, u32, u32) = (7, 2, 16);

/// Parse a canonical `major.minor.patch` Redis version string and verify it is
/// at least [`MIN_REDIS_VERSION`] (`7.2.16`).
#[must_use]
pub fn parse_redis_version(raw: &str) -> Option<(u32, u32, u32)> {
    let mut parts = raw.split('.');
    let parse_part = |part: Option<&str>| -> Option<u32> {
        let part = part?;
        if part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let value: u32 = part.parse().ok()?;
        (value.to_string() == part).then_some(value)
    };
    let major = parse_part(parts.next())?;
    let minor = parse_part(parts.next())?;
    let patch = parse_part(parts.next())?;
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch))
}

#[must_use]
pub fn redis_version_supported(raw: &str) -> bool {
    parse_redis_version(raw).is_some_and(|version| version >= MIN_REDIS_VERSION)
}

#[cfg(feature = "redis-tests")]
#[doc(hidden)]
pub const CAS_SCRIPT_FOR_TESTS: &str = scripts::CAS;

/// Implement in the center's assembly adapter, not in an I/O-dependent core.
/// The type must reject unknown/duplicate fields and validate all domain
/// invariants, identity frontiers, object limits and future cleanup reserves.
/// Implementing this trait is an engineering contract, not a proof that the
/// state machine or its persistence adapter has been formally verified.
pub trait ControlState: Clone + Serialize + DeserializeOwned {
    const FORMAT_VERSION: u32;
    /// Supported nested profile domains, checked before general validation.
    /// Types without such profiles keep their existing validation contract.
    /// # Errors
    /// An unsupported nested profile must reject before general state use.
    fn check_supported_profiles(&self) -> Result<(), StoreError> {
        Ok(())
    }
    fn is_valid(&self) -> bool;
}

/// Fixed categories only; Redis errors, paths, credentials and payloads are
/// deliberately never included in `Display`, `Debug`, or an error source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreError {
    Configuration,
    WriterUnavailable,
    Unavailable,
    Missing,
    AlreadyInitialized,
    InvalidRecord,
    InvalidState,
    UnsupportedProfile,
    Capacity,
    RevisionExhausted,
    Conflict,
    WriteFenced,
    OutcomeUnknown,
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Configuration => "invalid center storage deployment",
            Self::WriterUnavailable => "center writer unavailable",
            Self::Unavailable => "center storage unavailable",
            Self::Missing => "center authority block missing",
            Self::AlreadyInitialized => "center authority block already initialized",
            Self::InvalidRecord => "invalid center authority record",
            Self::InvalidState => "invalid center control state",
            Self::UnsupportedProfile => "unsupported center lifecycle profile",
            Self::Capacity => "center authority capacity exhausted",
            Self::RevisionExhausted => "center revision exhausted",
            Self::Conflict => "center authority revision conflict",
            Self::WriteFenced => "center writes require durable reconciliation",
            Self::OutcomeUnknown => "center authority commit outcome unknown",
        })
    }
}

impl Error for StoreError {}
