//! Settled `Unload(Unloaded) -> Resume -> ... -> Unload(Unloaded)` rolling compaction.
//! Preserves Create(v1), confirmed SDK renewal, unconfirmed SDK renewal, and
//! the latest `Unload` boundary while keeping `operations.len() < operations_per_sandbox`.
use super::{DecisionError, LifecycleOperationRecord, Sandbox};
use crate::CompactedCycleSpan;
use sandproof_protocol::lifecycle::{ExpectedSession, LifecycleOperation};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CycleCompactionDecision {
    NoCompactionNeeded,
    CompactOldestSettledCycle,
    RejectCapacity,
}

#[must_use]
pub fn decide_settled_cycle_compaction(
    op_count: usize,
    operations_per_sandbox: u16,
    has_compactable_settled_cycle: bool,
    is_destroy: bool,
) -> CycleCompactionDecision {
    if super::permits_followup_operation_slot(op_count, operations_per_sandbox, is_destroy) {
        CycleCompactionDecision::NoCompactionNeeded
    } else if !is_destroy
        && operations_per_sandbox >= 4
        && op_count == usize::from(operations_per_sandbox) - 1
        && has_compactable_settled_cycle
    {
        CycleCompactionDecision::CompactOldestSettledCycle
    } else {
        CycleCompactionDecision::RejectCapacity
    }
}

#[must_use]
pub fn valid_compacted_version_link(
    prior_version: u64,
    expected: ExpectedSession,
    compacted_sdk_through: Option<u64>,
    confirmed_version: Option<u64>,
    compacted_cycle_through: Option<u64>,
    current_max_version: u64,
) -> bool {
    if super::renewal::valid_version_link_fields(
        prior_version,
        expected,
        compacted_sdk_through,
        confirmed_version,
    ) {
        return true;
    }
    match (expected, compacted_cycle_through) {
        (ExpectedSession::Version(exp), Some(through)) => {
            prior_version < exp && exp <= through && exp < current_max_version
        }
        _ => false,
    }
}

/// # Errors
/// Returns `DecisionError::Exhausted` if incrementing the capture highwater overflows `u64`.
pub fn next_capture_with_highwater(
    compacted_capture_highwater: u64,
    history_max_capture: u64,
) -> Result<u64, DecisionError> {
    let base = if compacted_capture_highwater > history_max_capture {
        compacted_capture_highwater
    } else {
        history_max_capture
    };
    super::resume::next_capture_value(base)
}

fn is_compactable_record_common(
    record: &LifecycleOperationRecord,
    confirmed_version: Option<u64>,
) -> bool {
    record.acceptance_time.sampled_at_ms().is_some()
        && record.terminal.is_none()
        && !record.resume_state_lost
        && confirmed_version.is_none_or(|cv| record.intent.accepted_version != cv)
}

fn is_settled_cycle_interior(
    record: &LifecycleOperationRecord,
    confirmed_version: Option<u64>,
) -> bool {
    if !is_compactable_record_common(record, confirmed_version) {
        return false;
    }
    match &record.intent.request.operation {
        LifecycleOperation::Renew { .. } => {
            if record.running.is_none() {
                return false;
            }
            if record.intent.request.binding.key.window.get() == 2 {
                confirmed_version.is_some_and(|cv| record.intent.accepted_version < cv)
            } else {
                true
            }
        }
        LifecycleOperation::Unload { .. } => record
            .unloaded
            .as_ref()
            .is_some_and(|obs| obs.outcome.continued().is_some()),
        _ => false,
    }
}

impl Sandbox {
    /// Locate the oldest settled `Unload(Unloaded) -> Resume -> ... -> Unload(Unloaded)`
    /// cycle span `start..end` that can be safely removed without disturbing
    /// `Create(v1)`, `confirmed_renewal`, unconfirmed SDK renewals, or the
    /// final `Unload(Unloaded)` boundary.
    pub(crate) fn find_oldest_compactable_cycle(&self) -> Option<Range<usize>> {
        let len = self.operations.len();
        if len < 4 {
            return None;
        }
        let confirmed_version = self
            .confirmed_renewal
            .as_ref()
            .map(|c| c.request.accepted_version);
        let mut start = 1usize;
        while start + 2 < len {
            let start_op = &self.operations[start];
            let prev_op = &self.operations[start - 1];
            let resume_op = &self.operations[start + 1];
            let start_is_settled_unload = matches!(
                start_op.intent.request.operation,
                LifecycleOperation::Unload { .. }
            ) && start_op
                .unloaded
                .as_ref()
                .is_some_and(|obs| obs.outcome.unloaded().is_some())
                && is_compactable_record_common(start_op, confirmed_version);
            let next_is_settled_resume = matches!(
                resume_op.intent.request.operation,
                LifecycleOperation::Resume { .. }
            ) && resume_op.running.is_some()
                && is_compactable_record_common(resume_op, confirmed_version);
            let prev_has_running =
                prev_op.running().is_some() && prev_op.running_incarnation().is_some();

            if prev_has_running && start_is_settled_unload && next_is_settled_resume {
                let mut end = start + 2;
                while end < len {
                    let candidate = &self.operations[end];
                    if matches!(
                        candidate.intent.request.operation,
                        LifecycleOperation::Unload { .. }
                    ) && candidate
                        .unloaded
                        .as_ref()
                        .is_some_and(|obs| obs.outcome.unloaded().is_some())
                    {
                        return Some(start..end);
                    }
                    if !is_settled_cycle_interior(candidate, confirmed_version) {
                        break;
                    }
                    end += 1;
                }
            }
            start += 1;
        }
        None
    }

    pub(crate) fn compact_oldest_settled_cycle(&mut self) -> bool {
        let Some(range) = self.find_oldest_compactable_cycle() else {
            return false;
        };
        if range.start == 0 || range.end >= self.operations.len() {
            return false;
        }
        let prev_version = self.operations[range.start - 1].intent.accepted_version;
        let next_op = &self.operations[range.end];
        let next_version = next_op.intent.accepted_version;
        let ExpectedSession::Version(next_expected) = next_op.intent.request.binding.expected
        else {
            return false;
        };
        let LifecycleOperation::Unload {
            source_incarnation, ..
        } = next_op.intent.request.operation
        else {
            return false;
        };
        let mut first_version = self.operations[range.start].intent.accepted_version;
        let mut max_version = 0u64;
        let mut max_capture = 0u64;
        let mut max_sampled_ms = 0u64;
        let mut saw_sampled = false;
        let mut index = range.start;
        while index < range.end {
            let record = &self.operations[index];
            if record.intent.accepted_version > max_version {
                max_version = record.intent.accepted_version;
            }
            if let LifecycleOperation::Unload { capture, .. } = record.intent.request.operation {
                let value = capture.get();
                if value > max_capture {
                    max_capture = value;
                }
            }
            if let Some(at_ms) = record.acceptance_time.sampled_at_ms()
                && (!saw_sampled || at_ms > max_sampled_ms)
            {
                max_sampled_ms = at_ms;
                saw_sampled = true;
            }
            index += 1;
        }
        if first_version < 2
            || max_version < 2
            || max_capture < 1
            || !saw_sampled
            || next_expected < max_version
            || next_expected >= next_version
        {
            return false;
        }

        let mut remaining_spans = Vec::with_capacity(self.compacted_cycle_spans.len() + 1);
        for span in self.compacted_cycle_spans.drain(..) {
            if span.first_version > prev_version && span.through_version < next_version {
                if span.first_version < first_version {
                    first_version = span.first_version;
                }
                if span.max_capture > max_capture {
                    max_capture = span.max_capture;
                }
            } else {
                remaining_spans.push(span);
            }
        }
        let merged = CompactedCycleSpan {
            first_version,
            through_version: next_expected,
            max_capture,
            end_incarnation: source_incarnation.get(),
        };
        let insert_at = remaining_spans
            .iter()
            .position(|span| span.first_version > merged.first_version)
            .unwrap_or(remaining_spans.len());
        remaining_spans.insert(insert_at, merged);
        self.compacted_cycle_spans = remaining_spans;
        self.compacted_cycle_through = self
            .compacted_cycle_spans
            .last()
            .map(|span| span.through_version);
        self.compacted_capture_highwater = self
            .compacted_cycle_spans
            .last()
            .map(|span| span.max_capture);
        self.compacted_cycle_sampled_max_ms = Some(self.compacted_cycle_sampled_max_ms.map_or(
            max_sampled_ms,
            |prev| {
                if prev > max_sampled_ms {
                    prev
                } else {
                    max_sampled_ms
                }
            },
        ));
        self.operations.drain(range);
        true
    }

    pub(crate) fn is_sdk_bridged_before(&self, prior_version: u64, first_version: u64) -> bool {
        if first_version == prior_version.saturating_add(1) {
            return true;
        }
        let Some(sdk_version) = first_version.checked_sub(1) else {
            return false;
        };
        self.compacted_sdk_through
            .is_some_and(|sdk| sdk_version <= sdk)
            && self
                .confirmed_renewal
                .as_ref()
                .is_some_and(|confirmed| sdk_version < confirmed.request.accepted_version)
    }

    pub(crate) fn matching_cycle_span(
        &self,
        prior_version: u64,
        expected: ExpectedSession,
    ) -> Option<&CompactedCycleSpan> {
        let ExpectedSession::Version(expected_version) = expected else {
            return None;
        };
        self.compacted_cycle_spans.iter().find(|span| {
            span.through_version == expected_version
                && prior_version < span.first_version
                && self.is_sdk_bridged_before(prior_version, span.first_version)
                && !self.operations.iter().any(|record| {
                    record.intent.accepted_version > prior_version
                        && record.intent.accepted_version <= span.through_version
                })
        })
    }

    pub(crate) fn compacted_capture_highwater_before(&self, version: u64) -> u64 {
        let mut highwater = 0u64;
        for span in &self.compacted_cycle_spans {
            if span.through_version < version && span.max_capture > highwater {
                highwater = span.max_capture;
            }
        }
        highwater
    }

    pub(crate) fn valid_cycle_compaction_fields(&self, last_accepted_version: u64) -> bool {
        if self.compacted_cycle_spans.is_empty() {
            return self.compacted_cycle_through.is_none()
                && self.compacted_capture_highwater.is_none()
                && self.compacted_cycle_sampled_max_ms.is_none();
        }
        if self.compacted_cycle_spans.len() >= self.operations.len()
            || self.compacted_cycle_sampled_max_ms.is_none()
        {
            return false;
        }
        let mut prev_span: Option<&CompactedCycleSpan> = None;
        for span in &self.compacted_cycle_spans {
            if span.first_version < 2
                || span.first_version >= span.through_version
                || span.through_version >= last_accepted_version
                || span.max_capture < 1
                || span.end_incarnation < 2
            {
                return false;
            }
            if let Some(prev) = prev_span
                && (prev.through_version >= span.first_version
                    || prev.max_capture >= span.max_capture
                    || prev.end_incarnation >= span.end_incarnation)
            {
                return false;
            }
            let Some(pair_index) = self.operations.windows(2).position(|pair| {
                pair[0].intent.accepted_version < span.first_version
                    && span.through_version < pair[1].intent.accepted_version
            }) else {
                return false;
            };
            let prev_op = &self.operations[pair_index];
            let next_op = &self.operations[pair_index + 1];
            let LifecycleOperation::Unload {
                source_incarnation, ..
            } = next_op.intent.request.operation
            else {
                return false;
            };
            if next_op.intent.request.binding.expected
                != ExpectedSession::Version(span.through_version)
                || source_incarnation.get() != span.end_incarnation
                || prev_op
                    .running_incarnation()
                    .is_none_or(|prev_inc| span.end_incarnation <= prev_inc.get())
                || !self.is_sdk_bridged_before(prev_op.intent.accepted_version, span.first_version)
            {
                return false;
            }
            prev_span = Some(span);
        }
        self.compacted_cycle_through
            == self
                .compacted_cycle_spans
                .last()
                .map(|span| span.through_version)
            && self.compacted_capture_highwater
                == self
                    .compacted_cycle_spans
                    .last()
                    .map(|span| span.max_capture)
    }

    pub(crate) fn compact_for_followup_if_needed(
        &self,
        operations_per_sandbox: u16,
        is_destroy: bool,
        reject_capacity_directly: bool,
        host_supports_compaction: bool,
    ) -> Result<Self, DecisionError> {
        let mut working = self.clone();
        let has_compactable_settled_cycle =
            host_supports_compaction && working.find_oldest_compactable_cycle().is_some();
        match decide_settled_cycle_compaction(
            working.operations.len(),
            operations_per_sandbox,
            has_compactable_settled_cycle,
            is_destroy,
        ) {
            CycleCompactionDecision::NoCompactionNeeded => {}
            CycleCompactionDecision::CompactOldestSettledCycle => {
                if !working.compact_oldest_settled_cycle() {
                    return Err(DecisionError::Invalid);
                }
            }
            CycleCompactionDecision::RejectCapacity => {
                if reject_capacity_directly {
                    return Err(DecisionError::Capacity);
                }
            }
        }
        Ok(working)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decide_settled_cycle_compaction_covers_all_branches() {
        // Below cap - 1: no compaction needed (for both regular and destroy).
        assert_eq!(
            decide_settled_cycle_compaction(2, 5, false, false),
            CycleCompactionDecision::NoCompactionNeeded
        );
        assert_eq!(
            decide_settled_cycle_compaction(2, 5, true, false),
            CycleCompactionDecision::NoCompactionNeeded
        );

        // At cap - 1: Destroy always fits without compaction.
        assert_eq!(
            decide_settled_cycle_compaction(4, 5, false, true),
            CycleCompactionDecision::NoCompactionNeeded
        );
        assert_eq!(
            decide_settled_cycle_compaction(4, 5, true, true),
            CycleCompactionDecision::NoCompactionNeeded
        );

        // At cap - 1: non-Destroy compacts when cap >= 4 and a settled cycle exists.
        assert_eq!(
            decide_settled_cycle_compaction(4, 5, true, false),
            CycleCompactionDecision::CompactOldestSettledCycle
        );
        assert_eq!(
            decide_settled_cycle_compaction(3, 4, true, false),
            CycleCompactionDecision::CompactOldestSettledCycle
        );

        // At cap - 1: rejects when no settled cycle exists or cap < 4.
        assert_eq!(
            decide_settled_cycle_compaction(4, 5, false, false),
            CycleCompactionDecision::RejectCapacity
        );
        assert_eq!(
            decide_settled_cycle_compaction(2, 3, true, false),
            CycleCompactionDecision::RejectCapacity
        );
        assert_eq!(
            decide_settled_cycle_compaction(0, 1, true, false),
            CycleCompactionDecision::RejectCapacity
        );

        // At or above cap: rejects even Destroy or with compactable cycle.
        assert_eq!(
            decide_settled_cycle_compaction(5, 5, true, false),
            CycleCompactionDecision::RejectCapacity
        );
        assert_eq!(
            decide_settled_cycle_compaction(5, 5, true, true),
            CycleCompactionDecision::RejectCapacity
        );
    }

    #[test]
    fn valid_compacted_version_link_covers_sdk_and_cycle_compaction() {
        assert!(!valid_compacted_version_link(
            1,
            ExpectedSession::Absent,
            None,
            None,
            None,
            5,
        ));
        assert!(valid_compacted_version_link(
            1,
            ExpectedSession::Version(1),
            None,
            None,
            None,
            2,
        ));
        // SDK compaction hole.
        assert!(valid_compacted_version_link(
            1,
            ExpectedSession::Version(2),
            Some(2),
            Some(3),
            None,
            3,
        ));
        // Cycle compaction hole: prior_version < exp <= through < current_max_version.
        assert!(valid_compacted_version_link(
            1,
            ExpectedSession::Version(3),
            None,
            None,
            Some(3),
            4,
        ));
        assert!(valid_compacted_version_link(
            1,
            ExpectedSession::Version(2),
            None,
            None,
            Some(3),
            4,
        ));
        // Boundary rejections.
        assert!(!valid_compacted_version_link(
            1,
            ExpectedSession::Version(4),
            None,
            None,
            Some(3),
            4,
        ));
        assert!(!valid_compacted_version_link(
            1,
            ExpectedSession::Version(3),
            None,
            None,
            Some(3),
            3,
        ));
        assert!(!valid_compacted_version_link(
            3,
            ExpectedSession::Version(4),
            None,
            None,
            Some(3),
            5,
        ));
        assert!(!valid_compacted_version_link(
            4,
            ExpectedSession::Version(3),
            None,
            None,
            Some(3),
            5,
        ));
    }

    #[test]
    fn next_capture_with_highwater_takes_max_and_checks_overflow() {
        assert_eq!(next_capture_with_highwater(0, 0), Ok(1));
        assert_eq!(next_capture_with_highwater(5, 2), Ok(6));
        assert_eq!(next_capture_with_highwater(2, 5), Ok(6));
        assert_eq!(next_capture_with_highwater(5, 5), Ok(6));
        assert_eq!(
            next_capture_with_highwater(u64::MAX, 0),
            Err(DecisionError::Exhausted)
        );
        assert_eq!(
            next_capture_with_highwater(0, u64::MAX),
            Err(DecisionError::Exhausted)
        );
    }
}
