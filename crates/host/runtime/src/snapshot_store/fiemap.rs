//! Safe `FIEMAP_FLAG_SYNC` extent matching for incremental `Merkle4M` chunk reuse.

use super::{
    FileStamp, invalid,
    merkle::{CHUNK_BYTES_U64, merkle_chunk_span},
};
use crate::{
    RuntimeError,
    snapshot_policy::{FiemapChunkDecision, decide_fiemap_chunk_reuse},
};
use fiemap::{Fiemap, FiemapExtentFlags, FiemapFlags};
use std::{
    fs::{File, Metadata},
    os::unix::fs::MetadataExt,
};

const UNSTABLE_EXTENT_FLAGS: FiemapExtentFlags = FiemapExtentFlags::UNKNOWN
    .union(FiemapExtentFlags::DELALLOC)
    .union(FiemapExtentFlags::UNWRITTEN)
    .union(FiemapExtentFlags::ENCODED)
    .union(FiemapExtentFlags::DATA_ENCRYPTED)
    .union(FiemapExtentFlags::NOT_ALIGNED)
    .union(FiemapExtentFlags::DATA_INLINE)
    .union(FiemapExtentFlags::DATA_TAIL);

const ALLOWED_CLEAN_EXTENT_FLAGS: FiemapExtentFlags = FiemapExtentFlags::LAST
    .union(FiemapExtentFlags::MERGED)
    .union(FiemapExtentFlags::SHARED);

#[derive(Clone, Copy, Debug)]
pub(crate) struct ExtentRecord {
    pub(crate) logical: u64,
    pub(crate) physical: u64,
    pub(crate) length: u64,
    pub(crate) flags: FiemapExtentFlags,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PhysicalSlice {
    offset_in_chunk: u64,
    len: u64,
    physical: u64,
}

#[derive(Debug)]
pub(crate) struct IncrementalChunkPlan {
    pub(crate) decisions: Vec<FiemapChunkDecision>,
    pub(crate) fiemap_supported: bool,
    pub(crate) child_chunk_has_data: Vec<bool>,
}

fn is_parent_sealed_0o400(meta: &Metadata) -> bool {
    meta.is_file() && meta.nlink() == 1 && (meta.mode() & 0o7777) == 0o400
}

fn flags_are_clean_shared(flags: FiemapExtentFlags) -> bool {
    !flags.intersects(UNSTABLE_EXTENT_FLAGS)
        && (flags.bits() & !ALLOWED_CLEAN_EXTENT_FLAGS.bits()) == 0
        && flags.contains(FiemapExtentFlags::SHARED)
}

fn extents_sorted_and_disjoint(extents: &[ExtentRecord]) -> bool {
    let mut prev_end = 0_u64;
    for ext in extents {
        if ext.length == 0 {
            return false;
        }
        let Some(logical_end) = ext.logical.checked_add(ext.length) else {
            return false;
        };
        if ext.physical.checked_add(ext.length).is_none() || ext.logical < prev_end {
            return false;
        }
        prev_end = logical_end;
    }
    true
}

fn collect_fiemap_extents(file: &File) -> Option<Vec<ExtentRecord>> {
    let mut extents = Vec::new();
    let mut prev_end = 0_u64;
    let mut saw_last = false;
    for item in Fiemap::with_flags(file, FiemapFlags::SYNC) {
        let ext = item.ok()?;
        if ext.fe_length == 0 {
            return None;
        }
        let logical_end = ext.fe_logical.checked_add(ext.fe_length)?;
        ext.fe_physical.checked_add(ext.fe_length)?;
        if ext.fe_logical < prev_end {
            return None;
        }
        prev_end = logical_end;
        saw_last = ext.fe_flags.contains(FiemapExtentFlags::LAST);
        extents.push(ExtentRecord {
            logical: ext.fe_logical,
            physical: ext.fe_physical,
            length: ext.fe_length,
            flags: ext.fe_flags,
        });
    }
    if !extents.is_empty() && !saw_last {
        return None;
    }
    Some(extents)
}

fn normalized_chunk_slices(
    extents: &[ExtentRecord],
    chunk_start: u64,
    chunk_end: u64,
) -> Option<Vec<PhysicalSlice>> {
    let start_idx =
        extents.partition_point(|ext| ext.logical.saturating_add(ext.length) <= chunk_start);
    let mut slices: Vec<PhysicalSlice> = Vec::new();
    for ext in &extents[start_idx..] {
        if ext.logical >= chunk_end {
            break;
        }
        if !flags_are_clean_shared(ext.flags) {
            return None;
        }
        let ext_end = ext.logical.checked_add(ext.length)?;
        let overlap_start = ext.logical.max(chunk_start);
        let overlap_end = ext_end.min(chunk_end);
        if overlap_start < overlap_end {
            let offset_in_chunk = overlap_start - chunk_start;
            let len = overlap_end - overlap_start;
            let physical = ext.physical.checked_add(overlap_start - ext.logical)?;
            if let Some(last) = slices.last_mut()
                && last.offset_in_chunk.checked_add(last.len) == Some(offset_in_chunk)
                && last.physical.checked_add(last.len) == Some(physical)
            {
                last.len = last.len.checked_add(len)?;
            } else {
                slices.push(PhysicalSlice {
                    offset_in_chunk,
                    len,
                    physical,
                });
            }
        }
    }
    Some(slices)
}

fn chunk_has_non_unwritten_extent(
    extents: &[ExtentRecord],
    chunk_start: u64,
    chunk_end: u64,
) -> bool {
    let start_idx =
        extents.partition_point(|ext| ext.logical.saturating_add(ext.length) <= chunk_start);
    for ext in &extents[start_idx..] {
        if ext.logical >= chunk_end {
            break;
        }
        let ext_end = ext.logical.saturating_add(ext.length);
        if ext.logical < chunk_end
            && ext_end > chunk_start
            && !ext.flags.contains(FiemapExtentFlags::UNWRITTEN)
        {
            return true;
        }
    }
    false
}

fn chunks_match_cleanly(
    child_extents: &[ExtentRecord],
    parent_extents: &[ExtentRecord],
    chunk_start: u64,
    chunk_end: u64,
) -> bool {
    match (
        normalized_chunk_slices(child_extents, chunk_start, chunk_end),
        normalized_chunk_slices(parent_extents, chunk_start, chunk_end),
    ) {
        (Some(child_slices), Some(parent_slices)) => child_slices == parent_slices,
        _ => false,
    }
}

#[allow(clippy::too_many_arguments, clippy::fn_params_excessive_bools)]
pub(crate) fn decide_chunks_from_extents(
    fiemap_supported: bool,
    parent_sidecar_verified: bool,
    parent_stamp_unchanged: bool,
    parent_sealed_0o400: bool,
    child_length: u64,
    parent_length: u64,
    child_extents: &[ExtentRecord],
    parent_extents: &[ExtentRecord],
) -> Result<(Vec<FiemapChunkDecision>, Vec<bool>), RuntimeError> {
    let num_chunks = usize::try_from(child_length.div_ceil(CHUNK_BYTES_U64))
        .map_err(|_| invalid("merkle chunk count overflow"))?;
    let extents_valid = fiemap_supported
        && extents_sorted_and_disjoint(child_extents)
        && extents_sorted_and_disjoint(parent_extents);
    let mut decisions = Vec::with_capacity(num_chunks);
    let mut child_chunk_has_data = Vec::with_capacity(num_chunks);
    for idx in 0..num_chunks {
        let idx_u64 = u64::try_from(idx).map_err(|_| invalid("merkle chunk index overflow"))?;
        let (chunk_start, chunk_len) = merkle_chunk_span(child_length, idx_u64)
            .ok_or_else(|| invalid("merkle chunk span overflow"))?;
        let chunk_end = chunk_start
            .checked_add(chunk_len)
            .ok_or_else(|| invalid("merkle chunk end overflow"))?;
        let has_data =
            extents_valid && chunk_has_non_unwritten_extent(child_extents, chunk_start, chunk_end);
        let chunk_extents_clean = extents_valid
            && chunks_match_cleanly(child_extents, parent_extents, chunk_start, chunk_end);
        let decision = decide_fiemap_chunk_reuse(
            extents_valid,
            parent_sidecar_verified,
            parent_stamp_unchanged,
            parent_sealed_0o400,
            chunk_extents_clean,
            child_length,
            parent_length,
            chunk_end,
        );
        decisions.push(decision);
        child_chunk_has_data.push(has_data);
    }
    Ok((decisions, child_chunk_has_data))
}

pub(crate) fn plan_incremental_chunks(
    child_file: &File,
    child_length: u64,
    parent_file: &File,
    parent_expected_stamp: &FileStamp,
    parent_sidecar_verified: bool,
) -> Result<IncrementalChunkPlan, RuntimeError> {
    let before_meta = parent_file.metadata().ok();
    let before_sealed = before_meta.as_ref().is_some_and(is_parent_sealed_0o400);
    let before_stamp_ok = before_meta
        .as_ref()
        .is_some_and(|meta| FileStamp::from_metadata(meta) == *parent_expected_stamp);

    let child_before = child_file.metadata().ok();
    let child_before_ok = child_before.as_ref().is_some_and(|meta| {
        meta.is_file() && meta.dev() == parent_expected_stamp.device && meta.len() == child_length
    });

    let parent_extents = collect_fiemap_extents(parent_file);
    let child_extents = collect_fiemap_extents(child_file);

    let after_meta = parent_file.metadata().ok();
    let after_sealed = after_meta.as_ref().is_some_and(is_parent_sealed_0o400);
    let after_stamp_ok = after_meta
        .as_ref()
        .is_some_and(|meta| FileStamp::from_metadata(meta) == *parent_expected_stamp);

    let child_after = child_file.metadata().ok();
    let child_stamp_unchanged = match (child_before.as_ref(), child_after.as_ref()) {
        (Some(b), Some(a)) => FileStamp::from_metadata(b) == FileStamp::from_metadata(a),
        _ => false,
    };

    let parent_sealed_0o400 = before_sealed && after_sealed;
    let parent_stamp_unchanged = before_stamp_ok && after_stamp_ok;

    let (fiemap_supported, child_vec, parent_vec) = match (
        child_before_ok && child_stamp_unchanged,
        child_extents,
        parent_extents,
    ) {
        (true, Some(c), Some(p)) => (true, c, p),
        _ => (false, Vec::new(), Vec::new()),
    };

    let (decisions, child_chunk_has_data) = decide_chunks_from_extents(
        fiemap_supported,
        parent_sidecar_verified,
        parent_stamp_unchanged,
        parent_sealed_0o400,
        child_length,
        parent_expected_stamp.length,
        &child_vec,
        &parent_vec,
    )?;

    Ok(IncrementalChunkPlan {
        decisions,
        fiemap_supported,
        child_chunk_has_data,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const FOUR_MIB: u64 = CHUNK_BYTES_U64;

    fn shared(logical: u64, physical: u64, length: u64) -> ExtentRecord {
        ExtentRecord {
            logical,
            physical,
            length,
            flags: FiemapExtentFlags::SHARED,
        }
    }

    #[test]
    fn matching_shared_extents_coalesced_and_holes_reuse_clean_chunks_only() {
        let len = 3 * FOUR_MIB + 1234;
        // Parent: chunk 0 = [0, 4M) shared; chunk 1 = hole; chunk 2 = [8M, 9M) + [10M, 12M) shared; chunk 3 = tail shared
        let parent = vec![
            shared(0, 100_000, FOUR_MIB),
            shared(2 * FOUR_MIB, 200_000, 1024 * 1024),
            shared(2 * FOUR_MIB + 2 * 1024 * 1024, 300_000, 2 * 1024 * 1024),
            shared(3 * FOUR_MIB, 400_000, 1234),
        ];
        // Child splits chunk 0 into two physically-contiguous slices, matches chunk 1..3
        let child = vec![
            shared(0, 100_000, 2 * 1024 * 1024),
            shared(2 * 1024 * 1024, 100_000 + 2 * 1024 * 1024, 2 * 1024 * 1024),
            shared(2 * FOUR_MIB, 200_000, 1024 * 1024),
            shared(2 * FOUR_MIB + 2 * 1024 * 1024, 300_000, 2 * 1024 * 1024),
            ExtentRecord {
                logical: 3 * FOUR_MIB,
                physical: 400_000,
                length: 1234,
                flags: FiemapExtentFlags::SHARED | FiemapExtentFlags::LAST,
            },
        ];
        let (decisions, has_data) =
            decide_chunks_from_extents(true, true, true, true, len, len, &child, &parent).unwrap();
        assert_eq!(decisions, vec![FiemapChunkDecision::ReuseParentLeaf; 4]);
        assert_eq!(has_data, vec![true, false, true, true]);
    }

    #[test]
    fn speculative_preallocation_beyond_eof_does_not_taint_in_bounds_chunks() {
        let len = FOUR_MIB + 4096;
        let parent = vec![
            shared(0, 500_000, FOUR_MIB),
            shared(FOUR_MIB, 600_000, 4096),
        ];
        let child = vec![
            shared(0, 500_000, FOUR_MIB),
            shared(FOUR_MIB, 600_000, 4096),
            ExtentRecord {
                logical: FOUR_MIB + 4096,
                physical: 700_000,
                length: 4096,
                flags: FiemapExtentFlags::UNWRITTEN | FiemapExtentFlags::LAST,
            },
        ];
        let (decisions, _) =
            decide_chunks_from_extents(true, true, true, true, len, len, &child, &parent).unwrap();
        assert_eq!(decisions, vec![FiemapChunkDecision::ReuseParentLeaf; 2]);
    }

    #[test]
    fn unstable_flags_missing_shared_or_mismatches_fail_closed_to_rehash() {
        let len = 2 * FOUR_MIB;
        let base = vec![shared(0, 100_000, 2 * FOUR_MIB)];

        for unstable in [
            FiemapExtentFlags::UNKNOWN,
            FiemapExtentFlags::DELALLOC,
            FiemapExtentFlags::UNWRITTEN,
            FiemapExtentFlags::ENCODED,
            FiemapExtentFlags::DATA_ENCRYPTED,
            FiemapExtentFlags::NOT_ALIGNED,
            FiemapExtentFlags::DATA_INLINE,
            FiemapExtentFlags::DATA_TAIL,
            FiemapExtentFlags::from_bits_retain(1 << 30),
        ] {
            let child = vec![
                shared(0, 100_000, FOUR_MIB),
                ExtentRecord {
                    logical: FOUR_MIB,
                    physical: 100_000 + FOUR_MIB,
                    length: FOUR_MIB,
                    flags: FiemapExtentFlags::SHARED | unstable,
                },
            ];
            let (decisions, _) =
                decide_chunks_from_extents(true, true, true, true, len, len, &child, &base)
                    .unwrap();
            assert_eq!(
                decisions,
                vec![
                    FiemapChunkDecision::ReuseParentLeaf,
                    FiemapChunkDecision::RehashFromDisk
                ],
                "unstable flag {unstable:?} must fail closed"
            );
        }

        // Missing SHARED flag in chunk 1
        let unshared_child = vec![
            shared(0, 100_000, FOUR_MIB),
            ExtentRecord {
                logical: FOUR_MIB,
                physical: 100_000 + FOUR_MIB,
                length: FOUR_MIB,
                flags: FiemapExtentFlags::LAST,
            },
        ];
        let (decisions, _) =
            decide_chunks_from_extents(true, true, true, true, len, len, &unshared_child, &base)
                .unwrap();
        assert_eq!(
            decisions,
            vec![
                FiemapChunkDecision::ReuseParentLeaf,
                FiemapChunkDecision::RehashFromDisk
            ]
        );

        // Physical address mismatch in chunk 1
        let phys_mismatch = vec![
            shared(0, 100_000, FOUR_MIB),
            shared(FOUR_MIB, 999_999, FOUR_MIB),
        ];
        let (decisions, _) =
            decide_chunks_from_extents(true, true, true, true, len, len, &phys_mismatch, &base)
                .unwrap();
        assert_eq!(
            decisions,
            vec![
                FiemapChunkDecision::ReuseParentLeaf,
                FiemapChunkDecision::RehashFromDisk
            ]
        );

        // Hole punched in chunk 1 of child
        let punched_child = vec![shared(0, 100_000, FOUR_MIB)];
        let (decisions, _) =
            decide_chunks_from_extents(true, true, true, true, len, len, &punched_child, &base)
                .unwrap();
        assert_eq!(
            decisions,
            vec![
                FiemapChunkDecision::ReuseParentLeaf,
                FiemapChunkDecision::RehashFromDisk
            ]
        );

        // Any guard false -> all chunks RehashFromDisk
        for (supported, verified, unchanged, sealed, clen, plen) in [
            (false, true, true, true, len, len),
            (true, false, true, true, len, len),
            (true, true, false, true, len, len),
            (true, true, true, false, len, len),
            (true, true, true, true, len + 1, len),
        ] {
            let (decisions, _) = decide_chunks_from_extents(
                supported, verified, unchanged, sealed, clen, plen, &base, &base,
            )
            .unwrap();
            assert!(
                decisions
                    .iter()
                    .all(|d| *d == FiemapChunkDecision::RehashFromDisk)
            );
        }
    }

    #[test]
    fn same_device_and_child_stamp_required() {
        use std::fs::Permissions;
        use std::io::Write as _;
        use std::os::unix::fs::PermissionsExt as _;

        let dir = tempfile::tempdir().unwrap();
        let parent_path = dir.path().join("parent.bin");
        let child_path = dir.path().join("child.bin");

        let mut parent = File::options()
            .create_new(true)
            .read(true)
            .write(true)
            .open(&parent_path)
            .unwrap();
        parent.write_all(&[0xAB; 4096]).unwrap();
        parent.sync_all().unwrap();
        parent
            .set_permissions(Permissions::from_mode(0o400))
            .unwrap();
        let parent_stamp = FileStamp::from_metadata(&parent.metadata().unwrap());

        let mut child = File::options()
            .create_new(true)
            .read(true)
            .write(true)
            .open(&child_path)
            .unwrap();
        child.write_all(&[0xAB; 4096]).unwrap();
        child.sync_all().unwrap();

        // 1. Cross-device mismatch via differing parent_expected_stamp.device -> fiemap_supported = false
        let mut wrong_dev_stamp = parent_stamp.clone();
        wrong_dev_stamp.device ^= 1;
        let plan = plan_incremental_chunks(&child, 4096, &parent, &wrong_dev_stamp, true).unwrap();
        assert!(!plan.fiemap_supported);
        assert_eq!(plan.decisions, vec![FiemapChunkDecision::RehashFromDisk]);

        // 2. Child length mismatch -> fiemap_supported = false
        let plan_len = plan_incremental_chunks(&child, 8192, &parent, &parent_stamp, true).unwrap();
        assert!(!plan_len.fiemap_supported);
        assert_eq!(
            plan_len.decisions,
            vec![FiemapChunkDecision::RehashFromDisk]
        );

        // 3. Real cross-device check if /dev/shm is a separate device
        if let Ok(shm_dir) = tempfile::tempdir_in("/dev/shm") {
            let shm_path = shm_dir.path().join("child-shm.bin");
            let mut shm_child = File::options()
                .create_new(true)
                .read(true)
                .write(true)
                .open(&shm_path)
                .unwrap();
            shm_child.write_all(&[0xAB; 4096]).unwrap();
            shm_child.sync_all().unwrap();
            if shm_child.metadata().unwrap().dev() != parent_stamp.device {
                let shm_plan =
                    plan_incremental_chunks(&shm_child, 4096, &parent, &parent_stamp, true)
                        .unwrap();
                assert!(!shm_plan.fiemap_supported);
                assert_eq!(
                    shm_plan.decisions,
                    vec![FiemapChunkDecision::RehashFromDisk]
                );
            }
        }
    }
}
