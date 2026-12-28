//! Constructive O(1) network namespace retirement checks.

use super::RuntimeError;
use super::helper_gate::HelperGateTrackedStatus;
use std::{ffi::OsStr, fs::File, io::Read, os::unix::ffi::OsStrExt, path::Path};

const MAX_MOUNTINFO_BYTES: u64 = 16 * 1024 * 1024;

fn decode_mountinfo_path(raw: &[u8]) -> Result<Vec<u8>, RuntimeError> {
    let mut out = Vec::with_capacity(raw.len());
    let mut index = 0;
    while index < raw.len() {
        if raw[index] == b'\\' {
            if index + 3 >= raw.len() {
                return Err(RuntimeError::Protocol("truncated mountinfo octal escape"));
            }
            let d0 = raw[index + 1];
            let d1 = raw[index + 2];
            let d2 = raw[index + 3];
            if !(b'0'..=b'3').contains(&d0)
                || !(b'0'..=b'7').contains(&d1)
                || !(b'0'..=b'7').contains(&d2)
            {
                return Err(RuntimeError::Protocol("invalid mountinfo octal escape"));
            }
            let byte = ((d0 - b'0') << 6) | ((d1 - b'0') << 3) | (d2 - b'0');
            if byte == 0 {
                return Err(RuntimeError::Protocol("NUL byte in mountinfo mountpoint"));
            }
            out.push(byte);
            index += 4;
        } else {
            out.push(raw[index]);
            index += 1;
        }
    }
    Ok(out)
}

fn parse_mountinfo_mountpoint(line: &[u8]) -> Result<&[u8], RuntimeError> {
    if line.is_empty() {
        return Err(RuntimeError::Protocol("empty line in mountinfo"));
    }
    let mut fields = line.split(|&byte| byte == b' ');
    let _mount_id = fields
        .next()
        .filter(|field| !field.is_empty())
        .ok_or(RuntimeError::Protocol("malformed mountinfo mount ID"))?;
    let _parent_id = fields
        .next()
        .filter(|field| !field.is_empty())
        .ok_or(RuntimeError::Protocol("malformed mountinfo parent ID"))?;
    let _major_minor = fields
        .next()
        .filter(|field| !field.is_empty())
        .ok_or(RuntimeError::Protocol("malformed mountinfo device"))?;
    let _root = fields
        .next()
        .filter(|field| !field.is_empty())
        .ok_or(RuntimeError::Protocol("malformed mountinfo root"))?;
    let mountpoint = fields
        .next()
        .filter(|field| !field.is_empty())
        .ok_or(RuntimeError::Protocol("malformed mountinfo mountpoint"))?;
    let _mount_options = fields
        .next()
        .filter(|field| !field.is_empty())
        .ok_or(RuntimeError::Protocol("malformed mountinfo mount options"))?;

    let mut found_separator = false;
    let mut post_separator_count = 0usize;
    for field in fields {
        if found_separator {
            post_separator_count += 1;
        } else {
            if field.is_empty() {
                return Err(RuntimeError::Protocol("malformed mountinfo field spacing"));
            }
            if field == b"-" {
                found_separator = true;
            }
        }
    }
    if !found_separator || post_separator_count < 2 {
        return Err(RuntimeError::Protocol("malformed mountinfo separator"));
    }
    Ok(mountpoint)
}

/// Inspect `/proc/self/mountinfo` bytes for an active mount at `target`.
///
/// Decodes `/proc/self/mountinfo` 5th-field octal escapes (`\040`, `\011`,
/// `\012`, `\134`, etc.) and validates line structure so malformed input
/// fails closed with an error.
///
/// # Errors
/// Rejects non-absolute target paths and malformed `/proc/self/mountinfo` lines.
pub(crate) fn mountinfo_contains_mountpoint(
    mountinfo: &[u8],
    target: &Path,
) -> Result<bool, RuntimeError> {
    if !target.is_absolute() {
        return Err(RuntimeError::InvalidConfiguration(
            "mountinfo target path must be absolute",
        ));
    }
    if mountinfo.is_empty() {
        return Ok(false);
    }
    let lines = mountinfo.strip_suffix(b"\n").unwrap_or(mountinfo);
    let mut found = false;
    for line in lines.split(|&byte| byte == b'\n') {
        let mountpoint_raw = parse_mountinfo_mountpoint(line)?;
        let decoded = decode_mountinfo_path(mountpoint_raw)?;
        if Path::new(OsStr::from_bytes(&decoded)) == target {
            found = true;
        }
    }
    Ok(found)
}

/// Confirm constructively that a named network namespace handle is absent from
/// `/run/netns` AND not mounted in `/proc/self/mountinfo`.
///
/// Fails closed to `Ok(false)` on any I/O/parse error, size bound exceedance,
/// still-present path, or active mount entry.
///
/// # Errors
/// Never surfaces transient mount observation failures as `true`; returns
/// `Ok(false)` on uncertainty to force `/proc` fallback.
#[allow(clippy::unnecessary_wraps)]
pub(crate) fn netns_handle_unmounted_and_removed(netns_path: &Path) -> Result<bool, RuntimeError> {
    if !netns_path.is_absolute() {
        return Ok(false);
    }
    match super::path_present(netns_path) {
        Ok(false) => {}
        Ok(true) | Err(_) => return Ok(false),
    }
    let Ok(file) = File::open("/proc/self/mountinfo") else {
        return Ok(false);
    };
    let mut bytes = Vec::new();
    if file
        .take(MAX_MOUNTINFO_BYTES + 1)
        .read_to_end(&mut bytes)
        .is_err()
    {
        return Ok(false);
    }
    if bytes.len() as u64 > MAX_MOUNTINFO_BYTES {
        return Ok(false);
    }
    match mountinfo_contains_mountpoint(&bytes, netns_path) {
        Ok(false) => Ok(true),
        Ok(true) | Err(_) => Ok(false),
    }
}

/// Constructive O(1) proof that no task or helper descriptor can still hold the
/// retired private network namespace: the isolated cgroup v2 leaf reached
/// `populated 0` and was removed via `rmdir`, every tracked helper child is
/// reaped with all `CLOEXEC` descriptors closed, and the named netns handle is
/// unmounted and removed.
#[must_use]
pub(crate) fn observe_netns_unheld_constructive(
    cgroup_empty_and_removed: bool,
    helper_status: HelperGateTrackedStatus,
    netns_removed: bool,
) -> bool {
    cgroup_empty_and_removed && helper_status.all_tracked_reaped_and_closed && netns_removed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mountinfo_detects_present_absent_and_octal_escaped_mountpoints() {
        let sample = concat!(
            "25 1 0:4 / / rw,relatime shared:1 - ext4 /dev/sda1 rw\n",
            "42 25 0:5 / /run/netns/vm-abc\\040def\\011tab\\012nl\\134slash rw,nosuid - nsfs nsfs rw\n",
            "43 25 0:5 / /run/netns/vm-plain rw,nosuid shared:2 - nsfs nsfs rw\n",
        )
        .as_bytes();

        assert!(mountinfo_contains_mountpoint(sample, Path::new("/run/netns/vm-plain")).unwrap());
        assert!(
            mountinfo_contains_mountpoint(
                sample,
                Path::new("/run/netns/vm-abc def\ttab\nnl\\slash")
            )
            .unwrap()
        );
        assert!(
            !mountinfo_contains_mountpoint(sample, Path::new("/run/netns/vm-missing")).unwrap()
        );
        assert!(!mountinfo_contains_mountpoint(b"", Path::new("/run/netns/vm-plain")).unwrap());
    }

    #[test]
    fn mountinfo_rejects_malformed_lines_and_invalid_escapes() {
        let cases: &[&[u8]] = &[
            b"\n",
            b"25 1 0:4 /\n",
            b"25 1 0:4 / /run/netns/vm-1 rw,nosuid\n",
            b"25 1 0:4 / /run/netns/vm-1 rw,nosuid - nsfs\n",
            b"25 1 0:4 / /run/netns/vm-\\080 rw,nosuid - nsfs nsfs rw\n",
            b"25 1 0:4 / /run/netns/vm-\\400 rw,nosuid - nsfs nsfs rw\n",
            b"25 1 0:4 / /run/netns/vm-\\000 rw,nosuid - nsfs nsfs rw\n",
            b"25 1 0:4 / /run/netns/vm-\\04 rw,nosuid - nsfs nsfs rw\n",
            b"25 1 0:4 / /run/netns/vm-1 rw,nosuid - nsfs nsfs rw\n\n",
        ];
        for malformed in cases {
            assert!(
                mountinfo_contains_mountpoint(malformed, Path::new("/run/netns/vm-1")).is_err(),
                "expected error for malformed mountinfo: {:?}",
                String::from_utf8_lossy(malformed)
            );
        }
        assert!(mountinfo_contains_mountpoint(b"", Path::new("relative/path")).is_err());
    }

    #[test]
    fn observe_netns_unheld_constructive_requires_all_three_witnesses() {
        let reaped = HelperGateTrackedStatus {
            all_tracked_reaped_and_closed: true,
        };
        let live = HelperGateTrackedStatus {
            all_tracked_reaped_and_closed: false,
        };
        assert!(observe_netns_unheld_constructive(true, reaped, true));
        assert!(!observe_netns_unheld_constructive(false, reaped, true));
        assert!(!observe_netns_unheld_constructive(true, live, true));
        assert!(!observe_netns_unheld_constructive(true, reaped, false));
    }

    #[test]
    fn netns_handle_unmounted_and_removed_fails_closed_for_existing_or_relative_paths() {
        let temp = tempfile::tempdir().unwrap();
        let existing = temp.path().join("vm-existing");
        std::fs::write(&existing, b"").unwrap();
        assert!(!netns_handle_unmounted_and_removed(&existing).unwrap());
        assert!(!netns_handle_unmounted_and_removed(Path::new("relative/netns")).unwrap());
        let absent = temp.path().join("vm-absent");
        assert!(netns_handle_unmounted_and_removed(&absent).unwrap());
    }
}
