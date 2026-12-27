#!/usr/bin/env bash
# Ephemeral end-to-end smoke check for unified Firecracker v1.16.1 +
# unpatched Linux 6.1.176 (CONFIG_BTRFS_FS=y) covering both Mode 1
# (dirty-page tracking, Full + Diff snapshot, SIGKILL, restore with 0 B loss
# and same guest PID) and Mode 2 (zero-initrd, zero-.ko in-guest Btrfs mount,
# subvolume create/snapshot/isolation/delete).
#
# Creates all disks and sockets inside a temporary work directory and removes
# all spawned Firecracker processes and temp files on exit.

set -euo pipefail

readonly DEFAULT_VMLINUX_SHA256="2b5a7cfa8ba7896ae23561144d94ffc0af44c259a6eed0c6b771439f624bf559"
readonly DEFAULT_FC_VERSION="Firecracker v1.16.1"

usage() {
  cat <<'EOF'
Usage: scripts/smoke-unified-firecracker.sh [options]

Options:
  --firecracker PATH              Path to firecracker binary (default: `command -v firecracker`)
  --vmlinux PATH                  Path to unified vmlinux (required, or set VMLINUX_PATH)
  --expected-vmlinux-sha256 HEX   Expected vmlinux SHA-256 (default: 2b5a7cfa...bf559)
  --expected-fc-version STR       Expected substring in `firecracker --version` (default: "Firecracker v1.16.1")
  --work-dir PATH                 Temp work directory (default: mktemp -d; deleted on exit)
  -h, --help                      Show this help

Requires host tools: python3, sha256sum, truncate, mkfs.ext4, mkfs.btrfs,
btrfs, static busybox, ldd, and read/write /dev/kvm access (run as root or a
user in the kvm group).
EOF
}

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

require_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "missing required host command: $1"
}

FIRECRACKER_BIN="${FIRECRACKER_BIN:-}"
VMLINUX_PATH="${VMLINUX_PATH:-}"
EXPECTED_VMLINUX_SHA256="${DEFAULT_VMLINUX_SHA256}"
EXPECTED_FC_VERSION="${DEFAULT_FC_VERSION}"
WORK_DIR=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --firecracker)
      FIRECRACKER_BIN="${2:-}"
      shift 2
      ;;
    --vmlinux)
      VMLINUX_PATH="${2:-}"
      shift 2
      ;;
    --expected-vmlinux-sha256)
      EXPECTED_VMLINUX_SHA256="${2:-}"
      shift 2
      ;;
    --expected-fc-version)
      EXPECTED_FC_VERSION="${2:-}"
      shift 2
      ;;
    --work-dir)
      WORK_DIR="${2:-}"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option: $1"
      ;;
  esac
done

if [[ -z "${FIRECRACKER_BIN}" ]]; then
  FIRECRACKER_BIN="$(command -v firecracker 2>/dev/null || true)"
fi
[[ -n "${FIRECRACKER_BIN}" && -x "${FIRECRACKER_BIN}" ]] \
  || die "firecracker binary not found or not executable; pass --firecracker PATH"
[[ -n "${VMLINUX_PATH}" && -r "${VMLINUX_PATH}" ]] \
  || die "vmlinux not found or not readable; pass --vmlinux PATH"

for cmd in python3 sha256sum truncate mkfs.ext4 mkfs.btrfs btrfs busybox ldd awk grep; do
  require_cmd "${cmd}"
done

[[ -r /dev/kvm && -w /dev/kvm ]] \
  || die "/dev/kvm is not read/write for current user (run with kvm group access or as root)"

ACTUAL_VMLINUX_SHA256="$(sha256sum "${VMLINUX_PATH}" | awk '{print $1}')"
if [[ "${ACTUAL_VMLINUX_SHA256}" != "${EXPECTED_VMLINUX_SHA256}" ]]; then
  die "vmlinux SHA-256 mismatch: expected ${EXPECTED_VMLINUX_SHA256}, got ${ACTUAL_VMLINUX_SHA256}"
fi
printf 'OK vmlinux sha256: %s\n' "${ACTUAL_VMLINUX_SHA256}"

FC_VERSION_OUT="$("${FIRECRACKER_BIN}" --version 2>&1 | head -n 1)"
if [[ "${FC_VERSION_OUT}" != *"${EXPECTED_FC_VERSION}"* ]]; then
  die "Firecracker version mismatch: expected substring '${EXPECTED_FC_VERSION}', got '${FC_VERSION_OUT}'"
fi
printf 'OK firecracker version: %s\n' "${FC_VERSION_OUT}"

if [[ -z "${WORK_DIR}" ]]; then
  WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/fc-unified-smoke.XXXXXX")"
  CLEAN_NEEDED="1"
else
  mkdir -p "${WORK_DIR}"
  CLEAN_NEEDED="0"
fi
WORK_DIR="$(cd "${WORK_DIR}" && pwd)"
chmod 0755 "${WORK_DIR}"

cleanup() {
  local rc=$?
  if [[ -f "${WORK_DIR}/pids" ]]; then
    while IFS= read -r pid; do
      [[ -n "${pid}" ]] || continue
      kill -9 "${pid}" >/dev/null 2>&1 || true
    done < "${WORK_DIR}/pids"
  fi
  if [[ "${CLEAN_NEEDED}" == "1" && -d "${WORK_DIR}" ]]; then
    rm -rf "${WORK_DIR}"
  fi
  exit "${rc}"
}
trap cleanup EXIT INT TERM

# Build minimal ephemeral rootfs (static busybox + host btrfs CLI + shared libs).
# Zero initrd and zero kernel modules (.ko).
ROOTFS_DIR="${WORK_DIR}/rootfs"
mkdir -p "${ROOTFS_DIR}"/{bin,sbin,etc,proc,sys,dev,run,tmp,mnt/btrfs,usr/bin,lib64}

BUSYBOX_BIN="$(command -v busybox)"
if ldd "${BUSYBOX_BIN}" >/dev/null 2>&1 && ldd "${BUSYBOX_BIN}" | grep -q '=>'; then
  die "expected statically linked busybox at ${BUSYBOX_BIN}"
fi
cp -L "${BUSYBOX_BIN}" "${ROOTFS_DIR}/bin/busybox"
chmod 0755 "${ROOTFS_DIR}/bin/busybox"

for applet in sh test '[' mount umount mkdir cat echo sleep sync sha256sum dd grep zcat gunzip rm ls cut tr poweroff reboot uname ps kill touch stat head tail seq; do
  ln -sf /bin/busybox "${ROOTFS_DIR}/bin/${applet}"
done

BTRFS_BIN="$(command -v btrfs)"
cp -L "${BTRFS_BIN}" "${ROOTFS_DIR}/usr/bin/btrfs"
chmod 0755 "${ROOTFS_DIR}/usr/bin/btrfs"

while IFS= read -r lib; do
  [[ -f "${lib}" ]] || continue
  dest="${ROOTFS_DIR}${lib}"
  mkdir -p "$(dirname "${dest}")"
  cp -L "${lib}" "${dest}"
done < <(ldd "${BTRFS_BIN}" | awk '
  /=> \// { print $3 }
  /^[[:space:]]*\// { print $1 }
' | sort -u)

cat > "${ROOTFS_DIR}/sbin/init" <<'INIT_EOF'
#!/bin/sh
set -eu

mount -t proc proc /proc
mount -t sysfs sysfs /sys
grep -q ' /dev devtmpfs ' /proc/mounts || mount -t devtmpfs devtmpfs /dev
mount -t tmpfs tmpfs /run

echo "SMOKE_KERNEL=$(uname -r)"

zcat /proc/config.gz > /run/ikconfig
for flag in \
  "CONFIG_BTRFS_FS=y" \
  "CONFIG_BTRFS_FS_POSIX_ACL=y" \
  "CONFIG_CRYPTO_CRC32C_INTEL=y" \
  "CONFIG_OVERLAY_FS=y" \
  "CONFIG_USER_NS=y" \
  "CONFIG_PID_NS=y" \
  "# CONFIG_MODULES is not set"
do
  grep -qxF "${flag}" /run/ikconfig || {
    echo "SMOKE_FAIL missing_kconfig=${flag}"
    reboot -f
  }
done
rm -f /run/ikconfig
echo "SMOKE_KCONFIG=PASS"

grep -qw btrfs /proc/filesystems || {
  echo "SMOKE_FAIL btrfs_not_in_proc_filesystems"
  reboot -f
}

# Mode 2: mount Btrfs disk with zero initrd and zero .ko modules; exercise subvolume lifecycle.
mount -t btrfs /dev/vdb /mnt/btrfs
grep -q " /mnt/btrfs btrfs " /proc/mounts || {
  echo "SMOKE_FAIL btrfs_not_in_proc_mounts"
  reboot -f
}

/usr/bin/btrfs subvolume create /mnt/btrfs/base >/dev/null
echo "verinest-unified-btrfs-seed" > /mnt/btrfs/base/seed.txt
SEED_SHA="$(sha256sum /mnt/btrfs/base/seed.txt | cut -d' ' -f1)"

for i in 1 2 3 4; do
  /usr/bin/btrfs subvolume snapshot /mnt/btrfs/base "/mnt/btrfs/branch-${i}" >/dev/null
done

echo "branch-1-only" > /mnt/btrfs/branch-1/extra.txt
echo "branch-2-modified" > /mnt/btrfs/branch-2/seed.txt
rm -f /mnt/btrfs/branch-3/seed.txt

test "$(sha256sum /mnt/btrfs/base/seed.txt | cut -d' ' -f1)" = "${SEED_SHA}"
test "$(sha256sum /mnt/btrfs/branch-4/seed.txt | cut -d' ' -f1)" = "${SEED_SHA}"
test ! -e /mnt/btrfs/base/extra.txt
test ! -e /mnt/btrfs/branch-2/extra.txt
test ! -e /mnt/btrfs/branch-4/extra.txt
test -f /mnt/btrfs/branch-1/extra.txt
test "$(cat /mnt/btrfs/branch-2/seed.txt)" = "branch-2-modified"
test ! -e /mnt/btrfs/branch-3/seed.txt

SUBVOL_COUNT="$(/usr/bin/btrfs subvolume list /mnt/btrfs | grep -c 'path ')"
test "${SUBVOL_COUNT}" -eq 5

for i in 1 2 3 4; do
  /usr/bin/btrfs subvolume delete "/mnt/btrfs/branch-${i}" >/dev/null
done
/usr/bin/btrfs subvolume delete /mnt/btrfs/base >/dev/null
sync
umount /mnt/btrfs
echo "SMOKE_MODE2_BTRFS=PASS subvols_exercised=${SUBVOL_COUNT} seed_sha256=${SEED_SHA}"

# Mode 1: guest RAM marker + live PID preserved across Full + Diff snapshot restore.
dd if=/dev/urandom of=/run/ram_marker.bin bs=1048576 count=1 2>/dev/null
RAM_SHA="$(sha256sum /run/ram_marker.bin | cut -d' ' -f1)"
(
  while true; do
    sleep 1
  done
) >/dev/null 2>&1 &
HB_PID=$!

echo "SMOKE_READY_FULL pid=${HB_PID} ram_sha256=${RAM_SHA}"

IFS= read -r CMD_LINE || CMD_LINE=""
if [ "${CMD_LINE}" != "GO_DIFF" ]; then
  echo "SMOKE_FAIL unexpected_cmd_1=${CMD_LINE}"
  reboot -f
fi

dd if=/dev/urandom of=/run/diff_marker.bin bs=524288 count=1 2>/dev/null
DIFF_SHA="$(sha256sum /run/diff_marker.bin | cut -d' ' -f1)"
kill -0 "${HB_PID}" || {
  echo "SMOKE_FAIL hb_pid_dead_before_diff"
  reboot -f
}
echo "SMOKE_READY_DIFF pid=${HB_PID} diff_sha256=${DIFF_SHA}"

IFS= read -r CMD_LINE2 || CMD_LINE2=""
if [ "${CMD_LINE2}" != "CHECK_RESTORE" ]; then
  echo "SMOKE_FAIL unexpected_cmd_2=${CMD_LINE2}"
  reboot -f
fi

RAM_SHA2="$(sha256sum /run/ram_marker.bin | cut -d' ' -f1)"
DIFF_SHA2="$(sha256sum /run/diff_marker.bin | cut -d' ' -f1)"
if kill -0 "${HB_PID}" 2>/dev/null; then
  ALIVE="yes"
else
  ALIVE="no"
fi
echo "SMOKE_RESTORED pid=${HB_PID} ram_sha256=${RAM_SHA2} diff_sha256=${DIFF_SHA2} alive=${ALIVE}"
reboot -f
INIT_EOF
chmod 0755 "${ROOTFS_DIR}/sbin/init"

ROOTFS_IMG="${WORK_DIR}/rootfs.ext4"
BTRFS_IMG="${WORK_DIR}/btrfs.img"
truncate -s 64M "${ROOTFS_IMG}"
mkfs.ext4 -q -F -E root_owner=0:0 -d "${ROOTFS_DIR}" "${ROOTFS_IMG}"
rm -rf "${ROOTFS_DIR}"

truncate -s 128M "${BTRFS_IMG}"
mkfs.btrfs -q -f -L verinest-smoke "${BTRFS_IMG}"

python3 - "${FIRECRACKER_BIN}" "${VMLINUX_PATH}" "${WORK_DIR}" "${ROOTFS_IMG}" "${BTRFS_IMG}" <<'PY'
import http.client
import json
import os
import re
import signal
import socket
import subprocess
import sys
import time
from pathlib import Path

fc_bin, vmlinux, work_dir_s, rootfs_img, btrfs_img = sys.argv[1:]
work_dir = Path(work_dir_s)
pids_file = work_dir / "pids"


class UnixHTTPConnection(http.client.HTTPConnection):
    def __init__(self, sock_path: str, timeout: float = 15.0):
        super().__init__("localhost", timeout=timeout)
        self.sock_path = sock_path

    def connect(self):
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self.timeout)
        sock.connect(self.sock_path)
        self.sock = sock


def api(sock_path: Path, method: str, path: str, payload=None):
    body = json.dumps(payload).encode("utf-8") if payload is not None else None
    headers = {"Accept": "application/json"}
    if body is not None:
        headers["Content-Type"] = "application/json"
        headers["Content-Length"] = str(len(body))
    conn = UnixHTTPConnection(str(sock_path))
    try:
        conn.request(method, path, body=body, headers=headers)
        resp = conn.getresponse()
        raw = resp.read().decode("utf-8", errors="replace")
        if resp.status not in (200, 204):
            raise RuntimeError(f"API {method} {path} failed: HTTP {resp.status}: {raw}")
        return raw
    finally:
        conn.close()


def wait_for_sock(sock_path: Path, timeout: float = 10.0):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if sock_path.exists():
            try:
                api(sock_path, "GET", "/")
                return
            except Exception:
                pass
        time.sleep(0.05)
    raise RuntimeError(f"timed out waiting for Firecracker socket {sock_path}")


def wait_for_log(log_path: Path, pattern: str, proc: subprocess.Popen, timeout: float = 30.0):
    rx = re.compile(pattern)
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if log_path.exists():
            text = log_path.read_text(encoding="utf-8", errors="replace")
            m = rx.search(text)
            if m:
                return m
            if "SMOKE_FAIL" in text:
                raise RuntimeError(f"guest reported failure:\n{text}")
        if proc.poll() is not None:
            text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else ""
            raise RuntimeError(f"firecracker exited early (rc={proc.returncode}):\n{text}")
        time.sleep(0.05)
    text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else ""
    raise RuntimeError(f"timed out waiting for {pattern!r} in {log_path}:\n{text}")


def spawn_fc(sock_path: Path, log_path: Path):
    cmd = [
        fc_bin,
        "--api-sock",
        str(sock_path),
    ]
    log_fh = open(log_path, "w", encoding="utf-8")
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=log_fh,
        stderr=subprocess.STDOUT,
        close_fds=True,
    )
    with open(pids_file, "a", encoding="utf-8") as pf:
        pf.write(f"{proc.pid}\n")
    return proc, log_fh


def kill_proc(proc: subprocess.Popen):
    if proc.poll() is not None:
        return
    os.kill(proc.pid, signal.SIGKILL)
    try:
        proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        pass


def sparse_data_bytes(path: Path) -> int:
    total = 0
    size = path.stat().st_size
    fd = os.open(path, os.O_RDONLY)
    try:
        pos = 0
        while pos < size:
            try:
                data_start = os.lseek(fd, pos, os.SEEK_DATA)
            except OSError:
                break
            try:
                hole_start = os.lseek(fd, data_start, os.SEEK_HOLE)
            except OSError:
                hole_start = size
            total += hole_start - data_start
            pos = hole_start
    finally:
        os.close(fd)
    return total


def merge_sparse_diff(full_path: Path, diff_path: Path, merged_path: Path):
    size = full_path.stat().st_size
    if diff_path.stat().st_size != size:
        raise RuntimeError(f"snapshot mem size mismatch: full={size}, diff={diff_path.stat().st_size}")
    with open(full_path, "rb") as src, open(merged_path, "wb") as dst:
        while True:
            chunk = src.read(4 * 1024 * 1024)
            if not chunk:
                break
            dst.write(chunk)
    copied = 0
    dfd = os.open(diff_path, os.O_RDONLY)
    mfd = os.open(merged_path, os.O_RDWR)
    try:
        pos = 0
        while pos < size:
            try:
                data_start = os.lseek(dfd, pos, os.SEEK_DATA)
            except OSError:
                break
            try:
                hole_start = os.lseek(dfd, data_start, os.SEEK_HOLE)
            except OSError:
                hole_start = size
            length = hole_start - data_start
            os.lseek(dfd, data_start, os.SEEK_SET)
            os.lseek(mfd, data_start, os.SEEK_SET)
            rem = length
            while rem > 0:
                buf = os.read(dfd, min(rem, 4 * 1024 * 1024))
                if not buf:
                    break
                os.write(mfd, buf)
                rem -= len(buf)
                copied += len(buf)
            pos = hole_start
    finally:
        os.close(dfd)
        os.close(mfd)
    return copied


fc1_sock = work_dir / "fc1.sock"
fc1_log = work_dir / "fc1.serial.log"
fc2_sock = work_dir / "fc2.sock"
fc2_log = work_dir / "fc2.serial.log"
full_state = work_dir / "full.state"
full_mem = work_dir / "full.mem"
diff_state = work_dir / "diff.state"
diff_mem = work_dir / "diff.mem"
merged_mem = work_dir / "merged.mem"

fc1, fc1_fh = spawn_fc(fc1_sock, fc1_log)
fc2 = None
fc2_fh = None

try:
    wait_for_sock(fc1_sock)
    api(fc1_sock, "PUT", "/machine-config", {
        "vcpu_count": 2,
        "mem_size_mib": 256,
        "track_dirty_pages": True,
    })
    api(fc1_sock, "PUT", "/boot-source", {
        "kernel_image_path": vmlinux,
        "boot_args": "console=ttyS0 reboot=k panic=1 pci=off init=/sbin/init",
    })
    api(fc1_sock, "PUT", "/drives/rootfs", {
        "drive_id": "rootfs",
        "path_on_host": rootfs_img,
        "is_root_device": True,
        "is_read_only": False,
    })
    api(fc1_sock, "PUT", "/drives/btrfs_data", {
        "drive_id": "btrfs_data",
        "path_on_host": btrfs_img,
        "is_root_device": False,
        "is_read_only": False,
    })
    api(fc1_sock, "PUT", "/actions", {"action_type": "InstanceStart"})

    m_kern = wait_for_log(fc1_log, r"SMOKE_KERNEL=(\S+)", fc1)
    m_kcfg = wait_for_log(fc1_log, r"SMOKE_KCONFIG=(\S+)", fc1)
    m_m2 = wait_for_log(fc1_log, r"SMOKE_MODE2_BTRFS=PASS subvols_exercised=(\d+) seed_sha256=([0-9a-f]+)", fc1)
    m_full = wait_for_log(fc1_log, r"SMOKE_READY_FULL pid=(\d+) ram_sha256=([0-9a-f]+)", fc1)

    print(f"OK guest_kernel={m_kern.group(1)} kconfig={m_kcfg.group(1)}")
    print(f"OK mode2_btrfs subvols_exercised={m_m2.group(1)} seed_sha256={m_m2.group(2)}")

    hb_pid = m_full.group(1)
    ram_sha = m_full.group(2)

    api(fc1_sock, "PATCH", "/vm", {"state": "Paused"})
    api(fc1_sock, "PUT", "/snapshot/create", {
        "snapshot_type": "Full",
        "snapshot_path": str(full_state),
        "mem_file_path": str(full_mem),
    })
    api(fc1_sock, "PATCH", "/vm", {"state": "Resumed"})

    assert fc1.stdin is not None
    fc1.stdin.write(b"GO_DIFF\n")
    fc1.stdin.flush()

    m_diff = wait_for_log(fc1_log, r"SMOKE_READY_DIFF pid=(\d+) diff_sha256=([0-9a-f]+)", fc1)
    if m_diff.group(1) != hb_pid:
        raise RuntimeError(f"PID changed before diff snapshot: {hb_pid} -> {m_diff.group(1)}")
    diff_sha = m_diff.group(2)

    api(fc1_sock, "PATCH", "/vm", {"state": "Paused"})
    api(fc1_sock, "PUT", "/snapshot/create", {
        "snapshot_type": "Diff",
        "snapshot_path": str(diff_state),
        "mem_file_path": str(diff_mem),
    })

    # Simulate abrupt VMM SIGKILL after Diff snapshot persistence.
    kill_proc(fc1)
    fc1_fh.close()

    full_bytes = full_mem.stat().st_size
    dirty_bytes = sparse_data_bytes(diff_mem)
    if not (0 < dirty_bytes < full_bytes):
        raise RuntimeError(f"unexpected diff snapshot dirty bytes: dirty={dirty_bytes} full={full_bytes}")

    merged_copied = merge_sparse_diff(full_mem, diff_mem, merged_mem)
    print(f"OK mode1_snapshots full_bytes={full_bytes} diff_dirty_bytes={dirty_bytes} merged_copied={merged_copied}")

    # Restore Diff snapshot (merged onto Full backing memory) in a brand new Firecracker process.
    fc2, fc2_fh = spawn_fc(fc2_sock, fc2_log)
    wait_for_sock(fc2_sock)
    api(fc2_sock, "PUT", "/snapshot/load", {
        "snapshot_path": str(diff_state),
        "mem_backend": {
            "backend_path": str(merged_mem),
            "backend_type": "File",
        },
        "enable_diff_snapshots": True,
        "resume_vm": True,
    })

    assert fc2.stdin is not None
    fc2.stdin.write(b"CHECK_RESTORE\n")
    fc2.stdin.flush()

    m_res = wait_for_log(
        fc2_log,
        r"SMOKE_RESTORED pid=(\d+) ram_sha256=([0-9a-f]+) diff_sha256=([0-9a-f]+) alive=(\w+)",
        fc2,
    )
    fc2.wait(timeout=10)
    fc2_fh.close()

    if (m_res.group(1), m_res.group(2), m_res.group(3), m_res.group(4)) != (hb_pid, ram_sha, diff_sha, "yes"):
        raise RuntimeError(
            "restore mismatch: "
            f"expected={(hb_pid, ram_sha, diff_sha, 'yes')} "
            f"got={m_res.groups()}"
        )
    print(f"OK mode1_restore_zero_loss pid={hb_pid} ram_sha256={ram_sha} diff_sha256={diff_sha} alive=yes")
    print("OK unified Firecracker Mode 1 + Mode 2 smoke PASSED")
finally:
    kill_proc(fc1)
    if fc2 is not None:
        kill_proc(fc2)
    if not fc1_fh.closed:
        fc1_fh.close()
    if fc2_fh is not None and not fc2_fh.closed:
        fc2_fh.close()
PY
