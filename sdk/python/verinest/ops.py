"""Local VeriNest ops tooling: doctor, init, up, down, status, logs, and mTLS rotation.

Every generated ``center.json``, ``host.json``, and ``redis.conf`` matches the exact
``#[serde(deny_unknown_fields)]`` schemas verified by ``sandproof-center`` and
``sandproof-host``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import pwd
import re
import secrets
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any

from .client import VeriNestClient
from .protocol import U64_MAX, VeriNestError, ReadyStatus

# Linux sockaddr_un.sun_path has 108 bytes INCLUDING the trailing NUL terminator,
# so encoded path bytes must satisfy len(fsencode(path)) < 108 (<= 107).
UNIX_SUN_PATH_MAX = 108
MAX_ENCODED_SOCKET_PATH_BYTES = UNIX_SUN_PATH_MAX - 1

DEFAULT_ALIAS_ROOT = Path("/run/vn")
NONROOT_FALLBACK_ALIAS_ROOT = Path("/tmp/vn")
DEFAULT_TLS_DAYS = 365
DEFAULT_NAMESPACE = "0123456789abcdef"
DEFAULT_PROJECT_ID = 63801
DEFAULT_UID_BASE = 3200000
DEFAULT_CENTER_UID = 64001
DEFAULT_REDIS_UID = 64002
DEFAULT_REDIS_OPERATION_TIMEOUT_MS = 5000
MAX_PREWARM_POOL_SIZE = 256
DEFAULT_MAX_PREWARM_POOL_SIZE = 64
DEFAULT_OPERATIONS_PER_SANDBOX = 32
MIN_OPERATIONS_PER_SANDBOX = 8
MAX_OPERATIONS_PER_SANDBOX = 128
DEFAULT_MAX_TRANSFERS_PER_VM = 16
MIN_MAX_TRANSFERS_PER_VM = 2
DEFAULT_RESULT_RETENTION_MS = 15_000
DEFAULT_MAX_TIMEOUT_SECS = 3600
DEFAULT_MAX_TEMPLATE_SIZE_GIB = 12
MIN_MAX_TEMPLATES = 2
MAX_MAX_TEMPLATES = 256
DEFAULT_RETRY_LIMIT = 3
SCALAR_BYTES = 4096
# Tight defaults satisfying Rust capacity.rs invariants with headroom:
# - max_input_bytes >= SCALAR_BYTES + 9 (4105); 4608 leaves 512 B for network policy JSON
# - max_receipt_bytes >= max_input_bytes + SCALAR_BYTES (8704)
# - max_transaction_bytes (131072) >= max_transaction_inputs (16) * max_input_bytes (4608)
# - max_tail_inputs >= max(max_transaction_inputs, prune_batch_rows=500)
# - max_tail_bytes >= max_transaction_bytes (131072)
DEFAULT_MAX_INPUT_BYTES = 4608
DEFAULT_MAX_RECEIPT_BYTES = DEFAULT_MAX_INPUT_BYTES + SCALAR_BYTES  # 8704
DEFAULT_MAX_TAIL_INPUTS = 500
DEFAULT_MAX_TAIL_BYTES = 512 * 1024
OPTIONS_BYTES = 65536
RESULT_CONFIRMATION_BODY_BYTES = 8192
RENEWAL_CONFIRMATION_BODY_BYTES = 8192
TERMINAL_RESULT_BODY_BYTES = 8192
RETENTION_LANE_BYTES = RESULT_CONFIRMATION_BODY_BYTES + 1024
HOST_METADATA_BYTES = 768 * 1024 * 1024
MAX_BLOCK_BYTES = 64 * 1024 * 1024
LIFECYCLE_16MIB_LIMIT = MAX_BLOCK_BYTES
MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024

# Exact top-level keys accepted by Rust #[serde(deny_unknown_fields)] parsers.
CENTER_TOP_LEVEL_KEYS = frozenset(
    {
        "deployment_id",
        "center_id",
        "bind",
        "domain",
        "credentials",
        "data_token_key",
        "max_timeout_secs",
        "max_lifetime_secs",
        "startup_timeout_secs",
        "reply_timeout_ms",
        "poll_interval_ms",
        "expiry_scan_ms",
        "node_observation",
        "public_ipv4_enabled",
        "request_admission",
        "data_transfer",
        "redis",
        "tls",
        "bounds",
        "tenants",
        "nodes",
        "template_registry",
        "metadata_budget",
        "private_builds",
        "private_build_boundary",
        "templates",
        "template_registrations",
        "artifact_service",
    }
)
CENTER_OPTIONAL_TOP_LEVEL_KEYS = frozenset(
    {
        "allow_non_loopback_bind",
        "branching",
        "checkpoint_save",
        "whole_machine_branch_lifecycle",
    }
)

HOST_TOP_LEVEL_KEYS = frozenset(
    {
        "native",
        "inbox",
        "protected_bootstrap_path",
        "source_observation",
        "capture",
        "internal",
        "template_cache",
        "artifact_source",
    }
)
HOST_OPTIONAL_TOP_LEVEL_KEYS = frozenset(
    {
        "checkpoint_save",
        "checkpoint_preparation",
    }
)

HOST_NATIVE_KEYS = frozenset(
    {
        "namespace",
        "database",
        "node_state_dir",
        "jailer",
        "firecracker",
        "chroot_base",
        "kernel",
        "rootfs",
        "uid_base",
        "bounded_host",
        "maintenance",
        "vcpu_count",
        "memory_mib",
        "enable_memory_diff",
        "template_snapshot_dir",
        "prewarm_pool_size",
        "host_resources",
        "file_policy_digest",
        "max_active_global",
        "max_active_per_tenant",
        "max_disk_bytes_global",
        "max_disk_bytes_per_tenant",
        "cleanup_reserve_bytes",
        "max_timeout_secs",
        "max_lifetime_secs",
        "startup_timeout_secs",
        "default_timeout_secs",
        "public_ipv4_enabled",
        "expiry_scan_seconds",
        "data_transfer",
        "templates",
        "hot_fanout",
    }
)

DATA_TRANSFER_KEYS = frozenset(
    {
        "file_upload_bytes",
        "file_download_bytes",
        "command_input_bytes",
        "rpc_request_bytes",
        "rpc_response_bytes",
        "max_transfers",
        "max_transfers_per_vm",
        "control_reserve",
        "request_idle_seconds",
        "file_idle_seconds",
        "write_idle_seconds",
    }
)


class OpsError(RuntimeError):
    """Error raised during local deployment initialization, startup, or validation."""


@dataclass(frozen=True)
class SunPathBudget:
    """Static validation result for Firecracker Jailer UNIX socket path budget."""

    chroot_base: str
    firecracker_name: str
    namespace: str
    longest_socket_path: str
    encoded_bytes: int
    max_encoded_bytes: int = MAX_ENCODED_SOCKET_PATH_BYTES
    limit_with_nul: int = UNIX_SUN_PATH_MAX

    @property
    def valid(self) -> bool:
        return self.encoded_bytes < self.limit_with_nul

    @property
    def remaining_bytes(self) -> int:
        return self.max_encoded_bytes - self.encoded_bytes

    @property
    def max_chroot_base_bytes(self) -> int:
        suffix = f"/{self.firecracker_name}/vm-{self.namespace}-{U64_MAX}/root/api.socket"
        return self.max_encoded_bytes - len(os.fsencode(suffix))

    def to_dict(self) -> dict[str, Any]:
        return {
            "chroot_base": self.chroot_base,
            "firecracker_name": self.firecracker_name,
            "namespace": self.namespace,
            "longest_socket_path": self.longest_socket_path,
            "encoded_bytes": self.encoded_bytes,
            "with_nul_bytes": self.encoded_bytes + 1,
            "limit_with_nul": self.limit_with_nul,
            "remaining_bytes": self.remaining_bytes,
            "max_chroot_base_bytes": self.max_chroot_base_bytes,
            "valid": self.valid,
        }


@dataclass(frozen=True)
class ShortPathAlias:
    """Short ``/run/vn/<4-char>`` alias pointing to a capture root to satisfy ``sun_path``."""

    alias_path: Path
    target_path: Path
    mode: str  # "bind_mount" | "symlink" | "direct"

    @property
    def chroot_base(self) -> Path:
        return self.alias_path / "v"

    def to_dict(self) -> dict[str, str]:
        return {
            "alias_path": str(self.alias_path),
            "target_path": str(self.target_path),
            "chroot_base": str(self.chroot_base),
            "mode": self.mode,
        }


@dataclass(frozen=True)
class TlsBundleInfo:
    """Summary of generated or renewed local mTLS DER material."""

    ca_dir: Path
    center_tls_dir: Path
    host_tls_dir: Path
    ca_pin_sha256: str
    center_pin_sha256: str
    host_pin_sha256: str
    days: int
    center_not_after: str
    host_not_after: str
    previous_center_pin_sha256: str | None = None
    previous_host_pin_sha256: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "ca_dir": str(self.ca_dir),
            "center_tls_dir": str(self.center_tls_dir),
            "host_tls_dir": str(self.host_tls_dir),
            "ca_pin_sha256": self.ca_pin_sha256,
            "center_pin_sha256": self.center_pin_sha256,
            "host_pin_sha256": self.host_pin_sha256,
            "days": self.days,
            "center_not_after": self.center_not_after,
            "host_not_after": self.host_not_after,
            "previous_center_pin_sha256": self.previous_center_pin_sha256,
            "previous_host_pin_sha256": self.previous_host_pin_sha256,
        }


@dataclass(frozen=True)
class DoctorCheck:
    """Single diagnostic item reported by ``verinest doctor``."""

    name: str
    status: str  # "ok" | "warn" | "fail"
    detail: str
    remediation: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "name": self.name,
            "status": self.status,
            "detail": self.detail,
        }
        if self.remediation:
            out["remediation"] = self.remediation
        return out


@dataclass(frozen=True)
class DoctorReport:
    """Aggregated result of ``verinest doctor``."""

    platform: str
    checks: list[DoctorCheck] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return all(c.status != "fail" for c in self.checks)

    def to_dict(self) -> dict[str, Any]:
        return {
            "platform": self.platform,
            "ok": self.ok,
            "checks": [c.to_dict() for c in self.checks],
        }


# ----------------------------------------------------------------------
# Service identity, ownership, and staging helpers
# ----------------------------------------------------------------------


def resolve_service_identities(
    *,
    center_uid: int | None = None,
    center_gid: int | None = None,
    redis_uid: int | None = None,
    redis_gid: int | None = None,
    uid_base: int = DEFAULT_UID_BASE,
    effective_euid: int | None = None,
) -> dict[str, tuple[int, int]]:
    """Resolve ``center`` and ``redis`` ``(uid, gid)`` pairs.

    ``sandproof-center`` strictly refuses to run as ``uid == 0``. When running as
    root, auto-detects ``sandproof-center`` / ``sandproof-redis`` accounts via
    ``pwd.getpwnam`` and falls back to ``64001:64001`` and ``64002:64002``.
    When not root (unit tests / macOS), defaults to the caller's ``euid:egid``
    unless explicit UID overrides are supplied.
    """
    euid = os.geteuid() if effective_euid is None else effective_euid

    def _lookup_account(name: str, fallback: int) -> tuple[int, int]:
        try:
            entry = pwd.getpwnam(name)
            return int(entry.pw_uid), int(entry.pw_gid)
        except KeyError:
            return fallback, fallback

    if euid == 0:
        if center_uid is None:
            c_uid, c_gid_default = _lookup_account("sandproof-center", DEFAULT_CENTER_UID)
        else:
            c_uid, c_gid_default = int(center_uid), int(center_uid)
        c_gid = c_gid_default if center_gid is None else int(center_gid)

        if redis_uid is None:
            r_uid, r_gid_default = _lookup_account("sandproof-redis", DEFAULT_REDIS_UID)
        else:
            r_uid, r_gid_default = int(redis_uid), int(redis_uid)
        r_gid = r_gid_default if redis_gid is None else int(redis_gid)

        if c_uid == 0 or r_uid == 0:
            raise OpsError("center_uid and redis_uid must be non-zero unprivileged UIDs")
        if c_uid == r_uid:
            raise OpsError("center_uid and redis_uid must be distinct")
        if c_uid >= uid_base or r_uid >= uid_base:
            raise OpsError(
                f"service UIDs ({c_uid}, {r_uid}) must be below VM uid_base ({uid_base})"
            )
        return {"host": (0, 0), "center": (c_uid, c_gid), "redis": (r_uid, r_gid)}

    egid = os.getegid()
    c_uid = euid if center_uid is None else int(center_uid)
    c_gid = egid if center_gid is None else int(center_gid)
    r_uid = euid if redis_uid is None else int(redis_uid)
    r_gid = egid if redis_gid is None else int(redis_gid)
    return {"host": (euid, egid), "center": (c_uid, c_gid), "redis": (r_uid, r_gid)}


def _maybe_chown(path: Path, uid: int | None, gid: int | None) -> None:
    if os.geteuid() == 0 and uid is not None and gid is not None:
        os.chown(path, uid, gid)


def _chown_tree(root: Path, uid: int, gid: int) -> None:
    if os.geteuid() != 0:
        return
    os.chown(root, uid, gid)
    for dirpath, dirnames, filenames in os.walk(root):
        dp = Path(dirpath)
        for d in dirnames:
            os.chown(dp / d, uid, gid, follow_symlinks=False)
        for f in filenames:
            os.chown(dp / f, uid, gid, follow_symlinks=False)


def _is_trusted_root_file(path: Path) -> bool:
    """Return True if ``path`` satisfies Rust ``check_trusted_path`` + regular single-link file."""
    if not path.is_absolute():
        return False
    try:
        current = Path("/")
        for part in path.parts[1:]:
            current = current / part
            st = current.lstat()
            if stat.S_ISLNK(st.st_mode) or st.st_uid != 0 or (st.st_mode & 0o022) != 0:
                return False
        leaf = path.lstat()
        return stat.S_ISREG(leaf.st_mode) and leaf.st_nlink == 1
    except OSError:
        return False


def _file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _stage_immutable_file(
    source: Path,
    target: Path,
    *,
    uid: int | None = None,
    gid: int | None = None,
    mode: int = 0o400,
) -> tuple[str, int]:
    """Copy ``source`` to ``target`` with ``st_nlink == 1``, exact ``mode``, and optional ownership.

    Preserves sparse allocation via ``cp --reflink=auto --sparse=always`` on Linux
    when available, falling back cleanly to ``shutil.copyfile``.
    """
    src = Path(source)
    if not src.is_file():
        raise OpsError(f"cannot stage missing file: {src}")
    target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    tmp_path = target.parent / f".{target.name}.{secrets.token_hex(6)}.tmp"
    try:
        used_cp = False
        if sys.platform == "linux" and Path("/usr/bin/cp").is_file():
            proc = subprocess.run(
                [
                    "/usr/bin/cp",
                    "--reflink=auto",
                    "--sparse=always",
                    "--no-clobber",
                    str(src),
                    str(tmp_path),
                ],
                capture_output=True,
                text=True,
            )
            used_cp = proc.returncode == 0
        if not used_cp:
            if tmp_path.exists():
                tmp_path.unlink()
            shutil.copyfile(src, tmp_path)
        _maybe_chown(tmp_path, uid, gid)
        os.chmod(tmp_path, mode)
        with tmp_path.open("rb") as fh:
            os.fsync(fh.fileno())
        os.replace(tmp_path, target)
    except BaseException:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    return _file_sha256(target), target.stat().st_size


def resolve_template_artifacts(
    template_dir: str | Path,
    *,
    kernel: Path | None = None,
    rootfs: Path | None = None,
) -> tuple[Path, Path]:
    """Auto-detect ``kernel`` and ``rootfs`` artifacts inside ``template_dir``."""
    base = Path(template_dir)
    if not base.is_dir():
        raise OpsError(f"template directory does not exist: {base}")

    resolved_kernel = kernel
    if resolved_kernel is None:
        for candidate in ("vmlinux", "kernel", "vmlinux.bin", "bzImage"):
            path = base / candidate
            if path.is_file():
                resolved_kernel = path
                break
    if resolved_kernel is None:
        raise OpsError(
            f"no kernel artifact found in {base} (expected one of vmlinux, kernel, vmlinux.bin, bzImage)"
        )

    resolved_rootfs = rootfs
    if resolved_rootfs is None:
        for candidate in ("rootfs.ext4", "rootfs.img", "rootfs"):
            path = base / candidate
            if path.is_file():
                resolved_rootfs = path
                break
    if resolved_rootfs is None:
        raise OpsError(
            f"no rootfs artifact found in {base} (expected one of rootfs.ext4, rootfs.img, rootfs)"
        )

    return resolved_kernel, resolved_rootfs


def _which_with_sbin(name: str) -> str | None:
    """Resolve ``name`` from ``PATH`` plus standard Linux sbin directories."""
    found = shutil.which(name)
    if found:
        return found
    extra_dirs = ("/usr/sbin", "/sbin", "/usr/local/sbin")
    current_path = os.environ.get("PATH", "")
    search_path = os.pathsep.join([p for p in (current_path, *extra_dirs) if p])
    return shutil.which(name, path=search_path)


def _resolve_tool_binary(name: str, default_path: str) -> Path:
    found = _which_with_sbin(name)
    if found:
        return Path(found).resolve(strict=False)
    return Path(default_path)


# ----------------------------------------------------------------------
# 1. Static sun_path <= 108 bytes validator & /run/vn/<4-char> alias
# ----------------------------------------------------------------------


def validate_sun_path(
    chroot_base: str | Path,
    *,
    namespace: str = DEFAULT_NAMESPACE,
    firecracker_name: str = "firecracker",
) -> SunPathBudget:
    """Check whether the worst-case Firecracker Jailer socket path fits in ``sun_path`` (108 bytes).

    Matches ``crates/host/node/src/linux.rs``::

        chroot_base / firecracker.file_name() / f"vm-{namespace}-{u64::MAX}" / "root/api.socket"
        len(os.fsencode(longest_socket)) < 108
    """
    if not re.fullmatch(r"[0-9a-f]{16}", namespace):
        raise ValueError(f"namespace must be 16 lowercase hex chars, got {namespace!r}")
    if not firecracker_name or "/" in firecracker_name or "\0" in firecracker_name:
        raise ValueError(f"invalid firecracker binary name: {firecracker_name!r}")

    base_path = Path(chroot_base)
    longest = (
        base_path
        / firecracker_name
        / f"vm-{namespace}-{U64_MAX}"
        / "root"
        / "api.socket"
    )
    encoded_bytes = len(os.fsencode(longest))
    return SunPathBudget(
        chroot_base=str(base_path),
        firecracker_name=firecracker_name,
        namespace=namespace,
        longest_socket_path=str(longest),
        encoded_bytes=encoded_bytes,
    )


def make_short_alias_id(seed: str | Path | None = None) -> str:
    """Produce a 4-char lowercase hex identifier for ``/run/vn/<4-char>``."""
    if seed is None:
        return secrets.token_hex(2)
    return hashlib.sha256(os.fsencode(str(seed))).hexdigest()[:4]


def _path_writable_for_mkdir(path: Path) -> bool:
    if path.exists():
        return path.is_dir() and os.access(path, os.W_OK | os.X_OK)
    parent = path.parent
    while not parent.exists() and parent != parent.parent:
        parent = parent.parent
    return parent.is_dir() and os.access(parent, os.W_OK | os.X_OK)


def resolve_alias_root(
    alias_root: str | Path | None = None,
    *,
    materialize: bool = True,
    effective_euid: int | None = None,
) -> Path:
    """Resolve the short-alias root directory.

    Honors explicit ``alias_root`` or ``VERINEST_ALIAS_ROOT`` first. When running
    as root (or planning with ``materialize=False``), strictly uses ``/run/vn``.
    When non-root and materializing, falls back to ``/tmp/vn`` if ``/run/vn`` is
    not writable.
    """
    if alias_root is not None:
        return Path(alias_root)
    env_root = os.environ.get("VERINEST_ALIAS_ROOT") or os.environ.get("CERTIBOX_ALIAS_ROOT")
    if env_root:
        return Path(env_root)
    euid = os.geteuid() if effective_euid is None else effective_euid
    if euid == 0 or not materialize:
        return DEFAULT_ALIAS_ROOT
    if _path_writable_for_mkdir(DEFAULT_ALIAS_ROOT):
        return DEFAULT_ALIAS_ROOT
    return NONROOT_FALLBACK_ALIAS_ROOT


def allocate_short_alias(
    target_capture_parent: str | Path,
    *,
    alias_root: str | Path | None = None,
    alias_id: str | None = None,
    namespace: str = DEFAULT_NAMESPACE,
    firecracker_name: str = "firecracker",
    prefer_bind_mount: bool = True,
    materialize: bool = True,
) -> ShortPathAlias:
    """Create or plan a short ``/run/vn/<4-char>`` alias for ``capture.layout_parent``.

    On Linux as root with ``prefer_bind_mount=True``, uses ``mount --bind`` so
    ``sandproof-host`` sees a real non-symlink directory on the same XFS device;
    otherwise falls back to a symlink (usable for non-root staging and tests).
    """
    target = Path(target_capture_parent).resolve(strict=False)
    root = resolve_alias_root(alias_root, materialize=materialize)
    short_id = alias_id if alias_id is not None else make_short_alias_id(target)
    if not re.fullmatch(r"[0-9a-z]{4}", short_id):
        raise ValueError(f"short alias ID must be 4 lowercase alphanumeric chars, got {short_id!r}")

    alias_path = root / short_id
    budget = validate_sun_path(
        alias_path / "v",
        namespace=namespace,
        firecracker_name=firecracker_name,
    )
    if not budget.valid:
        raise OpsError(
            f"even short alias {alias_path / 'v'} exceeds Linux sun_path limit "
            f"({budget.encoded_bytes} >= {UNIX_SUN_PATH_MAX} bytes)"
        )

    if not materialize:
        mode = (
            "bind_mount"
            if (prefer_bind_mount and sys.platform == "linux" and os.geteuid() == 0)
            else "symlink"
        )
        return ShortPathAlias(alias_path=alias_path, target_path=target, mode=mode)

    target.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(target, 0o700)
    root.mkdir(parents=True, exist_ok=True, mode=0o711)
    if os.geteuid() == 0 or root.stat().st_uid == os.geteuid():
        os.chmod(root, 0o711)

    if prefer_bind_mount and sys.platform == "linux" and os.geteuid() == 0:
        alias_path.mkdir(exist_ok=True, mode=0o700)
        os.chmod(alias_path, 0o700)
        if not _is_mountpoint(alias_path):
            subprocess.run(
                ["mount", "--bind", str(target), str(alias_path)],
                check=True,
                capture_output=True,
                text=True,
            )
        return ShortPathAlias(alias_path=alias_path, target_path=target, mode="bind_mount")

    if alias_path.is_symlink():
        if Path(os.readlink(alias_path)) != target:
            alias_path.unlink()
            alias_path.symlink_to(target, target_is_directory=True)
    elif alias_path.exists():
        raise OpsError(f"short alias path {alias_path} already exists and is not a symlink")
    else:
        alias_path.symlink_to(target, target_is_directory=True)
    return ShortPathAlias(alias_path=alias_path, target_path=target, mode="symlink")


def cleanup_short_alias(alias: ShortPathAlias | dict[str, Any]) -> bool:
    """Cleanly remove a bind-mounted or symlinked short alias; returns True if removed."""
    if isinstance(alias, dict):
        alias_path = Path(alias["alias_path"])
        mode = str(alias.get("mode", "symlink"))
    else:
        alias_path = alias.alias_path
        mode = alias.mode

    if mode == "direct":
        return False
    if mode == "bind_mount":
        if alias_path.exists() and _is_mountpoint(alias_path):
            subprocess.run(["umount", str(alias_path)], check=True, capture_output=True, text=True)
        if alias_path.is_dir():
            alias_path.rmdir()
            return True
        return False
    if alias_path.is_symlink():
        alias_path.unlink()
        return True
    return False


def _is_mountpoint(path: Path) -> bool:
    try:
        return os.path.ismount(path)
    except OSError:
        return False


# ----------------------------------------------------------------------
# 2. 365-day local mTLS DER CA + center/host leaf certs & smooth renew
# ----------------------------------------------------------------------


def _write_private_bytes(
    path: Path,
    data: bytes,
    *,
    mode: int = 0o600,
    uid: int | None = None,
    gid: int | None = None,
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        os.fchmod(fd, mode)
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        _maybe_chown(Path(tmp_name), uid, gid)
        os.replace(tmp_name, path)
    except BaseException:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _run_openssl(args: list[str], *, openssl_bin: str = "openssl") -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            [openssl_bin, *args],
            check=True,
            capture_output=True,
            text=True,
        )
    except FileNotFoundError as exc:
        raise OpsError(f"openssl binary not found ({openssl_bin!r})") from exc
    except subprocess.CalledProcessError as exc:
        raise OpsError(
            f"openssl {' '.join(args[:3])} failed (exit {exc.returncode}): {exc.stderr.strip()}"
        ) from exc


def cert_der_sha256(der_path: Path) -> str:
    """Return lowercase hex SHA-256 of a DER certificate (matches ``CertificatePin``)."""
    return hashlib.sha256(der_path.read_bytes()).hexdigest()


def inspect_tls_cert(der_path: Path, *, openssl_bin: str = "openssl") -> dict[str, Any]:
    """Inspect a DER X.509 certificate via ``openssl x509``."""
    proc = _run_openssl(
        [
            "x509",
            "-inform",
            "DER",
            "-in",
            str(der_path),
            "-noout",
            "-subject",
            "-issuer",
            "-dates",
            "-ext",
            "subjectAltName,extendedKeyUsage,basicConstraints",
        ],
        openssl_bin=openssl_bin,
    )
    info: dict[str, Any] = {
        "path": str(der_path),
        "pin_sha256": cert_der_sha256(der_path),
        "raw": proc.stdout,
    }
    for line in proc.stdout.splitlines():
        if line.startswith("subject="):
            info["subject"] = line.split("=", 1)[1].strip()
        elif line.startswith("issuer="):
            info["issuer"] = line.split("=", 1)[1].strip()
        elif line.startswith("notBefore="):
            info["not_before"] = line.split("=", 1)[1].strip()
        elif line.startswith("notAfter="):
            not_after = line.split("=", 1)[1].strip()
            info["not_after"] = not_after
            try:
                parsed = datetime.strptime(not_after, "%b %d %H:%M:%S %Y %Z").replace(
                    tzinfo=timezone.utc
                )
                delta = parsed - datetime.now(timezone.utc)
                info["days_remaining"] = round(delta.total_seconds() / 86400.0, 2)
            except ValueError:
                pass
    return info


def _issue_ca(
    ca_dir: Path,
    *,
    days: int,
    openssl_bin: str,
) -> tuple[Path, Path, Path]:
    ca_key_pem = ca_dir / "ca-key.pem"
    ca_cert_pem = ca_dir / "ca.pem"
    ca_cert_der = ca_dir / "ca.der"
    ext_cfg = ca_dir / "ca.cnf"
    ext_cfg.write_text(
        "[req]\n"
        "distinguished_name = dn\n"
        "x509_extensions = v3_ca\n"
        "prompt = no\n"
        "[dn]\n"
        "CN = VeriNest Local CA\n"
        "[v3_ca]\n"
        "basicConstraints = critical, CA:TRUE\n"
        "keyUsage = critical, keyCertSign, digitalSignature, cRLSign\n"
        "subjectKeyIdentifier = hash\n",
        encoding="utf-8",
    )
    os.chmod(ext_cfg, 0o600)

    _run_openssl(
        ["ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(ca_key_pem)],
        openssl_bin=openssl_bin,
    )
    os.chmod(ca_key_pem, 0o600)
    _run_openssl(
        [
            "req",
            "-x509",
            "-new",
            "-sha256",
            "-days",
            str(days),
            "-key",
            str(ca_key_pem),
            "-config",
            str(ext_cfg),
            "-out",
            str(ca_cert_pem),
        ],
        openssl_bin=openssl_bin,
    )
    os.chmod(ca_cert_pem, 0o600)
    _run_openssl(
        ["x509", "-in", str(ca_cert_pem), "-outform", "DER", "-out", str(ca_cert_der)],
        openssl_bin=openssl_bin,
    )
    os.chmod(ca_cert_der, 0o600)
    return ca_key_pem, ca_cert_pem, ca_cert_der


def _issue_dual_role_leaf(
    work_dir: Path,
    *,
    name: str,
    dns_name: str,
    ca_key_pem: Path,
    ca_cert_pem: Path,
    days: int,
    openssl_bin: str,
) -> tuple[bytes, bytes]:
    """Issue a dual-EKU (serverAuth + clientAuth) DER leaf cert + PKCS#8 DER key."""
    key_pem = work_dir / f"{name}-key.pem"
    key_der = work_dir / f"{name}-key.der"
    csr_pem = work_dir / f"{name}.csr"
    cert_pem = work_dir / f"{name}.pem"
    cert_der = work_dir / f"{name}.der"
    ext_file = work_dir / f"{name}.ext"

    ext_file.write_text(
        "basicConstraints = critical, CA:FALSE\n"
        "keyUsage = critical, digitalSignature\n"
        "extendedKeyUsage = serverAuth, clientAuth\n"
        f"subjectAltName = DNS:{dns_name}\n"
        "subjectKeyIdentifier = hash\n"
        "authorityKeyIdentifier = keyid,issuer\n",
        encoding="utf-8",
    )
    os.chmod(ext_file, 0o600)

    _run_openssl(
        ["ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", str(key_pem)],
        openssl_bin=openssl_bin,
    )
    os.chmod(key_pem, 0o600)
    # Convert to unencrypted PKCS#8 DER for rustls PrivateKeyDer::try_from.
    _run_openssl(
        [
            "pkcs8",
            "-topk8",
            "-nocrypt",
            "-in",
            str(key_pem),
            "-outform",
            "DER",
            "-out",
            str(key_der),
        ],
        openssl_bin=openssl_bin,
    )
    os.chmod(key_der, 0o600)

    _run_openssl(
        ["req", "-new", "-key", str(key_pem), "-subj", f"/CN={dns_name}", "-out", str(csr_pem)],
        openssl_bin=openssl_bin,
    )
    serial_hex = secrets.token_hex(16)
    _run_openssl(
        [
            "x509",
            "-req",
            "-sha256",
            "-days",
            str(days),
            "-in",
            str(csr_pem),
            "-CA",
            str(ca_cert_pem),
            "-CAkey",
            str(ca_key_pem),
            "-set_serial",
            f"0x{serial_hex}",
            "-extfile",
            str(ext_file),
            "-out",
            str(cert_pem),
        ],
        openssl_bin=openssl_bin,
    )
    # Verify chain immediately with OpenSSL so misconfigured extensions fail closed.
    _run_openssl(
        ["verify", "-CAfile", str(ca_cert_pem), str(cert_pem)],
        openssl_bin=openssl_bin,
    )
    _run_openssl(
        ["x509", "-in", str(cert_pem), "-outform", "DER", "-out", str(cert_der)],
        openssl_bin=openssl_bin,
    )
    return cert_der.read_bytes(), key_der.read_bytes()


def generate_tls_material(
    state_dir: str | Path,
    *,
    days: int = DEFAULT_TLS_DAYS,
    center_server_name: str = "center.test",
    host_server_name: str = "host.test",
    center_owner: tuple[int, int] | None = None,
    openssl_bin: str = "openssl",
) -> TlsBundleInfo:
    """Generate a 365-day self-signed local CA and dual-role DER certs for center & host."""
    if days <= 0:
        raise ValueError(f"days must be positive, got {days}")
    root = Path(state_dir)
    ca_dir = root / "tls-ca"
    center_tls = root / "center" / "control" / "tls"
    host_tls = root / "host" / "control" / "tls"
    root.mkdir(parents=True, exist_ok=True, mode=0o711 if os.geteuid() == 0 else 0o700)
    for directory in (ca_dir, center_tls, host_tls):
        directory.mkdir(parents=True, exist_ok=True, mode=0o700)
        os.chmod(directory, 0o700)

    c_uid, c_gid = center_owner if center_owner is not None else (None, None)
    _maybe_chown(center_tls, c_uid, c_gid)

    ca_key_pem, ca_cert_pem, ca_cert_der = _issue_ca(ca_dir, days=days, openssl_bin=openssl_bin)
    ca_bytes = ca_cert_der.read_bytes()

    with tempfile.TemporaryDirectory(prefix="verinest-tls-", dir=ca_dir) as tmp:
        work = Path(tmp)
        os.chmod(work, 0o700)
        center_cert, center_key = _issue_dual_role_leaf(
            work,
            name="center",
            dns_name=center_server_name,
            ca_key_pem=ca_key_pem,
            ca_cert_pem=ca_cert_pem,
            days=days,
            openssl_bin=openssl_bin,
        )
        host_cert, host_key = _issue_dual_role_leaf(
            work,
            name="host",
            dns_name=host_server_name,
            ca_key_pem=ca_key_pem,
            ca_cert_pem=ca_cert_pem,
            days=days,
            openssl_bin=openssl_bin,
        )

    if hashlib.sha256(center_cert).digest() == hashlib.sha256(host_cert).digest():
        raise OpsError("center and host leaf pins unexpectedly collided")

    # Stage center TLS directory (owned by center_uid:center_gid when root)
    _write_private_bytes(center_tls / "ca.der", ca_bytes, uid=c_uid, gid=c_gid)
    _write_private_bytes(center_tls / "center.der", center_cert, uid=c_uid, gid=c_gid)
    _write_private_bytes(center_tls / "center-key.der", center_key, uid=c_uid, gid=c_gid)
    _write_private_bytes(center_tls / "host.der", host_cert, uid=c_uid, gid=c_gid)

    # Stage host TLS directory (owned by root when root)
    _write_private_bytes(host_tls / "ca.der", ca_bytes, uid=0, gid=0)
    _write_private_bytes(host_tls / "host.der", host_cert, uid=0, gid=0)
    _write_private_bytes(host_tls / "host-key.der", host_key, uid=0, gid=0)
    _write_private_bytes(host_tls / "center.der", center_cert, uid=0, gid=0)

    center_info = inspect_tls_cert(center_tls / "center.der", openssl_bin=openssl_bin)
    host_info = inspect_tls_cert(host_tls / "host.der", openssl_bin=openssl_bin)
    bundle = TlsBundleInfo(
        ca_dir=ca_dir,
        center_tls_dir=center_tls,
        host_tls_dir=host_tls,
        ca_pin_sha256=cert_der_sha256(ca_cert_der),
        center_pin_sha256=center_info["pin_sha256"],
        host_pin_sha256=host_info["pin_sha256"],
        days=days,
        center_not_after=str(center_info.get("not_after", "")),
        host_not_after=str(host_info.get("not_after", "")),
    )
    _write_private_bytes(
        ca_dir / "tls-manifest.json",
        json.dumps(bundle.to_dict(), indent=2).encode("utf-8"),
    )
    return bundle


def renew_tls_material(
    state_dir: str | Path,
    *,
    days: int = DEFAULT_TLS_DAYS,
    keep_previous_pin: bool = True,
    rotate_ca: bool = False,
    center_server_name: str = "center.test",
    host_server_name: str = "host.test",
    openssl_bin: str = "openssl",
) -> TlsBundleInfo:
    """Smoothly renew center and host mTLS leaf certificates under the local CA."""
    if days <= 0:
        raise ValueError(f"days must be positive, got {days}")
    root = Path(state_dir)
    ca_dir = root / "tls-ca"
    center_tls = root / "center" / "control" / "tls"
    host_tls = root / "host" / "control" / "tls"

    c_uid: int | None = None
    c_gid: int | None = None
    meta_path = root / "run" / "deployment.json"
    if meta_path.is_file():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        if isinstance(meta.get("center_uid"), int) and isinstance(meta.get("center_gid"), int):
            c_uid = meta["center_uid"]
            c_gid = meta["center_gid"]

    ca_key_pem = ca_dir / "ca-key.pem"
    ca_cert_pem = ca_dir / "ca.pem"
    ca_cert_der = ca_dir / "ca.der"

    if rotate_ca or not (ca_key_pem.is_file() and ca_cert_pem.is_file()):
        ca_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
        os.chmod(ca_dir, 0o700)
        ca_key_pem, ca_cert_pem, ca_cert_der = _issue_ca(
            ca_dir, days=days, openssl_bin=openssl_bin
        )
        keep_previous_pin = False

    center_tls.mkdir(parents=True, exist_ok=True, mode=0o700)
    host_tls.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(center_tls, 0o700)
    os.chmod(host_tls, 0o700)
    _maybe_chown(center_tls, c_uid, c_gid)

    old_center_bytes = (
        (center_tls / "center.der").read_bytes()
        if (center_tls / "center.der").is_file()
        else None
    )
    old_host_bytes = (
        (host_tls / "host.der").read_bytes()
        if (host_tls / "host.der").is_file()
        else None
    )

    with tempfile.TemporaryDirectory(prefix="verinest-tls-renew-", dir=ca_dir) as tmp:
        work = Path(tmp)
        os.chmod(work, 0o700)
        center_cert, center_key = _issue_dual_role_leaf(
            work,
            name="center",
            dns_name=center_server_name,
            ca_key_pem=ca_key_pem,
            ca_cert_pem=ca_cert_pem,
            days=days,
            openssl_bin=openssl_bin,
        )
        host_cert, host_key = _issue_dual_role_leaf(
            work,
            name="host",
            dns_name=host_server_name,
            ca_key_pem=ca_key_pem,
            ca_cert_pem=ca_cert_pem,
            days=days,
            openssl_bin=openssl_bin,
        )

    ca_bytes = ca_cert_der.read_bytes()
    prev_center_pin: str | None = None
    prev_host_pin: str | None = None

    center_prev_host = center_tls / "host-prev.der"
    host_prev_center = host_tls / "center-prev.der"

    if keep_previous_pin and old_host_bytes and old_host_bytes != host_cert:
        _write_private_bytes(center_prev_host, old_host_bytes, uid=c_uid, gid=c_gid)
        prev_host_pin = hashlib.sha256(old_host_bytes).hexdigest()
    elif center_prev_host.exists():
        center_prev_host.unlink()

    if keep_previous_pin and old_center_bytes and old_center_bytes != center_cert:
        _write_private_bytes(host_prev_center, old_center_bytes, uid=0, gid=0)
        prev_center_pin = hashlib.sha256(old_center_bytes).hexdigest()
    elif host_prev_center.exists():
        host_prev_center.unlink()

    _write_private_bytes(center_tls / "ca.der", ca_bytes, uid=c_uid, gid=c_gid)
    _write_private_bytes(center_tls / "center.der", center_cert, uid=c_uid, gid=c_gid)
    _write_private_bytes(center_tls / "center-key.der", center_key, uid=c_uid, gid=c_gid)
    _write_private_bytes(center_tls / "host.der", host_cert, uid=c_uid, gid=c_gid)

    _write_private_bytes(host_tls / "ca.der", ca_bytes, uid=0, gid=0)
    _write_private_bytes(host_tls / "host.der", host_cert, uid=0, gid=0)
    _write_private_bytes(host_tls / "host-key.der", host_key, uid=0, gid=0)
    _write_private_bytes(host_tls / "center.der", center_cert, uid=0, gid=0)

    center_cfg_path = root / "center" / "control" / "center.json"
    if center_cfg_path.is_file():
        cfg = json.loads(center_cfg_path.read_text(encoding="utf-8"))
        pins = [str(center_tls / "host.der")]
        if prev_host_pin is not None:
            pins.append(str(center_prev_host))
        for node in cfg.get("nodes", []):
            node["peer_certificates_der"] = list(pins)
        _write_private_bytes(
            center_cfg_path,
            json.dumps(cfg, indent=2).encode("utf-8"),
            uid=c_uid,
            gid=c_gid,
        )

    host_cfg_path = root / "host" / "control" / "host.json"
    if host_cfg_path.is_file():
        cfg = json.loads(host_cfg_path.read_text(encoding="utf-8"))
        pins = [str(host_tls / "center.der")]
        if prev_center_pin is not None:
            pins.append(str(host_prev_center))
        if isinstance(cfg.get("internal"), dict) and isinstance(cfg["internal"].get("tls"), dict):
            cfg["internal"]["tls"]["center_leaves"] = list(pins)
        if isinstance(cfg.get("artifact_source"), dict) and isinstance(
            cfg["artifact_source"].get("tls"), dict
        ):
            cfg["artifact_source"]["tls"]["artifact_leaves"] = list(pins)
        _write_private_bytes(
            host_cfg_path,
            json.dumps(cfg, indent=2).encode("utf-8"),
            uid=0,
            gid=0,
        )

    center_info = inspect_tls_cert(center_tls / "center.der", openssl_bin=openssl_bin)
    host_info = inspect_tls_cert(host_tls / "host.der", openssl_bin=openssl_bin)
    bundle = TlsBundleInfo(
        ca_dir=ca_dir,
        center_tls_dir=center_tls,
        host_tls_dir=host_tls,
        ca_pin_sha256=cert_der_sha256(ca_cert_der),
        center_pin_sha256=center_info["pin_sha256"],
        host_pin_sha256=host_info["pin_sha256"],
        days=days,
        center_not_after=str(center_info.get("not_after", "")),
        host_not_after=str(host_info.get("not_after", "")),
        previous_center_pin_sha256=prev_center_pin,
        previous_host_pin_sha256=prev_host_pin,
    )
    _write_private_bytes(
        ca_dir / "tls-manifest.json",
        json.dumps(bundle.to_dict(), indent=2).encode("utf-8"),
    )
    return bundle


# ----------------------------------------------------------------------
# 3. Exact host.json, center.json, and redis.conf builders & validators
# ----------------------------------------------------------------------


def _sha256_and_size(path: Path) -> tuple[str, int | None]:
    if path.is_file():
        return _file_sha256(path), path.stat().st_size
    return "0" * 64, None


def _sha256_bytes_or_default(path: Path, fill: int) -> list[int]:
    if path.is_file():
        h = hashlib.sha256()
        with path.open("rb") as fh:
            for chunk in iter(lambda: fh.read(1024 * 1024), b""):
                h.update(chunk)
        return list(h.digest())
    return [fill] * 32


def build_redis_config(
    redis_dir: Path,
    *,
    port: int,
    password: str,
    memory_bytes: int = MAX_BLOCK_BYTES * 4 + 16 * MIB,
    log_file: Path | None = None,
) -> str:
    """Render a durable loopback ``redis.conf`` matching ``deploy/redis.example.conf``."""
    if not (1 <= port <= 65535):
        raise ValueError(f"invalid redis port: {port}")
    if not password or not password.isascii():
        raise ValueError("redis password must be non-empty ASCII")
    data_dir = redis_dir / "data"
    logfile_line = f'logfile "{log_file}"' if log_file else 'logfile ""'
    return (
        "bind 127.0.0.1\n"
        f"port {port}\n"
        "protected-mode yes\n"
        "daemonize no\n"
        "supervised no\n"
        f"requirepass {password}\n"
        f"dir {data_dir}\n"
        "appendonly yes\n"
        "appendfsync always\n"
        "no-appendfsync-on-rewrite no\n"
        "aof-load-truncated no\n"
        "auto-aof-rewrite-percentage 100\n"
        "auto-aof-rewrite-min-size 16mb\n"
        f"maxmemory {memory_bytes}\n"
        "maxmemory-policy noeviction\n"
        "set-proc-title no\n"
        'save ""\n'
        "loglevel warning\n"
        f"{logfile_line}\n"
    )


def _validate_operations_per_sandbox(value: Any) -> int:
    if (
        isinstance(value, bool)
        or not isinstance(value, int)
        or value < MIN_OPERATIONS_PER_SANDBOX
        or value > MAX_OPERATIONS_PER_SANDBOX
    ):
        raise ValueError(
            "operations_per_sandbox must be an integer in "
            f"{MIN_OPERATIONS_PER_SANDBOX}..={MAX_OPERATIONS_PER_SANDBOX}, got {value!r}"
        )
    return int(value)


def _validate_max_transfers_per_vm(value: Any) -> int:
    if (
        isinstance(value, bool)
        or not isinstance(value, int)
        or value < MIN_MAX_TRANSFERS_PER_VM
    ):
        raise ValueError(
            f"max_transfers_per_vm must be an integer >= {MIN_MAX_TRANSFERS_PER_VM} "
            f"(strictly greater than control_reserve=1), got {value!r}"
        )
    return int(value)


def _ceil_mib(value: int) -> int:
    return ((value + MIB - 1) // MIB) * MIB


def single_pause_graph() -> dict[str, int]:
    """Mirror ``capacity::single_pause_graph()`` in ``crates/host/controller/service``."""
    logical_base = 10
    attempts_base = logical_base * (DEFAULT_RETRY_LIMIT + 1)
    receipts_base = attempts_base * 2
    records_base = 11 + logical_base + attempts_base
    references_base = 2 * attempts_base + 4 + 2
    policy_copies_base = 3 + 1 + 1 + 1 + 3 * (DEFAULT_RETRY_LIMIT + 1)
    inputs_base = (
        4 * attempts_base
        + logical_base * DEFAULT_RETRY_LIMIT
        + logical_base
        + (DEFAULT_RETRY_LIMIT + 1)
        + 6
        + 3
        + 3
        + 5
        + 2
        + 2
    )
    sql_rows_base = 1 + 2 + attempts_base + receipts_base + logical_base + 7

    logical = logical_base + 6
    attempts = logical * (DEFAULT_RETRY_LIMIT + 1)
    receipts = attempts * 2
    return {
        "logical": logical,
        "attempts": attempts,
        "receipts": receipts,
        "records": records_base + (logical - logical_base) + (attempts - attempts_base) + 3,
        "references": references_base + 2 * (attempts - attempts_base) + 8,
        "policy_copies": policy_copies_base,
        "inputs": (
            inputs_base
            + 4 * (attempts - attempts_base)
            + (logical - logical_base) * (DEFAULT_RETRY_LIMIT + 1)
            + 16
            + (DEFAULT_RETRY_LIMIT + 1)
            + 2
        ),
        "sql_rows": (
            sql_rows_base
            + (attempts - attempts_base)
            + (receipts - receipts_base)
            + (logical - logical_base)
            + 1
        ),
        "operations": 3,
    }


def graph(n: int) -> dict[str, int]:
    """Mirror ``capacity::graph()`` for ``3 <= n <= 128``."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 3 or n > MAX_OPERATIONS_PER_SANDBOX:
        raise ValueError(
            f"operations_per_sandbox for graph() must be in 3..={MAX_OPERATIONS_PER_SANDBOX}, got {n!r}"
        )
    base = single_pause_graph()
    factor = n - 2
    plan_refs = 0 if n == 3 else 2 * n * n
    return {
        "logical": base["logical"] * factor,
        "attempts": base["attempts"] * factor,
        "receipts": base["receipts"] * factor,
        "records": base["records"] * factor,
        "references": base["references"] * factor + plan_refs,
        "policy_copies": base["policy_copies"] * factor,
        "inputs": base["inputs"] * factor,
        "sql_rows": base["sql_rows"] * factor,
        "operations": n,
    }


def sql_lease(
    g: dict[str, int],
    *,
    max_input_bytes: int = DEFAULT_MAX_INPUT_BYTES,
    max_receipt_bytes: int = DEFAULT_MAX_RECEIPT_BYTES,
) -> int:
    """Mirror ``capacity::sql_lease()`` in ``crates/host/controller/service``."""
    actions = g["attempts"] * (max_input_bytes + SCALAR_BYTES)
    receipts = (g["attempts"] + g["receipts"]) * max_receipt_bytes
    keys = g["logical"] * (max_input_bytes + SCALAR_BYTES)
    return (
        actions
        + receipts
        + keys
        + 4 * max_input_bytes
        + 3 * OPTIONS_BYTES
        + g["sql_rows"] * SCALAR_BYTES
    )


def compute_host_metadata_envelope(
    max_active: int,
    max_transfers_per_vm: int,
    *,
    max_live_sandboxes: int | None = None,
    max_identity_bytes: int = 4096,
    max_lease_bytes: int = 1 * MIB,
) -> dict[str, int]:
    """Mirror ``HostMetadataEnvelope::derive()`` in ``crates/host/node/src/storage_envelope.rs``.

    Computes exact conservative payload bytes and inode counts, plus padded
    ``host_metadata_bytes`` and ``host_metadata_inodes`` suitable for ``host.json``.
    """
    positions = int(max_active)
    if positions <= 0:
        raise ValueError(f"max_active must be positive, got {max_active!r}")
    routes_per_slot = int(max_transfers_per_vm)
    if routes_per_slot <= 0:
        raise ValueError(f"max_transfers_per_vm must be positive, got {max_transfers_per_vm!r}")
    live_cap = positions if max_live_sandboxes is None else int(max_live_sandboxes)
    if live_cap <= 0:
        raise ValueError(f"max_live_sandboxes must be positive, got {max_live_sandboxes!r}")
    live = min(positions, live_cap)
    incarnation_targets = 5  # host_slots::retirement_paths().len()
    claim_record_names = 11  # sandbox_runtime::CLAIM_RECORD_NAMES.len()
    stage_files = 2  # node_staging::STAGE_FILES.len()
    max_node_payload = 16 * MIB  # node_staging::MAX_PAYLOAD
    max_claim_record_bytes = 1 * MIB  # sandbox_runtime::MAX_CLAIM_RECORD_BYTES
    max_helper_marker_bytes = 16_384  # sandbox_runtime::MAX_HELPER_MARKER_BYTES
    roots = 2 + 4 + 2  # state_dir, .claims, NODE_STATE_DIRECTORIES(4), BOUNDED_STATE_DIRECTORIES(2)

    targets = 1 + 2 * positions + incarnation_targets * live
    claim_files = 2 * claim_record_names * live
    helper_files = 2 * positions * (1 + routes_per_slot)
    node_payload = targets * (2 * max_node_payload + max_identity_bytes)
    payload_bytes = (
        node_payload
        + max_lease_bytes
        + claim_files * max_claim_record_bytes
        + helper_files * max_helper_marker_bytes
    )
    file_count = targets * (1 + stage_files) + 1 + claim_files + helper_files
    directory_count = roots + live + targets
    inode_count = file_count + directory_count
    host_metadata_bytes = max(HOST_METADATA_BYTES, _ceil_mib(payload_bytes) + 64 * MIB)
    host_metadata_inodes = max(2048, ((inode_count + 512 + 255) // 256) * 256)
    return {
        "envelope_payload_bytes": payload_bytes,
        "envelope_file_count": file_count,
        "envelope_directory_count": directory_count,
        "envelope_inode_count": inode_count,
        "host_metadata_bytes": host_metadata_bytes,
        "host_metadata_inodes": host_metadata_inodes,
    }


def compute_host_capacity_budget(
    operations_per_sandbox: int,
    max_active: int,
    effective_retention: int,
    *,
    max_input_bytes: int = DEFAULT_MAX_INPUT_BYTES,
    max_receipt_bytes: int = DEFAULT_MAX_RECEIPT_BYTES,
    max_tail_inputs: int = DEFAULT_MAX_TAIL_INPUTS,
    max_tail_bytes: int = DEFAULT_MAX_TAIL_BYTES,
    max_options_bytes: int = 4096,
    max_profile_bytes: int = 4096,
    max_manifest_bytes: int = 32768,
    max_work_bytes: int = 65536,
    max_configuration_bytes: int = 16384,
    host_metadata_bytes: int = HOST_METADATA_BYTES,
) -> dict[str, int]:
    """Compute coupled controller maintenance, SQLite, WAL, SHM, and cleanup budgets."""
    g = graph(operations_per_sandbox)
    lease = sql_lease(g, max_input_bytes=max_input_bytes, max_receipt_bytes=max_receipt_bytes)
    live_budget = max(max_active, effective_retention)
    base = 1 + max_active + 2
    max_retained_results = max(128, effective_retention * max(8, g["operations"] * 2))
    max_records = max(10000, base + live_budget * g["records"] + max_retained_results + 1024)
    max_references = max(
        4194304,
        live_budget * (g["references"] + g["policy_copies"] * 16) + 1024,
    )
    min_single_checkpoint = (
        base + 6 + g["records"] + g["references"] + 2
    ) * SCALAR_BYTES + g["policy_copies"] * 9
    per_sb_checkpoint = (g["records"] + g["references"] + 2) * SCALAR_BYTES + g["policy_copies"] * 256
    needed_checkpoint = max(
        min_single_checkpoint,
        (base + 6) * SCALAR_BYTES
        + live_budget * per_sb_checkpoint
        + max_retained_results * SCALAR_BYTES,
    )
    max_checkpoint_bytes = max(32 * MIB, _ceil_mib(needed_checkpoint))
    checkpoint_scratch_bytes = max(64 * MIB, 2 * max_checkpoint_bytes)
    # Global pre-reserved SQLite table charges (see capacity.rs, lifecycle_inbox/codec.rs,
    # capture/source.rs, and source_work/codec.rs).
    inbox_sql_bytes = (
        host_inbox_required_bytes(
            max_sessions=effective_retention,
            max_operations_per_session=operations_per_sandbox,
            max_options_bytes=max_options_bytes,
            max_profile_bytes=max_profile_bytes,
            max_manifest_bytes=max_manifest_bytes,
        )
        + 48
    )
    source_work_rows = effective_retention * (operations_per_sandbox - 2)
    source_work_row_bytes = (
        max_work_bytes
        + 4 * max_configuration_bytes
        + 8192
        + 131_072
        + 69_632
        + 4096
        + 8192
    ) + 80
    source_work_sql_bytes = (8192 + 48) + source_work_rows * source_work_row_bytes
    max_sql_rows = max(
        8192,
        live_budget * g["sql_rows"] + source_work_rows + 2 + 10 + max_active + 1024,
    )
    fixed_sql_upper = (
        211 + 256 * 1024 + max_active * SCALAR_BYTES + inbox_sql_bytes + source_work_sql_bytes
    )
    max_sql_bytes = max(256 * MIB, _ceil_mib(fixed_sql_upper + live_budget * lease))
    max_sql_value_bytes = min(MAX_BLOCK_BYTES, max(16 * MIB, _ceil_mib(inbox_sql_bytes)))

    page = 4096
    logical_db = max_sql_bytes + 2 * max_checkpoint_bytes + 2 * max_tail_bytes
    rows_db = max_sql_rows + 2 * max_tail_inputs + 2
    minimum_database = 8 * logical_db + (8 * rows_db + 64) * page
    max_database_bytes = max(4 * GIB, _ceil_mib(minimum_database))
    db_pages = max_database_bytes // page
    frame = page + 24
    raw_wal = 32 + db_pages * frame + 65536 + frame
    max_wal_bytes = _ceil_mib(raw_wal)
    frames = (max_wal_bytes + frame - 1) // frame
    regions = max(1, (frames + 4061) // 4062)
    max_shm_bytes = _ceil_mib(regions * 32768)
    max_online_storage_bytes = (
        max_database_bytes + max_wal_bytes + max_shm_bytes + checkpoint_scratch_bytes
    )
    cleanup_reserve_bytes = max_online_storage_bytes + host_metadata_bytes
    return {
        "max_input_bytes": max_input_bytes,
        "max_receipt_bytes": max_receipt_bytes,
        "max_tail_inputs": max_tail_inputs,
        "max_tail_bytes": max_tail_bytes,
        "max_retained_results": max_retained_results,
        "max_records": max_records,
        "max_references": max_references,
        "max_checkpoint_bytes": max_checkpoint_bytes,
        "checkpoint_scratch_bytes": checkpoint_scratch_bytes,
        "max_sql_rows": max_sql_rows,
        "max_sql_bytes": max_sql_bytes,
        "max_sql_value_bytes": max_sql_value_bytes,
        "inbox_sql_bytes": inbox_sql_bytes,
        "source_work_sql_bytes": source_work_sql_bytes,
        "max_database_bytes": max_database_bytes,
        "max_wal_bytes": max_wal_bytes,
        "max_shm_bytes": max_shm_bytes,
        "max_online_storage_bytes": max_online_storage_bytes,
        "cleanup_reserve_bytes": cleanup_reserve_bytes,
        "sql_lease_bytes": lease,
        "min_single_checkpoint_bytes": min_single_checkpoint,
    }


def center_bounds_required_bytes(
    *,
    max_nodes: int = 1,
    max_templates_per_node: int = 2,
    max_sandboxes: int,
    operations_per_sandbox: int,
    max_options_bytes: int = 4096,
) -> int:
    """Mirror ``Bounds::required_block_bytes`` in ``crates/center/core/src/model.rs``."""
    per_sandbox = (
        max_options_bytes * 8
        + operations_per_sandbox * (8192 + 128)
        + 8192
        + RESULT_CONFIRMATION_BODY_BYTES
        + RENEWAL_CONFIRMATION_BODY_BYTES
        + TERMINAL_RESULT_BODY_BYTES
        + 256
    )
    per_node = 4096 + max_templates_per_node * 512 + max_sandboxes * RETENTION_LANE_BYTES
    return max_sandboxes * per_sandbox + max_nodes * per_node + max_sandboxes * 256 + 8192


def center_required_bytes(
    *,
    max_sandboxes: int,
    operations_per_sandbox: int,
    max_options_bytes: int = 4096,
    max_nodes: int = 1,
    max_templates_per_node: int = 2,
    tenants_count: int = 1,
) -> int:
    """Mirror ``CenterState::required_authority_bytes`` in ``crates/center/core/src/{model,lifecycle}.rs``."""
    bounds_bytes = center_bounds_required_bytes(
        max_nodes=max_nodes,
        max_templates_per_node=max_templates_per_node,
        max_sandboxes=max_sandboxes,
        operations_per_sandbox=operations_per_sandbox,
        max_options_bytes=max_options_bytes,
    )
    lifecycle_bytes = tenants_count * (2 * 512) + 8192
    return bounds_bytes + lifecycle_bytes


def _default_max_options_bytes(inbox_sessions: int) -> int:
    """Adaptively shrink default max_options_bytes when inbox_sessions > 64."""
    return 1024 if inbox_sessions > 64 else 4096


def _default_retention_slots(
    max_active: int,
    *,
    operations_per_sandbox: int,
    max_options_bytes: int | None = None,
    max_templates_per_node: int = 2,
) -> int:
    """Default retention_slots = max(max_active * 4, 64), clamped to the 64 MiB byte budget."""
    target = max(max_active * 4, 64)
    for candidate in range(target, max_active - 1, -1):
        eff_opts = (
            _default_max_options_bytes(candidate)
            if max_options_bytes is None
            else int(max_options_bytes)
        )
        c_bytes = center_required_bytes(
            max_sandboxes=candidate,
            operations_per_sandbox=operations_per_sandbox,
            max_options_bytes=eff_opts,
            max_templates_per_node=max_templates_per_node,
        )
        h_bytes = host_inbox_required_bytes(
            max_sessions=candidate,
            max_operations_per_session=operations_per_sandbox,
            max_options_bytes=eff_opts,
        )
        if c_bytes <= MAX_BLOCK_BYTES and h_bytes <= MAX_BLOCK_BYTES:
            return candidate
    return max_active


def host_inbox_required_bytes(
    *,
    max_sessions: int,
    max_operations_per_session: int,
    max_options_bytes: int = 4096,
    max_profile_bytes: int = 4096,
    max_manifest_bytes: int = 32768,
) -> int:
    """Mirror ``config_required_bytes`` in ``lifecycle_inbox/model.rs``."""
    return (
        max_sessions
        * (
            4 * max_options_bytes
            + max_operations_per_session * 8192
            + 2 * max_manifest_bytes
            + max_profile_bytes
            + 4 * 8192
        )
        + 8192
    )


def max_supported_operations_per_sandbox(
    *,
    inbox_sessions: int,
    max_options_bytes: int = 4096,
    max_nodes: int = 1,
    max_templates_per_node: int = 2,
    tenants_count: int = 1,
    max_profile_bytes: int = 4096,
    max_manifest_bytes: int = 32768,
    limit_bytes: int = LIFECYCLE_16MIB_LIMIT,
) -> int:
    """Return the largest ``operations_per_sandbox`` fitting within ``16 MiB`` for ``inbox_sessions``."""
    best = 0
    for ops in range(MIN_OPERATIONS_PER_SANDBOX, MAX_OPERATIONS_PER_SANDBOX + 1):
        c_bytes = center_required_bytes(
            max_sandboxes=inbox_sessions,
            operations_per_sandbox=ops,
            max_options_bytes=max_options_bytes,
            max_nodes=max_nodes,
            max_templates_per_node=max_templates_per_node,
            tenants_count=tenants_count,
        )
        h_bytes = host_inbox_required_bytes(
            max_sessions=inbox_sessions,
            max_operations_per_session=ops,
            max_options_bytes=max_options_bytes,
            max_profile_bytes=max_profile_bytes,
            max_manifest_bytes=max_manifest_bytes,
        )
        if c_bytes <= limit_bytes and h_bytes <= limit_bytes:
            best = ops
        else:
            break
    return best


def _enforce_lifecycle_16mib_budget(
    *,
    inbox_sessions: int,
    operations_per_sandbox: int,
    max_options_bytes: int = 4096,
    max_nodes: int = 1,
    max_templates_per_node: int = 2,
    tenants_count: int = 1,
    max_profile_bytes: int = 4096,
    max_manifest_bytes: int = 32768,
) -> None:
    c_bytes = center_required_bytes(
        max_sandboxes=inbox_sessions,
        operations_per_sandbox=operations_per_sandbox,
        max_options_bytes=max_options_bytes,
        max_nodes=max_nodes,
        max_templates_per_node=max_templates_per_node,
        tenants_count=tenants_count,
    )
    h_bytes = host_inbox_required_bytes(
        max_sessions=inbox_sessions,
        max_operations_per_session=operations_per_sandbox,
        max_options_bytes=max_options_bytes,
        max_profile_bytes=max_profile_bytes,
        max_manifest_bytes=max_manifest_bytes,
    )
    if c_bytes > MAX_BLOCK_BYTES or h_bytes > MAX_BLOCK_BYTES:
        max_ops = max_supported_operations_per_sandbox(
            inbox_sessions=inbox_sessions,
            max_options_bytes=max_options_bytes,
            max_nodes=max_nodes,
            max_templates_per_node=max_templates_per_node,
            tenants_count=tenants_count,
            max_profile_bytes=max_profile_bytes,
            max_manifest_bytes=max_manifest_bytes,
        )
        raise OpsError(
            f"operations_per_sandbox={operations_per_sandbox} with inbox_sessions={inbox_sessions} "
            f"exceeds the 64 MiB ({MAX_BLOCK_BYTES} bytes) authority/inbox budget: "
            f"center_required_bytes={c_bytes}, host_inbox_required_bytes={h_bytes}; "
            f"maximum supported operations_per_sandbox for inbox_sessions={inbox_sessions} is {max_ops}"
        )


def build_host_config(
    *,
    state_dir: Path,
    capture_layout_parent: Path,
    deployment_id: str,
    center_id: str,
    node_id: str = "host-runtime",
    namespace: str = DEFAULT_NAMESPACE,
    host_bind: str = "127.0.0.1:9000",
    artifact_address: str = "127.0.0.1:9100",
    firecracker: Path = Path("/usr/bin/firecracker"),
    jailer: Path = Path("/usr/bin/jailer"),
    kernel: Path = Path("/var/lib/sandproof-host/control/bootstrap/kernel"),
    rootfs: Path = Path("/var/lib/sandproof-host/control/bootstrap/rootfs.ext4"),
    cgroup_parent: Path = Path("/sys/fs/cgroup/sandproof-vms"),
    uid_base: int = DEFAULT_UID_BASE,
    vcpu_count: int = 1,
    memory_mib: int = 512,
    max_active: int = 2,
    retention_slots: int | None = None,
    center_uid: int | None = None,
    redis_uid: int | None = None,
    chattr_path: Path | None = None,
    lsattr_path: Path | None = None,
    project_id: int = DEFAULT_PROJECT_ID,
    public_ipv4_enabled: bool = False,
    template_user: str = "root",
    template_workdir: str = "/root",
    template_snapshot_dir: Path | None = None,
    template_cache_dir: Path | None = None,
    prewarm_pool_size: int | None = None,
    enable_memory_diff: bool | None = None,
    operations_per_sandbox: int = DEFAULT_OPERATIONS_PER_SANDBOX,
    max_transfers_per_vm: int = DEFAULT_MAX_TRANSFERS_PER_VM,
    max_options_bytes: int | None = None,
    max_templates: int | None = None,
    max_template_size_gib: int = DEFAULT_MAX_TEMPLATE_SIZE_GIB,
    max_vm_memory_mib: int | None = None,
    max_vm_disk_gib: int | None = None,
    rootfs_budget_gib: int | None = None,
    material_quota_gib: int | None = None,
    max_timeout_secs: int = DEFAULT_MAX_TIMEOUT_SECS,
) -> dict[str, Any]:
    """Generate a complete ``host.json`` matching ``crates/host/server/src/linux/host_entry/configuration.rs``."""
    effective_ops_per_sandbox = _validate_operations_per_sandbox(operations_per_sandbox)
    effective_max_transfers_per_vm = _validate_max_transfers_per_vm(max_transfers_per_vm)
    effective_max_timeout_secs = int(max_timeout_secs)
    if effective_max_timeout_secs < 300:
        raise ValueError(f"max_timeout_secs must be >= 300, got {effective_max_timeout_secs}")
    effective_max_templates = 2 if max_templates is None else int(max_templates)
    if isinstance(max_templates, bool) or not (MIN_MAX_TEMPLATES <= effective_max_templates <= MAX_MAX_TEMPLATES):
        raise ValueError(
            f"max_templates must be in {MIN_MAX_TEMPLATES}..={MAX_MAX_TEMPLATES}, got {max_templates!r}"
        )
    if isinstance(max_template_size_gib, bool) or int(max_template_size_gib) < 1:
        raise ValueError(f"max_template_size_gib must be >= 1, got {max_template_size_gib!r}")
    effective_max_template_size_gib = int(max_template_size_gib)
    if vcpu_count <= 0:
        raise ValueError(f"vcpu_count must be positive, got {vcpu_count}")
    if memory_mib < 128:
        raise ValueError(f"memory_mib must be >= 128, got {memory_mib}")
    if max_vm_memory_mib is not None:
        if isinstance(max_vm_memory_mib, bool) or int(max_vm_memory_mib) < max(128, memory_mib):
            raise ValueError(
                f"max_vm_memory_mib must be >= max(128, memory_mib={memory_mib}), got {max_vm_memory_mib!r}"
            )
        effective_max_vm_memory_mib = int(max_vm_memory_mib)
    else:
        effective_max_vm_memory_mib = memory_mib
    if max_vm_disk_gib is not None:
        if isinstance(max_vm_disk_gib, bool) or int(max_vm_disk_gib) < 1:
            raise ValueError(f"max_vm_disk_gib must be >= 1, got {max_vm_disk_gib!r}")
        effective_max_vm_disk_gib: int | None = int(max_vm_disk_gib)
    else:
        effective_max_vm_disk_gib = None
    if rootfs_budget_gib is not None:
        if isinstance(rootfs_budget_gib, bool) or int(rootfs_budget_gib) < 1:
            raise ValueError(f"rootfs_budget_gib must be >= 1, got {rootfs_budget_gib!r}")
        effective_rootfs_budget_gib: int | None = int(rootfs_budget_gib)
    else:
        effective_rootfs_budget_gib = None
    if material_quota_gib is not None:
        if isinstance(material_quota_gib, bool) or int(material_quota_gib) < 1:
            raise ValueError(f"material_quota_gib must be >= 1, got {material_quota_gib!r}")
        effective_material_quota_gib: int | None = int(material_quota_gib)
    else:
        effective_material_quota_gib = None
    if max_active <= 0:
        raise ValueError(f"max_active (--slots) must be positive, got {max_active}")
    effective_retention = (
        _default_retention_slots(
            max_active,
            operations_per_sandbox=effective_ops_per_sandbox,
            max_options_bytes=max_options_bytes,
            max_templates_per_node=effective_max_templates,
        )
        if retention_slots is None
        else int(retention_slots)
    )
    if effective_retention < max_active:
        raise ValueError(
            f"retention_slots ({effective_retention}) must be >= max_active ({max_active})"
        )
    effective_max_options_bytes = (
        _default_max_options_bytes(effective_retention)
        if max_options_bytes is None
        else int(max_options_bytes)
    )
    if effective_max_options_bytes < 1 or effective_max_options_bytes > OPTIONS_BYTES:
        raise ValueError(
            f"max_options_bytes must be in 1..={OPTIONS_BYTES}, got {effective_max_options_bytes}"
        )
    _enforce_lifecycle_16mib_budget(
        inbox_sessions=effective_retention,
        operations_per_sandbox=effective_ops_per_sandbox,
        max_options_bytes=effective_max_options_bytes,
        max_templates_per_node=effective_max_templates,
    )
    if template_snapshot_dir is not None:
        snapshot_dir_path = Path(template_snapshot_dir)
        if not snapshot_dir_path.is_absolute():
            raise ValueError(f"template_snapshot_dir must be absolute, got {snapshot_dir_path}")
        effective_enable_diff: bool | None = (
            True if enable_memory_diff is None else bool(enable_memory_diff)
        )
        raw_prewarm = min(max_active, DEFAULT_MAX_PREWARM_POOL_SIZE) if prewarm_pool_size is None else prewarm_pool_size
    else:
        snapshot_dir_path = None
        effective_enable_diff = (
            None if enable_memory_diff is None else bool(enable_memory_diff)
        )
        raw_prewarm = 0 if prewarm_pool_size is None else prewarm_pool_size
    if isinstance(raw_prewarm, bool) or not isinstance(raw_prewarm, int):
        raise ValueError(f"prewarm_pool_size must be an integer, got {raw_prewarm!r}")
    effective_prewarm = int(raw_prewarm)
    if effective_prewarm < 0 or effective_prewarm > MAX_PREWARM_POOL_SIZE:
        raise ValueError(
            f"prewarm_pool_size must be in 0..={MAX_PREWARM_POOL_SIZE}, got {effective_prewarm}"
        )

    host_root = state_dir / "host"
    host_control = host_root / "control"
    host_tls = host_control / "tls"
    chroot_base = capture_layout_parent / "v"
    capture_store = capture_layout_parent / "s"

    # Fail closed if chroot_base violates Linux 108-byte sun_path limit.
    budget = validate_sun_path(
        chroot_base,
        namespace=namespace,
        firecracker_name=firecracker.name,
    )
    if not budget.valid:
        raise OpsError(
            f"chroot_base {chroot_base} violates Linux sun_path limit "
            f"({budget.encoded_bytes} >= {UNIX_SUN_PATH_MAX} bytes); "
            "use allocate_short_alias('/run/vn/<4-char>')"
        )

    resolved_chattr = chattr_path or _resolve_tool_binary("chattr", "/usr/bin/chattr")
    resolved_lsattr = lsattr_path or _resolve_tool_binary("lsattr", "/usr/bin/lsattr")

    # Use EXACT st_size whenever real files exist (sandproof-center/host check exact size_bytes).
    kernel_sha, actual_kernel_size = _sha256_and_size(kernel)
    rootfs_sha, actual_rootfs_size = _sha256_and_size(rootfs)
    kernel_bytes = actual_kernel_size if actual_kernel_size is not None else 64 * MIB
    rootfs_bytes = actual_rootfs_size if actual_rootfs_size is not None else 1 * GIB
    fc_size = firecracker.stat().st_size if firecracker.is_file() else 0

    kernel_copy_bytes = max(kernel_bytes, 64 * MIB)
    runtime_copy_bytes = max(fc_size, 16 * MIB)
    max_live_sandboxes = max(64, effective_retention * 2)
    meta_env = compute_host_metadata_envelope(
        max_active,
        effective_max_transfers_per_vm,
        max_live_sandboxes=max_live_sandboxes,
    )
    host_metadata_bytes = meta_env["host_metadata_bytes"]
    host_metadata_inodes = meta_env["host_metadata_inodes"]
    cap_budget = compute_host_capacity_budget(
        effective_ops_per_sandbox,
        max_active,
        effective_retention,
        max_options_bytes=effective_max_options_bytes,
        host_metadata_bytes=host_metadata_bytes,
    )
    rootfs_budget_bytes = (
        effective_rootfs_budget_gib * GIB
        if effective_rootfs_budget_gib is not None
        else max(rootfs_bytes * max_active, 2 * GIB)
    )
    host_mem_per_vm = memory_mib * MIB + 256 * MIB
    max_host_mem_per_vm = effective_max_vm_memory_mib * MIB + 256 * MIB
    max_memory_total = max_host_mem_per_vm * max_active
    cleanup_reserve = cap_budget["cleanup_reserve_bytes"]
    max_disk_global = rootfs_budget_bytes + cleanup_reserve
    memory_copy_bytes = max(4 * GIB, (effective_max_vm_memory_mib + 512) * MIB)
    disk_copy_bytes = max(
        rootfs_bytes,
        1 * GIB,
        (effective_max_vm_disk_gib * GIB) if effective_max_vm_disk_gib is not None else 0,
    )
    state_copy_bytes = 10_000_000
    # Matches Rust full_capture_reservation() in controller/lifecycle_inbox/source_work/full.rs:
    #   (state_bytes + memory_bytes + disk_bytes) * 2 + (2 * 262_144 + 65_536) per retained session.
    per_session_capture_reserve = (
        2 * (state_copy_bytes + effective_max_vm_memory_mib * MIB + disk_copy_bytes)
        + 2 * 262_144
        + 65_536
    )
    material_hard_bytes = (
        effective_material_quota_gib * GIB
        if effective_material_quota_gib is not None
        else max(
            16 * GIB,
            per_session_capture_reserve * effective_retention + 2 * GIB,
        )
    )
    material_hard_inodes = max(4096, effective_retention * 64 + max_active * 32)
    max_transfers = max(32, max_active * effective_max_transfers_per_vm)

    max_entry_bytes = max(rootfs_bytes + kernel_bytes, effective_max_template_size_gib * GIB)
    max_cache_downloads = min(effective_max_templates, 4)
    cache_metadata_bytes = 4096 + effective_max_templates * 2 * (64 * 1024 + 4096)
    cache_inode_budget = 4 + 5 * effective_max_templates + 5 * max_cache_downloads
    center_peak_bytes = max(12 * GIB, (rootfs_bytes + kernel_bytes) * 3 + 4 * GIB)
    host_control_peak_bytes = max(2 * GIB, (rootfs_bytes + kernel_bytes) + 1 * GIB)

    # Exact inode lower bound checked by PhysicalStorageProfile::required_inodes():
    #   1 (coordination file)
    # + (host_metadata_inodes + jail_inodes_per_slot * max_host_slots + 7)
    # + template_cache.inode_budget
    # + sum(service_data[*].inode_budget)
    # And preflight.rs + physical_profile.rs require:
    #   filesystem_overhead_inodes * fragment_bytes + marker_len <= filesystem_overhead_bytes.
    required_inodes = (
        1
        + (host_metadata_inodes + 12 * max_active + 7)
        + cache_inode_budget
        + (4096 + 4096 + 1024 + material_hard_inodes)
    )
    filesystem_overhead_inodes = max(required_inodes + 2048, 20480)
    filesystem_overhead_bytes = max(128 * MIB, filesystem_overhead_inodes * 4096 * 2 + 16 * MIB)

    ids = resolve_service_identities(
        center_uid=center_uid,
        redis_uid=redis_uid,
        uid_base=uid_base,
    )
    effective_center_uid = ids["center"][0]
    effective_redis_uid = ids["redis"][0]

    resolved_template_cache_dir = (
        Path(template_cache_dir)
        if template_cache_dir is not None
        else (host_root / "template-cache")
    )
    template_cache = {
        "namespace": namespace,
        "root": str(resolved_template_cache_dir),
        "max_entries": effective_max_templates,
        "max_downloads": max_cache_downloads,
        "max_entry_bytes": max_entry_bytes,
        "artifact_bytes": max_entry_bytes * effective_max_templates,
        "temporary_bytes": max_entry_bytes * max_cache_downloads,
        "metadata_bytes": cache_metadata_bytes,
        "inode_budget": cache_inode_budget,
    }

    data_transfer = {
        "file_upload_bytes": 64 * MIB,
        "file_download_bytes": 96 * MIB,
        "command_input_bytes": 8 * MIB,
        "rpc_request_bytes": 65536,
        "rpc_response_bytes": 1 * MIB,
        "max_transfers": max_transfers,
        "max_transfers_per_vm": effective_max_transfers_per_vm,
        "control_reserve": 1,
        "request_idle_seconds": 30,
        "file_idle_seconds": 30,
        "write_idle_seconds": 30,
    }

    descriptor = {
        "template_id": "base",
        "revision": "r1",
        "owner": None,
        "kernel": {
            "path": str(kernel),
            "sha256": kernel_sha,
            "size_bytes": kernel_bytes,
        },
        "rootfs": {
            "path": str(rootfs),
            "sha256": rootfs_sha,
            "size_bytes": rootfs_bytes,
        },
        "resources": {
            "cpu_count": vcpu_count,
            "memory_mib": memory_mib,
            "host_memory_bytes": host_mem_per_vm,
            "disk_bytes": rootfs_bytes,
        },
        "envd_version": "0.9.0",
        "startup": {
            "workdir": template_workdir,
            "argv": [],
            "env_vars": {},
            "user": template_user,
        },
    }

    config: dict[str, Any] = {
        "native": {
            "namespace": namespace,
            "database": str(host_root / "db" / "controller.db"),
            "node_state_dir": str(host_root / "state"),
            "jailer": str(jailer),
            "firecracker": str(firecracker),
            "chroot_base": str(chroot_base),
            "kernel": str(kernel),
            "rootfs": str(rootfs),
            "uid_base": uid_base,
            "bounded_host": {
                "physical_storage": {
                    "version": 1,
                    "coordination_file": str(host_root / "physical-profile"),
                    "pools": [
                        {
                            "role": "runtime",
                            "namespace": namespace,
                            "database": str(host_root / "db" / "controller.db"),
                            "node_state_dir": str(host_root / "state"),
                            "chroot_base": str(chroot_base),
                            "rootfs_budget_bytes": rootfs_budget_bytes,
                            "max_host_slots": max_active,
                            "kernel_copy_bytes": kernel_copy_bytes,
                            "runtime_copy_bytes": runtime_copy_bytes,
                            "cleanup_reserve_bytes": cleanup_reserve,
                            "host_metadata_bytes": host_metadata_bytes,
                            "host_metadata_inodes": host_metadata_inodes,
                            "jail_inodes_per_slot": 12,
                        }
                    ],
                    "public_build": None,
                    "host_template_caches": [dict(template_cache)],
                    "service_data": [
                        {
                            "root": str(state_dir / "center"),
                            "owner_uid": effective_center_uid,
                            "peak_bytes": center_peak_bytes,
                            "inode_budget": 4096,
                        },
                        {
                            "root": str(state_dir / "redis"),
                            "owner_uid": effective_redis_uid,
                            "peak_bytes": 1 * GIB,
                            "inode_budget": 4096,
                        },
                        {
                            "root": str(host_control),
                            "owner_uid": 0,
                            "peak_bytes": host_control_peak_bytes,
                            "inode_budget": 1024,
                        },
                        {
                            "root": str(capture_store),
                            "owner_uid": 0,
                            "peak_bytes": material_hard_bytes,
                            "inode_budget": material_hard_inodes,
                            "on_demand_capture": True,
                        },
                    ],
                    "filesystem_overhead_bytes": filesystem_overhead_bytes,
                    "filesystem_overhead_inodes": filesystem_overhead_inodes,
                },
                "console_policy": "discard",
                "maintenance": {
                    "max_retained_results": cap_budget["max_retained_results"],
                    "max_host_slots": max_active,
                    "windows": {
                        "max_open_windows": 2,
                        "max_duration_ms": 1000,
                    },
                },
                "uid_base": uid_base,
                "uplink_base": 0,
            },
            "maintenance": {
                "capacity": {
                    "max_live_sandboxes": max_live_sandboxes,
                    "max_sql_rows": cap_budget["max_sql_rows"],
                    "max_sql_bytes": cap_budget["max_sql_bytes"],
                    "max_sql_value_bytes": cap_budget["max_sql_value_bytes"],
                    "max_receipt_bytes": cap_budget["max_receipt_bytes"],
                    "max_transaction_inputs": 16,
                    "max_transaction_bytes": 131072,
                    "max_database_bytes": cap_budget["max_database_bytes"],
                    "max_wal_bytes": cap_budget["max_wal_bytes"],
                    "max_shm_bytes": cap_budget["max_shm_bytes"],
                    "checkpoint_scratch_bytes": cap_budget["checkpoint_scratch_bytes"],
                    "max_online_storage_bytes": cap_budget["max_online_storage_bytes"],
                },
                "retention_ms": 60000,
                "max_operations_per_sandbox": effective_ops_per_sandbox,
                "max_checkpoint_bytes": cap_budget["max_checkpoint_bytes"],
                "max_records": cap_budget["max_records"],
                "max_references": cap_budget["max_references"],
                "max_tail_inputs": cap_budget["max_tail_inputs"],
                "max_tail_bytes": cap_budget["max_tail_bytes"],
                "max_input_bytes": cap_budget["max_input_bytes"],
                "prune_batch_rows": 500,
            },
            "vcpu_count": vcpu_count,
            "memory_mib": memory_mib,
            "host_resources": {
                "cgroup_parent": str(cgroup_parent),
                "memory_max_bytes": host_mem_per_vm,
            },
            "file_policy_digest": 1,
            "max_active_global": max_active,
            "max_active_per_tenant": max_active,
            "max_disk_bytes_global": max_disk_global,
            "max_disk_bytes_per_tenant": rootfs_budget_bytes,
            "cleanup_reserve_bytes": cleanup_reserve,
            "max_timeout_secs": effective_max_timeout_secs,
            "max_lifetime_secs": max(3600, effective_max_timeout_secs),
            "startup_timeout_secs": 300,
            "default_timeout_secs": min(300, effective_max_timeout_secs),
            "public_ipv4_enabled": public_ipv4_enabled,
            "expiry_scan_seconds": 1,
            "data_transfer": data_transfer,
            "templates": {
                "templates": [descriptor],
                "aliases": {"default": "base"},
                "compute_limits": {
                    "max_vcpus_global": vcpu_count * max_active,
                    "max_vcpus_per_tenant": vcpu_count * max_active,
                    "max_memory_bytes_global": max_memory_total,
                    "max_memory_bytes_per_tenant": max_memory_total,
                },
            },
        },
        "inbox": {
            "center": {
                "deployment": deployment_id,
                "center": center_id,
            },
            "node": {
                "deployment_id": deployment_id,
                "node_id": node_id,
                "node_generation": 1,
            },
            "host_epoch": None,
            "max_sessions": effective_retention,
            "max_operations_per_session": effective_ops_per_sandbox,
            "max_options_bytes": effective_max_options_bytes,
            "max_profile_bytes": 4096,
            "max_manifest_bytes": 32768,
        },
        "protected_bootstrap_path": str(host_control / "host-bootstrap.json"),
        "source_observation": {
            "max_work_bytes": 65536,
            "max_configuration_bytes": 16384,
            "max_executable_bytes": max(64 * MIB, runtime_copy_bytes),
            "max_kernel_bytes": max(256 * MIB, kernel_copy_bytes),
            "max_disk_bytes": max(rootfs_budget_bytes, disk_copy_bytes),
            "max_material_bytes": material_hard_bytes,
        },
        "internal": {
            "bind": host_bind,
            "max_connections": max_transfers + 8,
            "handshake_timeout_ms": 2000,
            "request_timeout_ms": 10000,
            "tls": {
                "identity_chain": [str(host_tls / "host.der")],
                "private_key": str(host_tls / "host-key.der"),
                "roots": [str(host_tls / "ca.der")],
                "center_leaves": [str(host_tls / "center.der")],
            },
        },
        "template_cache": template_cache,
        "artifact_source": {
            "address": artifact_address,
            "server_name": "center.test",
            "tls": {
                "identity_chain": [str(host_tls / "host.der")],
                "private_key": str(host_tls / "host-key.der"),
                "roots": [str(host_tls / "ca.der")],
                "artifact_leaves": [str(host_tls / "center.der")],
            },
            "max_connections": max(4, max_cache_downloads),
            "handshake_timeout_ms": 2000,
            "request_timeout_ms": 10000,
            "download_timeout_ms": 900000,
            "idle_timeout_ms": 30000,
        },
        "capture": {
            "layout_parent": str(capture_layout_parent),
            "layout_binding": list(hashlib.sha256(f"{deployment_id}:{node_id}".encode()).digest()),
            "state_copy_bytes": 10_000_000,
            "memory_copy_bytes": memory_copy_bytes,
            "disk_copy_bytes": disk_copy_bytes,
            "api_timeout_ms": 30000,
            "worker_timeout_ms": 300000,
            "material_project": {
                "project_id": project_id,
                "hard_bytes": material_hard_bytes,
                "hard_inodes": material_hard_inodes,
                "chattr": {
                    "path": str(resolved_chattr),
                    "sha256": _sha256_bytes_or_default(resolved_chattr, 2),
                },
                "lsattr": {
                    "path": str(resolved_lsattr),
                    "sha256": _sha256_bytes_or_default(resolved_lsattr, 3),
                },
            },
        },
    }
    if snapshot_dir_path is not None:
        config["native"]["template_snapshot_dir"] = str(snapshot_dir_path)
    if effective_enable_diff is not None:
        config["native"]["enable_memory_diff"] = effective_enable_diff
    if prewarm_pool_size is not None or effective_prewarm > 0:
        config["native"]["prewarm_pool_size"] = effective_prewarm
    validate_host_config(config)
    return config


def build_center_config(
    *,
    state_dir: Path,
    host_config: dict[str, Any],
    api_key: str,
    redis_password: str,
    public_bind: str = "127.0.0.1:3000",
    redis_address: str = "127.0.0.1:6379",
    redis_username: str = "default",
    redis_operation_timeout_ms: int = DEFAULT_REDIS_OPERATION_TIMEOUT_MS,
    domain: str = "verinest.local",
    result_retention_ms: int = DEFAULT_RESULT_RETENTION_MS,
    max_templates: int | None = None,
) -> dict[str, Any]:
    """Generate a complete ``center.json`` matching ``crates/center/service/src/deployment.rs``."""
    if len(api_key) < 32 or not all(33 <= ord(ch) <= 126 for ch in api_key):
        raise ValueError("api_key must be >= 32 printable ASCII characters (no spaces)")

    center_root = state_dir / "center"
    center_control = center_root / "control"
    center_tls = center_control / "tls"

    native = host_config["native"]
    inbox = host_config["inbox"]
    node_identity = inbox["node"]
    deployment_id = node_identity["deployment_id"]
    center_id = inbox["center"]["center"]
    retention_slots = inbox["max_sessions"]
    _enforce_lifecycle_16mib_budget(
        inbox_sessions=retention_slots,
        operations_per_sandbox=inbox["max_operations_per_session"],
        max_options_bytes=inbox["max_options_bytes"],
        max_nodes=1,
        max_templates_per_node=host_config["template_cache"]["max_entries"],
        tenants_count=1,
        max_profile_bytes=inbox["max_profile_bytes"],
        max_manifest_bytes=inbox["max_manifest_bytes"],
    )
    data_transfer = dict(native["data_transfer"])
    max_transfers = int(data_transfer["max_transfers"])

    compute = native["templates"]["compute_limits"]
    platform_limit = {
        "instances": native["max_active_global"],
        "cpu": compute["max_vcpus_global"],
        "memory_bytes": compute["max_memory_bytes_global"],
        "disk_bytes": native["max_disk_bytes_global"] - native["cleanup_reserve_bytes"],
    }
    tenant_limit = {
        "instances": native["max_active_per_tenant"],
        "cpu": compute["max_vcpus_per_tenant"],
        "memory_bytes": compute["max_memory_bytes_per_tenant"],
        "disk_bytes": native["max_disk_bytes_per_tenant"],
    }

    center_templates: list[dict[str, Any]] = []
    registrations: list[dict[str, str]] = []
    total_template_bytes = 0
    for item in native["templates"]["templates"]:
        copied = json.loads(json.dumps(item))
        copied["kernel"]["path"] = str(center_root / "assets" / "kernel")
        copied["rootfs"]["path"] = str(center_root / "assets" / "rootfs.ext4")
        total_template_bytes += int(copied["kernel"]["size_bytes"]) + int(
            copied["rootfs"]["size_bytes"]
        )
        center_templates.append(copied)
        registrations.append(
            {
                "revision": f"{item['template_id']}-{item['revision']}",
                "template_id": item["template_id"],
            }
        )

    max_artifact_per_tenant = max(8 * GIB, total_template_bytes * 4)
    max_artifact_global = max_artifact_per_tenant * 2

    common_tls = {
        "certificate_chain_der": [str(center_tls / "center.der")],
        "private_key_der": str(center_tls / "center-key.der"),
        "trusted_roots_der": [str(center_tls / "ca.der")],
    }

    config: dict[str, Any] = {
        "deployment_id": deployment_id,
        "center_id": center_id,
        "bind": public_bind,
        "domain": domain,
        "credentials": [{"tenant": 1, "secret": api_key}],
        "data_token_key": str(center_control / "token.key"),
        "max_timeout_secs": native["max_timeout_secs"],
        "max_lifetime_secs": native["max_lifetime_secs"],
        "startup_timeout_secs": native["startup_timeout_secs"],
        "reply_timeout_ms": 25000,
        "poll_interval_ms": 20,
        "expiry_scan_ms": native["expiry_scan_seconds"] * 1000,
        "node_observation": {
            "health_window_ms": native["expiry_scan_seconds"] * 1000 + 5000,
            "max_clock_skew_ms": 100,
        },
        "public_ipv4_enabled": native["public_ipv4_enabled"],
        "request_admission": {
            "max_pending_requests": min(
                8192,
                max(
                    4 * retention_slots + max(retention_slots, 32),
                    max_transfers + 8,
                    256,
                ),
            ),
            "control_reserve": max(retention_slots, 32),
        },
        "data_transfer": data_transfer,
        "redis": {
            "address": redis_address,
            "username": redis_username,
            "password": redis_password,
            "max_block_bytes": MAX_BLOCK_BYTES,
            "memory_bytes": MAX_BLOCK_BYTES * 4 + 16 * MIB,
            "operation_timeout_ms": int(redis_operation_timeout_ms),
            "writer_root": str(center_root / "writer"),
        },
        "tls": {
            **common_tls,
            "max_connections": max_transfers + 8,
            "handshake_timeout_ms": 2000,
            "request_timeout_ms": 10000,
        },
        "bounds": {
            "max_nodes": 1,
            "max_templates_per_node": host_config["template_cache"]["max_entries"],
            "max_sandboxes": retention_slots,
            "operations_per_sandbox": inbox["max_operations_per_session"],
            "max_options_bytes": inbox["max_options_bytes"],
            "result_retention_ms": int(result_retention_ms),
            "platform": platform_limit,
        },
        "tenants": [{"tenant": "1", "limit": tenant_limit}],
        "nodes": [
            {
                "registration": {
                    "identity": dict(node_identity),
                    "role": "runtime",
                    "limit": dict(platform_limit),
                    "mode": "accepting",
                    "healthy_until_ms": 0,
                    "free": {
                        "instances": 0,
                        "cpu": 0,
                        "memory_bytes": 0,
                        "disk_bytes": 0,
                    },
                    "templates": [],
                    "protocol_version": 2,
                    "retention_slots": retention_slots,
                },
                "address": host_config["internal"]["bind"],
                "server_name": "host.test",
                "peer_certificates_der": [str(center_tls / "host.der")],
            }
        ],
        "template_registry": {
            "root": str(center_root / "registry"),
            "max_templates_global": (
                int(host_config["template_cache"]["max_entries"])
                if max_templates is None
                else int(max_templates)
            ),
            "max_templates_per_tenant": (
                int(host_config["template_cache"]["max_entries"])
                if max_templates is None
                else int(max_templates)
            ),
            "max_artifact_bytes_global": max_artifact_global,
            "max_artifact_bytes_per_tenant": max_artifact_per_tenant,
            "validation_timeout_secs": 300,
        },
        "metadata_budget": {
            "max_certificate_bytes": 65536,
        },
        "private_builds": None,
        "private_build_boundary": None,
        "templates": {
            "templates": center_templates,
            "aliases": dict(native["templates"]["aliases"]),
            "compute_limits": dict(compute),
        },
        "template_registrations": registrations,
        "artifact_service": {
            "bind": host_config["artifact_source"]["address"],
            "server_name": host_config["artifact_source"]["server_name"],
            "tls": dict(common_tls),
            "max_connections": max(4, int(host_config["template_cache"]["max_downloads"])),
            "handshake_timeout_ms": 2000,
            "request_timeout_ms": 10000,
            "stream_timeout_ms": 900000,
        },
    }
    validate_center_config(config)
    return config


def validate_center_config(config: dict[str, Any]) -> None:
    """Validate ``center.json`` keys & cross-field invariants against ``deployment.rs``."""
    keys = set(config.keys())
    unknown = keys - (CENTER_TOP_LEVEL_KEYS | CENTER_OPTIONAL_TOP_LEVEL_KEYS)
    missing = CENTER_TOP_LEVEL_KEYS - keys
    if unknown:
        raise OpsError(f"center.json has unknown fields rejected by deny_unknown_fields: {sorted(unknown)}")
    if missing:
        raise OpsError(f"center.json is missing required fields: {sorted(missing)}")

    dt = config["data_transfer"]
    if set(dt.keys()) != DATA_TRANSFER_KEYS:
        raise OpsError(f"center.json data_transfer key mismatch: {sorted(dt.keys())}")
    if (
        isinstance(dt["control_reserve"], bool)
        or not isinstance(dt["control_reserve"], int)
        or dt["control_reserve"] < 1
        or isinstance(dt["max_transfers_per_vm"], bool)
        or not isinstance(dt["max_transfers_per_vm"], int)
        or dt["max_transfers_per_vm"] < MIN_MAX_TRANSFERS_PER_VM
        or dt["max_transfers_per_vm"] <= dt["control_reserve"]
        or dt["max_transfers_per_vm"] > dt["max_transfers"]
    ):
        raise OpsError(
            "center.json data_transfer must satisfy "
            f"1 <= control_reserve < max_transfers_per_vm (and >= {MIN_MAX_TRANSFERS_PER_VM}) <= max_transfers"
        )
    if config["tls"]["max_connections"] <= dt["max_transfers"]:
        raise OpsError("center.json tls.max_connections must exceed data_transfer.max_transfers")
    if config["max_timeout_secs"] < 300:
        raise OpsError("center.json max_timeout_secs must be >= 300")
    max_tpl_node = config["bounds"]["max_templates_per_node"]
    if (
        isinstance(max_tpl_node, bool)
        or not isinstance(max_tpl_node, int)
        or not (MIN_MAX_TEMPLATES <= max_tpl_node <= MAX_MAX_TEMPLATES)
    ):
        raise OpsError(
            f"center.json bounds.max_templates_per_node must be an integer in "
            f"{MIN_MAX_TEMPLATES}..={MAX_MAX_TEMPLATES}"
        )
    ops_per_sandbox = config["bounds"]["operations_per_sandbox"]
    if (
        isinstance(ops_per_sandbox, bool)
        or not isinstance(ops_per_sandbox, int)
        or ops_per_sandbox < MIN_OPERATIONS_PER_SANDBOX
        or ops_per_sandbox > MAX_OPERATIONS_PER_SANDBOX
    ):
        raise OpsError(
            "center.json bounds.operations_per_sandbox must be an integer in "
            f"{MIN_OPERATIONS_PER_SANDBOX}..={MAX_OPERATIONS_PER_SANDBOX}"
        )
    bounds = config["bounds"]
    _enforce_lifecycle_16mib_budget(
        inbox_sessions=int(bounds["max_sandboxes"]),
        operations_per_sandbox=ops_per_sandbox,
        max_options_bytes=int(bounds["max_options_bytes"]),
        max_nodes=int(bounds["max_nodes"]),
        max_templates_per_node=int(bounds["max_templates_per_node"]),
        tenants_count=max(1, len(config["tenants"])),
    )

    bind = config["bind"]
    artifact_bind = config["artifact_service"]["bind"]
    if bind == artifact_bind:
        raise OpsError("center.json bind and artifact_service.bind must differ")

    nodes = config["nodes"]
    if not nodes:
        raise OpsError("center.json requires at least one registered node")
    for node in nodes:
        if node["address"] in (bind, artifact_bind):
            raise OpsError("center.json node address collides with center/artifact bind")
        reg = node["registration"]
        if reg["healthy_until_ms"] != 0 or reg["templates"] != []:
            raise OpsError("center.json initial node registration must have healthy_until_ms=0 and templates=[]")
        if reg["free"] != {"instances": 0, "cpu": 0, "memory_bytes": 0, "disk_bytes": 0}:
            raise OpsError("center.json initial node registration must have zero free resources")


def validate_host_config(config: dict[str, Any]) -> None:
    """Validate ``host.json`` keys & cross-field invariants against ``host_entry/configuration.rs``."""
    keys = set(config.keys())
    unknown = keys - (HOST_TOP_LEVEL_KEYS | HOST_OPTIONAL_TOP_LEVEL_KEYS)
    missing = HOST_TOP_LEVEL_KEYS - keys
    if unknown:
        raise OpsError(f"host.json has unknown fields rejected by deny_unknown_fields: {sorted(unknown)}")
    if missing:
        raise OpsError(f"host.json is missing required fields: {sorted(missing)}")

    native = config["native"]
    unknown_native = set(native.keys()) - HOST_NATIVE_KEYS
    if unknown_native:
        raise OpsError(f"host.json native has unknown fields: {sorted(unknown_native)}")

    if not (1 <= native["default_timeout_secs"] <= native["max_lifetime_secs"]):
        raise OpsError(
            f"host.json native.default_timeout_secs ({native['default_timeout_secs']}) "
            f"must be in 1..={native['max_lifetime_secs']}"
        )
    tc_entries = config["template_cache"]["max_entries"]
    if (
        isinstance(tc_entries, bool)
        or not isinstance(tc_entries, int)
        or not (MIN_MAX_TEMPLATES <= tc_entries <= MAX_MAX_TEMPLATES)
    ):
        raise OpsError(
            f"host.json template_cache.max_entries must be an integer in "
            f"{MIN_MAX_TEMPLATES}..={MAX_MAX_TEMPLATES}"
        )
    tc_downloads = config["template_cache"]["max_downloads"]
    if (
        isinstance(tc_downloads, bool)
        or not isinstance(tc_downloads, int)
        or not (1 <= tc_downloads <= tc_entries)
    ):
        raise OpsError(
            f"host.json template_cache.max_downloads ({tc_downloads}) must be an integer in 1..={tc_entries}"
        )
    artifact_src = config["artifact_source"]
    artifact_conns = artifact_src["max_connections"]
    if (
        isinstance(artifact_conns, bool)
        or not isinstance(artifact_conns, int)
        or not (tc_downloads <= artifact_conns <= 8192)
    ):
        raise OpsError(
            f"host.json artifact_source.max_connections ({artifact_conns}) must be an integer in "
            f"{tc_downloads}..=8192 (>= template_cache.max_downloads)"
        )
    if (
        artifact_src["idle_timeout_ms"] <= 0
        or artifact_src["idle_timeout_ms"] > artifact_src["download_timeout_ms"]
        or artifact_src["download_timeout_ms"] > 86_400_000
    ):
        raise OpsError("host.json artifact_source idle/download timeouts out of bounds")
    max_ops_sandbox = native["maintenance"]["max_operations_per_sandbox"]
    if (
        isinstance(max_ops_sandbox, bool)
        or not isinstance(max_ops_sandbox, int)
        or max_ops_sandbox < MIN_OPERATIONS_PER_SANDBOX
        or max_ops_sandbox > MAX_OPERATIONS_PER_SANDBOX
    ):
        raise OpsError(
            "host.json native.maintenance.max_operations_per_sandbox must be an integer in "
            f"{MIN_OPERATIONS_PER_SANDBOX}..={MAX_OPERATIONS_PER_SANDBOX}"
        )
    max_ops_session = config["inbox"]["max_operations_per_session"]
    if (
        isinstance(max_ops_session, bool)
        or not isinstance(max_ops_session, int)
        or max_ops_session < MIN_OPERATIONS_PER_SANDBOX
        or max_ops_session > MAX_OPERATIONS_PER_SANDBOX
    ):
        raise OpsError(
            "host.json inbox.max_operations_per_session must be an integer in "
            f"{MIN_OPERATIONS_PER_SANDBOX}..={MAX_OPERATIONS_PER_SANDBOX}"
        )
    if "template_snapshot_dir" in native and native["template_snapshot_dir"] is not None:
        snap_dir = native["template_snapshot_dir"]
        if not isinstance(snap_dir, str) or not Path(snap_dir).is_absolute():
            raise OpsError("host.json native.template_snapshot_dir must be an absolute path")
    if "prewarm_pool_size" in native:
        pool_size = native["prewarm_pool_size"]
        if (
            isinstance(pool_size, bool)
            or not isinstance(pool_size, int)
            or pool_size < 0
            or pool_size > MAX_PREWARM_POOL_SIZE
        ):
            raise OpsError(
                f"host.json native.prewarm_pool_size must be an integer in 0..={MAX_PREWARM_POOL_SIZE}"
            )
    if native["uid_base"] != native["bounded_host"]["uid_base"]:
        raise OpsError("host.json native.uid_base must match bounded_host.uid_base")
    if native["bounded_host"].get("console_policy") != "discard":
        raise OpsError("host.json bounded_host.console_policy must be 'discard'")

    dt = native["data_transfer"]
    if set(dt.keys()) != DATA_TRANSFER_KEYS:
        raise OpsError(f"host.json data_transfer key mismatch: {sorted(dt.keys())}")
    if (
        isinstance(dt["control_reserve"], bool)
        or not isinstance(dt["control_reserve"], int)
        or dt["control_reserve"] < 1
        or isinstance(dt["max_transfers_per_vm"], bool)
        or not isinstance(dt["max_transfers_per_vm"], int)
        or dt["max_transfers_per_vm"] < MIN_MAX_TRANSFERS_PER_VM
        or dt["max_transfers_per_vm"] <= dt["control_reserve"]
        or dt["max_transfers_per_vm"] > dt["max_transfers"]
    ):
        raise OpsError(
            "host.json data_transfer must satisfy "
            f"1 <= control_reserve < max_transfers_per_vm (and >= {MIN_MAX_TRANSFERS_PER_VM}) <= max_transfers"
        )
    if config["internal"]["max_connections"] <= dt["max_transfers"]:
        raise OpsError("host.json internal.max_connections must exceed data_transfer.max_transfers")

    inbox = config["inbox"]
    _enforce_lifecycle_16mib_budget(
        inbox_sessions=int(inbox["max_sessions"]),
        operations_per_sandbox=max_ops_session,
        max_options_bytes=int(inbox["max_options_bytes"]),
        max_nodes=1,
        max_templates_per_node=int(config["template_cache"]["max_entries"]),
        tenants_count=1,
        max_profile_bytes=int(inbox["max_profile_bytes"]),
        max_manifest_bytes=int(inbox["max_manifest_bytes"]),
    )

    maint = native["maintenance"]
    cap = maint["capacity"]
    g = graph(max_ops_sandbox)
    base = 1 + int(native["bounded_host"]["maintenance"]["max_host_slots"]) + int(
        native["bounded_host"]["maintenance"]["windows"]["max_open_windows"]
    )
    min_ckpt = (base + 6 + g["records"] + g["references"] + 2) * SCALAR_BYTES + g[
        "policy_copies"
    ] * 9
    if int(maint["max_checkpoint_bytes"]) < min_ckpt:
        raise OpsError(
            f"host.json native.maintenance.max_checkpoint_bytes ({maint['max_checkpoint_bytes']}) "
            f"must be >= {min_ckpt} for max_operations_per_sandbox={max_ops_sandbox}"
        )
    if int(cap["checkpoint_scratch_bytes"]) < 2 * int(maint["max_checkpoint_bytes"]):
        raise OpsError(
            "host.json checkpoint_scratch_bytes must be >= 2 * max_checkpoint_bytes"
        )
    min_sql_rows = g["sql_rows"] + 10 + int(native["bounded_host"]["maintenance"]["max_host_slots"])
    if int(cap["max_sql_rows"]) < min_sql_rows:
        raise OpsError(
            f"host.json max_sql_rows ({cap['max_sql_rows']}) must be >= {min_sql_rows}"
        )
    sql_value_cap = int(cap["max_sql_value_bytes"])
    min_sql_value_cap = host_inbox_required_bytes(
        max_sessions=int(inbox["max_sessions"]),
        max_operations_per_session=max_ops_session,
        max_options_bytes=int(inbox["max_options_bytes"]),
        max_profile_bytes=int(inbox["max_profile_bytes"]),
        max_manifest_bytes=int(inbox["max_manifest_bytes"]),
    )
    if sql_value_cap < min_sql_value_cap or sql_value_cap > MAX_BLOCK_BYTES:
        raise OpsError(
            f"host.json max_sql_value_bytes ({sql_value_cap}) must be in "
            f"{min_sql_value_cap}..={MAX_BLOCK_BYTES}"
        )
    max_input_bytes = int(maint["max_input_bytes"])
    max_receipt_bytes = int(cap["max_receipt_bytes"])
    max_tx_inputs = int(cap["max_transaction_inputs"])
    max_tx_bytes = int(cap["max_transaction_bytes"])
    max_tail_inputs = int(maint["max_tail_inputs"])
    max_tail_bytes = int(maint["max_tail_bytes"])
    if max_input_bytes < SCALAR_BYTES + 9:
        raise OpsError(
            f"host.json max_input_bytes ({max_input_bytes}) must be >= {SCALAR_BYTES + 9}"
        )
    if max_receipt_bytes < max_input_bytes + SCALAR_BYTES or max_receipt_bytes > sql_value_cap:
        raise OpsError(
            f"host.json max_receipt_bytes ({max_receipt_bytes}) must be in "
            f"{max_input_bytes + SCALAR_BYTES}..={sql_value_cap}"
        )
    if max_tx_inputs < 4 or max_tx_inputs > max_tail_inputs:
        raise OpsError("host.json max_transaction_inputs must be in 4..=max_tail_inputs")
    if max_tx_bytes < max_tx_inputs * max_input_bytes or max_tx_bytes > max_tail_bytes:
        raise OpsError(
            "host.json max_transaction_bytes must be in "
            "max_transaction_inputs*max_input_bytes..=max_tail_bytes"
        )
    page = 4096
    logical_db = int(cap["max_sql_bytes"]) + 2 * int(maint["max_checkpoint_bytes"]) + 2 * max_tail_bytes
    rows_db = int(cap["max_sql_rows"]) + 2 * max_tail_inputs + 2
    min_database = 8 * logical_db + (8 * rows_db + 64) * page
    db_bytes = int(cap["max_database_bytes"])
    db_pages = db_bytes // page
    if db_pages == 0 or db_pages * page < min_database:
        raise OpsError(
            f"host.json max_database_bytes ({db_bytes}) must be >= {min_database}"
        )
    frame = page + 24
    min_wal = 32 + db_pages * frame + 65536 + frame
    if int(cap["max_wal_bytes"]) < min_wal:
        raise OpsError(
            f"host.json max_wal_bytes ({cap['max_wal_bytes']}) must be >= {min_wal}"
        )
    wal_frames = (min_wal + frame - 1) // frame
    min_shm = max(1, (wal_frames + 4061) // 4062) * 32768
    if int(cap["max_shm_bytes"]) < min_shm:
        raise OpsError(
            f"host.json max_shm_bytes ({cap['max_shm_bytes']}) must be >= {min_shm}"
        )
    min_online = (
        int(cap["max_database_bytes"])
        + int(cap["max_wal_bytes"])
        + int(cap["max_shm_bytes"])
        + int(cap["checkpoint_scratch_bytes"])
    )
    if int(cap["max_online_storage_bytes"]) < min_online:
        raise OpsError(
            f"host.json max_online_storage_bytes ({cap['max_online_storage_bytes']}) "
            f"must be >= db+wal+shm+scratch ({min_online})"
        )

    layout_parent = Path(config["capture"]["layout_parent"])
    if layout_parent / "v" != Path(native["chroot_base"]):
        raise OpsError("host.json capture.layout_parent/v must equal native.chroot_base")
    if config["source_observation"]["max_material_bytes"] != config["capture"]["material_project"]["hard_bytes"]:
        raise OpsError("host.json source_observation.max_material_bytes must equal material_project.hard_bytes")
    min_single_capture_reserve = (
        2
        * (
            int(config["capture"]["state_copy_bytes"])
            + int(native["memory_mib"]) * MIB
            + int(config["capture"]["disk_copy_bytes"])
        )
        + 2 * 262_144
        + 65_536
    )
    if int(config["source_observation"]["max_material_bytes"]) < min_single_capture_reserve:
        raise OpsError(
            "host.json source_observation.max_material_bytes is smaller than a single "
            f"full_capture_reservation ({min_single_capture_reserve} bytes)"
        )
    if config["source_observation"]["max_disk_bytes"] < config["capture"]["disk_copy_bytes"]:
        raise OpsError("host.json source_observation.max_disk_bytes must be >= capture.disk_copy_bytes")

    cap_online = native["maintenance"]["capacity"]["max_online_storage_bytes"]
    if native["cleanup_reserve_bytes"] < cap_online:
        raise OpsError("host.json cleanup_reserve_bytes must cover max_online_storage_bytes")
    if native["cleanup_reserve_bytes"] >= native["max_disk_bytes_global"]:
        raise OpsError("host.json cleanup_reserve_bytes must be < max_disk_bytes_global")

    phys = native["bounded_host"]["physical_storage"]
    required_inodes = 1
    for pool in phys.get("pools", []):
        meta_env = compute_host_metadata_envelope(
            int(pool["max_host_slots"]),
            int(dt["max_transfers_per_vm"]),
            max_live_sandboxes=int(cap["max_live_sandboxes"]),
        )
        if int(pool["host_metadata_inodes"]) < meta_env["envelope_inode_count"]:
            raise OpsError(
                f"host.json pool.host_metadata_inodes ({pool['host_metadata_inodes']}) "
                f"must be >= HostMetadataEnvelope::derive().inode_count ({meta_env['envelope_inode_count']})"
            )
        if int(pool["host_metadata_bytes"]) < meta_env["envelope_payload_bytes"]:
            raise OpsError(
                f"host.json pool.host_metadata_bytes ({pool['host_metadata_bytes']}) "
                f"must be >= HostMetadataEnvelope::derive().payload_bytes ({meta_env['envelope_payload_bytes']})"
            )
        if int(pool["host_metadata_bytes"]) + cap_online > int(pool["cleanup_reserve_bytes"]):
            raise OpsError(
                "host.json pool.host_metadata_bytes + max_online_storage_bytes "
                "must be <= pool.cleanup_reserve_bytes"
            )
        required_inodes += (
            int(pool["host_metadata_inodes"])
            + int(pool["jail_inodes_per_slot"]) * int(pool["max_host_slots"])
            + 7
        )
    if phys.get("public_build"):
        required_inodes += int(phys["public_build"]["inode_budget"])
    for cache in phys.get("host_template_caches", []):
        required_inodes += int(cache["inode_budget"])
    for svc in phys.get("service_data", []):
        required_inodes += int(svc["inode_budget"])
    if int(phys["filesystem_overhead_inodes"]) < required_inodes:
        raise OpsError(
            f"host.json filesystem_overhead_inodes ({phys['filesystem_overhead_inodes']}) "
            f"must be >= required_inodes ({required_inodes})"
        )

    budget = validate_sun_path(
        native["chroot_base"],
        namespace=native["namespace"],
        firecracker_name=Path(native["firecracker"]).name,
    )
    if not budget.valid:
        raise OpsError(
            f"host.json chroot_base exceeds Linux sun_path budget "
            f"({budget.encoded_bytes} >= {UNIX_SUN_PATH_MAX})"
        )


# ----------------------------------------------------------------------
# 4. Doctor checks
# ----------------------------------------------------------------------


def _decode_proc_mounts_field(value: str) -> str:
    return (
        value.replace("\\040", " ")
        .replace("\\011", "\t")
        .replace("\\012", "\n")
        .replace("\\134", "\\")
    )


def _best_mount_entry(
    target: Path,
    mounts_path: Path = Path("/proc/mounts"),
) -> tuple[str, str, str] | None:
    """Return ``(mount_source, fstype, mount_options)`` for ``target`` via ``/proc/mounts``."""
    if not mounts_path.is_file():
        return None
    resolved = target.resolve(strict=False)
    best: tuple[int, str, str, str] | None = None
    for line in mounts_path.read_text(encoding="utf-8", errors="replace").splitlines():
        parts = line.split()
        if len(parts) < 4:
            continue
        source = _decode_proc_mounts_field(parts[0])
        mount_point = _decode_proc_mounts_field(parts[1])
        fstype, opts = parts[2], parts[3]
        mp = Path(mount_point)
        if resolved == mp or mp in resolved.parents:
            depth = len(mp.parts)
            if best is None or depth >= best[0]:
                best = (depth, source, fstype, opts)
    if best is None:
        return None
    return best[1], best[2], best[3]


def _detect_mount_info(target: Path) -> tuple[str, str] | None:
    """Return ``(fstype, mount_options)`` for ``target`` on Linux via ``/proc/mounts``."""
    entry = _best_mount_entry(target)
    if entry is None:
        return None
    return entry[1], entry[2]


def _detect_mount_source(target: Path) -> str | None:
    """Return the backing mount source (e.g. ``/dev/loop8``) for ``target`` via ``/proc/mounts``."""
    entry = _best_mount_entry(target)
    if entry is None:
        return None
    return entry[0]


def _extract_loop_device_name(mount_source: str | None) -> str | None:
    """Extract ``loopN`` from a block device path like ``/dev/loop8`` or ``/dev/loop8p1``."""
    if not mount_source:
        return None
    match = re.fullmatch(r"/dev/(loop\d+)(?:p\d+)?", mount_source.strip())
    if not match:
        return None
    return match.group(1)


def _read_loop_direct_io(
    loop_name: str,
    *,
    sys_block_root: Path = Path("/sys/block"),
) -> str | None:
    """Read ``/sys/block/<loopN>/loop/dio``; return stripped text or ``None`` if unreadable."""
    dio_path = sys_block_root / loop_name / "loop" / "dio"
    try:
        return dio_path.read_text(encoding="utf-8", errors="replace").strip()
    except OSError:
        return None


def run_doctor(
    *,
    state_dir: Path | None = None,
    chroot_base: Path | None = None,
    namespace: str = DEFAULT_NAMESPACE,
    firecracker_name: str = "firecracker",
    openssl_bin: str = "openssl",
) -> DoctorReport:
    """Run static and runtime host diagnostics for VeriNest."""
    checks: list[DoctorCheck] = []
    sys_plat = platform.system().lower()

    if sys_plat == "linux":
        checks.append(DoctorCheck("platform", "ok", f"Linux ({platform.release()})"))
    else:
        checks.append(
            DoctorCheck(
                "platform",
                "warn",
                f"{platform.system()} detected; local KVM host runtime requires Linux",
                remediation="Run SDK, CLI, and MCP client against a Linux VeriNest center via --url / VERINEST_URL.",
            )
        )

    if sys_plat == "linux":
        kvm = Path("/dev/kvm")
        if kvm.exists() and os.access(kvm, os.R_OK | os.W_OK):
            checks.append(DoctorCheck("kvm", "ok", "/dev/kvm is accessible (read/write)"))
        elif kvm.exists():
            checks.append(
                DoctorCheck(
                    "kvm",
                    "fail",
                    "/dev/kvm exists but is not readable/writable by current user",
                    remediation="Run host services as root or grant kvm group permissions.",
                )
            )
        else:
            checks.append(
                DoctorCheck(
                    "kvm",
                    "fail",
                    "/dev/kvm not found",
                    remediation="Enable hardware virtualization (VT-x/AMD-V) and load kvm_intel/kvm_amd.",
                )
            )

    if not shutil.which(openssl_bin):
        checks.append(
            DoctorCheck(
                "openssl",
                "fail",
                f"missing required binary: {openssl_bin}",
                remediation="Install OpenSSL CLI (`openssl`) for mTLS DER certificate generation.",
            )
        )
    else:
        checks.append(DoctorCheck("openssl", "ok", f"found {shutil.which(openssl_bin)}"))

    runtime_bins = [
        "sandproof-center",
        "sandproof-host",
        "redis-server",
        "firecracker",
        "jailer",
        "ip",
        "conntrack",
        "chattr",
        "lsattr",
    ]
    missing_rt = [b for b in runtime_bins if not _which_with_sbin(b)]
    if not missing_rt:
        checks.append(DoctorCheck("runtime_binaries", "ok", "all runtime binaries found in PATH"))
    else:
        status = "fail" if sys_plat == "linux" else "warn"
        checks.append(
            DoctorCheck(
                "runtime_binaries",
                status,
                f"missing runtime binaries: {', '.join(missing_rt)}",
                remediation="Build `sandproof-center` & `sandproof-host` and install Firecracker, Jailer, Redis, iproute2, conntrack, e2fsprogs.",
            )
        )

    effective_chroot = chroot_base or (
        (state_dir / "host" / "capture" / "v") if state_dir else Path("/run/vn/0000/v")
    )
    budget = validate_sun_path(
        effective_chroot,
        namespace=namespace,
        firecracker_name=firecracker_name,
    )
    if budget.valid:
        checks.append(
            DoctorCheck(
                "sun_path_budget",
                "ok",
                f"longest socket path is {budget.encoded_bytes}/{MAX_ENCODED_SOCKET_PATH_BYTES} bytes "
                f"(+NUL={budget.encoded_bytes + 1}/{UNIX_SUN_PATH_MAX}, headroom={budget.remaining_bytes}B)",
            )
        )
    else:
        checks.append(
            DoctorCheck(
                "sun_path_budget",
                "fail",
                f"chroot_base {effective_chroot} produces {budget.encoded_bytes}-byte socket path "
                f"(exceeds Linux sun_path max {MAX_ENCODED_SOCKET_PATH_BYTES} bytes; "
                f"max chroot_base is {budget.max_chroot_base_bytes} bytes)",
                remediation="Use `verinest init` to bind/symlink a short `/run/vn/<4-char>` alias.",
            )
        )

    if sys_plat == "linux":
        probe_dir = state_dir or Path("/var/lib")
        mount_info = _detect_mount_info(probe_dir)
        if mount_info is not None:
            fstype, opts = mount_info
            opt_set = set(opts.split(","))
            if fstype == "xfs" and ("prjquota" in opt_set or "pquota" in opt_set):
                checks.append(DoctorCheck("xfs_prjquota", "ok", f"{probe_dir} is on XFS with prjquota"))
            else:
                checks.append(
                    DoctorCheck(
                        "xfs_prjquota",
                        "warn",
                        f"{probe_dir} is on {fstype} (options={opts}); snapshot capture requires XFS with prjquota",
                        remediation="Mount capture storage on XFS with `-o prjquota`.",
                    )
                )
            if fstype == "xfs":
                mount_source = _detect_mount_source(probe_dir)
                loop_name = _extract_loop_device_name(mount_source)
                if loop_name is not None:
                    loop_dev = f"/dev/{loop_name}"
                    dio = _read_loop_direct_io(loop_name)
                    if dio == "1":
                        checks.append(
                            DoctorCheck(
                                "loop_direct_io",
                                "ok",
                                f"{probe_dir} is on loopback XFS ({loop_dev}) with --direct-io=on enabled",
                            )
                        )
                    elif dio == "0":
                        checks.append(
                            DoctorCheck(
                                "loop_direct_io",
                                "warn",
                                f"{probe_dir} is on loopback XFS ({loop_dev}) with direct-io disabled (dio=0); "
                                "double-buffered page cache can cause fsync stalls on ext4-backed loopback XFS",
                                remediation=(
                                    f"Enable direct I/O on {loop_dev} (`sudo losetup --direct-io=on {loop_dev}`) "
                                    "or recreate the loop device with `sudo losetup -f --show --direct-io=on <image>`."
                                ),
                            )
                        )
                    else:
                        reason = "unreadable" if dio is None else f"unexpected value {dio!r}"
                        checks.append(
                            DoctorCheck(
                                "loop_direct_io",
                                "warn",
                                f"{probe_dir} is on loopback XFS ({loop_dev}) and /sys/block/{loop_name}/loop/dio "
                                f"is {reason}; cannot confirm --direct-io=on",
                                remediation=(
                                    f"Enable direct I/O on {loop_dev} (`sudo losetup --direct-io=on {loop_dev}`) "
                                    "or recreate the loop device with `sudo losetup -f --show --direct-io=on <image>`."
                                ),
                            )
                        )
        cgroup_ctrl = Path("/sys/fs/cgroup/cgroup.controllers")
        if cgroup_ctrl.is_file():
            checks.append(DoctorCheck("cgroup_v2", "ok", "unified cgroup v2 hierarchy available"))
        else:
            checks.append(
                DoctorCheck(
                    "cgroup_v2",
                    "fail",
                    "/sys/fs/cgroup/cgroup.controllers not found",
                    remediation="Boot Linux with unified cgroup v2 enabled.",
                )
            )

    if state_dir is not None:
        center_cert = state_dir / "center" / "control" / "tls" / "center.der"
        if center_cert.is_file() and shutil.which(openssl_bin):
            try:
                info = inspect_tls_cert(center_cert, openssl_bin=openssl_bin)
                days_left = info.get("days_remaining")
                if isinstance(days_left, (int, float)) and days_left < 30:
                    checks.append(
                        DoctorCheck(
                            "tls_expiry",
                            "warn",
                            f"center leaf certificate expires in {days_left:.1f} days ({info.get('not_after')})",
                            remediation="Run `verinest tls renew` to rotate local mTLS leaf certs.",
                        )
                    )
                else:
                    checks.append(
                        DoctorCheck(
                            "tls_expiry",
                            "ok",
                            f"center leaf certificate valid ({days_left} days remaining)",
                        )
                    )
            except OpsError as exc:
                checks.append(DoctorCheck("tls_expiry", "fail", str(exc)))

    return DoctorReport(platform=sys_plat, checks=checks)


def format_doctor_report(report: DoctorReport) -> str:
    """Format a :class:`DoctorReport` as a clean human-readable checklist."""
    badges = {"ok": "[PASS]", "warn": "[WARN]", "fail": "[FAIL]"}
    lines = [f"VeriNest Doctor ({report.platform})"]
    for item in report.checks:
        lines.append(f"  {badges.get(item.status, '[????]')} {item.name}: {item.detail}")
        if item.remediation:
            lines.append(f"         -> {item.remediation}")
    summary = "READY" if report.ok else "ISSUES DETECTED"
    lines.append(f"Summary: {summary}")
    return "\n".join(lines)


# ----------------------------------------------------------------------
# 5. Deployment lifecycle: init / up / down / status / logs
# ----------------------------------------------------------------------


def default_state_dir() -> Path:
    env = (
        os.environ.get("VERINEST_STATE_DIR")
        or os.environ.get("VERINEST_DATA_DIR")
        or os.environ.get("CERTIBOX_STATE_DIR")
        or os.environ.get("CERTIBOX_DATA_DIR")
    )
    if env:
        return Path(env)
    if os.geteuid() == 0:
        return Path("/var/lib/verinest")
    return Path.home() / ".local" / "share" / "verinest"


def _free_loopback_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return int(sock.getsockname()[1])


def init_deployment(
    state_dir: str | Path,
    *,
    public_bind: str = "127.0.0.1:3000",
    host_bind: str | None = None,
    artifact_bind: str | None = None,
    redis_port: int | None = None,
    alias_root: Path | None = None,
    template_dir: Path | None = None,
    firecracker: Path | None = None,
    jailer: Path | None = None,
    kernel: Path | None = None,
    rootfs: Path | None = None,
    cgroup_parent: Path = Path("/sys/fs/cgroup/sandproof-vms"),
    namespace: str = DEFAULT_NAMESPACE,
    vcpu_count: int = 1,
    memory_mib: int = 512,
    max_active: int = 2,
    retention_slots: int | None = None,
    project_id: int = DEFAULT_PROJECT_ID,
    center_uid: int | None = None,
    center_gid: int | None = None,
    redis_uid: int | None = None,
    redis_gid: int | None = None,
    uid_base: int = DEFAULT_UID_BASE,
    tls_days: int = DEFAULT_TLS_DAYS,
    prefer_bind_mount: bool = True,
    openssl_bin: str = "openssl",
    template_user: str = "root",
    template_workdir: str = "/root",
    template_snapshot_dir: Path | None = None,
    prewarm_pool_size: int | None = None,
    enable_memory_diff: bool | None = None,
    prewarm_template: bool | None = None,
    operations_per_sandbox: int = DEFAULT_OPERATIONS_PER_SANDBOX,
    max_transfers_per_vm: int = DEFAULT_MAX_TRANSFERS_PER_VM,
    result_retention_ms: int = DEFAULT_RESULT_RETENTION_MS,
    max_options_bytes: int | None = None,
    max_templates: int | None = None,
    max_template_size_gib: int = DEFAULT_MAX_TEMPLATE_SIZE_GIB,
    max_vm_memory_mib: int | None = None,
    max_vm_disk_gib: int | None = None,
    rootfs_budget_gib: int | None = None,
    material_quota_gib: int | None = None,
    max_timeout_secs: int = DEFAULT_MAX_TIMEOUT_SECS,
) -> dict[str, Any]:
    """Initialize a private VeriNest local deployment directory, mTLS certs, staged assets, and configs."""
    effective_ops = _validate_operations_per_sandbox(operations_per_sandbox)
    _validate_max_transfers_per_vm(max_transfers_per_vm)
    effective_max_templates = 2 if max_templates is None else int(max_templates)
    if isinstance(max_templates, bool) or not (MIN_MAX_TEMPLATES <= effective_max_templates <= MAX_MAX_TEMPLATES):
        raise ValueError(
            f"max_templates must be in {MIN_MAX_TEMPLATES}..={MAX_MAX_TEMPLATES}, got {max_templates!r}"
        )
    if max_active <= 0:
        raise ValueError(f"max_active (--slots) must be positive, got {max_active}")
    effective_retention = (
        _default_retention_slots(
            max_active,
            operations_per_sandbox=effective_ops,
            max_options_bytes=max_options_bytes,
            max_templates_per_node=effective_max_templates,
        )
        if retention_slots is None
        else int(retention_slots)
    )
    if effective_retention < max_active:
        raise ValueError(
            f"retention_slots ({effective_retention}) must be >= max_active ({max_active})"
        )
    effective_max_options_bytes = (
        _default_max_options_bytes(effective_retention)
        if max_options_bytes is None
        else int(max_options_bytes)
    )
    _enforce_lifecycle_16mib_budget(
        inbox_sessions=effective_retention,
        operations_per_sandbox=effective_ops,
        max_options_bytes=effective_max_options_bytes,
        max_templates_per_node=effective_max_templates,
    )
    root = Path(state_dir).resolve(strict=False)
    is_root = os.geteuid() == 0
    ids = resolve_service_identities(
        center_uid=center_uid,
        center_gid=center_gid,
        redis_uid=redis_uid,
        redis_gid=redis_gid,
        uid_base=uid_base,
    )
    c_uid, c_gid = ids["center"]
    r_uid, r_gid = ids["redis"]

    # Root traversal: 0o711 when root so unprivileged center/redis can traverse into their private 0o700 dirs.
    root.mkdir(parents=True, exist_ok=True, mode=0o711 if is_root else 0o700)
    os.chmod(root, 0o711 if is_root else 0o700)

    # IMPORTANT: Do NOT pre-create host/capture/v or host/capture/s!
    # SnapshotLayout::initialize calls mkdirat("v") and mkdirat("s") on an EMPTY parent.
    center_dirs = (
        root / "center",
        root / "center" / "control",
        root / "center" / "registry",
        root / "center" / "registry" / "inbox",
        root / "center" / "registry" / "artifacts",
        root / "center" / "assets",
        root / "center" / "writer",
    )
    redis_dirs = (
        root / "redis",
        root / "redis" / "data",
    )
    host_dirs = (
        root / "host",
        root / "host" / "control",
        root / "host" / "control" / "bootstrap",
        root / "host" / "db",
        root / "host" / "state",
        root / "host" / "capture",
        root / "host" / "template-cache",
        root / "host" / "template-cache" / "inbox",
        root / "host" / "template-cache" / "artifacts",
    )
    for directory in (*center_dirs, *redis_dirs, *host_dirs, root / "run"):
        directory.mkdir(parents=True, exist_ok=True, mode=0o700)
        os.chmod(directory, 0o700)

    # Shared logs dir: 0o711 when root with per-role chowned 0o600 log files.
    logs_dir = root / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True, mode=0o711 if is_root else 0o700)
    os.chmod(logs_dir, 0o711 if is_root else 0o700)
    for log_name, owner in (
        ("center.log", (c_uid, c_gid)),
        ("redis.log", (r_uid, r_gid)),
        ("host.log", (0, 0)),
    ):
        log_file = logs_dir / log_name
        if not log_file.exists():
            _write_private_bytes(log_file, b"", mode=0o600, uid=owner[0], gid=owner[1])
        else:
            _maybe_chown(log_file, owner[0], owner[1])
            os.chmod(log_file, 0o600)

    # Touch empty .cache.lock and physical-profile coordination file if absent.
    for empty_file in (
        root / "host" / "template-cache" / ".cache.lock",
        root / "host" / "physical-profile",
    ):
        if not empty_file.exists():
            _write_private_bytes(empty_file, b"", mode=0o600, uid=0, gid=0)

    if template_dir is not None:
        kernel, rootfs = resolve_template_artifacts(template_dir, kernel=kernel, rootfs=rootfs)

    fc_path = (firecracker or Path(shutil.which("firecracker") or "/usr/bin/firecracker")).resolve(strict=False)
    jailer_path = (jailer or Path(shutil.which("jailer") or "/usr/bin/jailer")).resolve(strict=False)
    raw_kernel = kernel or (root / "host" / "control" / "bootstrap" / "kernel")
    raw_rootfs = rootfs or (root / "host" / "control" / "bootstrap" / "rootfs.ext4")

    effective_prewarm_template = (
        (template_snapshot_dir is not None) if prewarm_template is None else bool(prewarm_template)
    )
    raw_capture_parent = root / "host" / "capture"
    direct_budget = validate_sun_path(
        raw_capture_parent / "v",
        namespace=namespace,
        firecracker_name=fc_path.name,
    )
    if direct_budget.valid:
        alias = ShortPathAlias(
            alias_path=raw_capture_parent,
            target_path=raw_capture_parent,
            mode="direct",
        )
        capture_layout_parent = alias.alias_path
    else:
        raw_alias_workspace = root / "host" / "x"
        raw_alias_workspace.mkdir(parents=True, exist_ok=True, mode=0o700)
        os.chmod(raw_alias_workspace, 0o700)
        alias = allocate_short_alias(
            raw_alias_workspace,
            alias_root=alias_root,
            namespace=namespace,
            firecracker_name=fc_path.name,
            prefer_bind_mount=prefer_bind_mount,
            materialize=True,
        )
        # Keep capture_layout_parent (`c`) empty before SnapshotLayout::initialize,
        # while placing sibling `t` (template-snapshot), `k` (template-cache),
        # and `b` (bootstrap/{kernel,rootfs.ext4}) under the exact same bind-mount stx_mnt_id.
        capture_layout_parent = alias.alias_path / "c"
        capture_layout_parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        os.chmod(capture_layout_parent, 0o700)
        _maybe_chown(capture_layout_parent, 0, 0)
        alias_budget = validate_sun_path(
            capture_layout_parent / "v",
            namespace=namespace,
            firecracker_name=fc_path.name,
        )
        if not alias_budget.valid:
            raise OpsError(
                f"aliased chroot_base {capture_layout_parent / 'v'} exceeds Linux sun_path limit "
                f"({alias_budget.encoded_bytes} >= {UNIX_SUN_PATH_MAX} bytes)"
            )

    resolved_template_cache_dir: Path | None = None
    if alias.mode == "bind_mount":
        resolved_template_cache_dir = alias.alias_path / "k"
        for sub_dir in (
            resolved_template_cache_dir,
            resolved_template_cache_dir / "inbox",
            resolved_template_cache_dir / "artifacts",
        ):
            sub_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
            os.chmod(sub_dir, 0o700)
            _maybe_chown(sub_dir, 0, 0)
        cache_lock = resolved_template_cache_dir / ".cache.lock"
        if not cache_lock.exists():
            _write_private_bytes(cache_lock, b"", mode=0o600, uid=0, gid=0)

    # Stage immutable 0o400 (st_nlink == 1) copies into center/assets (and host/control/bootstrap or alias/b when needed).
    same_mount_bootstrap = alias.mode != "direct" and (
        effective_prewarm_template or alias.mode == "bind_mount"
    )
    host_kernel = raw_kernel
    host_rootfs = raw_rootfs
    if raw_kernel.is_file():
        _stage_immutable_file(
            raw_kernel,
            root / "center" / "assets" / "kernel",
            uid=c_uid,
            gid=c_gid,
            mode=0o400,
        )
        bootstrap_kernel = (
            (alias.alias_path / "b" / "kernel")
            if same_mount_bootstrap
            else (root / "host" / "control" / "bootstrap" / "kernel")
        )
        if raw_kernel.resolve(strict=False) == bootstrap_kernel.resolve(strict=False):
            _maybe_chown(bootstrap_kernel, 0, 0)
            os.chmod(bootstrap_kernel, 0o400)
            host_kernel = bootstrap_kernel
        elif not _is_trusted_root_file(raw_kernel) or same_mount_bootstrap:
            host_kernel = bootstrap_kernel
            _stage_immutable_file(raw_kernel, host_kernel, uid=0, gid=0, mode=0o400)
    if raw_rootfs.is_file():
        _stage_immutable_file(
            raw_rootfs,
            root / "center" / "assets" / "rootfs.ext4",
            uid=c_uid,
            gid=c_gid,
            mode=0o400,
        )
        bootstrap_rootfs = (
            (alias.alias_path / "b" / "rootfs.ext4")
            if same_mount_bootstrap
            else (root / "host" / "control" / "bootstrap" / "rootfs.ext4")
        )
        if raw_rootfs.resolve(strict=False) == bootstrap_rootfs.resolve(strict=False):
            _maybe_chown(bootstrap_rootfs, 0, 0)
            os.chmod(bootstrap_rootfs, 0o400)
            host_rootfs = bootstrap_rootfs
        elif not _is_trusted_root_file(raw_rootfs) or same_mount_bootstrap:
            host_rootfs = bootstrap_rootfs
            _stage_immutable_file(raw_rootfs, host_rootfs, uid=0, gid=0, mode=0o400)

    tls_bundle = generate_tls_material(
        root,
        days=tls_days,
        center_owner=(c_uid, c_gid),
        openssl_bin=openssl_bin,
    )

    api_key = "cb_" + secrets.token_hex(24)  # 51 chars, printable ASCII
    redis_password = secrets.token_hex(24)
    token_key_path = root / "center" / "control" / "token.key"
    _write_private_bytes(token_key_path, secrets.token_bytes(32), uid=c_uid, gid=c_gid)

    resolved_host_bind = host_bind or f"127.0.0.1:{_free_loopback_port()}"
    resolved_artifact_bind = artifact_bind or f"127.0.0.1:{_free_loopback_port()}"
    resolved_redis_port = redis_port or _free_loopback_port()
    deployment_id = f"vn-{secrets.token_hex(8)}"
    center_id = "center-local"

    resolved_snapshot_dir: Path | None = template_snapshot_dir
    if effective_prewarm_template and resolved_snapshot_dir is None:
        resolved_snapshot_dir = (
            (root / "host" / "template-snapshot")
            if alias.mode == "direct"
            else (alias.alias_path / "t")
        )
    if resolved_snapshot_dir is not None:
        resolved_snapshot_dir = (
            resolved_snapshot_dir
            if (alias.mode != "direct" and template_snapshot_dir is None)
            else Path(resolved_snapshot_dir).resolve(strict=False)
        )
        resolved_snapshot_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
        os.chmod(resolved_snapshot_dir, 0o700)
        _maybe_chown(resolved_snapshot_dir, 0, 0)

    host_cfg = build_host_config(
        state_dir=root,
        capture_layout_parent=capture_layout_parent,
        deployment_id=deployment_id,
        center_id=center_id,
        namespace=namespace,
        host_bind=resolved_host_bind,
        artifact_address=resolved_artifact_bind,
        firecracker=fc_path,
        jailer=jailer_path,
        kernel=host_kernel,
        rootfs=host_rootfs,
        cgroup_parent=cgroup_parent,
        uid_base=uid_base,
        vcpu_count=vcpu_count,
        memory_mib=memory_mib,
        max_active=max_active,
        retention_slots=retention_slots,
        center_uid=c_uid,
        redis_uid=r_uid,
        project_id=project_id,
        template_user=template_user,
        template_workdir=template_workdir,
        template_snapshot_dir=resolved_snapshot_dir,
        template_cache_dir=resolved_template_cache_dir,
        prewarm_pool_size=prewarm_pool_size,
        enable_memory_diff=enable_memory_diff,
        operations_per_sandbox=operations_per_sandbox,
        max_transfers_per_vm=max_transfers_per_vm,
        max_options_bytes=effective_max_options_bytes,
        max_templates=effective_max_templates,
        max_template_size_gib=max_template_size_gib,
        max_vm_memory_mib=max_vm_memory_mib,
        max_vm_disk_gib=max_vm_disk_gib,
        rootfs_budget_gib=rootfs_budget_gib,
        material_quota_gib=material_quota_gib,
        max_timeout_secs=max_timeout_secs,
    )
    center_cfg = build_center_config(
        state_dir=root,
        host_config=host_cfg,
        api_key=api_key,
        redis_password=redis_password,
        public_bind=public_bind,
        redis_address=f"127.0.0.1:{resolved_redis_port}",
        result_retention_ms=result_retention_ms,
        max_templates=max_templates,
    )
    redis_conf = build_redis_config(
        root / "redis",
        port=resolved_redis_port,
        password=redis_password,
        memory_bytes=center_cfg["redis"]["memory_bytes"],
        log_file=logs_dir / "redis.log",
    )

    host_cfg_path = root / "host" / "control" / "host.json"
    center_cfg_path = root / "center" / "control" / "center.json"
    redis_conf_path = root / "redis" / "redis.conf"
    api_key_path = root / "run" / "api.key"
    meta_path = root / "run" / "deployment.json"

    _write_private_bytes(host_cfg_path, json.dumps(host_cfg, indent=2).encode("utf-8"), uid=0, gid=0)
    _write_private_bytes(
        center_cfg_path, json.dumps(center_cfg, indent=2).encode("utf-8"), uid=c_uid, gid=c_gid
    )
    _write_private_bytes(redis_conf_path, redis_conf.encode("utf-8"), uid=r_uid, gid=r_gid)
    _write_private_bytes(api_key_path, (api_key + "\n").encode("utf-8"))

    # Enforce strict per-role ownership across each service subtree when root.
    _chown_tree(root / "center", c_uid, c_gid)
    _chown_tree(root / "redis", r_uid, r_gid)
    _chown_tree(root / "host", 0, 0)

    metadata = {
        "schema_version": 1,
        "deployment_id": deployment_id,
        "state_dir": str(root),
        "api_url": f"http://{public_bind}",
        "api_key_file": str(api_key_path),
        "center_config": str(center_cfg_path),
        "host_config": str(host_cfg_path),
        "redis_config": str(redis_conf_path),
        "redis_address": f"127.0.0.1:{resolved_redis_port}",
        "center_uid": c_uid,
        "center_gid": c_gid,
        "redis_uid": r_uid,
        "redis_gid": r_gid,
        "cgroup_parent": str(cgroup_parent),
        "short_alias": alias.to_dict(),
        "sun_path": validate_sun_path(
            capture_layout_parent / "v",
            namespace=namespace,
            firecracker_name=fc_path.name,
        ).to_dict(),
        "tls": tls_bundle.to_dict(),
        "prewarm_template": effective_prewarm_template,
        "initialized_services": False,
    }
    _write_private_bytes(meta_path, json.dumps(metadata, indent=2).encode("utf-8"))
    return metadata


def _wait_redis_pong(address: str, password: str, *, timeout: float = 10.0) -> None:
    host, raw_port = address.rsplit(":", 1)
    port = int(raw_port)
    pw_bytes = password.encode("utf-8")
    wire = (
        f"*2\r\n$4\r\nAUTH\r\n${len(pw_bytes)}\r\n".encode("ascii")
        + pw_bytes
        + b"\r\n*1\r\n$4\r\nPING\r\n"
    )
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            with socket.create_connection((host, port), timeout=1.0) as conn:
                conn.sendall(wire)
                with conn.makefile("rb") as incoming:
                    auth_line = incoming.readline(64)
                    ping_line = incoming.readline(64)
                    if auth_line == b"+OK\r\n" and ping_line == b"+PONG\r\n":
                        return
        except OSError:
            pass
        time.sleep(0.1)
    raise OpsError(f"Redis at {address} did not respond to AUTH+PING within {timeout}s")


def _is_zombie(pid: int) -> bool:
    """Return True if ``pid`` is a terminated zombie awaiting waitpid."""
    if sys.platform == "linux":
        try:
            stat_text = Path(f"/proc/{pid}/stat").read_text(encoding="utf-8", errors="replace")
            fields = stat_text.rsplit(")", 1)[1].split()
            return bool(fields) and fields[0] == "Z"
        except (OSError, IndexError):
            return False
    try:
        out = subprocess.check_output(
            ["ps", "-o", "state=", "-p", str(pid)],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=2.0,
        ).strip()
        return out.startswith("Z")
    except (OSError, subprocess.SubprocessError):
        return False


def _pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return not _is_zombie(pid)


def _stop_pid(pid: int, *, force: bool = False, timeout: float = 10.0) -> bool:
    if not _pid_alive(pid):
        return True
    sig = signal.SIGKILL if force else signal.SIGTERM
    try:
        os.kill(pid, sig)
    except ProcessLookupError:
        return True
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if not _pid_alive(pid):
            return True
        time.sleep(0.05)
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        return True
    kill_deadline = time.monotonic() + 3.0
    while time.monotonic() < kill_deadline:
        if not _pid_alive(pid):
            return True
        time.sleep(0.05)
    return not _pid_alive(pid)


def _load_deployment_meta(state_dir: Path) -> dict[str, Any]:
    meta_path = state_dir / "run" / "deployment.json"
    if not meta_path.is_file():
        raise OpsError(
            f"deployment not initialized in {state_dir}; run `verinest init --data-dir {state_dir}` first"
        )
    return json.loads(meta_path.read_text(encoding="utf-8"))


def _stage_binary_if_needed(
    source: Path,
    target: Path,
    *,
    uid: int,
    gid: int,
) -> Path:
    """Stage a private ``0o500`` copy of a service binary if absent or updated."""
    src = source.resolve(strict=False)
    if target.is_file():
        st = target.lstat()
        if (
            stat.S_ISREG(st.st_mode)
            and st.st_nlink == 1
            and (st.st_mode & 0o7777) == 0o500
            and (os.geteuid() != 0 or (st.st_uid == uid and st.st_gid == gid))
            and _file_sha256(target) == _file_sha256(src)
        ):
            return target
    _stage_immutable_file(src, target, uid=uid, gid=gid, mode=0o500)
    return target


def _ensure_cgroup_parent_delegated(cg_path: Path) -> None:
    """Create ``cg_path`` (0o700) and delegate ``+cpu +memory`` in ``cgroup.subtree_control``."""
    cg_path.mkdir(parents=True, exist_ok=True, mode=0o700)
    os.chmod(cg_path, 0o700)
    subtree = cg_path / "cgroup.subtree_control"
    if not subtree.is_file():
        return
    current = set(subtree.read_text(encoding="utf-8", errors="replace").split())
    if {"cpu", "memory"} <= current:
        return
    parent_subtree = cg_path.parent / "cgroup.subtree_control"
    if parent_subtree.is_file():
        parent_current = set(parent_subtree.read_text(encoding="utf-8", errors="replace").split())
        missing_parent = [c for c in ("cpu", "memory") if c not in parent_current]
        if missing_parent:
            try:
                parent_subtree.write_text(" ".join(f"+{c}" for c in missing_parent), encoding="utf-8")
            except OSError:
                pass
    missing = [c for c in ("cpu", "memory") if c not in current]
    if missing:
        subtree.write_text(" ".join(f"+{c}" for c in missing), encoding="utf-8")


def _is_valid_sealed_template_snapshot(snap_dir: Path, host_cfg: dict[str, Any]) -> bool:
    """Verify ``template-manifest.json`` and sealed snapshot files before skipping ``prewarm-template``."""
    manifest_path = snap_dir / "template-manifest.json"
    if not manifest_path.is_file():
        return False
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, ValueError):
        return False
    if not isinstance(manifest, dict):
        return False
    version = manifest.get("version")
    vcpu_count = manifest.get("vcpu_count")
    memory_mib = manifest.get("memory_mib")
    native = host_cfg.get("native", {})
    if (
        isinstance(version, bool)
        or version != 1
        or manifest.get("tenant_free_sealed") is not True
        or isinstance(vcpu_count, bool)
        or vcpu_count != native.get("vcpu_count")
        or isinstance(memory_mib, bool)
        or memory_mib != native.get("memory_mib")
    ):
        return False
    for filename in ("base-state.bin", "base-mem.bin", "base-rootfs.ext4"):
        bundle_file = snap_dir / filename
        try:
            if not bundle_file.is_file() or bundle_file.stat().st_size <= 0:
                return False
        except OSError:
            return False
    return True


def up_deployment(
    state_dir: str | Path,
    *,
    auto_init: bool = False,
    init_kwargs: dict[str, Any] | None = None,
    wait_ready_timeout: float = 90.0,
    center_bin: str | None = None,
    host_bin: str | None = None,
    redis_bin: str | None = None,
    prewarm_template: bool | None = None,
) -> dict[str, Any]:
    """Start local Redis, ``sandproof-host``, and ``sandproof-center`` and wait for readiness."""
    root = Path(state_dir).resolve(strict=False)
    meta_path = root / "run" / "deployment.json"
    if not meta_path.is_file():
        if auto_init or init_kwargs:
            effective_init_kwargs = dict(init_kwargs or {})
            if prewarm_template is not None and "prewarm_template" not in effective_init_kwargs:
                effective_init_kwargs["prewarm_template"] = prewarm_template
            init_deployment(root, **effective_init_kwargs)
        else:
            raise OpsError(
                f"deployment not initialized in {root}; run `verinest init` or pass --auto-init"
            )
    meta = _load_deployment_meta(root)
    effective_prewarm_template = (
        bool(meta.get("prewarm_template", False))
        if prewarm_template is None
        else bool(prewarm_template)
    )

    resolved_redis = redis_bin or shutil.which("redis-server")
    resolved_host = host_bin or shutil.which("sandproof-host")
    resolved_center = center_bin or shutil.which("sandproof-center")
    missing = [
        name
        for name, path in (
            ("redis-server", resolved_redis),
            ("sandproof-host", resolved_host),
            ("sandproof-center", resolved_center),
        )
        if not path
    ]
    if missing:
        raise OpsError(f"cannot start VeriNest; missing binaries: {', '.join(missing)}")

    is_root = os.geteuid() == 0
    c_uid = int(meta.get("center_uid", DEFAULT_CENTER_UID if is_root else os.geteuid()))
    c_gid = int(meta.get("center_gid", DEFAULT_CENTER_UID if is_root else os.getegid()))
    r_uid = int(meta.get("redis_uid", DEFAULT_REDIS_UID if is_root else os.geteuid()))
    r_gid = int(meta.get("redis_gid", DEFAULT_REDIS_UID if is_root else os.getegid()))

    # Stage private 0o500 binaries when running as root on Linux so private_root_path passes.
    if is_root and sys.platform == "linux":
        exec_host = _stage_binary_if_needed(
            Path(str(resolved_host)), root / "host" / "control" / "sandproof-host", uid=0, gid=0
        )
        exec_center = _stage_binary_if_needed(
            Path(str(resolved_center)),
            root / "center" / "control" / "sandproof-center",
            uid=c_uid,
            gid=c_gid,
        )
        exec_redis = _stage_binary_if_needed(
            Path(str(resolved_redis)), root / "redis" / "redis-server", uid=r_uid, gid=r_gid
        )
    else:
        exec_host = Path(str(resolved_host))
        exec_center = Path(str(resolved_center))
        exec_redis = Path(str(resolved_redis))

    center_cfg_path = Path(meta["center_config"])
    host_cfg_path = Path(meta["host_config"])
    redis_conf_path = Path(meta["redis_config"])
    center_cfg = json.loads(center_cfg_path.read_text(encoding="utf-8"))
    host_cfg = json.loads(host_cfg_path.read_text(encoding="utf-8"))
    logs_dir = root / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True, mode=0o711 if is_root else 0o700)

    # Ensure VM cgroup parent exists with 0o700 and cpu/memory delegated on Linux root.
    cgroup_parent_str = meta.get("cgroup_parent") or host_cfg["native"].get("host_resources", {}).get(
        "cgroup_parent"
    )
    if is_root and sys.platform == "linux" and cgroup_parent_str:
        _ensure_cgroup_parent_delegated(Path(cgroup_parent_str))

    state_file = root / "run" / "state.json"
    if state_file.is_file():
        existing = json.loads(state_file.read_text(encoding="utf-8"))
        alive = {
            role: pid
            for role, pid in existing.get("pids", {}).items()
            if isinstance(pid, int) and _pid_alive(pid)
        }
        if alive:
            raise OpsError(
                f"VeriNest services already running ({alive}); run `verinest down` first"
            )

    pids: dict[str, int] = {}
    started_procs: list[tuple[str, subprocess.Popen[bytes]]] = []

    def _priv_kwargs(role: str) -> dict[str, Any]:
        # umask=0o077 ensures Redis AOF/appendonlydir and center writer/registry files
        # satisfy sandproof-host's strict mode & 0o077 == 0 service_data invariant.
        base: dict[str, Any] = {"umask": 0o077}
        if not is_root:
            return base
        if role == "center":
            return {**base, "user": c_uid, "group": c_gid, "extra_groups": []}
        if role == "redis":
            return {**base, "user": r_uid, "group": r_gid, "extra_groups": []}
        return base

    def _spawn(role: str, cmd: list[str]) -> subprocess.Popen[bytes]:
        log_path = logs_dir / f"{role}.log"
        with log_path.open("ab") as log_handle:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=log_handle,
                stderr=subprocess.STDOUT,
                start_new_session=True,
                **_priv_kwargs(role),
            )
        pids[role] = proc.pid
        started_procs.append((role, proc))
        return proc

    def _run_step(
        cmd: list[str], *, role: str, timeout: float = 30.0
    ) -> subprocess.CompletedProcess[str]:
        try:
            return subprocess.run(
                cmd,
                check=True,
                capture_output=True,
                text=True,
                timeout=timeout,
                **_priv_kwargs(role),
            )
        except subprocess.CalledProcessError as exc:
            detail = (exc.stderr or exc.stdout or "").strip()
            raise OpsError(
                f"{Path(cmd[0]).name} {cmd[1] if len(cmd) > 1 else ''} failed "
                f"(exit {exc.returncode}): {detail}"
            ) from exc

    try:
        # 1. First-boot explicit host provisioning & initialization BEFORE starting Redis
        # so service_data validation sees completely quiescent redis/ and center/ subtrees.
        if not meta.get("initialized_services", False):
            _run_step(
                [str(exec_host), "provision-capture-layout", "--config", str(host_cfg_path)],
                role="host",
            )
            boot = _run_step(
                [str(exec_host), "provision-bootstrap", "--config", str(host_cfg_path)],
                role="host",
            )
            host_cfg["inbox"]["host_epoch"] = json.loads(boot.stdout)
            _write_private_bytes(
                host_cfg_path, json.dumps(host_cfg, indent=2).encode("utf-8"), uid=0, gid=0
            )
            _run_step(
                [str(exec_host), "initialize", "--config", str(host_cfg_path)],
                role="host",
            )

        if effective_prewarm_template:
            snap_dir_raw = host_cfg["native"].get("template_snapshot_dir")
            if not snap_dir_raw:
                raise OpsError(
                    "prewarm_template=True requires native.template_snapshot_dir in host.json"
                )
            snap_dir = Path(snap_dir_raw)
            snap_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
            os.chmod(snap_dir, 0o700)
            _maybe_chown(snap_dir, 0, 0)
            if not _is_valid_sealed_template_snapshot(snap_dir, host_cfg):
                _run_step(
                    [str(exec_host), "prewarm-template", "--config", str(host_cfg_path)],
                    role="host",
                    timeout=75.0,
                )

        # 2. Start Redis as unprivileged redis_uid (umask 0o077) and wait for AUTH+PING
        _spawn("redis", [str(exec_redis), str(redis_conf_path)])
        _wait_redis_pong(
            center_cfg["redis"]["address"],
            center_cfg["redis"]["password"],
            timeout=min(10.0, wait_ready_timeout),
        )

        # 3. Start host (root, umask 0o077)
        _spawn("host", [str(exec_host), "serve", "--config", str(host_cfg_path)])

        # 4. Initialize center as unprivileged center_uid on first boot, then start center
        if not meta.get("initialized_services", False):
            _run_step(
                [str(exec_center), "initialize", "--config", str(center_cfg_path)],
                role="center",
            )
            meta["initialized_services"] = True
            _write_private_bytes(meta_path, json.dumps(meta, indent=2).encode("utf-8"))

        _spawn("center", [str(exec_center), "serve", "--config", str(center_cfg_path)])

        runtime_state = {
            "schema_version": 1,
            "deployment_id": meta["deployment_id"],
            "api_url": meta["api_url"],
            "pids": pids,
            "short_alias": meta.get("short_alias"),
            "cgroup_parent": cgroup_parent_str,
            "started_at": datetime.now(timezone.utc).isoformat(),
        }
        _write_private_bytes(state_file, json.dumps(runtime_state, indent=2).encode("utf-8"))

        # 5. Wait for readyz + cached template revisions (falling back to /v2/sandboxes if readyz absent)
        expected_templates = [
            str(reg["revision"])
            for reg in center_cfg.get("template_registrations", [])
            if isinstance(reg, dict) and reg.get("revision")
        ]
        api_key = Path(meta["api_key_file"]).read_text(encoding="utf-8").strip()
        client = VeriNestClient(meta["api_url"], api_key)
        deadline = time.monotonic() + wait_ready_timeout
        ready_payload: dict[str, Any] | None = None
        last_status: ReadyStatus | None = None
        while time.monotonic() < deadline:
            for role, proc in started_procs:
                if proc.poll() is not None:
                    raise OpsError(
                        f"service {role} exited prematurely with code {proc.returncode}; "
                        f"check {logs_dir / (role + '.log')}"
                    )
            try:
                status = client.readyz()
                last_status = status
                if status.ready and status.has_templates(expected_templates):
                    ready_payload = status.to_dict()
                    break
            except VeriNestError as exc:
                if exc.status_code == 404:
                    try:
                        client.list(limit=1)
                        ready_payload = {"ready": True, "fallback": "/v2/sandboxes"}
                        break
                    except VeriNestError:
                        pass
            time.sleep(0.2)
        if ready_payload is None:
            if last_status is not None and last_status.ready and expected_templates:
                observed = sorted(
                    {t for node in last_status.nodes for t in (node.templates or ())}
                )
                raise OpsError(
                    f"VeriNest nodes became healthy but required template revisions "
                    f"{expected_templates} were not cached within {wait_ready_timeout}s "
                    f"(observed: {observed}); check {logs_dir / 'host.log'}"
                )
            raise OpsError(f"VeriNest services did not become ready within {wait_ready_timeout}s")
        return {**runtime_state, "readyz": ready_payload}
    except BaseException:
        for role in ("center", "host", "redis"):
            if role in pids:
                _stop_pid(pids[role], force=True)
        raise


def _cleanup_empty_subcgroups(cgroup_parent: Path) -> list[str]:
    """Remove empty child cgroup directories under ``cgroup_parent``; return removed names."""
    removed: list[str] = []
    if not cgroup_parent.is_dir():
        return removed
    for child in sorted(cgroup_parent.iterdir()):
        if not child.is_dir() or child.is_symlink():
            continue
        procs_file = child / "cgroup.procs"
        if procs_file.is_file():
            try:
                if procs_file.read_text(encoding="utf-8", errors="replace").strip():
                    continue
            except OSError:
                continue
        try:
            child.rmdir()
            removed.append(str(child))
        except OSError:
            pass
    return removed


def _list_leftover_subcgroups(cgroup_parent: Path | None) -> list[str]:
    if cgroup_parent is None or not cgroup_parent.is_dir():
        return []
    return [
        str(child)
        for child in sorted(cgroup_parent.iterdir())
        if child.is_dir() and not child.is_symlink()
    ]


def verify_zero_residue(
    state_dir: str | Path,
    *,
    cgroup_parent: Path | None = None,
) -> dict[str, Any]:
    """Verify no tracked processes, stale aliases, or leftover VM sub-cgroups remain."""
    root = Path(state_dir).resolve(strict=False)
    state_file = root / "run" / "state.json"
    meta_file = root / "run" / "deployment.json"
    survivors: dict[str, int] = {}
    alias_leftover: str | None = None
    resolved_cg = cgroup_parent

    if state_file.is_file():
        state = json.loads(state_file.read_text(encoding="utf-8"))
        for role, pid in state.get("pids", {}).items():
            if isinstance(pid, int) and _pid_alive(pid):
                survivors[role] = pid
        alias = state.get("short_alias")
        if isinstance(alias, dict) and alias.get("mode") != "direct":
            alias_path = Path(alias["alias_path"])
            if alias_path.is_symlink() or _is_mountpoint(alias_path):
                alias_leftover = str(alias_path)
        if resolved_cg is None and isinstance(state.get("cgroup_parent"), str):
            resolved_cg = Path(state["cgroup_parent"])

    if resolved_cg is None and meta_file.is_file():
        meta = json.loads(meta_file.read_text(encoding="utf-8"))
        if isinstance(meta.get("cgroup_parent"), str):
            resolved_cg = Path(meta["cgroup_parent"])

    leftover_cgroups = _list_leftover_subcgroups(resolved_cg)

    return {
        "clean": not survivors and alias_leftover is None and not leftover_cgroups,
        "surviving_pids": survivors,
        "alias_leftover": alias_leftover,
        "leftover_cgroups": leftover_cgroups,
    }


def down_deployment(
    state_dir: str | Path,
    *,
    force: bool = False,
    cleanup_alias: bool = True,
    cgroup_parent: Path | None = None,
) -> dict[str, Any]:
    """Stop tracked center/host/redis processes, clean aliases & empty cgroups, and verify zero residue."""
    root = Path(state_dir).resolve(strict=False)
    state_file = root / "run" / "state.json"
    meta_path = root / "run" / "deployment.json"
    stopped: dict[str, bool] = {}
    alias_removed = False
    removed_cgroups: list[str] = []

    resolved_cg = cgroup_parent
    if state_file.is_file():
        state = json.loads(state_file.read_text(encoding="utf-8"))
        pids = state.get("pids", {})
        for role in ("center", "host", "redis"):
            pid = pids.get(role)
            if isinstance(pid, int):
                stopped[role] = _stop_pid(pid, force=force)
        alias = state.get("short_alias")
        if cleanup_alias and isinstance(alias, dict):
            alias_removed = cleanup_short_alias(alias)
        if resolved_cg is None and isinstance(state.get("cgroup_parent"), str):
            resolved_cg = Path(state["cgroup_parent"])
    elif meta_path.is_file():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        alias = meta.get("short_alias")
        if cleanup_alias and isinstance(alias, dict):
            alias_removed = cleanup_short_alias(alias)
        if resolved_cg is None and isinstance(meta.get("cgroup_parent"), str):
            resolved_cg = Path(meta["cgroup_parent"])

    if resolved_cg is not None and resolved_cg.is_dir():
        if (sys.platform == "linux" and os.geteuid() == 0) or cgroup_parent is not None:
            removed_cgroups = _cleanup_empty_subcgroups(resolved_cg)

    residue = verify_zero_residue(root, cgroup_parent=resolved_cg)
    if residue["clean"] and state_file.is_file():
        state_file.unlink(missing_ok=True)

    return {
        "stopped": stopped,
        "alias_removed": alias_removed,
        "removed_cgroups": removed_cgroups,
        "residue": residue,
    }


def deployment_status(
    state_dir: str | Path,
    *,
    api_url: str | None = None,
    api_key: str | None = None,
) -> dict[str, Any]:
    """Inspect local process liveness and live ``GET /sandproof/readyz`` status."""
    root = Path(state_dir).resolve(strict=False)
    state_file = root / "run" / "state.json"
    meta_path = root / "run" / "deployment.json"

    services: dict[str, dict[str, Any]] = {}
    resolved_url = api_url
    resolved_key = api_key

    if meta_path.is_file():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        resolved_url = resolved_url or meta.get("api_url")
        if not resolved_key and meta.get("api_key_file"):
            key_path = Path(meta["api_key_file"])
            if key_path.is_file():
                resolved_key = key_path.read_text(encoding="utf-8").strip()

    if state_file.is_file():
        state = json.loads(state_file.read_text(encoding="utf-8"))
        for role, pid in state.get("pids", {}).items():
            services[role] = {
                "pid": pid,
                "alive": isinstance(pid, int) and _pid_alive(pid),
            }

    readyz_data: dict[str, Any] | None = None
    readyz_error: str | None = None
    if resolved_url and resolved_key:
        try:
            client = VeriNestClient(resolved_url, resolved_key, timeout=5.0)
            readyz_data = client.readyz().to_dict()
        except VeriNestError as exc:
            readyz_error = str(exc)

    return {
        "state_dir": str(root),
        "api_url": resolved_url,
        "services": services,
        "readyz": readyz_data,
        "readyz_error": readyz_error,
    }


def read_logs(
    state_dir: str | Path,
    *,
    service: str = "all",
    tail: int = 100,
) -> dict[str, list[str]]:
    """Return the last ``tail`` lines from service logs under ``state_dir/logs``."""
    root = Path(state_dir).resolve(strict=False)
    logs_dir = root / "logs"
    targets = ("center", "host", "redis") if service == "all" else (service,)
    output: dict[str, list[str]] = {}
    for name in targets:
        if name not in ("center", "host", "redis"):
            raise ValueError(f"unknown service log {name!r}; expected all|center|host|redis")
        path = logs_dir / f"{name}.log"
        if not path.is_file():
            output[name] = []
            continue
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        output[name] = lines[-tail:] if tail > 0 else lines
    return output


def _is_remote_url(source: str) -> bool:
    lower = source.strip().lower()
    return lower.startswith(("http://", "https://", "ftp://", "s3://", "gs://", "oci://"))


def import_template_tar(
    source: str | Path,
    output_dir: str | Path,
    *,
    name: str | None = None,
    kernel: Path | None = None,
    allow_remote_url: bool = False,
) -> dict[str, Any]:
    """Import an offline Docker save tar or OCI image layout tar into a template directory.

    Rejects remote URLs unless ``allow_remote_url=True``. Validates all archive
    member paths against traversal/escapes before extracting layers, and emits
    a ``template.json`` manifest recording image digest, layers, and startup defaults.
    """
    import io
    import tarfile
    import urllib.request

    source_str = str(source)
    if _is_remote_url(source_str):
        if not allow_remote_url:
            raise OpsError(
                f"remote URL {source_str!r} rejected; pass --allow-remote-url to permit downloading"
            )
        if not source_str.lower().startswith(("http://", "https://")):
            raise OpsError(f"unsupported remote URL scheme for template import: {source_str!r}")
        raw_tar_bytes = urllib.request.urlopen(source_str, timeout=120).read()
        tar_ctx: Any = tarfile.open(fileobj=io.BytesIO(raw_tar_bytes), mode="r:*")
        source_sha256 = hashlib.sha256(raw_tar_bytes).hexdigest()
    else:
        src_path = Path(source_str).resolve(strict=True)
        if not src_path.is_file():
            raise OpsError(f"template archive not found: {src_path}")
        tar_ctx = tarfile.open(src_path, mode="r:*")
        source_sha256, _ = _sha256_and_size(src_path)

    dest = Path(output_dir).resolve(strict=False)
    if dest.exists() and any(dest.iterdir()):
        raise OpsError(f"template import output directory must be empty: {dest}")
    dest.mkdir(parents=True, exist_ok=True, mode=0o700)
    rootfs_dir = dest / "rootfs"
    rootfs_dir.mkdir(parents=True, exist_ok=True, mode=0o755)
    rootfs_root = rootfs_dir.resolve(strict=True)

    def _safe_rel_parts(raw_name: str) -> tuple[str, ...]:
        if not raw_name or "\x00" in raw_name or raw_name.startswith("/"):
            raise OpsError(f"unsafe archive path: {raw_name!r}")
        parts = tuple(p for p in raw_name.split("/") if p not in ("", "."))
        if any(p == ".." for p in parts):
            raise OpsError(f"archive path traversal rejected: {raw_name!r}")
        return parts

    def _resolve_safe_parent(parts: tuple[str, ...], *, create: bool) -> Path:
        current = rootfs_root
        for segment in parts:
            next_path = current / segment
            if next_path.is_symlink():
                raise OpsError(f"symlink traversal rejected inside template archive: {next_path}")
            if not next_path.exists():
                if create:
                    next_path.mkdir(mode=0o755)
                else:
                    return next_path
            elif not next_path.is_dir():
                raise OpsError(f"non-directory path component in template archive: {next_path}")
            resolved = next_path.resolve(strict=False)
            if resolved != rootfs_root and not resolved.is_relative_to(rootfs_root):
                raise OpsError(f"template archive path escapes rootfs: {next_path}")
            current = resolved
        return current

    def _remove_entry_safely(victim: Path) -> None:
        if victim.is_symlink():
            victim.unlink(missing_ok=True)
        elif victim.is_dir():
            shutil.rmtree(victim)
        else:
            victim.unlink(missing_ok=True)

    def _apply_layer_tar(layer_bytes: bytes) -> int:
        extracted = 0
        with tarfile.open(fileobj=io.BytesIO(layer_bytes), mode="r:*") as layer_tf:
            for member in layer_tf.getmembers():
                parts = _safe_rel_parts(member.name)
                if not parts:
                    continue
                leaf = parts[-1]
                if leaf.startswith(".wh."):
                    # Handle OCI whiteout markers without traversing symlinks outside rootfs.
                    parent = _resolve_safe_parent(parts[:-1], create=False)
                    if not parent.exists() or parent.is_symlink() or not parent.is_dir():
                        continue
                    if leaf == ".wh..wh..opq":
                        for child in list(parent.iterdir()):
                            _remove_entry_safely(child)
                    else:
                        target_name = leaf[len(".wh.") :]
                        if target_name and target_name not in (".", ".."):
                            _remove_entry_safely(parent / target_name)
                    continue
                parent = _resolve_safe_parent(parts[:-1], create=True)
                target = parent / leaf
                if member.isdir():
                    if target.is_symlink():
                        raise OpsError(f"cannot replace symlink with directory: {target}")
                    target.mkdir(exist_ok=True)
                elif member.isfile():
                    if target.is_symlink():
                        target.unlink(missing_ok=True)
                    elif target.is_dir():
                        shutil.rmtree(target)
                    fobj = layer_tf.extractfile(member)
                    if fobj is not None:
                        target.write_bytes(fobj.read())
                        target.chmod(member.mode & 0o777)
                        extracted += 1
                elif member.issym():
                    if "\x00" in member.linkname:
                        raise OpsError(f"unsafe symlink target in layer: {member.linkname!r}")
                    if target.is_dir() and not target.is_symlink():
                        shutil.rmtree(target)
                    else:
                        target.unlink(missing_ok=True)
                    target.symlink_to(member.linkname)
                    extracted += 1
                elif member.islnk():
                    link_parts = _safe_rel_parts(member.linkname)
                    if not link_parts:
                        raise OpsError(f"empty hardlink target in layer: {member.linkname!r}")
                    link_parent = _resolve_safe_parent(link_parts[:-1], create=False)
                    link_src = link_parent / link_parts[-1]
                    if link_src.is_symlink() or not link_src.is_file():
                        raise OpsError(f"unsafe or missing hardlink target: {member.linkname!r}")
                    resolved_src = link_src.resolve(strict=True)
                    if not resolved_src.is_relative_to(rootfs_root):
                        raise OpsError(f"hardlink target escapes rootfs: {member.linkname!r}")
                    if target.is_dir() and not target.is_symlink():
                        shutil.rmtree(target)
                    else:
                        target.unlink(missing_ok=True)
                    os.link(resolved_src, target)
                    extracted += 1
        return extracted

    with tar_ctx as tf:
        members: dict[str, tarfile.TarInfo] = {}
        for m in tf.getmembers():
            parts = _safe_rel_parts(m.name)
            if parts:
                members["/".join(parts)] = m

        def _read_member(key: str) -> bytes:
            info = members.get(key)
            if info is None or not info.isfile():
                raise OpsError(f"missing expected archive entry {key!r}")
            fobj = tf.extractfile(info)
            if fobj is None:
                raise OpsError(f"unreadable archive entry {key!r}")
            return fobj.read()

        if "oci-layout" in members and "index.json" in members:
            archive_format = "oci"
            index = json.loads(_read_member("index.json").decode("utf-8"))
            manifests = index.get("manifests") or []
            if not manifests:
                raise OpsError("OCI archive index.json contains no manifests")
            desc = manifests[0]
            digest = str(desc.get("digest", ""))
            if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest):
                raise OpsError(f"invalid OCI manifest digest: {digest!r}")
            image_digest = digest
            manifest_obj = json.loads(_read_member(f"blobs/sha256/{digest[7:]}").decode("utf-8"))
            cfg_digest = str(manifest_obj["config"]["digest"])
            if not re.fullmatch(r"sha256:[0-9a-f]{64}", cfg_digest):
                raise OpsError(f"invalid OCI config digest: {cfg_digest!r}")
            config_obj = json.loads(_read_member(f"blobs/sha256/{cfg_digest[7:]}").decode("utf-8"))
            container_cfg = config_obj.get("config") or {}
            layer_ids: list[str] = []
            files_extracted = 0
            for layer_desc in manifest_obj.get("layers") or []:
                ldigest = str(layer_desc.get("digest", ""))
                if not re.fullmatch(r"sha256:[0-9a-f]{64}", ldigest):
                    raise OpsError(f"invalid OCI layer digest: {ldigest!r}")
                layer_bytes = _read_member(f"blobs/sha256/{ldigest[7:]}")
                if hashlib.sha256(layer_bytes).hexdigest() != ldigest[7:]:
                    raise OpsError(f"OCI layer digest mismatch for {ldigest}")
                files_extracted += _apply_layer_tar(layer_bytes)
                layer_ids.append(ldigest)
        elif "manifest.json" in members:
            archive_format = "docker"
            manifest_list = json.loads(_read_member("manifest.json").decode("utf-8"))
            if not isinstance(manifest_list, list) or not manifest_list:
                raise OpsError("Docker manifest.json must be a non-empty list")
            entry = manifest_list[0]
            cfg_name = entry.get("Config", "")
            cfg_parts = _safe_rel_parts(cfg_name)
            if not cfg_parts:
                raise OpsError("Docker manifest.json missing Config path")
            cfg_bytes = _read_member("/".join(cfg_parts))
            config_obj = json.loads(cfg_bytes.decode("utf-8"))
            container_cfg = config_obj.get("config") or {}
            image_digest = "sha256:" + hashlib.sha256(cfg_bytes).hexdigest()
            layer_ids = []
            files_extracted = 0
            for layer_name in entry.get("Layers") or []:
                l_parts = _safe_rel_parts(layer_name)
                if not l_parts:
                    raise OpsError(f"invalid Docker layer path: {layer_name!r}")
                l_key = "/".join(l_parts)
                layer_bytes = _read_member(l_key)
                files_extracted += _apply_layer_tar(layer_bytes)
                layer_ids.append(l_key)
        else:
            raise OpsError(
                "unsupported template tar format: expected OCI (oci-layout + index.json) "
                "or Docker save (manifest.json)"
            )

    raw_env = container_cfg.get("Env") or []
    env_vars: dict[str, str] = {}
    for item in raw_env:
        if isinstance(item, str) and "=" in item:
            k, v = item.split("=", 1)
            env_vars[k] = v
    argv = list(container_cfg.get("Entrypoint") or []) + list(container_cfg.get("Cmd") or [])
    result: dict[str, Any] = {
        "schema_version": 1,
        "name": name or (Path(source_str).stem if not _is_remote_url(source_str) else "imported"),
        "format": archive_format,
        "source_sha256": source_sha256,
        "image_digest": image_digest,
        "layers": layer_ids,
        "files_extracted": files_extracted,
        "rootfs_dir": str(rootfs_dir),
        "startup": {
            "user": str(container_cfg.get("User") or "root"),
            "workdir": str(container_cfg.get("WorkingDir") or "/"),
            "env_vars": env_vars,
            "argv": argv,
        },
    }
    if kernel is not None:
        k_path = Path(kernel).resolve(strict=True)
        k_sha, k_size = _sha256_and_size(k_path)
        shutil.copyfile(k_path, dest / "kernel")
        (dest / "kernel").chmod(0o444)
        result["kernel"] = {"path": str(dest / "kernel"), "sha256": k_sha, "size_bytes": k_size}

    _write_private_bytes(
        dest / "template.json",
        json.dumps(result, indent=2).encode("utf-8"),
        mode=0o600,
    )
    return result
