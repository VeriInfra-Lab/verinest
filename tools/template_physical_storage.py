"""Fixed shared-filesystem growth bounds and operation-specific headroom.

The operator provisions one private coordination file for every managed pool on
this volume. The Rust host activates it only with all managed roots empty and
the byte growth envelope plus largest-operation headroom and 2x inode peak free. Other profiles, unmanaged writers, external collectors
and filesystem/jailer-specific overhead beyond the declared bound are explicit
availability premises. This is not a filesystem quota or a second controller.
"""
import fcntl
import json
import os
from pathlib import Path
import stat
import sys

_SDK_PYTHON = str(Path(__file__).resolve().parents[1] / "sdk" / "python")
if _SDK_PYTHON not in sys.path:
    sys.path.insert(0, _SDK_PYTHON)

from verinest import capacity as _vn_capacity

MAXIMUM = _vn_capacity.MAXIMUM
PROFILE_FIELDS = _vn_capacity.PROFILE_FIELDS
POOL_FIELDS = _vn_capacity.POOL_FIELDS
PUBLIC_FIELDS = _vn_capacity.PUBLIC_FIELDS
CACHE_FIELDS = _vn_capacity.CACHE_FIELDS
SERVICE_FIELDS = _vn_capacity.SERVICE_FIELDS

positive = _vn_capacity.positive_int
envelope = _vn_capacity.physical_envelope
_envelope_components = _vn_capacity.physical_envelope_components
envelope_breakdown = _vn_capacity.physical_envelope_breakdown
_new_work_headroom = _vn_capacity.physical_new_work_headroom
activation_budget = _vn_capacity.physical_activation_budget


def minimum_inode_provision(profile):
    """Count all declared components while preserving the pre-existing floor."""
    _, inodes = _envelope_components(profile)
    return max(positive(profile["filesystem_overhead_inodes"]), inodes)


def _cleanup_headroom(profile):
    return profile['filesystem_overhead_bytes'] + sum(pool['cleanup_reserve_bytes'] for pool in profile['pools'])


def publication_headroom(profile):
    """The existing public builder's immediate workspace/registry requirement."""
    envelope(profile)
    public = profile['public_build']
    if public is None:
        raise ValueError('public build physical provision required')
    return _cleanup_headroom(profile) + public['workspace_bytes'] + public['registry_bytes']


def activation_capacity(profile, filesystem):
    """Compare the activation budget with the actual available bytes and inodes."""
    budget = activation_budget(profile)
    free = os.statvfs(filesystem)
    available_bytes = free.f_bavail * free.f_frsize
    available_inodes = free.f_favail
    return dict(budget, available_bytes=available_bytes, available_inodes=available_inodes,
                missing_bytes=max(0, budget['required_bytes'] - available_bytes),
                missing_inodes=max(0, budget['required_inodes'] - available_inodes))


def validate_configuration(runtime, builder, build, *, file_size=None):
    """Cross-check both known configs; host additionally derives its exact metadata.

    Both pools require the same complete profile and explicit capacity.
    Missing configuration is rejection, never an optional successful mode.
    """
    def optional_object(pool, key):
        value = pool.get(key)
        if value is None:
            return {}
        if type(value) is not dict:
            raise ValueError("invalid optional physical configuration: " + key)
        return value
    profiles = [optional_object(pool, "bounded_host").get("physical_storage") for pool in (runtime, builder)]
    full = [optional_object(pool, "maintenance").get("capacity") for pool in (runtime, builder)]
    if (any(type(value) is not dict or not value for value in full) or profiles[0] is None
            or profiles[0] != profiles[1] or not build.get("bounded_builds")):
        raise ValueError("full physical capacity requires identical explicit profiles and bounded pools/builds")
    profile = profiles[0]
    journal = sum(positive(build["bounded_builds"][field]) for field in ("database_bytes", "wal_bytes", "recovery_reserve_bytes"))
    if build["limits"]["workspace_bytes"] < journal:
        raise ValueError("physical workspace must contain the complete public journal reserve")
    peak, inodes = envelope(profile)
    if len(profile["pools"]) != 2 or profile["public_build"] is None:
        raise ValueError("public builds require the fixed runtime/builder physical profile")
    size = file_size or (lambda path: Path(path).stat().st_size)
    for role, settings in (("runtime", runtime), ("builder", builder)):
        matches = [pool for pool in profile["pools"] if pool["namespace"] == settings["namespace"]]
        if len(matches) != 1:
            raise ValueError("physical profile does not name this pool")
        pool = matches[0]
        host = settings["bounded_host"]
        capacity = settings["maintenance"]["capacity"]
        if (pool["role"] != role
                or any(pool[field] != settings[field] for field in ("database", "node_state_dir", "chroot_base"))
                or pool["rootfs_budget_bytes"] != settings["max_disk_bytes_global"] - settings["cleanup_reserve_bytes"]
                or pool["cleanup_reserve_bytes"] != settings["cleanup_reserve_bytes"]
                or pool["max_host_slots"] != host["maintenance"]["max_host_slots"]
                or pool["host_metadata_bytes"] + capacity["max_online_storage_bytes"] > pool["cleanup_reserve_bytes"]):
            raise ValueError("physical profile differs from a configured pool budget")
        kernel = max([size(settings["kernel"])] + [item["kernel"]["size_bytes"] for item in settings["templates"]["templates"]])
        if role == 'runtime':
            kernel = max(kernel, build['registry']['max_artifact_bytes_per_tenant'])
        if pool["kernel_copy_bytes"] < kernel or pool["runtime_copy_bytes"] < size(settings["firecracker"]):
            raise ValueError("physical profile omits a kernel/runtime copy maximum")
    public, registry = profile["public_build"], build["registry"]
    # Registry artifact quota excludes the retained manifest and owner marker.
    registry_peak = registry["max_artifact_bytes_global"] + registry["max_templates_global"] * (64 * 1024 + 87)
    # Workspace: root + lease/DB/WAL/SHM, final (directory + nine files)
    # and preparing (directory + two marker names) per retained job. Candidate
    # staging: one directory + up to five files per job. Published registry:
    # registry/inbox/artifacts + directory/kernel/rootfs/manifest/owner per row.
    inode_minimum = 8 + 19 * build["limits"]["max_jobs"] + 5 * registry["max_templates_global"]
    if (public["root"] != build["root"] or public["registry_root"] != registry["root"]
            or public['workspace_owner_uid'] != os.geteuid()
            or public['registry_owner_uid'] != build['registry_owner_uid']
            or public["workspace_bytes"] != build["limits"]["workspace_bytes"]
            or public["max_jobs"] != build["limits"]["max_jobs"] or public["max_templates"] != registry["max_templates_global"]
            or public["registry_bytes"] < registry_peak or public["inode_budget"] < inode_minimum):
        raise ValueError("physical profile omits public workspace/registry envelope")
    return profile, peak, inodes


class PhysicalProfileLease:
    """Read-only admission lease; only the Rust host may activate fresh roots."""
    def __init__(self, profile):
        self.profile = profile
        self.peak, self.inodes = envelope(profile)
        path = Path(profile["coordination_file"])
        self.file = path.open("rb")
        try:
            fcntl.flock(self.file.fileno(), fcntl.LOCK_SH | fcntl.LOCK_NB)
            self.identity = (os.fstat(self.file.fileno()).st_dev, os.fstat(self.file.fileno()).st_ino)
            self.validate()
            # Complete bytes may follow an initializer's uncertain fsync.
            # Confirm their durability; Python never writes/repairs a prefix.
            os.fsync(self.file.fileno())
            parent = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
            try:
                os.fsync(parent)
            finally:
                os.close(parent)
        except BaseException:
            self.file.close()
            raise

    def validate(self):
        path = Path(self.profile["coordination_file"])
        if path.resolve(strict=True) != path:
            raise ValueError("physical profile coordination path changed")
        meta, current = os.fstat(self.file.fileno()), path.lstat()
        if (not stat.S_ISREG(meta.st_mode) or stat.S_ISLNK(current.st_mode) or meta.st_nlink != 1
                or meta.st_uid != os.geteuid() or meta.st_mode & 0o077 or meta.st_size > 16 * 1024 * 1024
                or (current.st_dev, current.st_ino) != self.identity or (meta.st_dev, meta.st_ino) != self.identity):
            raise ValueError("physical profile coordination identity changed")
        self.file.seek(0)
        encoded = self.file.read(16 * 1024 * 1024 + 1)
        marker = json.loads(encoded)
        if marker != {"version": 1, "device": meta.st_dev, "inode": meta.st_ino, "profile": self.profile}:
            raise ValueError("physical profile is unactivated or changed")
        paths = [Path(pool["database"]).parent for pool in self.profile["pools"]]
        paths += [Path(pool[field]) for pool in self.profile["pools"] for field in ("node_state_dir", "chroot_base")]
        if self.profile["public_build"]:
            paths += [Path(self.profile["public_build"][field]) for field in ("root", "registry_root")]
        paths += [Path(cache['root']) for cache in self.profile['host_template_caches']]
        paths += [Path(service['root']) for service in self.profile['service_data']]
        for path in paths:
            metadata = path.lstat()
            public = self.profile['public_build']
            owner = os.geteuid()
            if public is not None:
                for field,owner_field in (('root','workspace_owner_uid'),('registry_root','registry_owner_uid')):
                    if path==Path(public[field]):
                        owner=public[owner_field]
            services = [service for service in self.profile['service_data'] if Path(service['root']) == path]
            if services:
                owner = services[0]['owner_uid']
            if (not stat.S_ISDIR(metadata.st_mode) or metadata.st_uid != owner or metadata.st_mode & 0o077
                    or metadata.st_dev != meta.st_dev or path.resolve(strict=True) != path):
                raise ValueError("physical profile paths must be private on the shared filesystem")
        # The host's cache owns its exclusive lifetime lock. This helper only
        # checks the provisioned original inode; it never takes a second cache
        # lock or creates/repairs a missing one behind the host's authority.
        for cache in self.profile['host_template_caches']:
            lock = Path(cache['root']) / '.cache.lock'
            metadata = lock.lstat()
            if (not stat.S_ISREG(metadata.st_mode) or metadata.st_nlink != 1
                    or metadata.st_uid != os.geteuid() or metadata.st_mode & 0o7777 != 0o600
                    or metadata.st_size != 0 or metadata.st_dev != meta.st_dev
                    or lock.resolve(strict=True) != lock):
                raise ValueError('physical cache lock must retain its exact private provision')
        space = os.statvfs(self.file.fileno())
        if self.inodes * space.f_frsize + len(encoded) > self.profile["filesystem_overhead_bytes"]:
            raise ValueError("physical overhead does not cover block rounding")

    def admit(self, free_bytes):
        self.validate()
        space = os.statvfs(self.file.fileno())
        return free_bytes >= publication_headroom(self.profile) and space.f_favail >= self.inodes

    def close(self):
        if not self.file.closed:
            fcntl.flock(self.file.fileno(), fcntl.LOCK_UN)
            self.file.close()
