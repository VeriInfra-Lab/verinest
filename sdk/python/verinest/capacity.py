"""Single authoritative Python capacity calculator aligned byte-for-byte with Rust.

Re-exported and used by:
  - ``verinest.ops`` (``build_host_config``, ``build_center_config``, validators)
  - ``tools/template_physical_storage.py`` (physical profile envelope/budget checks)
  - ``tests/system/_complete_runtime.py`` (test runtime DTO maintenance profile)

Exact formulas match:
  - Host SQL/WAL/SHM: ``crates/host/controller/service/src/controller/capacity.rs``
    (``sql_rows_base = 141``, ``single_pause_graph().sql_rows = 220``,
    ``max_transaction_inputs = 16``, ``max_transaction_bytes = 131072``,
    no ``controller_internal_inbox`` table).
  - Host metadata envelope: ``crates/host/node/src/storage_envelope.rs``.
  - Center authority + registry metadata: ``crates/center/core/src/model.rs`` and
    ``crates/center/service/src/business/metadata.rs``.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024
MAXIMUM = 2**63 - 1

MIN_OPERATIONS_PER_SANDBOX = 8
MAX_OPERATIONS_PER_SANDBOX = 128
DEFAULT_RETRY_LIMIT = 3
SCALAR_BYTES = 4096
OPTIONS_BYTES = 65536
DEFAULT_MAX_INPUT_BYTES = 4608
DEFAULT_MAX_RECEIPT_BYTES = DEFAULT_MAX_INPUT_BYTES + SCALAR_BYTES  # 8704
DEFAULT_MAX_TRANSACTION_INPUTS = 16
DEFAULT_MAX_TRANSACTION_BYTES = 131072
DEFAULT_MAX_TAIL_INPUTS = 500
DEFAULT_MAX_TAIL_BYTES = 512 * 1024

RESULT_CONFIRMATION_BODY_BYTES = 8192
RENEWAL_CONFIRMATION_BODY_BYTES = 8192
TERMINAL_RESULT_BODY_BYTES = 8192
RETENTION_LANE_BYTES = TERMINAL_RESULT_BODY_BYTES + 1024  # 9216
REQUEST_BODY_BYTES = 4 * OPTIONS_BYTES + 16 * 1024  # 278528
REGISTRY_DEFAULT_CERTIFICATE_BYTES = OPTIONS_BYTES  # 65536
REGISTRY_METADATA_BASE_BYTES = 8192 + 256 * 512  # 139264
DEFAULT_PROTECTED_CONFIG_JSON_BYTES = 16384

HOST_METADATA_BYTES = 768 * MIB
MAX_BLOCK_BYTES = 64 * MIB
LIFECYCLE_16MIB_LIMIT = MAX_BLOCK_BYTES

# Physical storage profile field sets (tools/template_physical_storage.py)
PROFILE_FIELDS = {
    "version",
    "coordination_file",
    "pools",
    "public_build",
    "host_template_caches",
    "service_data",
    "filesystem_overhead_bytes",
    "filesystem_overhead_inodes",
}
POOL_FIELDS = {
    "role",
    "namespace",
    "database",
    "node_state_dir",
    "chroot_base",
    "rootfs_budget_bytes",
    "max_host_slots",
    "kernel_copy_bytes",
    "runtime_copy_bytes",
    "cleanup_reserve_bytes",
    "host_metadata_bytes",
    "host_metadata_inodes",
    "jail_inodes_per_slot",
}
PUBLIC_FIELDS = {
    "workspace_owner_uid",
    "registry_owner_uid",
    "root",
    "registry_root",
    "workspace_bytes",
    "registry_bytes",
    "max_jobs",
    "max_templates",
    "inode_budget",
}
CACHE_FIELDS = {
    "namespace",
    "root",
    "max_entries",
    "max_downloads",
    "max_entry_bytes",
    "artifact_bytes",
    "temporary_bytes",
    "metadata_bytes",
    "inode_budget",
}
SERVICE_FIELDS = {"root", "owner_uid", "peak_bytes", "inode_budget"}


def ceil_mib(value: int) -> int:
    return ((value + MIB - 1) // MIB) * MIB


def positive_int(value: Any) -> int:
    if type(value) is not int or not 0 < value <= MAXIMUM:
        raise ValueError("explicit representable physical budget required")
    return value


def single_pause_graph() -> dict[str, int]:
    """Mirror ``capacity::single_pause_graph()`` in ``crates/host/controller/service``."""
    logical_base = 10
    attempts_base = logical_base * (DEFAULT_RETRY_LIMIT + 1)  # 40
    receipts_base = attempts_base * 2  # 80
    records_base = 11 + logical_base + attempts_base  # 61
    references_base = 2 * attempts_base + 4 + 2  # 86
    policy_copies_base = 3 + 1 + 1 + 1 + 3 * (DEFAULT_RETRY_LIMIT + 1)  # 18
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
    # +1 for fork_snapshot_pin (matches capacity.rs:39, total 141)
    sql_rows_base = 1 + 2 + attempts_base + receipts_base + logical_base + 7 + 1

    logical = logical_base + 6  # 16
    attempts = logical * (DEFAULT_RETRY_LIMIT + 1)  # 64
    receipts = attempts * 2  # 128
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
        ),  # 220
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


def registry_record_bytes(
    max_certificate_bytes: int = REGISTRY_DEFAULT_CERTIFICATE_BYTES,
) -> int:
    """Mirror ``MetadataBudget::record_bytes()`` in ``crates/center/service/src/business/metadata.rs``.

    Equals ``565,248`` when ``max_certificate_bytes == 65,536``.
    """
    return (
        3 * OPTIONS_BYTES
        + int(max_certificate_bytes)
        + REQUEST_BODY_BYTES
        + TERMINAL_RESULT_BODY_BYTES
        + 16 * 1024
    )


def registry_metadata_required_bytes(
    *,
    max_templates_global: int = 2,
    max_certificate_bytes: int = REGISTRY_DEFAULT_CERTIFICATE_BYTES,
    config_json_bytes: int = DEFAULT_PROTECTED_CONFIG_JSON_BYTES,
    cache_cutoffs_len: int = 0,
    private_builds_bytes: int = 0,
    branch_batches_bytes: int = 0,
    checkpoints_bytes: int = 0,
) -> int:
    """Mirror ``RegistryMetadata::required_block_bytes()`` in ``crates/center/service/src/business/metadata.rs``."""
    return (
        int(config_json_bytes)
        + int(cache_cutoffs_len) * 1024
        + int(private_builds_bytes)
        + int(branch_batches_bytes)
        + int(checkpoints_bytes)
        + REGISTRY_METADATA_BASE_BYTES
        + int(max_templates_global) * registry_record_bytes(max_certificate_bytes)
    )


def center_bounds_required_bytes(
    *,
    max_nodes: int = 1,
    max_templates_per_node: int = 2,
    max_sandboxes: int,
    operations_per_sandbox: int,
    max_options_bytes: int = 4096,
    tenants_count: int = 1,
) -> int:
    """Mirror merged ``Bounds::required_block_bytes(tenant_count)`` in ``crates/center/core/src/model.rs``."""
    per_sandbox = (
        max_options_bytes * 8
        + operations_per_sandbox * (8192 + 128)
        + 8192
        + RESULT_CONFIRMATION_BODY_BYTES
        + RENEWAL_CONFIRMATION_BODY_BYTES
        + TERMINAL_RESULT_BODY_BYTES
        + 512
    )
    per_node = 4096 + max_templates_per_node * 512 + max_sandboxes * RETENTION_LANE_BYTES
    return max_sandboxes * per_sandbox + max_nodes * per_node + tenants_count * 1024 + 16384


def center_required_bytes(
    *,
    max_sandboxes: int,
    operations_per_sandbox: int,
    max_options_bytes: int = 4096,
    max_nodes: int = 1,
    max_templates_per_node: int = 2,
    tenants_count: int = 1,
    max_templates_global: int | None = None,
    max_certificate_bytes: int = REGISTRY_DEFAULT_CERTIFICATE_BYTES,
    config_json_bytes: int = DEFAULT_PROTECTED_CONFIG_JSON_BYTES,
    include_registry_metadata: bool = True,
) -> int:
    """Mirror ``BusinessEnvelope<RegistryMetadata>::required_block_bytes()``."""
    bounds_bytes = center_bounds_required_bytes(
        max_nodes=max_nodes,
        max_templates_per_node=max_templates_per_node,
        max_sandboxes=max_sandboxes,
        operations_per_sandbox=operations_per_sandbox,
        max_options_bytes=max_options_bytes,
        tenants_count=tenants_count,
    )
    if not include_registry_metadata:
        return bounds_bytes
    tpl_global = max_templates_per_node if max_templates_global is None else int(max_templates_global)
    meta_bytes = registry_metadata_required_bytes(
        max_templates_global=tpl_global,
        max_certificate_bytes=max_certificate_bytes,
        config_json_bytes=config_json_bytes,
    )
    return bounds_bytes + meta_bytes


def compute_host_metadata_envelope(
    max_active: int,
    max_transfers_per_vm: int,
    *,
    max_live_sandboxes: int | None = None,
    max_identity_bytes: int = 4096,
    max_lease_bytes: int = 1 * MIB,
) -> dict[str, int]:
    """Mirror ``HostMetadataEnvelope::derive()`` in ``crates/host/node/src/storage_envelope.rs``."""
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
    roots = 3 + 4 + 2  # state_dir, .claims, .staging, NODE_STATE_DIRECTORIES(4), BOUNDED_STATE_DIRECTORIES(2)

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
    host_metadata_bytes = max(HOST_METADATA_BYTES, ceil_mib(payload_bytes) + 64 * MIB)
    host_metadata_inodes = max(2048, ((inode_count + 512 + 255) // 256) * 256)
    return {
        "envelope_payload_bytes": payload_bytes,
        "envelope_file_count": file_count,
        "envelope_directory_count": directory_count,
        "envelope_inode_count": inode_count,
        "host_metadata_bytes": host_metadata_bytes,
        "host_metadata_inodes": host_metadata_inodes,
    }


def compute_sqlite_envelope(
    *,
    max_sql_bytes: int,
    max_checkpoint_bytes: int,
    max_tail_bytes: int,
    max_sql_rows: int,
    max_tail_inputs: int,
    checkpoint_scratch_bytes: int,
    page: int = 4096,
) -> dict[str, int]:
    """Mirror SQLite DB/WAL/SHM sizing in ``capacity.rs::prepare_connection``."""
    logical_db = max_sql_bytes + 2 * max_checkpoint_bytes + 2 * max_tail_bytes
    rows_db = max_sql_rows + 2 * max_tail_inputs + 2
    minimum_database = 8 * logical_db + (8 * rows_db + 64) * page
    max_database_bytes = max(4 * GIB, ceil_mib(minimum_database))
    db_pages = max_database_bytes // page
    frame = page + 24
    raw_wal = 32 + db_pages * frame + 65536 + frame
    max_wal_bytes = ceil_mib(raw_wal)
    frames = (max_wal_bytes + frame - 1) // frame
    regions = max(1, (frames + 4061) // 4062)
    max_shm_bytes = ceil_mib(regions * 32768)
    max_online_storage_bytes = (
        max_database_bytes + max_wal_bytes + max_shm_bytes + checkpoint_scratch_bytes
    )
    return {
        "minimum_database_bytes": minimum_database,
        "max_database_bytes": max_database_bytes,
        "max_wal_bytes": max_wal_bytes,
        "max_shm_bytes": max_shm_bytes,
        "max_online_storage_bytes": max_online_storage_bytes,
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
    max_checkpoint_bytes = max(32 * MIB, ceil_mib(needed_checkpoint))
    checkpoint_scratch_bytes = max(64 * MIB, 2 * max_checkpoint_bytes)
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
    max_sql_bytes = max(256 * MIB, ceil_mib(fixed_sql_upper + live_budget * lease))
    max_sql_value_bytes = min(MAX_BLOCK_BYTES, max(16 * MIB, ceil_mib(inbox_sql_bytes)))

    db_env = compute_sqlite_envelope(
        max_sql_bytes=max_sql_bytes,
        max_checkpoint_bytes=max_checkpoint_bytes,
        max_tail_bytes=max_tail_bytes,
        max_sql_rows=max_sql_rows,
        max_tail_inputs=max_tail_inputs,
        checkpoint_scratch_bytes=checkpoint_scratch_bytes,
    )
    cleanup_reserve_bytes = db_env["max_online_storage_bytes"] + host_metadata_bytes
    return {
        "max_input_bytes": max_input_bytes,
        "max_receipt_bytes": max_receipt_bytes,
        "max_transaction_inputs": DEFAULT_MAX_TRANSACTION_INPUTS,
        "max_transaction_bytes": DEFAULT_MAX_TRANSACTION_BYTES,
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
        "max_database_bytes": db_env["max_database_bytes"],
        "max_wal_bytes": db_env["max_wal_bytes"],
        "max_shm_bytes": db_env["max_shm_bytes"],
        "max_online_storage_bytes": db_env["max_online_storage_bytes"],
        "cleanup_reserve_bytes": cleanup_reserve_bytes,
        "sql_lease_bytes": lease,
        "min_single_checkpoint_bytes": min_single_checkpoint,
    }


def physical_envelope_components(profile: dict[str, Any]) -> tuple[list[dict[str, Any]], int]:
    """Validate physical profile allocation components and count their inode peaks."""
    if (
        type(profile) is not dict
        or set(profile) != PROFILE_FIELDS
        or type(profile["version"]) is not int
        or profile["version"] != 1
        or type(profile["pools"]) is not list
        or not 1 <= len(profile["pools"]) <= 2
    ):
        raise ValueError("invalid fixed physical profile")
    parts: list[dict[str, Any]] = [
        {"kind": "filesystem_overhead", "bytes": positive_int(profile["filesystem_overhead_bytes"])}
    ]
    inodes = 1
    roots: list[str] = [profile["coordination_file"]]
    namespaces: set[str] = set()
    roles: list[str] = []
    for pool in profile["pools"]:
        if type(pool) is not dict or set(pool) != POOL_FIELDS:
            raise ValueError("invalid physical pool")
        namespace = pool["namespace"]
        if (
            not isinstance(namespace, str)
            or len(namespace) != 16
            or any(c not in "0123456789abcdef" for c in namespace)
            or namespace in namespaces
        ):
            raise ValueError("physical pool namespace mismatch")
        namespaces.add(namespace)
        roles.append(pool["role"])
        for field in POOL_FIELDS - {"role", "namespace", "database", "node_state_dir", "chroot_base"}:
            positive_int(pool[field])
        if pool["jail_inodes_per_slot"] < 4 or pool["host_metadata_bytes"] > pool["cleanup_reserve_bytes"]:
            raise ValueError("physical pool metadata bound is insufficient")
        roots.extend(pool[field] for field in ("database", "node_state_dir", "chroot_base"))
        parts.extend(
            (
                {"kind": "working_disks", "role": pool["role"], "bytes": pool["rootfs_budget_bytes"]},
                {
                    "kind": "runtime_copies",
                    "role": pool["role"],
                    "bytes": pool["max_host_slots"]
                    * (pool["kernel_copy_bytes"] + pool["runtime_copy_bytes"]),
                },
                {"kind": "cleanup", "role": pool["role"], "bytes": pool["cleanup_reserve_bytes"]},
            )
        )
        inodes += (
            pool["host_metadata_inodes"]
            + pool["max_host_slots"] * pool["jail_inodes_per_slot"]
            + 7
        )
    public = profile["public_build"]
    if sorted(roles) != (["runtime"] if public is None else ["builder", "runtime"]):
        raise ValueError("unsupported physical pool roles")
    if public is not None:
        if type(public) is not dict or set(public) != PUBLIC_FIELDS:
            raise ValueError("invalid physical public build profile")
        if any(
            type(public[name]) is not int or not 0 <= public[name] <= 2**32 - 1
            for name in ("workspace_owner_uid", "registry_owner_uid")
        ):
            raise ValueError("explicit representable public build owner required")
        parts.extend(
            (
                {"kind": "build_workspace", "bytes": positive_int(public["workspace_bytes"])},
                {"kind": "build_registry", "bytes": positive_int(public["registry_bytes"])},
            )
        )
        inodes += positive_int(public["inode_budget"])
        if public["inode_budget"] < 8 + 19 * positive_int(public["max_jobs"]) + 5 * positive_int(
            public["max_templates"]
        ):
            raise ValueError("physical public inode provision is insufficient")
        roots.extend((public["root"], public["registry_root"]))
    caches = profile["host_template_caches"]
    if type(caches) is not list or len(caches) > 2:
        raise ValueError("explicit finite physical host template caches required")
    cache_namespaces: set[str] = set()
    for cache in caches:
        if type(cache) is not dict or set(cache) != CACHE_FIELDS:
            raise ValueError("invalid physical host template cache profile")
        namespace = cache["namespace"]
        if (
            not isinstance(namespace, str)
            or namespace not in namespaces
            or namespace in cache_namespaces
        ):
            raise ValueError("physical cache must name one distinct original pool")
        cache_namespaces.add(namespace)
        for name in CACHE_FIELDS - {"root", "namespace"}:
            positive_int(cache[name])
        if (
            cache["max_downloads"] > cache["max_entries"]
            or cache["max_entry_bytes"] > cache["artifact_bytes"]
            or cache["temporary_bytes"] < cache["max_downloads"] * cache["max_entry_bytes"]
            or cache["metadata_bytes"] < 4096 + cache["max_entries"] * 2 * (64 * 1024 + 4096)
            or cache["inode_budget"] < 4 + 5 * cache["max_entries"] + 5 * cache["max_downloads"]
        ):
            raise ValueError(
                "host template cache omits retained, unknown-download or metadata provision"
            )
        parts.extend(
            {
                "kind": "host_template_cache_" + field,
                "root": cache["root"],
                "bytes": cache[field + "_bytes"],
            }
            for field in ("artifact", "metadata")
        )
        inodes += cache["inode_budget"]
        roots.append(cache["root"])
    services = profile["service_data"]
    if type(services) is not list or len(services) > 8:
        raise ValueError("explicit finite physical service data required")
    for service in services:
        if (
            type(service) is not dict
            or set(service) not in (SERVICE_FIELDS, SERVICE_FIELDS | {"on_demand_capture"})
            or type(service["owner_uid"]) is not int
            or not 0 <= service["owner_uid"] <= 2**32 - 1
        ):
            raise ValueError("invalid fixed physical service data owner or fields")
        size = positive_int(service["peak_bytes"])
        if "on_demand_capture" in service:
            jail = Path(profile["pools"][0]["chroot_base"])
            if (
                service["on_demand_capture"] is not True
                or len(profile["pools"]) != 1
                or service["owner_uid"] != 0
                or jail.name != "v"
                or service["root"] != str(jail.with_name("s"))
            ):
                raise ValueError("on-demand capture requires the single runtime snapshot root")
        else:
            parts.append({"kind": "service_data", "root": service["root"], "bytes": size})
        inodes += positive_int(service["inode_budget"])
        roots.append(service["root"])
    paths: list[Path] = []
    for value in roots:
        if (
            not isinstance(value, str)
            or not value.startswith("/")
            or "\0" in value
            or any(p in ("", ".", "..") for p in value.split("/")[1:])
        ):
            raise ValueError("absolute canonical physical profile path required")
        path = Path(value)
        if path == Path("/") or any(
            path == other or path in other.parents or other in path.parents for other in paths
        ):
            raise ValueError("physical allocation roots overlap")
        paths.append(path)
    return parts, inodes


def physical_new_work_headroom(profile: dict[str, Any]) -> int:
    largest = 0
    for pool in profile["pools"]:
        largest = max(largest, pool["kernel_copy_bytes"] + pool["runtime_copy_bytes"])
    for cache in profile["host_template_caches"]:
        largest = max(largest, cache["metadata_bytes"])
    return largest


def physical_envelope_breakdown(profile: dict[str, Any]) -> tuple[list[dict[str, Any]], int]:
    parts, inodes = physical_envelope_components(profile)
    peak = sum(item["bytes"] for item in parts)
    if (
        peak + physical_new_work_headroom(profile) > MAXIMUM
        or 2 * positive_int(profile["filesystem_overhead_inodes"]) > MAXIMUM
        or profile["filesystem_overhead_inodes"] < inodes
    ):
        raise ValueError("physical envelope overflow or insufficient inode provision")
    return parts, profile["filesystem_overhead_inodes"]


def physical_envelope(profile: dict[str, Any]) -> tuple[int, int]:
    parts, inodes = physical_envelope_breakdown(profile)
    return sum(item["bytes"] for item in parts), inodes


def physical_activation_budget(profile: dict[str, Any]) -> dict[str, Any]:
    parts, inodes = physical_envelope_breakdown(profile)
    peak = sum(item["bytes"] for item in parts)
    headroom = physical_new_work_headroom(profile)
    return {
        "parts": parts,
        "peak_bytes": peak,
        "headroom_bytes": headroom,
        "required_bytes": peak + headroom,
        "required_inodes": 2 * inodes,
    }
