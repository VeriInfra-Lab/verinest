"""Unit tests covering Wave 1 Slice S4: scaling, bind-mount alignment, Contract C3, SDK, and template import."""

from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

_SDK_ROOT = Path(__file__).resolve().parents[1]
if str(_SDK_ROOT) not in sys.path:
    sys.path.insert(0, str(_SDK_ROOT))

from verinest.cli import _collect_init_kwargs, build_parser
from verinest.client import VeriNestClient
from verinest.ops import (
    DEFAULT_MAX_TEMPLATE_SIZE_GIB,
    DEFAULT_MAX_TIMEOUT_SECS,
    DEFAULT_OPERATIONS_PER_SANDBOX,
    DEFAULT_RESULT_RETENTION_MS,
    GIB,
    MAX_BLOCK_BYTES,
    MAX_MAX_TEMPLATES,
    MIB,
    MIN_MAX_TEMPLATES,
    OpsError,
    ShortPathAlias,
    build_center_config,
    build_host_config,
    center_bounds_required_bytes,
    center_required_bytes,
    compute_host_capacity_budget,
    host_inbox_required_bytes,
    import_template_tar,
    init_deployment,
    validate_center_config,
    validate_host_config,
)
from verinest.protocol import (
    HttpTransport,
    RetryConfig,
    SessionStatus,
    VeriNestConflictError,
    encode_connect_frame,
)


def _exec_ok_stream(stdout: bytes = b"ok\n") -> bytes:
    import base64

    return encode_connect_frame(
        {"event": {"start": {"pid": 7}}}
    ) + encode_connect_frame(
        {"event": {"data": {"stdout": base64.b64encode(stdout).decode("ascii")}}}
    ) + encode_connect_frame(
        {"event": {"end": {"exitCode": 0, "exited": True}}}
    )


class S4OpsScalingTests(unittest.TestCase):
    def test_center_required_bytes_matches_contract_c3_exact_arithmetic(self):
        # Exact numbers posted by @s3-center-guest in Contract C3 (#6).
        c64_1024 = center_required_bytes(
            max_nodes=1,
            max_templates_per_node=16,
            max_sandboxes=64,
            operations_per_sandbox=32,
            max_options_bytes=1024,
            tenants_count=1,
        )
        self.assertEqual(
            center_bounds_required_bytes(
                max_nodes=1,
                max_templates_per_node=16,
                max_sandboxes=64,
                operations_per_sandbox=32,
                max_options_bytes=1024,
            ),
            20_303_872,
        )
        self.assertEqual(c64_1024, 20_313_088)
        self.assertLess(c64_1024, MAX_BLOCK_BYTES)

        c64_4096 = center_required_bytes(
            max_nodes=1,
            max_templates_per_node=16,
            max_sandboxes=64,
            operations_per_sandbox=32,
            max_options_bytes=4096,
            tenants_count=1,
        )
        self.assertEqual(c64_4096, 21_885_952)
        self.assertLess(c64_4096, MAX_BLOCK_BYTES)
        self.assertLess(
            host_inbox_required_bytes(
                max_sessions=64,
                max_operations_per_session=32,
                max_options_bytes=4096,
            ),
            MAX_BLOCK_BYTES,
        )

    def test_healthy_defaults_and_adaptive_max_options_bytes(self):
        self.assertEqual(DEFAULT_OPERATIONS_PER_SANDBOX, 32)
        self.assertEqual(DEFAULT_RESULT_RETENTION_MS, 15_000)
        self.assertEqual(DEFAULT_MAX_TIMEOUT_SECS, 3600)
        self.assertEqual(DEFAULT_MAX_TEMPLATE_SIZE_GIB, 12)
        self.assertEqual((MIN_MAX_TEMPLATES, MAX_MAX_TEMPLATES), (2, 256))

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-def-") as tmp:
            root = Path(tmp)
            snap = root / "snap"
            host_cfg = build_host_config(
                state_dir=root / "st",
                capture_layout_parent=root / "cap",
                deployment_id="dep-s4",
                center_id="ctr-s4",
                max_active=8,
                template_snapshot_dir=snap,
            )
            center_cfg = build_center_config(
                state_dir=root / "st",
                host_config=host_cfg,
                api_key="a" * 32,
                redis_password="b" * 32,
            )
            # retention_slots = max(8 * 4, 64) = 64
            self.assertEqual(host_cfg["inbox"]["max_sessions"], 64)
            self.assertEqual(host_cfg["native"]["prewarm_pool_size"], 8)
            self.assertEqual(host_cfg["native"]["max_timeout_secs"], 3600)
            self.assertEqual(host_cfg["inbox"]["max_operations_per_session"], 32)
            self.assertEqual(host_cfg["inbox"]["max_options_bytes"], 4096)
            self.assertEqual(host_cfg["template_cache"]["max_entry_bytes"], 12 * GIB)
            self.assertEqual(center_cfg["bounds"]["result_retention_ms"], 15_000)
            self.assertEqual(center_cfg["bounds"]["max_sandboxes"], 64)
            self.assertEqual(center_cfg["bounds"]["max_templates_per_node"], 2)
            self.assertEqual(center_cfg["request_admission"]["control_reserve"], 64)
            self.assertEqual(center_cfg["request_admission"]["max_pending_requests"], 320)

            # allow_non_loopback_bind accepted by validate_center_config (S3 alignment)
            center_non_loop = json.loads(json.dumps(center_cfg))
            center_non_loop["allow_non_loopback_bind"] = True
            validate_center_config(center_non_loop)

            # When inbox_sessions > 64, default max_options_bytes adapts down to 1024
            host_large = build_host_config(
                state_dir=root / "st-lg",
                capture_layout_parent=root / "cap-lg",
                deployment_id="dep-s4",
                center_id="ctr-s4",
                max_active=32,
                template_snapshot_dir=snap,
            )
            self.assertGreater(host_large["inbox"]["max_sessions"], 64)
            self.assertEqual(host_large["inbox"]["max_options_bytes"], 1024)
            self.assertEqual(host_large["native"]["prewarm_pool_size"], 32)

            # prewarm_pool_size default capped at 64 even when max_active > 64, while explicit up to 256 allowed
            host_cap = build_host_config(
                state_dir=root / "st-cap",
                capture_layout_parent=root / "cap-cap",
                deployment_id="dep-s4",
                center_id="ctr-s4",
                max_active=100,
                retention_slots=100,
                operations_per_sandbox=16,
                template_snapshot_dir=snap,
            )
            self.assertEqual(host_cap["native"]["prewarm_pool_size"], 64)
            host_explicit_256 = build_host_config(
                state_dir=root / "st-256",
                capture_layout_parent=root / "cap-256",
                deployment_id="dep-s4",
                center_id="ctr-s4",
                max_active=100,
                retention_slots=100,
                operations_per_sandbox=16,
                template_snapshot_dir=snap,
                prewarm_pool_size=256,
            )
            self.assertEqual(host_explicit_256["native"]["prewarm_pool_size"], 256)

            # Relaxed default_timeout_secs validation (1..=max_lifetime_secs)
            relaxed = json.loads(json.dumps(host_cfg))
            relaxed["native"]["default_timeout_secs"] = 600
            validate_host_config(relaxed)
            relaxed["native"]["default_timeout_secs"] = 0
            with self.assertRaises(OpsError):
                validate_host_config(relaxed)

    def test_max_templates_and_new_sizing_flags_wire_into_both_configs(self):
        parser = build_parser()
        args = parser.parse_args(
            [
                "init",
                "--max-templates",
                "16",
                "--max-template-size-gib",
                "14",
                "--max-vm-memory-mib",
                "8192",
                "--max-vm-disk-gib",
                "20",
                "--rootfs-budget-gib",
                "64",
                "--material-quota-gib",
                "128",
            ]
        )
        kw = _collect_init_kwargs(args)
        self.assertEqual(kw["max_templates"], 16)
        self.assertEqual(kw["max_template_size_gib"], 14)
        self.assertEqual(kw["max_vm_memory_mib"], 8192)
        self.assertEqual(kw["max_vm_disk_gib"], 20)
        self.assertEqual(kw["rootfs_budget_gib"], 64)
        self.assertEqual(kw["material_quota_gib"], 128)

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-flags-") as tmp:
            root = Path(tmp)
            host_cfg = build_host_config(
                state_dir=root / "st",
                capture_layout_parent=root / "cap",
                deployment_id="dep-1",
                center_id="ctr-1",
                max_active=2,
                retention_slots=4,
                max_templates=16,
                max_template_size_gib=14,
                max_vm_memory_mib=8192,
                max_vm_disk_gib=20,
                rootfs_budget_gib=64,
                material_quota_gib=128,
            )
            center_cfg = build_center_config(
                state_dir=root / "st",
                host_config=host_cfg,
                api_key="a" * 32,
                redis_password="b" * 32,
                max_templates=16,
            )
            tc = host_cfg["template_cache"]
            self.assertEqual(tc["max_entries"], 16)
            self.assertEqual(tc["max_entry_bytes"], 14 * GIB)
            self.assertEqual(tc["artifact_bytes"], 16 * 14 * GIB)
            self.assertEqual(center_cfg["bounds"]["max_templates_per_node"], 16)
            self.assertEqual(center_cfg["template_registry"]["max_templates_global"], 16)
            self.assertEqual(host_cfg["capture"]["memory_copy_bytes"], (8192 + 512) * MIB)
            self.assertEqual(host_cfg["capture"]["disk_copy_bytes"], 20 * GIB)
            self.assertEqual(host_cfg["native"]["max_disk_bytes_per_tenant"], 64 * GIB)
            self.assertEqual(host_cfg["capture"]["material_project"]["hard_bytes"], 128 * GIB)
            validate_host_config(host_cfg)
            validate_center_config(center_cfg)

            for bad_tpl in (1, 257, True):
                with self.assertRaises(ValueError):
                    build_host_config(
                        state_dir=root / "bad",
                        capture_layout_parent=root / "cap-bad",
                        deployment_id="dep-1",
                        center_id="ctr-1",
                        max_templates=bad_tpl,
                    )

    def test_artifact_source_max_connections_covers_template_cache_max_downloads(self):
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-art-") as tmp:
            root = Path(tmp)
            for max_tpl in (None, 16, 256):
                with self.subTest(max_templates=max_tpl):
                    label = "default" if max_tpl is None else str(max_tpl)
                    host_cfg = build_host_config(
                        state_dir=root / f"st-{label}",
                        capture_layout_parent=root / f"cap-{label}",
                        deployment_id="dep-art",
                        center_id="ctr-art",
                        max_active=2,
                        retention_slots=4,
                        max_templates=max_tpl,
                    )
                    center_cfg = build_center_config(
                        state_dir=root / f"st-{label}",
                        host_config=host_cfg,
                        api_key="a" * 32,
                        redis_password="b" * 32,
                        max_templates=max_tpl,
                    )
                    max_dl = host_cfg["template_cache"]["max_downloads"]
                    self.assertGreaterEqual(host_cfg["artifact_source"]["max_connections"], max_dl)
                    self.assertLessEqual(host_cfg["artifact_source"]["max_connections"], 8192)
                    self.assertGreaterEqual(center_cfg["artifact_service"]["max_connections"], max_dl)
                    validate_host_config(host_cfg)
                    validate_center_config(center_cfg)

                    # Lowering artifact_source.max_connections below max_downloads must fail closed.
                    bad = json.loads(json.dumps(host_cfg))
                    bad["artifact_source"]["max_connections"] = max_dl - 1
                    with self.assertRaisesRegex(OpsError, "artifact_source.max_connections"):
                        validate_host_config(bad)

    def test_capacity_budget_tight_defaults_for_slots_16_and_66_keep_rust_parity(self):
        from tools.template_physical_storage import activation_budget

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-cap-") as tmp:
            root = Path(tmp)
            for slots, ret, ops, old_activation_gib in (
                (16, 64, 32, 318.7),
                (66, 72, 32, 416.9),
            ):
                with self.subTest(slots=slots, ret=ret, ops=ops):
                    host_cfg = build_host_config(
                        state_dir=root / f"st-{slots}",
                        capture_layout_parent=root / f"cap-{slots}",
                        deployment_id="dep-cap",
                        center_id="ctr-cap",
                        max_active=slots,
                        retention_slots=ret,
                        operations_per_sandbox=ops,
                    )
                    validate_host_config(host_cfg)
                    maint = host_cfg["native"]["maintenance"]
                    cap = maint["capacity"]
                    self.assertEqual(maint["max_input_bytes"], 4608)
                    self.assertEqual(cap["max_receipt_bytes"], 8704)
                    self.assertEqual(maint["max_tail_inputs"], 500)
                    self.assertEqual(maint["max_tail_bytes"], 512 * 1024)
                    self.assertGreaterEqual(maint["max_tail_inputs"], maint["prune_batch_rows"])
                    phys = host_cfg["native"]["bounded_host"]["physical_storage"]
                    ab = activation_budget(phys)
                    # Strictly smaller than legacy 8192/16384/1000/4MiB sizing (~50 GiB saved at 16/64/32, ~58 GiB at 66/72/32)
                    self.assertLess(ab["required_bytes"] / GIB, old_activation_gib - 40.0)
                    # Exact Rust minimum_database / wal / shm parity checked fail-closed by validate_host_config
                    bad_db = json.loads(json.dumps(host_cfg))
                    bad_db["native"]["maintenance"]["capacity"]["max_database_bytes"] -= 1 * MIB
                    with self.assertRaisesRegex(OpsError, "max_database_bytes"):
                        validate_host_config(bad_db)
                    bad_wal = json.loads(json.dumps(host_cfg))
                    bad_wal["native"]["maintenance"]["capacity"]["max_wal_bytes"] -= 1 * MIB
                    with self.assertRaisesRegex(OpsError, "max_wal_bytes"):
                        validate_host_config(bad_wal)
                    bad_input = json.loads(json.dumps(host_cfg))
                    bad_input["native"]["maintenance"]["max_input_bytes"] = 4096
                    with self.assertRaisesRegex(OpsError, "max_input_bytes"):
                        validate_host_config(bad_input)

    def test_max_sql_value_bytes_and_material_inodes_scale_dynamically(self):
        # Small config -> 16 MiB floor; large inbox (>16 MiB) -> scales dynamically up to 64 MiB.
        small = compute_host_capacity_budget(8, 2, 4)
        self.assertEqual(small["max_sql_value_bytes"], 16 * MIB)
        large = compute_host_capacity_budget(32, 64, 64, max_options_bytes=4096)
        self.assertGreater(large["max_sql_value_bytes"], 16 * MIB)
        self.assertLessEqual(large["max_sql_value_bytes"], MAX_BLOCK_BYTES)
        self.assertGreaterEqual(large["max_sql_value_bytes"], large["inbox_sql_bytes"])

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-ino-") as tmp:
            root = Path(tmp)
            cfg_big = build_host_config(
                state_dir=root / "big",
                capture_layout_parent=root / "cap-big",
                deployment_id="dep-1",
                center_id="ctr-1",
                max_active=64,
                retention_slots=128,
                operations_per_sandbox=32,
                max_options_bytes=1024,
            )
            self.assertGreater(cfg_big["capture"]["material_project"]["hard_inodes"], 4096)
            self.assertEqual(
                cfg_big["capture"]["material_project"]["hard_inodes"],
                128 * 64 + 64 * 32,
            )
            self.assertGreater(
                cfg_big["native"]["maintenance"]["capacity"]["max_sql_value_bytes"],
                16 * MIB,
            )
            validate_host_config(cfg_big)

    def test_bind_mount_places_capture_bootstrap_cache_and_snapshot_under_same_mount(self):
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-bm-") as tmp:
            root = Path(tmp)
            tpl = root / "tpl"
            tpl.mkdir()
            (tpl / "kernel").write_bytes(b"k" * 2048)
            (tpl / "rootfs.ext4").write_bytes(b"r" * 4096)
            alias_dir = root / "vn" / "abcd"
            alias_dir.mkdir(parents=True)
            fake_alias = ShortPathAlias(
                alias_path=alias_dir,
                target_path=root / "st" / "host" / "x",
                mode="bind_mount",
            )
            from verinest.ops import validate_sun_path as _real_validate_sun_path

            raw_capture_v = root / "st" / "host" / "capture" / "v"

            def _fake_validate_sun_path(path, **kw):
                if Path(path) == raw_capture_v:
                    return mock.MagicMock(valid=False, encoded_bytes=120)
                return _real_validate_sun_path(path, **kw)

            with (
                mock.patch("verinest.ops.validate_sun_path", side_effect=_fake_validate_sun_path),
                mock.patch("verinest.ops.allocate_short_alias", return_value=fake_alias),
            ):
                meta = init_deployment(
                    root / "st",
                    template_dir=tpl,
                    firecracker=Path("/usr/bin/firecracker"),
                    prewarm_template=True,
                )
            host_cfg = json.loads(Path(meta["host_config"]).read_text(encoding="utf-8"))
            mount_root = alias_dir
            for label, raw_path in (
                ("capture", host_cfg["capture"]["layout_parent"]),
                ("kernel", host_cfg["native"]["kernel"]),
                ("rootfs", host_cfg["native"]["rootfs"]),
                ("template_cache", host_cfg["template_cache"]["root"]),
                ("template_snapshot", host_cfg["native"]["template_snapshot_dir"]),
            ):
                with self.subTest(path=label):
                    self.assertTrue(
                        Path(raw_path).is_relative_to(mount_root),
                        f"{label}={raw_path} is not under bind-mount root {mount_root}",
                    )
            self.assertTrue((Path(host_cfg["template_cache"]["root"]) / ".cache.lock").is_file())


class S4SdkContractTests(unittest.TestCase):
    def test_pool_size_retry_defaults_timeouts_and_context_manager(self):
        transport = HttpTransport("http://127.0.0.1:3000")
        self.assertEqual(transport._max_pool_size, 128)
        self.assertEqual(transport.retry_config, RetryConfig(max_retries=8, base_delay_s=0.1, max_delay_s=10.0, jitter=0.1))

        with VeriNestClient("http://127.0.0.1:3000", "k" * 32) as client:
            self.assertEqual(client.timeout, 30.0)
            self.assertEqual(client.exec_timeout, 300.0)
            self.assertEqual(client.default_poll_timeout, 300.0)
            self.assertEqual(client.transport._max_pool_size, 128)
            with mock.patch.object(client.transport, "close", wraps=client.transport.close) as close_spy:
                client.close()
                close_spy.assert_called_once()

    def test_exec_socket_timeout_adds_ten_seconds(self):
        client = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        sb = client.create.__func__  # unused; instantiate directly
        from verinest.client import Sandbox

        box = Sandbox(client, sandbox_id="sb-1", envd_access_token="tok", phase="running", current_version=1)
        captured: dict[str, object] = {}

        def fake_raw(method, path, **kw):
            captured["timeout"] = kw["timeout"]
            captured["hdr"] = kw["headers"].get("Connect-Timeout-Ms")
            return 200, {}, _exec_ok_stream(b"hi\n")

        with mock.patch.object(client.transport, "request_raw", side_effect=fake_raw):
            res = box.exec("echo hi", timeout=45.0)
        self.assertEqual(res.stdout, "hi\n")
        self.assertEqual(captured["timeout"], 55.0)
        self.assertEqual(captured["hdr"], "45000")

        with mock.patch.object(client.transport, "request_raw", side_effect=fake_raw):
            box.exec("echo default")
        self.assertEqual(captured["timeout"], 310.0)
        self.assertEqual(captured["hdr"], "300000")

    def test_create_prefers_lifecycle_when_digest_and_resources_supplied(self):
        client = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        with mock.patch.object(client, "create_lifecycle", return_value="lc-sb") as lc_mock:
            out = client.create(
                template="base-r1",
                template_digest=[1] * 32,
                resources={"instances": 1, "cpu": 1, "memory_bytes": 512 * MIB, "disk_bytes": GIB},
                env_vars={"A": "1"},
            )
        self.assertEqual(out, "lc-sb")
        lc_mock.assert_called_once()
        params = lc_mock.call_args.args[0]
        self.assertEqual(params["template_revision"], "base-r1")
        self.assertEqual(params["template_digest"], [1] * 32)

    def test_409_sequence_window_and_auto_pause_retry_once(self):
        client = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        calls = {"create": 0, "window": 0}

        def fake_req_window():
            calls["window"] += 1
            return calls["window"]

        def fake_json(method, path, **kw):
            if path.endswith("/create"):
                calls["create"] += 1
                if calls["create"] == 1:
                    raise VeriNestConflictError(
                        "HTTP 409",
                        status_code=409,
                        reason="stale_window",
                        body={"message": "sequence window expired"},
                    )
                return 202, {}, {
                    "session": "sb-99",
                    "key": {"deployment": "d", "owner": "1", "window": 2, "sequence": 1},
                    "accepted_version": 1,
                }
            raise AssertionError(f"unexpected {method} {path}")

        with (
            mock.patch.object(client, "request_window", side_effect=fake_req_window),
            mock.patch.object(client.transport, "request_json", side_effect=fake_json),
        ):
            sb = client.create_lifecycle({"template_revision": "base-r1"}, wait_ready=False)
        self.assertEqual(sb.sandbox_id, "sb-99")
        self.assertEqual(calls["create"], 2)
        self.assertEqual(calls["window"], 2)

        # Auto-pause / version conflict retries once when expected_version is None.
        pcalls = {"unload": 0, "status": 0}

        def fake_pause_json(method, path, **kw):
            if path.endswith("/unload"):
                pcalls["unload"] += 1
                if pcalls["unload"] == 1:
                    raise VeriNestConflictError(
                        "HTTP 409",
                        status_code=409,
                        reason="auto_pause",
                        body={"message": "sandbox auto_pause in progress"},
                    )
                self.assertEqual(kw["json_body"]["expected_version"], 5)
                return 202, {}, {
                    "session": "sb-99",
                    "key": {"deployment": "d", "owner": "1", "window": 3, "sequence": 1},
                    "accepted_version": 6,
                }
            raise AssertionError(f"unexpected {method} {path}")

        def fake_status(sid, **kw):
            pcalls["status"] += 1
            ver = 4 if pcalls["status"] == 1 else 5
            return SessionStatus.from_dict(
                {
                    "session": sid,
                    "operation": {"deployment": "d", "owner": "1", "window": 2, "sequence": 1},
                    "current_version": ver,
                    "phase": "running",
                    "auto_resume": True,
                }
            )

        with (
            mock.patch.object(client, "request_window", return_value=3),
            mock.patch.object(client, "status", side_effect=fake_status),
            mock.patch.object(client.transport, "request_json", side_effect=fake_pause_json),
        ):
            view = client.pause("sb-99", wait=False)
        self.assertEqual(view.current_version, 6)
        self.assertEqual(pcalls["unload"], 2)

    def test_altered_replay_409_never_retries_even_with_expected_version_none(self):
        client = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        status_v = SessionStatus.from_dict(
            {
                "session": "sb-99",
                "operation": {"deployment": "d", "owner": "1", "window": 1, "sequence": 1},
                "current_version": 2,
                "phase": "running",
            }
        )
        for op_name, call in (
            ("create", lambda: client.create_lifecycle({"template_revision": "base-r1"}, wait_ready=False)),
            ("pause", lambda: client.pause("sb-99", expected_version=None, wait=False)),
            ("resume", lambda: client.resume("sb-99", expected_version=None, wait=False)),
            ("fork", lambda: client.fork("sb-99", expected_parent_version=None, wait=False)),
            ("destroy", lambda: client.destroy("sb-99", expected_version=None, wait=False)),
        ):
            with self.subTest(op=op_name):
                attempts = {"n": 0}

                def fail_altered(method, path, **kw):
                    attempts["n"] += 1
                    raise VeriNestConflictError(
                        "HTTP 409",
                        status_code=409,
                        reason="altered_replay",
                        body={"message": "altered window replay payload mismatch"},
                    )

                with (
                    mock.patch.object(client, "request_window", return_value=1),
                    mock.patch.object(client, "status", return_value=status_v),
                    mock.patch.object(client.transport, "request_json", side_effect=fail_altered),
                ):
                    with self.assertRaises(VeriNestConflictError):
                        call()
                self.assertEqual(attempts["n"], 1)

    def test_generic_409_refreshes_rotated_window_with_explicit_version_and_stops_when_unchanged(self):
        # 1. Generic empty-body HTTP 409 (matches real sandproof-center DecisionError::Stale)
        #    with rotated server window retries ONCE using the fresh window and SAME expected_version.
        client = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        client.window_manager.set_window(1)
        submitted: list[dict[str, int]] = []

        def fake_req_window() -> int:
            client.window_manager.set_window(2)
            return 2

        def fake_resume(method, path, **kw):
            submitted.append(dict(kw["json_body"]))
            if len(submitted) == 1:
                raise VeriNestConflictError(
                    "HTTP 409 for POST /sandproof/lifecycle/sessions/sb-2/resume (Conflict)",
                    status_code=409,
                    reason=None,
                    body={"code": 409, "message": "Conflict"},
                )
            return 202, {}, {
                "session": "sb-2",
                "key": {"deployment": "d", "owner": "1", "window": 2, "sequence": 1},
                "accepted_version": 4,
            }

        with (
            mock.patch.object(client, "request_window", side_effect=fake_req_window) as rw_spy,
            mock.patch.object(client.transport, "request_json", side_effect=fake_resume),
        ):
            sb = client.resume("sb-2", expected_version=3, wait=False)
        self.assertEqual(sb.current_version, 4)
        self.assertEqual(rw_spy.call_count, 1)
        self.assertEqual(
            submitted,
            [
                {"window": 1, "sequence": 1, "expected_version": 3},
                {"window": 2, "sequence": 1, "expected_version": 3},
            ],
        )

        # 2. Same window + explicit expected_version -> MUST re-raise without retrying.
        client2 = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        client2.window_manager.set_window(5)
        attempts = {"n": 0}

        def fail_generic(method, path, **kw):
            attempts["n"] += 1
            raise VeriNestConflictError(
                "HTTP 409 (Conflict)",
                status_code=409,
                reason=None,
                body={"code": 409, "message": "Conflict"},
            )

        with (
            mock.patch.object(client2, "request_window", return_value=5),
            mock.patch.object(client2.transport, "request_json", side_effect=fail_generic),
        ):
            with self.assertRaises(VeriNestConflictError):
                client2.resume("sb-2", expected_version=3, wait=False)
        self.assertEqual(attempts["n"], 1)

        # 3. Same window + expected_version=None: retries ONCE only if status.current_version changed.
        client3 = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        client3.window_manager.set_window(5)
        status_seq = iter([2, 3])
        seen_versions: list[int] = []

        def fake_status_adv(sid, **kw):
            return SessionStatus.from_dict(
                {
                    "session": sid,
                    "operation": {"deployment": "d", "owner": "1", "window": 5, "sequence": 1},
                    "current_version": next(status_seq),
                    "phase": "unloaded",
                }
            )

        def fake_resume_adv(method, path, **kw):
            seen_versions.append(kw["json_body"]["expected_version"])
            if len(seen_versions) == 1:
                raise VeriNestConflictError(
                    "HTTP 409 (Conflict)",
                    status_code=409,
                    reason=None,
                    body={"code": 409, "message": "Conflict"},
                )
            return 202, {}, {
                "session": "sb-3",
                "key": {"deployment": "d", "owner": "1", "window": 5, "sequence": 2},
                "accepted_version": 4,
            }

        with (
            mock.patch.object(client3, "request_window", return_value=5),
            mock.patch.object(client3, "status", side_effect=fake_status_adv),
            mock.patch.object(client3.transport, "request_json", side_effect=fake_resume_adv),
        ):
            sb3 = client3.resume("sb-3", expected_version=None, wait=False)
        self.assertEqual(sb3.current_version, 4)
        self.assertEqual(seen_versions, [2, 3])

    def test_public_session_view_auto_resume_preserved_on_connect(self):
        # Default False when omitted
        v_default = SessionStatus.from_dict(
            {
                "session": "sb-1",
                "operation": {"deployment": "d", "owner": "1", "window": 1, "sequence": 1},
                "current_version": 1,
                "phase": "running",
            }
        )
        self.assertFalse(v_default.auto_resume)
        self.assertIn("auto_resume", v_default.to_dict())

        # True propagated on connect() for both running and unloaded (404 detail) paths
        v_true = SessionStatus.from_dict(
            {
                "session": "sb-2",
                "operation": {"deployment": "d", "owner": "1", "window": 1, "sequence": 2},
                "current_version": 2,
                "phase": "unloaded",
                "auto_resume": True,
            }
        )
        client = VeriNestClient("http://127.0.0.1:3000", "k" * 32)
        from verinest.protocol import VeriNestNotFoundError

        with (
            mock.patch.object(client, "get_detail", side_effect=VeriNestNotFoundError("gone", status_code=404)),
            mock.patch.object(client, "status", return_value=v_true),
        ):
            sb_unloaded = client.connect("sb-2")
        self.assertTrue(sb_unloaded.auto_resume)
        self.assertEqual(sb_unloaded.phase, "unloaded")

        with (
            mock.patch.object(client, "get_detail", return_value={"sandboxID": "sb-2", "state": "running"}),
            mock.patch.object(client, "status", return_value=v_true),
        ):
            sb_running = client.connect("sb-2")
        self.assertTrue(sb_running.auto_resume)


class S4TemplateImportTests(unittest.TestCase):
    @staticmethod
    def _make_layer(files: dict[str, bytes]) -> bytes:
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as tf:
            for name, data in files.items():
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mode = 0o644
                tf.addfile(info, io.BytesIO(data))
        return buf.getvalue()

    def test_import_docker_and_oci_tars_and_reject_remote_url_by_default(self):
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-s4-imp-") as tmp:
            root = Path(tmp)
            # 1. Remote URL rejected unless allow_remote_url=True
            with self.assertRaises(OpsError):
                import_template_tar("https://example.com/image.tar", root / "remote-out")

            # 2. Docker save tar
            layer = self._make_layer({"etc/hello.txt": b"hello docker\n"})
            cfg = json.dumps({"config": {"User": "root", "WorkingDir": "/app", "Env": ["FOO=bar"], "Cmd": ["/bin/sh"]}}).encode()
            docker_tar = root / "docker.tar"
            with tarfile.open(docker_tar, "w") as tf:
                for name, data in (
                    ("manifest.json", json.dumps([{"Config": "cfg.json", "Layers": ["layer1/layer.tar"]}]).encode()),
                    ("cfg.json", cfg),
                    ("layer1/layer.tar", layer),
                ):
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    tf.addfile(info, io.BytesIO(data))
            out_docker = root / "out-docker"
            res_d = import_template_tar(docker_tar, out_docker, name="demo-docker")
            self.assertEqual(res_d["format"], "docker")
            self.assertEqual((out_docker / "rootfs/etc/hello.txt").read_bytes(), b"hello docker\n")
            self.assertEqual(res_d["startup"]["env_vars"], {"FOO": "bar"})
            self.assertEqual(res_d["startup"]["workdir"], "/app")

            # 3. OCI image layout tar
            oci_layer = self._make_layer({"etc/oci.txt": b"hello oci\n"})
            l_sha = hashlib.sha256(oci_layer).hexdigest()
            c_sha = hashlib.sha256(cfg).hexdigest()
            manifest = json.dumps(
                {
                    "schemaVersion": 2,
                    "config": {"digest": f"sha256:{c_sha}", "size": len(cfg)},
                    "layers": [{"digest": f"sha256:{l_sha}", "size": len(oci_layer)}],
                }
            ).encode()
            m_sha = hashlib.sha256(manifest).hexdigest()
            oci_tar = root / "oci.tar"
            with tarfile.open(oci_tar, "w") as tf:
                for name, data in (
                    ("oci-layout", json.dumps({"imageLayoutVersion": "1.0.0"}).encode()),
                    ("index.json", json.dumps({"schemaVersion": 2, "manifests": [{"digest": f"sha256:{m_sha}"}]}).encode()),
                    (f"blobs/sha256/{m_sha}", manifest),
                    (f"blobs/sha256/{c_sha}", cfg),
                    (f"blobs/sha256/{l_sha}", oci_layer),
                ):
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    tf.addfile(info, io.BytesIO(data))
            out_oci = root / "out-oci"
            res_o = import_template_tar(oci_tar, out_oci, name="demo-oci")
            self.assertEqual(res_o["format"], "oci")
            self.assertEqual((out_oci / "rootfs/etc/oci.txt").read_bytes(), b"hello oci\n")

            # 4. Path traversal rejected
            evil_tar = root / "evil.tar"
            with tarfile.open(evil_tar, "w") as tf:
                info = tarfile.TarInfo("../escape")
                data = b"nope"
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            with self.assertRaises(OpsError):
                import_template_tar(evil_tar, root / "out-evil")

            # 5. Symlink ancestor escape (write & whiteout) MUST fail closed without touching outside dir
            outside = root / "outside"
            outside.mkdir()
            victim = outside / "victim"
            victim.write_bytes(b"precious")

            def _make_docker_tar(tar_path: Path, layer_bytes: bytes) -> None:
                with tarfile.open(tar_path, "w") as tf:
                    for name, data in (
                        ("manifest.json", json.dumps([{"Config": "cfg.json", "Layers": ["layer1/layer.tar"]}]).encode()),
                        ("cfg.json", cfg),
                        ("layer1/layer.tar", layer_bytes),
                    ):
                        info = tarfile.TarInfo(name)
                        info.size = len(data)
                        tf.addfile(info, io.BytesIO(data))

            # 5a. Write via symlink ancestor
            sym_write_buf = io.BytesIO()
            with tarfile.open(fileobj=sym_write_buf, mode="w") as tf:
                s = tarfile.TarInfo("escape")
                s.type = tarfile.SYMTYPE
                s.linkname = str(outside)
                tf.addfile(s)
                f = tarfile.TarInfo("escape/pwned")
                payload = b"owned"
                f.size = len(payload)
                tf.addfile(f, io.BytesIO(payload))
            sym_write_tar = root / "sym-write.tar"
            _make_docker_tar(sym_write_tar, sym_write_buf.getvalue())
            with self.assertRaises(OpsError):
                import_template_tar(sym_write_tar, root / "out-sym-write")
            self.assertFalse((outside / "pwned").exists())

            # 5b. Whiteout via symlink ancestor
            sym_wh_buf = io.BytesIO()
            with tarfile.open(fileobj=sym_wh_buf, mode="w") as tf:
                s = tarfile.TarInfo("escape")
                s.type = tarfile.SYMTYPE
                s.linkname = str(outside)
                tf.addfile(s)
                w = tarfile.TarInfo("escape/.wh.victim")
                w.size = 0
                tf.addfile(w, io.BytesIO(b""))
            sym_wh_tar = root / "sym-wh.tar"
            _make_docker_tar(sym_wh_tar, sym_wh_buf.getvalue())
            with self.assertRaises(OpsError):
                import_template_tar(sym_wh_tar, root / "out-sym-wh")
            self.assertEqual(victim.read_bytes(), b"precious")

            # 6. Hardlink inside rootfs succeeds; escaping hardlink fails closed
            hl_buf = io.BytesIO()
            with tarfile.open(fileobj=hl_buf, mode="w") as tf:
                f = tarfile.TarInfo("bin/orig")
                data = b"ELF"
                f.size = len(data)
                f.mode = 0o755
                tf.addfile(f, io.BytesIO(data))
                h = tarfile.TarInfo("bin/alias")
                h.type = tarfile.LNKTYPE
                h.linkname = "bin/orig"
                tf.addfile(h)
            hl_tar = root / "hardlink.tar"
            _make_docker_tar(hl_tar, hl_buf.getvalue())
            out_hl = root / "out-hl"
            import_template_tar(hl_tar, out_hl)
            self.assertEqual((out_hl / "rootfs/bin/alias").read_bytes(), b"ELF")
            self.assertEqual(
                (out_hl / "rootfs/bin/orig").stat().st_ino,
                (out_hl / "rootfs/bin/alias").stat().st_ino,
            )

            hl_bad_buf = io.BytesIO()
            with tarfile.open(fileobj=hl_bad_buf, mode="w") as tf:
                h = tarfile.TarInfo("bin/evil")
                h.type = tarfile.LNKTYPE
                h.linkname = "../outside/victim"
                tf.addfile(h)
            hl_bad_tar = root / "hardlink-bad.tar"
            _make_docker_tar(hl_bad_tar, hl_bad_buf.getvalue())
            with self.assertRaises(OpsError):
                import_template_tar(hl_bad_tar, root / "out-hl-bad")

            # 7. CLI parser accepts `verinest template import --allow-remote-url`
            parser = build_parser()
            args = parser.parse_args(
                ["template", "import", str(oci_tar), "--output", str(root / "cli-out"), "--allow-remote-url", "--json"]
            )
            self.assertTrue(args.allow_remote_url)
            self.assertEqual(args.template_command, "import")


if __name__ == "__main__":
    unittest.main()
