"""Tests for sun_path 108-byte boundary, /run/vn/<4-char> alias, mTLS DER certs, configs, and doctor."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_SDK_ROOT = Path(__file__).resolve().parents[1]
_REPO_ROOT = _SDK_ROOT.parent.parent
if str(_SDK_ROOT) not in sys.path:
    sys.path.insert(0, str(_SDK_ROOT))

from verinest.cli import build_parser, main as cli_main  # noqa: E402
from verinest.ops import (  # noqa: E402
    DEFAULT_ALIAS_ROOT,
    DEFAULT_MAX_TRANSFERS_PER_VM,
    DEFAULT_REDIS_OPERATION_TIMEOUT_MS,
    DEFAULT_UID_BASE,
    MAX_ENCODED_SOCKET_PATH_BYTES,
    MIB,
    NONROOT_FALLBACK_ALIAS_ROOT,
    UNIX_SUN_PATH_MAX,
    OpsError,
    _ensure_cgroup_parent_delegated,
    _stage_binary_if_needed,
    allocate_short_alias,
    build_center_config,
    build_host_config,
    build_redis_config,
    cleanup_short_alias,
    down_deployment,
    format_doctor_report,
    generate_tls_material,
    init_deployment,
    inspect_tls_cert,
    renew_tls_material,
    resolve_alias_root,
    resolve_service_identities,
    run_doctor,
    validate_center_config,
    validate_host_config,
    validate_sun_path,
    verify_zero_residue,
)


class SunPathAndAliasTests(unittest.TestCase):
    def test_exact_108_byte_sun_path_boundary(self):
        # Suffix: "/firecracker/vm-0123456789abcdef-18446744073709551615/root/api.socket" = 69 bytes.
        # Max valid chroot_base is 107 - 69 = 38 bytes (107 bytes + 1 NUL = 108).
        max_base = "/" + "a" * 37  # 38 bytes
        at_107 = validate_sun_path(max_base)
        self.assertEqual(at_107.encoded_bytes, 107)
        self.assertEqual(at_107.max_encoded_bytes, MAX_ENCODED_SOCKET_PATH_BYTES)
        self.assertEqual(at_107.remaining_bytes, 0)
        self.assertTrue(at_107.valid)

        at_106 = validate_sun_path("/" + "a" * 36)
        self.assertEqual(at_106.encoded_bytes, 106)
        self.assertEqual(at_106.remaining_bytes, 1)
        self.assertTrue(at_106.valid)

        at_108 = validate_sun_path("/" + "a" * 38)
        self.assertEqual(at_108.encoded_bytes, UNIX_SUN_PATH_MAX)
        self.assertEqual(at_108.remaining_bytes, -1)
        self.assertFalse(at_108.valid)

        # Multibyte UTF-8 characters count by encoded byte length, not str len
        utf8_base = "/" + "雪" * 13  # 1 + 39 = 40 UTF-8 bytes -> 109 bytes total!
        utf8_budget = validate_sun_path(utf8_base)
        self.assertEqual(utf8_budget.encoded_bytes, 109)
        self.assertFalse(utf8_budget.valid)

    def test_short_run_vn_alias_layout_and_cleanup(self):
        # Verify planned /run/vn/<4-char> path fits comfortably under 108 bytes.
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("VERINEST_ALIAS_ROOT", None)
            os.environ.pop("CERTIBOX_ALIAS_ROOT", None)
            planned = allocate_short_alias(
                "/very/long/operator/workspace/path/exceeding/sun/path/limit/host/capture",
                materialize=False,
            )
        self.assertTrue(str(planned.alias_path).startswith("/run/vn/"))
        self.assertEqual(len(planned.alias_path.name), 4)
        budget = validate_sun_path(planned.chroot_base)
        self.assertTrue(budget.valid)
        self.assertEqual(budget.encoded_bytes, 83)  # "/run/vn/xxxx/v" (14) + 69 = 83 < 108

        # Materialize symlink alias under a short temporary root and clean it up
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            deep_target = tmp_path / "very" / "deep" / "workspace" / "directory" / "host" / "capture"
            alias_root = tmp_path / "a"
            alias = allocate_short_alias(
                deep_target,
                alias_root=alias_root,
                prefer_bind_mount=False,
                materialize=True,
            )
            self.assertTrue(alias.alias_path.is_symlink())
            self.assertEqual(Path(os.readlink(alias.alias_path)), deep_target.resolve())
            self.assertTrue(validate_sun_path(alias.chroot_base).valid)

            removed = cleanup_short_alias(alias)
            self.assertTrue(removed)
            self.assertFalse(alias.alias_path.exists())
            self.assertFalse(alias.alias_path.is_symlink())

    def test_resolve_alias_root_env_and_nonroot_fallback(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("VERINEST_ALIAS_ROOT", None)
            os.environ.pop("CERTIBOX_ALIAS_ROOT", None)
            # Root strictly keeps /run/vn
            self.assertEqual(resolve_alias_root(effective_euid=0), DEFAULT_ALIAS_ROOT)
            # Planning mode keeps canonical /run/vn
            self.assertEqual(
                resolve_alias_root(materialize=False, effective_euid=1000),
                DEFAULT_ALIAS_ROOT,
            )
            # Non-root falls back to /tmp/vn when /run/vn is not writable
            with mock.patch("verinest.ops._path_writable_for_mkdir", return_value=False):
                self.assertEqual(
                    resolve_alias_root(materialize=True, effective_euid=1000),
                    NONROOT_FALLBACK_ALIAS_ROOT,
                )
            # Non-root uses /run/vn if explicitly writable
            with mock.patch("verinest.ops._path_writable_for_mkdir", return_value=True):
                self.assertEqual(
                    resolve_alias_root(materialize=True, effective_euid=1000),
                    DEFAULT_ALIAS_ROOT,
                )

        # VERINEST_ALIAS_ROOT overrides default and legacy CERTIBOX_ALIAS_ROOT
        with mock.patch.dict(
            os.environ,
            {"VERINEST_ALIAS_ROOT": "/tmp/vn-env", "CERTIBOX_ALIAS_ROOT": "/tmp/legacy-env"},
        ):
            self.assertEqual(resolve_alias_root(effective_euid=0), Path("/tmp/vn-env"))
            self.assertEqual(resolve_alias_root(effective_euid=1000), Path("/tmp/vn-env"))
            # Explicit argument still takes top precedence
            self.assertEqual(
                resolve_alias_root(alias_root=Path("/tmp/vn-arg"), effective_euid=1000),
                Path("/tmp/vn-arg"),
            )

        # Legacy CERTIBOX_ALIAS_ROOT still works when VERINEST_ALIAS_ROOT is unset
        with mock.patch.dict(os.environ, {"CERTIBOX_ALIAS_ROOT": "/tmp/legacy-env"}, clear=False):
            os.environ.pop("VERINEST_ALIAS_ROOT", None)
            self.assertEqual(resolve_alias_root(effective_euid=0), Path("/tmp/legacy-env"))
            self.assertEqual(resolve_alias_root(effective_euid=1000), Path("/tmp/legacy-env"))

    def test_legacy_env_var_fallbacks_and_precedence(self):
        from verinest.client import VeriNestClient
        from verinest.ops import default_state_dir

        # default_state_dir: VERINEST_STATE_DIR > VERINEST_DATA_DIR > CERTIBOX_STATE_DIR > CERTIBOX_DATA_DIR
        with mock.patch.dict(
            os.environ,
            {
                "VERINEST_STATE_DIR": "/tmp/vn-state",
                "VERINEST_DATA_DIR": "/tmp/vn-data",
                "CERTIBOX_STATE_DIR": "/tmp/legacy-state",
                "CERTIBOX_DATA_DIR": "/tmp/legacy-data",
            },
            clear=False,
        ):
            self.assertEqual(default_state_dir(), Path("/tmp/vn-state"))

        with mock.patch.dict(
            os.environ,
            {"CERTIBOX_STATE_DIR": "/tmp/legacy-state", "CERTIBOX_DATA_DIR": "/tmp/legacy-data"},
            clear=False,
        ):
            os.environ.pop("VERINEST_STATE_DIR", None)
            os.environ.pop("VERINEST_DATA_DIR", None)
            self.assertEqual(default_state_dir(), Path("/tmp/legacy-state"))

        with mock.patch.dict(os.environ, {"CERTIBOX_DATA_DIR": "/tmp/legacy-data"}, clear=False):
            os.environ.pop("VERINEST_STATE_DIR", None)
            os.environ.pop("VERINEST_DATA_DIR", None)
            os.environ.pop("CERTIBOX_STATE_DIR", None)
            self.assertEqual(default_state_dir(), Path("/tmp/legacy-data"))

        # VeriNestClient URL & API key: VERINEST_* > CERTIBOX_* > SANDPROOF_*
        with mock.patch.dict(
            os.environ,
            {
                "VERINEST_URL": "http://127.0.0.1:4101",
                "VERINEST_API_KEY": "vn-key",
                "CERTIBOX_URL": "http://127.0.0.1:4102",
                "CERTIBOX_API_KEY": "legacy-key",
                "SANDPROOF_URL": "http://127.0.0.1:4103",
                "SANDPROOF_API_KEY": "sp-key",
            },
            clear=False,
        ):
            c = VeriNestClient()
            self.assertEqual(c.base_url, "http://127.0.0.1:4101")
            self.assertEqual(c.api_key, "vn-key")

        with mock.patch.dict(
            os.environ,
            {
                "CERTIBOX_URL": "http://127.0.0.1:4102",
                "CERTIBOX_API_KEY": "legacy-key",
                "SANDPROOF_URL": "http://127.0.0.1:4103",
                "SANDPROOF_API_KEY": "sp-key",
            },
            clear=False,
        ):
            os.environ.pop("VERINEST_URL", None)
            os.environ.pop("VERINEST_API_KEY", None)
            c_legacy = VeriNestClient()
            self.assertEqual(c_legacy.base_url, "http://127.0.0.1:4102")
            self.assertEqual(c_legacy.api_key, "legacy-key")

        with mock.patch.dict(
            os.environ,
            {
                "SANDPROOF_URL": "http://127.0.0.1:4103",
                "SANDPROOF_API_KEY": "sp-key",
            },
            clear=False,
        ):
            os.environ.pop("VERINEST_URL", None)
            os.environ.pop("VERINEST_API_KEY", None)
            os.environ.pop("CERTIBOX_URL", None)
            os.environ.pop("CERTIBOX_API_KEY", None)
            c_sp = VeriNestClient()
            self.assertEqual(c_sp.base_url, "http://127.0.0.1:4103")
            self.assertEqual(c_sp.api_key, "sp-key")


class TlsAndConfigSchemaTests(unittest.TestCase):
    def test_mtls_der_ca_leaf_generation_and_smooth_renewal_with_real_openssl(self):
        with tempfile.TemporaryDirectory() as tmp:
            state_dir = Path(tmp) / "state"
            bundle = generate_tls_material(state_dir, days=365)

            # Verify all DER files exist with strict 0o600 permissions inside 0o700 dirs
            for directory in (bundle.ca_dir, bundle.center_tls_dir, bundle.host_tls_dir):
                self.assertEqual(stat.S_IMODE(directory.stat().st_mode), 0o700)
            for cert_file in (
                bundle.center_tls_dir / "ca.der",
                bundle.center_tls_dir / "center.der",
                bundle.center_tls_dir / "center-key.der",
                bundle.center_tls_dir / "host.der",
                bundle.host_tls_dir / "ca.der",
                bundle.host_tls_dir / "host.der",
                bundle.host_tls_dir / "host-key.der",
                bundle.host_tls_dir / "center.der",
            ):
                self.assertTrue(cert_file.is_file(), f"missing {cert_file}")
                self.assertEqual(stat.S_IMODE(cert_file.stat().st_mode), 0o600)

            # Distinct leaf pins & valid PKCS#8 DER private keys
            self.assertNotEqual(bundle.center_pin_sha256, bundle.host_pin_sha256)
            self.assertNotEqual(bundle.center_pin_sha256, bundle.ca_pin_sha256)

            center_info = inspect_tls_cert(bundle.center_tls_dir / "center.der")
            host_info = inspect_tls_cert(bundle.host_tls_dir / "host.der")
            self.assertIn("DNS:center.test", center_info["raw"])
            self.assertIn("DNS:host.test", host_info["raw"])
            self.assertIn("TLS Web Server Authentication", center_info["raw"])
            self.assertIn("TLS Web Client Authentication", center_info["raw"])
            self.assertGreater(center_info["days_remaining"], 360)
            self.assertGreater(host_info["days_remaining"], 360)

            # Validate PKCS#8 DER private key parsing with real openssl
            for key_der in (
                bundle.center_tls_dir / "center-key.der",
                bundle.host_tls_dir / "host-key.der",
            ):
                proc = subprocess.run(
                    ["openssl", "pkey", "-inform", "DER", "-in", str(key_der), "-noout"],
                    check=True,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(proc.returncode, 0)

            # Write minimal configs so renewal updates dual-pin arrays
            (state_dir / "center" / "control" / "center.json").write_text(
                json.dumps({"nodes": [{"peer_certificates_der": [str(bundle.center_tls_dir / "host.der")]}]}),
                encoding="utf-8",
            )
            (state_dir / "host" / "control" / "host.json").write_text(
                json.dumps(
                    {
                        "internal": {"tls": {"center_leaves": [str(bundle.host_tls_dir / "center.der")]}},
                        "artifact_source": {"tls": {"artifact_leaves": [str(bundle.host_tls_dir / "center.der")]}},
                    }
                ),
                encoding="utf-8",
            )

            # Smooth renewal (dual-pin overlap)
            renewed = renew_tls_material(state_dir, days=365, keep_previous_pin=True)
            self.assertEqual(renewed.ca_pin_sha256, bundle.ca_pin_sha256)
            self.assertNotEqual(renewed.center_pin_sha256, bundle.center_pin_sha256)
            self.assertNotEqual(renewed.host_pin_sha256, bundle.host_pin_sha256)
            self.assertEqual(renewed.previous_center_pin_sha256, bundle.center_pin_sha256)
            self.assertEqual(renewed.previous_host_pin_sha256, bundle.host_pin_sha256)

            center_cfg = json.loads((state_dir / "center" / "control" / "center.json").read_text())
            host_cfg = json.loads((state_dir / "host" / "control" / "host.json").read_text())
            self.assertEqual(len(center_cfg["nodes"][0]["peer_certificates_der"]), 2)
            self.assertEqual(len(host_cfg["internal"]["tls"]["center_leaves"]), 2)
            self.assertEqual(len(host_cfg["artifact_source"]["tls"]["artifact_leaves"]), 2)

            # Finalize renewal (prune back to single pin)
            finalized = renew_tls_material(state_dir, days=365, keep_previous_pin=False)
            self.assertIsNone(finalized.previous_center_pin_sha256)
            self.assertIsNone(finalized.previous_host_pin_sha256)
            self.assertFalse((bundle.center_tls_dir / "host-prev.der").exists())
            self.assertFalse((bundle.host_tls_dir / "center-prev.der").exists())
            center_cfg2 = json.loads((state_dir / "center" / "control" / "center.json").read_text())
            self.assertEqual(len(center_cfg2["nodes"][0]["peer_certificates_der"]), 1)

    def test_repo_example_configs_and_generated_init_configs_pass_strict_schema(self):
        # 1. Validate canonical repo deploy examples directly
        repo_center = json.loads((_REPO_ROOT / "deploy" / "center.example.json").read_text(encoding="utf-8"))
        repo_host = json.loads((_REPO_ROOT / "deploy" / "host.example.json").read_text(encoding="utf-8"))
        validate_center_config(repo_center)
        validate_host_config(repo_host)

        # 2. Generated init_deployment configs pass strict deny_unknown_fields validators
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            state_dir = tmp_path / "workspace" / "deeply" / "nested" / "verinest-deployment"
            alias_root = tmp_path / "a"
            meta = init_deployment(
                state_dir,
                alias_root=alias_root,
                firecracker=Path("/usr/bin/firecracker"),
                prefer_bind_mount=False,
            )

            gen_center = json.loads(Path(meta["center_config"]).read_text(encoding="utf-8"))
            gen_host = json.loads(Path(meta["host_config"]).read_text(encoding="utf-8"))
            validate_center_config(gen_center)
            validate_host_config(gen_host)
            self.assertEqual(set(gen_center.keys()), set(repo_center.keys()))
            self.assertEqual(set(gen_host.keys()), set(repo_host.keys()))
            self.assertEqual(set(gen_host["native"].keys()), set(repo_host["native"].keys()))
            self.assertTrue(meta["sun_path"]["valid"])
            self.assertEqual(meta["short_alias"]["mode"], "symlink")

            # Unknown fields must be rejected
            bad_center = dict(gen_center, unexpected_field=True)
            with self.assertRaises(OpsError):
                validate_center_config(bad_center)
            bad_host = dict(gen_host, mode="legacy")
            with self.assertRaises(OpsError):
                validate_host_config(bad_host)

    def test_doctor_formatting_and_zero_residue_teardown(self):
        # Overlong chroot_base triggers sun_path_budget fail with clear remediation
        long_chroot = Path("/" + "segment/" * 8 + "v")
        report_bad = run_doctor(chroot_base=long_chroot)
        self.assertFalse(report_bad.ok)
        sun_check = next(c for c in report_bad.checks if c.name == "sun_path_budget")
        self.assertEqual(sun_check.status, "fail")
        self.assertIn("/run/vn/<4-char>", sun_check.remediation or "")

        text = format_doctor_report(report_bad)
        self.assertIn("[FAIL] sun_path_budget:", text)
        self.assertIn("Summary: ISSUES DETECTED", text)

        # Short chroot_base passes sun_path_budget
        report_ok = run_doctor(chroot_base=Path("/run/vn/a1b2/v"))
        sun_ok = next(c for c in report_ok.checks if c.name == "sun_path_budget")
        self.assertEqual(sun_ok.status, "ok")

        # Verify down_deployment stops a real tracked child process & cleans alias with zero residue
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            state_dir = tmp_path / "state"
            (state_dir / "run").mkdir(parents=True, mode=0o700)
            target = state_dir / "host" / "capture"
            alias_root = tmp_path / "a"
            alias = allocate_short_alias(target, alias_root=alias_root, prefer_bind_mount=False)
            child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
            self.addCleanup(lambda: child.kill() if child.poll() is None else None)
            (state_dir / "run" / "state.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "deployment_id": "vn-test",
                        "api_url": "http://127.0.0.1:3000",
                        "pids": {"center": child.pid},
                        "short_alias": alias.to_dict(),
                    }
                ),
                encoding="utf-8",
            )
            before = verify_zero_residue(state_dir)
            self.assertFalse(before["clean"])
            self.assertIn("center", before["surviving_pids"])

            teardown = down_deployment(state_dir)
            self.assertTrue(teardown["stopped"]["center"])
            self.assertTrue(teardown["alias_removed"])
            self.assertTrue(teardown["residue"]["clean"])
            child.wait(timeout=5)
            self.assertIsNotNone(child.returncode)

        # CLI doctor --json smoke test
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = cli_main(["doctor", "--chroot-base", "/run/vn/a1b2/v", "--json"])
        self.assertIn(code, (0, 1))
        parsed = json.loads(buf.getvalue())
        self.assertIn("checks", parsed)

    def test_exact_file_size_bytes_staged_assets_and_empty_capture_dir(self):
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            tpl_dir = tmp_path / "tpl"
            tpl_dir.mkdir(mode=0o755)
            kernel_bytes = b"K" * 12345
            rootfs_bytes = b"R" * 65536
            (tpl_dir / "vmlinux").write_bytes(kernel_bytes)
            (tpl_dir / "rootfs.ext4").write_bytes(rootfs_bytes)

            state_dir = tmp_path / "workspace" / "nested" / "vn-data"
            alias_root = tmp_path / "a"
            meta = init_deployment(
                state_dir,
                template_dir=tpl_dir,
                alias_root=alias_root,
                firecracker=Path("/usr/bin/firecracker"),
                prefer_bind_mount=False,
            )

            # 1. host/capture MUST be empty so SnapshotLayout::initialize can mkdirat("v") & mkdirat("s")
            capture_dir = state_dir / "host" / "capture"
            self.assertTrue(capture_dir.is_dir())
            self.assertEqual(list(capture_dir.iterdir()), [])

            # 2. Immutable 0o400 st_nlink==1 copies staged into center/assets and host/control/bootstrap
            for staged, expected in (
                (state_dir / "center" / "assets" / "kernel", kernel_bytes),
                (state_dir / "center" / "assets" / "rootfs.ext4", rootfs_bytes),
                (state_dir / "host" / "control" / "bootstrap" / "kernel", kernel_bytes),
                (state_dir / "host" / "control" / "bootstrap" / "rootfs.ext4", rootfs_bytes),
            ):
                self.assertTrue(staged.is_file(), f"missing staged asset {staged}")
                st = staged.lstat()
                self.assertEqual(stat.S_IMODE(st.st_mode), 0o400)
                self.assertEqual(st.st_nlink, 1)
                self.assertEqual(staged.read_bytes(), expected)

            # 3. Exact st_size & SHA-256 recorded (never clamped to 64 MiB / 1 GiB)
            host_cfg = json.loads(Path(meta["host_config"]).read_text(encoding="utf-8"))
            center_cfg = json.loads(Path(meta["center_config"]).read_text(encoding="utf-8"))
            validate_host_config(host_cfg)
            validate_center_config(center_cfg)

            expected_k_sha = hashlib.sha256(kernel_bytes).hexdigest()
            expected_r_sha = hashlib.sha256(rootfs_bytes).hexdigest()
            for cfg in (host_cfg["native"], center_cfg):
                desc = cfg["templates"]["templates"][0]
                self.assertEqual(desc["kernel"]["size_bytes"], len(kernel_bytes))
                self.assertEqual(desc["kernel"]["sha256"], expected_k_sha)
                self.assertEqual(desc["rootfs"]["size_bytes"], len(rootfs_bytes))
                self.assertEqual(desc["rootfs"]["sha256"], expected_r_sha)
                self.assertEqual(desc["resources"]["disk_bytes"], len(rootfs_bytes))
                self.assertEqual(desc["resources"]["memory_mib"], 512)
                self.assertEqual(desc["resources"]["host_memory_bytes"], (512 + 256) * MIB)
                self.assertEqual(desc["startup"]["user"], "root")
                self.assertEqual(desc["startup"]["workdir"], "/root")

            self.assertEqual(center_cfg["redis"]["operation_timeout_ms"], DEFAULT_REDIS_OPERATION_TIMEOUT_MS)
            phys = host_cfg["native"]["bounded_host"]["physical_storage"]
            required_inodes = (
                1
                + sum(
                    p["host_metadata_inodes"] + p["jail_inodes_per_slot"] * p["max_host_slots"] + 7
                    for p in phys["pools"]
                )
                + sum(c["inode_budget"] for c in phys["host_template_caches"])
                + sum(s["inode_budget"] for s in phys["service_data"])
            )
            self.assertGreaterEqual(phys["filesystem_overhead_inodes"], required_inodes)
            self.assertLessEqual(
                phys["filesystem_overhead_inodes"] * 4096 + 16 * MIB,
                phys["filesystem_overhead_bytes"],
            )
            # Undersized filesystem_overhead_inodes must fail validate_host_config (mirrors physical_storage.rs)
            bad_inodes = json.loads(json.dumps(host_cfg))
            bad_inodes["native"]["bounded_host"]["physical_storage"]["filesystem_overhead_inodes"] = 8192
            with self.assertRaises(OpsError):
                validate_host_config(bad_inodes)

            # 10 GiB rootfs must auto-size material_project.hard_bytes >= 2*(state+mem+disk)+metadata
            with mock.patch(
                "verinest.ops._sha256_and_size",
                side_effect=[("1" * 64, 44 * MIB), ("2" * 64, 10 * 1024 * 1024 * 1024)],
            ):
                large_cfg = build_host_config(
                    state_dir=state_dir,
                    capture_layout_parent=Path("/run/vn/ab12"),
                    deployment_id="vn-large",
                    center_id="center-local",
                    kernel=tpl_dir / "vmlinux",
                    rootfs=tpl_dir / "rootfs.ext4",
                    max_active=1,
                    retention_slots=1,
                    memory_mib=512,
                )
            validate_host_config(large_cfg)
            self.assertGreaterEqual(
                large_cfg["capture"]["material_project"]["hard_bytes"],
                2 * (10_000_000 + 512 * MIB + 10 * 1024 * 1024 * 1024) + 2 * 262_144 + 65_536,
            )

            # 4. Private 0o500 binary staging helper creates single-link 0o500 executable copy
            fake_bin = tmp_path / "fake-host"
            fake_bin.write_bytes(b"#!/bin/sh\nexit 0\n")
            staged_bin = _stage_binary_if_needed(
                fake_bin,
                state_dir / "host" / "control" / "sandproof-host",
                uid=os.geteuid(),
                gid=os.getegid(),
            )
            st_bin = staged_bin.lstat()
            self.assertEqual(stat.S_IMODE(st_bin.st_mode), 0o500)
            self.assertEqual(st_bin.st_nlink, 1)

    def test_unprivileged_service_identities_and_uid_propagation(self):
        # Simulated root resolution must produce distinct non-zero UIDs < uid_base
        root_ids = resolve_service_identities(effective_euid=0)
        self.assertEqual(root_ids["host"], (0, 0))
        self.assertGreater(root_ids["center"][0], 0)
        self.assertGreater(root_ids["redis"][0], 0)
        self.assertNotEqual(root_ids["center"][0], root_ids["redis"][0])
        self.assertLess(root_ids["center"][0], DEFAULT_UID_BASE)
        self.assertLess(root_ids["redis"][0], DEFAULT_UID_BASE)

        explicit_ids = resolve_service_identities(center_uid=64101, redis_uid=64102, effective_euid=0)
        self.assertEqual(explicit_ids["center"], (64101, 64101))
        self.assertEqual(explicit_ids["redis"], (64102, 64102))

        with self.assertRaises(OpsError):
            resolve_service_identities(center_uid=0, effective_euid=0)
        with self.assertRaises(OpsError):
            resolve_service_identities(redis_uid=0, effective_euid=0)
        with self.assertRaises(OpsError):
            resolve_service_identities(center_uid=64001, redis_uid=64001, effective_euid=0)
        with self.assertRaises(OpsError):
            resolve_service_identities(center_uid=DEFAULT_UID_BASE, effective_euid=0)

        # Explicit center_uid / redis_uid propagate into deployment.json & host.json service_data
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            state_dir = tmp_path / "cb"
            alias_root = tmp_path / "a"
            meta = init_deployment(
                state_dir,
                center_uid=64001,
                redis_uid=64002,
                alias_root=alias_root,
                firecracker=Path("/usr/bin/firecracker"),
                prefer_bind_mount=False,
            )
            self.assertEqual(meta["center_uid"], 64001)
            self.assertEqual(meta["redis_uid"], 64002)
            host_cfg = json.loads(Path(meta["host_config"]).read_text(encoding="utf-8"))
            svc_owners = {
                Path(entry["root"]).name: entry["owner_uid"]
                for entry in host_cfg["native"]["bounded_host"]["physical_storage"]["service_data"]
            }
            self.assertEqual(svc_owners["center"], 64001)
            self.assertEqual(svc_owners["redis"], 64002)
            self.assertEqual(svc_owners["control"], 0)
            self.assertEqual(svc_owners["s"], 0)

    def test_cli_data_dir_slots_inbox_template_and_up_flags(self):
        # Isolate both data dirs and VERINEST_ALIAS_ROOT inside a short temp directory
        # so the test never touches /run/vn or /tmp/vn on either macOS or Linux.
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            tpl_dir = tmp_path / "tpl"
            tpl_dir.mkdir()
            (tpl_dir / "kernel").write_bytes(b"k" * 4096)
            (tpl_dir / "rootfs.ext4").write_bytes(b"r" * 8192)
            alias_root = tmp_path / "a"

            with mock.patch.dict(os.environ, {"VERINEST_ALIAS_ROOT": str(alias_root)}):
                # 1. --data-dir AFTER subcommand (deep path exercises VERINEST_ALIAS_ROOT)
                deep_dir_1 = tmp_path / "very" / "deep" / "workspace" / "dir1"
                buf1 = io.StringIO()
                with contextlib.redirect_stdout(buf1):
                    code1 = cli_main(
                        [
                            "init",
                            "--data-dir",
                            str(deep_dir_1),
                            "--template",
                            str(tpl_dir),
                            "--firecracker",
                            "/usr/bin/firecracker",
                            "--slots",
                            "3",
                            "--inbox-sessions",
                            "6",
                            "--vcpu",
                            "2",
                            "--memory-mib",
                            "1024",
                            "--project-id",
                            "63809",
                            "--center-uid",
                            "64011",
                            "--redis-uid",
                            "64012",
                            "--max-transfers-per-vm",
                            "20",
                            "--json",
                        ]
                    )
                self.assertEqual(code1, 0, buf1.getvalue())
                meta1 = json.loads(buf1.getvalue())
                self.assertEqual(meta1["short_alias"]["mode"], "symlink")
                self.assertTrue(Path(meta1["short_alias"]["alias_path"]).is_relative_to(alias_root))
                host_cfg1 = json.loads(Path(meta1["host_config"]).read_text(encoding="utf-8"))
                center_cfg1 = json.loads(Path(meta1["center_config"]).read_text(encoding="utf-8"))
                self.assertEqual(host_cfg1["native"]["max_active_global"], 3)
                self.assertEqual(host_cfg1["inbox"]["max_sessions"], 6)
                self.assertEqual(host_cfg1["native"]["vcpu_count"], 2)
                self.assertEqual(host_cfg1["native"]["memory_mib"], 1024)
                self.assertEqual(host_cfg1["native"]["host_resources"]["memory_max_bytes"], (1024 + 256) * MIB)
                self.assertEqual(host_cfg1["native"]["data_transfer"]["max_transfers_per_vm"], 20)
                self.assertEqual(host_cfg1["native"]["data_transfer"]["max_transfers"], 60)
                self.assertEqual(center_cfg1["request_admission"]["control_reserve"], 32)
                self.assertEqual(center_cfg1["request_admission"]["max_pending_requests"], 256)
                self.assertEqual(center_cfg1["tls"]["max_connections"], 68)
                self.assertEqual(host_cfg1["internal"]["max_connections"], 68)
                self.assertEqual(host_cfg1["capture"]["material_project"]["project_id"], 63809)
                self.assertEqual(meta1["center_uid"], 64011)
                self.assertEqual(meta1["redis_uid"], 64012)

                # 2. --data-dir BEFORE subcommand (`verinest --data-dir DIR init ...`)
                data_dir_2 = tmp_path / "d2"
                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    code2 = cli_main(
                        [
                            "--data-dir",
                            str(data_dir_2),
                            "init",
                            "--template",
                            str(tpl_dir),
                            "--firecracker",
                            "/usr/bin/firecracker",
                            "--slots",
                            "2",
                            "--inbox-sessions",
                            "5",
                            "--vcpu",
                            "1",
                            "--memory-mib",
                            "512",
                            "--center-uid",
                            "64021",
                            "--redis-uid",
                            "64022",
                            "--json",
                        ]
                    )
                self.assertEqual(code2, 0, buf2.getvalue())
                meta2 = json.loads(buf2.getvalue())
                host_cfg2 = json.loads(Path(meta2["host_config"]).read_text(encoding="utf-8"))
                self.assertEqual(host_cfg2["native"]["max_active_global"], 2)
                self.assertEqual(host_cfg2["inbox"]["max_sessions"], 5)
                self.assertEqual(host_cfg2["native"]["host_resources"]["memory_max_bytes"], (512 + 256) * MIB)
                self.assertEqual(meta2["center_uid"], 64021)
                self.assertEqual(meta2["redis_uid"], 64022)

            # 3. Both top-level and subcommand --data-dir + all init flags parse cleanly on `up`
            parser = build_parser()
            ns_before = parser.parse_args(
                [
                    "--data-dir",
                    "/e2/vn",
                    "up",
                    "--template",
                    "/opt/tpl",
                    "--slots",
                    "4",
                    "--inbox-sessions",
                    "8",
                    "--vcpu",
                    "2",
                    "--memory-mib",
                    "1024",
                    "--project-id",
                    "63801",
                    "--center-uid",
                    "64001",
                    "--redis-uid",
                    "64002",
                ]
            )
            self.assertEqual(ns_before.state_dir, Path("/e2/vn"))
            self.assertEqual(ns_before.slots, 4)
            self.assertEqual(ns_before.inbox_sessions, 8)
            self.assertEqual(ns_before.vcpu, 2)
            self.assertEqual(ns_before.memory_mib, 1024)
            self.assertEqual(ns_before.template_dir, Path("/opt/tpl"))

            ns_after = parser.parse_args(["up", "--data-dir", "/e2/vn2", "--slots", "2"])
            self.assertEqual(ns_after.cmd_state_dir, Path("/e2/vn2"))
            self.assertEqual(ns_after.slots, 2)

    def test_down_deployment_cgroup_cleanup_delegation_and_residue(self):
        with tempfile.TemporaryDirectory(prefix="vn-cg-") as tmp:
            tmp_path = Path(tmp)
            state_dir = tmp_path / "state"
            (state_dir / "run").mkdir(parents=True, mode=0o700)
            cg_root = tmp_path / "cgroup"
            cg_root.mkdir()
            (cg_root / "cgroup.subtree_control").write_text("", encoding="utf-8")
            cg_parent = cg_root / "sandproof-vms"
            cg_parent.mkdir(mode=0o700)
            (cg_parent / "cgroup.subtree_control").write_text("", encoding="utf-8")

            # Verify cgroup parent delegation writes +cpu +memory
            _ensure_cgroup_parent_delegated(cg_parent)
            self.assertEqual(
                (cg_parent / "cgroup.subtree_control").read_text(encoding="utf-8"),
                "+cpu +memory",
            )
            self.assertEqual(
                (cg_root / "cgroup.subtree_control").read_text(encoding="utf-8"),
                "+cpu +memory",
            )

            # Empty VM sub-cgroup gets removed; non-empty sub-cgroup is reported as residue
            empty_vm = cg_parent / "vm-empty"
            empty_vm.mkdir(mode=0o700)
            busy_vm = cg_parent / "vm-busy"
            busy_vm.mkdir(mode=0o700)
            (busy_vm / "cgroup.procs").write_text("4242\n", encoding="utf-8")

            res1 = down_deployment(state_dir, cgroup_parent=cg_parent)
            self.assertFalse(empty_vm.exists())
            self.assertEqual(res1["removed_cgroups"], [str(empty_vm)])
            self.assertFalse(res1["residue"]["clean"])
            self.assertEqual(res1["residue"]["leftover_cgroups"], [str(busy_vm)])

            # Once busy sub-cgroup exits and is removed, verify_zero_residue reports clean=True
            (busy_vm / "cgroup.procs").unlink()
            res2 = down_deployment(state_dir, cgroup_parent=cg_parent)
            self.assertFalse(busy_vm.exists())
            self.assertTrue(res2["residue"]["clean"])
            self.assertEqual(res2["residue"]["leftover_cgroups"], [])

    def test_up_deployment_waits_for_expected_templates_and_defaults_90s(self):
        from verinest.ops import up_deployment
        from verinest.protocol import NodeReadyStatus, ReadyStatus, ResourceSnapshot, SandboxCounts

        self.assertEqual(build_parser().parse_args(["up"]).timeout, 90.0)

        def _mk_ready(templates: list[str] | None) -> ReadyStatus:
            res = ResourceSnapshot(instances=1, cpu=1, memory_bytes=1024, disk_bytes=2048)
            return ReadyStatus(
                ready=True,
                observed_at_ms=1000,
                nodes=[
                    NodeReadyStatus(
                        node_id="host-1",
                        node_generation=1,
                        role="runtime",
                        mode="accepting",
                        healthy=True,
                        healthy_until_ms=5000,
                        retention_slots=1,
                        free=res,
                        free_execution_slots=1,
                        limit=res,
                        templates=templates,
                    )
                ],
                sandboxes=SandboxCounts(0, 0, 0, 0, 0, 0, 0),
            )

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-up-") as tmp:
            tmp_path = Path(tmp)
            tpl_dir = tmp_path / "tpl"
            tpl_dir.mkdir()
            (tpl_dir / "kernel").write_bytes(b"k" * 4096)
            (tpl_dir / "rootfs.ext4").write_bytes(b"r" * 8192)
            state_dir = tmp_path / "st"

            with mock.patch.dict(os.environ, {"VERINEST_ALIAS_ROOT": str(tmp_path / "a")}):
                meta = init_deployment(
                    state_dir,
                    template_dir=tpl_dir,
                    firecracker=Path("/usr/bin/firecracker"),
                    prefer_bind_mount=False,
                )
            # Mark initialized so up_deployment only exercises spawn + readyz wait.
            meta["initialized_services"] = True
            Path(state_dir / "run" / "deployment.json").write_text(
                json.dumps(meta, indent=2), encoding="utf-8"
            )

            class _FakeProc:
                def __init__(self, pid: int):
                    self.pid = pid

                def poll(self):
                    return None

            pids_iter = iter([10001, 10002, 10003, 10004, 10005, 10006])
            ready_responses = iter([_mk_ready([]), _mk_ready([]), _mk_ready(["base-r1"])])

            with (
                mock.patch("verinest.ops.subprocess.Popen", side_effect=lambda *a, **kw: _FakeProc(next(pids_iter))),
                mock.patch("verinest.ops._wait_redis_pong"),
                mock.patch("verinest.ops._pid_alive", return_value=False),
                mock.patch("verinest.ops._stop_pid"),
                mock.patch("verinest.ops.time.sleep"),
                mock.patch("verinest.ops.VeriNestClient.readyz", side_effect=lambda *a, **kw: next(ready_responses)),
            ):
                res = up_deployment(
                    state_dir,
                    wait_ready_timeout=5.0,
                    redis_bin="/bin/true",
                    host_bin="/bin/true",
                    center_bin="/bin/true",
                )
            self.assertEqual(res["readyz"]["nodes"][0]["templates"], ["base-r1"])

            # If nodes stay healthy but never cache expected templates, OpsError names missing revision.
            (state_dir / "run" / "state.json").unlink()
            monotonic_vals = iter([0.0, 0.1, 0.2, 10.0])
            with (
                mock.patch("verinest.ops.subprocess.Popen", side_effect=lambda *a, **kw: _FakeProc(next(pids_iter))),
                mock.patch("verinest.ops._wait_redis_pong"),
                mock.patch("verinest.ops._pid_alive", return_value=False),
                mock.patch("verinest.ops._stop_pid"),
                mock.patch("verinest.ops.time.sleep"),
                mock.patch("verinest.ops.time.monotonic", side_effect=lambda: next(monotonic_vals)),
                mock.patch("verinest.ops.VeriNestClient.readyz", return_value=_mk_ready([])),
            ):
                with self.assertRaises(OpsError) as ctx:
                    up_deployment(
                        state_dir,
                        wait_ready_timeout=1.0,
                        redis_bin="/bin/true",
                        host_bin="/bin/true",
                        center_bin="/bin/true",
                    )
            self.assertIn("base-r1", str(ctx.exception))
            self.assertIn("not cached", str(ctx.exception))

    def test_dynamic_host_budget_scaling_for_ops_8_16_32_and_concurrency_defaults(self):
        self.assertEqual(DEFAULT_MAX_TRANSFERS_PER_VM, 16)
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-dyn-") as tmp:
            root = Path(tmp)
            prev_online = 0
            for ops in (8, 16, 32):
                host_cfg = build_host_config(
                    state_dir=root / f"st-{ops}",
                    capture_layout_parent=root / f"cap-{ops}",
                    deployment_id="dep-dyn",
                    center_id="ctr-dyn",
                    operations_per_sandbox=ops,
                )
                center_cfg = build_center_config(
                    state_dir=root / f"st-{ops}",
                    host_config=host_cfg,
                    api_key="a" * 32,
                    redis_password="b" * 32,
                )
                validate_host_config(host_cfg)
                validate_center_config(center_cfg)

                dt = host_cfg["native"]["data_transfer"]
                self.assertEqual(dt["max_transfers_per_vm"], 16)
                self.assertEqual(dt["max_transfers"], 32)
                self.assertEqual(host_cfg["internal"]["max_connections"], 40)
                self.assertEqual(center_cfg["request_admission"]["control_reserve"], 64)
                self.assertEqual(center_cfg["request_admission"]["max_pending_requests"], 320)
                self.assertEqual(center_cfg["tls"]["max_connections"], 40)

                maint = host_cfg["native"]["maintenance"]
                cap = maint["capacity"]
                self.assertGreaterEqual(cap["checkpoint_scratch_bytes"], 2 * maint["max_checkpoint_bytes"])
                self.assertGreaterEqual(
                    cap["max_online_storage_bytes"],
                    cap["max_database_bytes"]
                    + cap["max_wal_bytes"]
                    + cap["max_shm_bytes"]
                    + cap["checkpoint_scratch_bytes"],
                )
                self.assertGreaterEqual(
                    host_cfg["native"]["cleanup_reserve_bytes"],
                    cap["max_online_storage_bytes"] + 768 * MIB,
                )
                self.assertGreaterEqual(cap["max_online_storage_bytes"], prev_online)
                prev_online = cap["max_online_storage_bytes"]
                if ops == 16:
                    self.assertGreater(maint["max_checkpoint_bytes"], 32 * MIB)
                    self.assertGreater(cap["max_sql_rows"], 8192)
                if ops == 32:
                    self.assertGreaterEqual(maint["max_checkpoint_bytes"], 37_446_396)
                    self.assertGreater(cap["max_sql_rows"], 20_000)

    def test_max_transfers_per_vm_lower_bound_and_full_retention_sql_bytes(self):
        from verinest.ops import (
            MIN_MAX_TRANSFERS_PER_VM,
            compute_host_capacity_budget,
            host_inbox_required_bytes,
        )

        self.assertEqual(MIN_MAX_TRANSFERS_PER_VM, 2)
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-lim-") as tmp:
            root = Path(tmp)
            for bad in (1, 0, -1, True):
                with self.assertRaises(ValueError):
                    build_host_config(
                        state_dir=root / "st",
                        capture_layout_parent=root / "cap",
                        deployment_id="dep-lim",
                        center_id="ctr-lim",
                        max_transfers_per_vm=bad,  # type: ignore[arg-type]
                    )
            host_ok = build_host_config(
                state_dir=root / "st-ok",
                capture_layout_parent=root / "cap-ok",
                deployment_id="dep-lim",
                center_id="ctr-lim",
                max_transfers_per_vm=2,
            )
            center_ok = build_center_config(
                state_dir=root / "st-ok",
                host_config=host_ok,
                api_key="a" * 32,
                redis_password="b" * 32,
            )
            validate_host_config(host_ok)
            validate_center_config(center_ok)

            bad_host = dict(host_ok)
            bad_host["native"] = dict(host_ok["native"])
            bad_host["native"]["data_transfer"] = dict(host_ok["native"]["data_transfer"])
            bad_host["native"]["data_transfer"]["max_transfers_per_vm"] = 1
            with self.assertRaises(OpsError):
                validate_host_config(bad_host)

            bad_center = dict(center_ok)
            bad_center["data_transfer"] = dict(center_ok["data_transfer"])
            bad_center["data_transfer"]["max_transfers_per_vm"] = 1
            with self.assertRaises(OpsError):
                validate_center_config(bad_center)

            for ops, slots, ret in (
                (8, 2, 4),
                (16, 2, 4),
                (32, 2, 4),
                (40, 2, 4),
                (45, 2, 4),
                (128, 1, 1),
            ):
                b = compute_host_capacity_budget(ops, slots, ret)
                expected_inbox = (
                    host_inbox_required_bytes(max_sessions=ret, max_operations_per_session=ops) + 48
                )
                expected_sw_rows = ret * (ops - 2)
                expected_sw_bytes = (8192 + 48) + expected_sw_rows * 352_336
                self.assertEqual(b["inbox_sql_bytes"], expected_inbox)
                self.assertEqual(b["source_work_sql_bytes"], expected_sw_bytes)
                self.assertGreaterEqual(b["max_sql_bytes"], expected_inbox + expected_sw_bytes)
                self.assertGreaterEqual(b["max_sql_rows"], expected_sw_rows + 2)

    def test_host_metadata_envelope_scales_with_slots_and_transfers(self):
        from verinest.ops import compute_host_metadata_envelope

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-env-") as tmp:
            root = Path(tmp)
            # slots=1,4,8,16 fit within the 16 MiB center/inbox budget at ops=8.
            for slots in (1, 4, 8, 16):
                for transfers in (16, 64):
                    cfg = build_host_config(
                        state_dir=root / f"st-{slots}-{transfers}",
                        capture_layout_parent=root / f"cap-{slots}-{transfers}",
                        deployment_id="dep-env",
                        center_id="ctr-env",
                        max_active=slots,
                        max_transfers_per_vm=transfers,
                    )
                    validate_host_config(cfg)
                    pool = cfg["native"]["bounded_host"]["physical_storage"]["pools"][0]
                    cap = cfg["native"]["maintenance"]["capacity"]
                    env = compute_host_metadata_envelope(
                        slots,
                        transfers,
                        max_live_sandboxes=cap["max_live_sandboxes"],
                    )
                    self.assertGreaterEqual(pool["host_metadata_inodes"], env["envelope_inode_count"])
                    self.assertGreaterEqual(pool["host_metadata_bytes"], env["envelope_payload_bytes"])
                    self.assertLessEqual(
                        pool["host_metadata_bytes"] + cap["max_online_storage_bytes"],
                        pool["cleanup_reserve_bytes"],
                    )
                    self.assertLess(
                        cfg["native"]["cleanup_reserve_bytes"],
                        cfg["native"]["max_disk_bytes_global"],
                    )

            # With 64 MiB MAX_BLOCK_BYTES, slots=32 at ops=8 now fits; slots=64 with ops=32 exceeds 64 MiB.
            env32 = compute_host_metadata_envelope(32, 16, max_live_sandboxes=64)
            self.assertEqual(env32["envelope_inode_count"], 13 + 85 * 32)
            self.assertGreater(env32["host_metadata_inodes"], 2048)
            self.assertGreater(env32["host_metadata_bytes"], 768 * MIB)
            cfg32 = build_host_config(
                state_dir=root / "st-32-budget",
                capture_layout_parent=root / "cap-32-budget",
                deployment_id="dep-env",
                center_id="ctr-env",
                max_active=32,
            )
            self.assertEqual(cfg32["native"]["max_active_global"], 32)
            # With Contract C3 deduplicated center_required_bytes, 64 x 32 fits inside 64 MiB;
            # 64 x 128 exceeds the 64 MiB authority/inbox budget and fails closed.
            cfg64 = build_host_config(
                state_dir=root / "st-64-fit",
                capture_layout_parent=root / "cap-64-fit",
                deployment_id="dep-env",
                center_id="ctr-env",
                max_active=64,
                retention_slots=64,
                operations_per_sandbox=32,
            )
            self.assertEqual(cfg64["native"]["max_active_global"], 64)
            with self.assertRaises(OpsError):
                build_host_config(
                    state_dir=root / "st-64-over",
                    capture_layout_parent=root / "cap-64-over",
                    deployment_id="dep-env",
                    center_id="ctr-env",
                    max_active=64,
                    retention_slots=64,
                    operations_per_sandbox=128,
                )

            # Artificially lowering host_metadata_inodes or host_metadata_bytes must fail closed.
            cfg16 = build_host_config(
                state_dir=root / "st-16-bad",
                capture_layout_parent=root / "cap-16-bad",
                deployment_id="dep-env",
                center_id="ctr-env",
                max_active=16,
                max_transfers_per_vm=64,
            )
            bad_inodes = json.loads(json.dumps(cfg16))
            bad_inodes["native"]["bounded_host"]["physical_storage"]["pools"][0][
                "host_metadata_inodes"
            ] = 2048
            with self.assertRaises(OpsError):
                validate_host_config(bad_inodes)

            bad_bytes = json.loads(json.dumps(cfg16))
            bad_bytes["native"]["bounded_host"]["physical_storage"]["pools"][0][
                "host_metadata_bytes"
            ] = 768 * MIB
            with self.assertRaises(OpsError):
                validate_host_config(bad_bytes)

    def test_host_maintenance_prune_batch_rows_bounds(self):
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-prune-") as tmp:
            tmp_path = Path(tmp)
            state_dir = tmp_path / "state"
            alias_root = tmp_path / "a"
            meta = init_deployment(
                state_dir,
                alias_root=alias_root,
                firecracker=Path("/usr/bin/firecracker"),
                prefer_bind_mount=False,
            )
            host_cfg = json.loads(Path(meta["host_config"]).read_text(encoding="utf-8"))
            validate_host_config(host_cfg)
            maint = host_cfg["native"]["maintenance"]
            prune_batch_rows = maint["prune_batch_rows"]
            max_tail_inputs = maint["max_tail_inputs"]
            self.assertGreaterEqual(prune_batch_rows, 250)
            self.assertLessEqual(prune_batch_rows, max_tail_inputs)


class DoctorLoopDirectIoTests(unittest.TestCase):
    def test_mount_and_loop_dio_helpers_parse_proc_mounts_and_sysfs(self):
        from verinest.ops import (
            _best_mount_entry,
            _extract_loop_device_name,
            _read_loop_direct_io,
        )

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-mounts-") as tmp:
            root = Path(tmp)
            mounts_file = root / "mounts"
            mounts_file.write_text(
                "\n".join(
                    [
                        "/dev/nvme0n1p1 / ext4 rw,relatime 0 0",
                        "/dev/loop7 /srv/verinest ext4 rw,relatime 0 0",
                        "/dev/loop8 /srv/verinest xfs rw,relatime,prjquota 0 0",
                        "/dev/loop12p1 /srv/part xfs rw,prjquota 0 0",
                    ]
                )
                + "\n",
                encoding="utf-8",
            )

            # Deepest mount wins, and later overmount at same depth overrides earlier entry.
            vn_entry = _best_mount_entry(Path("/srv/verinest/host/capture"), mounts_path=mounts_file)
            self.assertEqual(vn_entry, ("/dev/loop8", "xfs", "rw,relatime,prjquota"))

            part_entry = _best_mount_entry(Path("/srv/part/sub"), mounts_path=mounts_file)
            self.assertEqual(part_entry, ("/dev/loop12p1", "xfs", "rw,prjquota"))

            root_entry = _best_mount_entry(Path("/opt/other"), mounts_path=mounts_file)
            self.assertEqual(root_entry, ("/dev/nvme0n1p1", "ext4", "rw,relatime"))

            self.assertEqual(_extract_loop_device_name("/dev/loop8"), "loop8")
            self.assertEqual(_extract_loop_device_name("/dev/loop12p1"), "loop12")
            self.assertIsNone(_extract_loop_device_name("/dev/nvme0n1p1"))
            self.assertIsNone(_extract_loop_device_name(None))

            sys_block = root / "sys_block"
            (sys_block / "loop8" / "loop").mkdir(parents=True)
            (sys_block / "loop8" / "loop" / "dio").write_text("0\n", encoding="utf-8")
            (sys_block / "loop12" / "loop").mkdir(parents=True)
            (sys_block / "loop12" / "loop" / "dio").write_text("1\n", encoding="utf-8")

            self.assertEqual(_read_loop_direct_io("loop8", sys_block_root=sys_block), "0")
            self.assertEqual(_read_loop_direct_io("loop12", sys_block_root=sys_block), "1")
            self.assertIsNone(_read_loop_direct_io("loop99", sys_block_root=sys_block))

    def test_doctor_loop_direct_io_warns_when_zero_and_ok_when_one(self):
        with (
            mock.patch("verinest.ops.platform.system", return_value="Linux"),
            mock.patch("verinest.ops.platform.release", return_value="6.8.0-test"),
            mock.patch("verinest.ops._detect_mount_info", return_value=("xfs", "rw,relatime,prjquota")),
            mock.patch("verinest.ops._detect_mount_source", return_value="/dev/loop8"),
        ):
            with mock.patch("verinest.ops._read_loop_direct_io", return_value="0"):
                report_warn = run_doctor(chroot_base=Path("/run/vn/a1b2/v"))
            xfs_chk = next(c for c in report_warn.checks if c.name == "xfs_prjquota")
            self.assertEqual(xfs_chk.status, "ok")
            dio_warn = next(c for c in report_warn.checks if c.name == "loop_direct_io")
            self.assertEqual(dio_warn.status, "warn")
            self.assertIn("/dev/loop8", dio_warn.detail)
            self.assertIn("dio=0", dio_warn.detail)
            self.assertIn("losetup --direct-io=on", dio_warn.remediation or "")
            rendered = format_doctor_report(report_warn)
            self.assertIn("[WARN] loop_direct_io:", rendered)
            self.assertIn("losetup --direct-io=on", rendered)

            with mock.patch("verinest.ops._read_loop_direct_io", return_value="1"):
                report_ok = run_doctor(chroot_base=Path("/run/vn/a1b2/v"))
            dio_ok = next(c for c in report_ok.checks if c.name == "loop_direct_io")
            self.assertEqual(dio_ok.status, "ok")
            self.assertIn("/dev/loop8", dio_ok.detail)
            self.assertIn("--direct-io=on", dio_ok.detail)

            with mock.patch("verinest.ops._read_loop_direct_io", return_value=None):
                report_unreadable = run_doctor(chroot_base=Path("/run/vn/a1b2/v"))
            dio_unreadable = next(c for c in report_unreadable.checks if c.name == "loop_direct_io")
            self.assertEqual(dio_unreadable.status, "warn")
            self.assertIn("losetup --direct-io=on", dio_unreadable.remediation or "")

    def test_doctor_non_loop_xfs_and_non_xfs_emit_no_loop_direct_io_check(self):
        with (
            mock.patch("verinest.ops.platform.system", return_value="Linux"),
            mock.patch("verinest.ops.platform.release", return_value="6.8.0-test"),
            mock.patch("verinest.ops._detect_mount_info", return_value=("xfs", "rw,relatime,prjquota")),
            mock.patch("verinest.ops._detect_mount_source", return_value="/dev/nvme0n1p1"),
        ):
            report_nvme = run_doctor(chroot_base=Path("/run/vn/a1b2/v"))
        xfs_chk = next(c for c in report_nvme.checks if c.name == "xfs_prjquota")
        self.assertEqual(xfs_chk.status, "ok")
        self.assertFalse(any(c.name == "loop_direct_io" for c in report_nvme.checks))

        with (
            mock.patch("verinest.ops.platform.system", return_value="Linux"),
            mock.patch("verinest.ops.platform.release", return_value="6.8.0-test"),
            mock.patch("verinest.ops._detect_mount_info", return_value=("ext4", "rw,relatime")),
            mock.patch("verinest.ops._detect_mount_source", return_value="/dev/loop8"),
        ):
            report_ext4 = run_doctor(chroot_base=Path("/run/vn/a1b2/v"))
        ext4_chk = next(c for c in report_ext4.checks if c.name == "xfs_prjquota")
        self.assertEqual(ext4_chk.status, "warn")
        self.assertFalse(any(c.name == "loop_direct_io" for c in report_ext4.checks))

    def test_redis_config_memory_bytes_matches_center_config(self):
        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn") as tmp:
            tmp_path = Path(tmp)
            tpl_dir = tmp_path / "tpl"
            tpl_dir.mkdir(mode=0o755)
            (tpl_dir / "vmlinux").write_bytes(b"K" * 1024)
            (tpl_dir / "rootfs.ext4").write_bytes(b"R" * 4096)

            state_dir = tmp_path / "state"
            alias_root = tmp_path / "a"
            init_deployment(
                state_dir,
                template_dir=tpl_dir,
                alias_root=alias_root,
                firecracker=Path("/usr/bin/firecracker"),
                prefer_bind_mount=False,
            )

            center_cfg = json.loads(
                (state_dir / "center" / "control" / "center.json").read_text(encoding="utf-8")
            )
            center_mem = int(center_cfg["redis"]["memory_bytes"])
            self.assertEqual(center_mem, 272 * MIB)

            rendered_default = build_redis_config(
                state_dir / "redis",
                port=6379,
                password="secret",
            )
            self.assertIn(f"\nmaxmemory {center_mem}\n", rendered_default)

            redis_conf = (state_dir / "redis" / "redis.conf").read_text(encoding="utf-8")
            self.assertIn(f"\nmaxmemory {center_mem}\n", redis_conf)


if __name__ == "__main__":
    unittest.main()
