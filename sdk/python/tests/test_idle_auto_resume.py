"""Unit tests for M3 PR-3b idle auto-pause, transparent auto-resume, Retry-After 503, and ops bounds."""

from __future__ import annotations

import contextlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import io
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import threading
import unittest
from unittest import mock
import urllib.error
from urllib.parse import parse_qs, urlsplit

_SDK_ROOT = Path(__file__).resolve().parents[1]
if str(_SDK_ROOT) not in sys.path:
    sys.path.insert(0, str(_SDK_ROOT))
_TESTS_DIR = Path(__file__).resolve().parent
if str(_TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(_TESTS_DIR))

from test_protocol_idempotency import (  # noqa: E402
    TEST_API_KEY,
    MockVeriNestState,
    make_handler,
)
from verinest import (  # noqa: E402
    IdlePolicy,
    RetryConfig,
    VeriNestClient,
    VeriNestUnavailableError,
)
from verinest.cli import _collect_init_kwargs, build_parser, main as cli_main  # noqa: E402
from verinest.mcp_server import TOOL_DEFINITIONS, VeriNestMcpServer  # noqa: E402
from verinest.ops import (  # noqa: E402
    DEFAULT_OPERATIONS_PER_SANDBOX,
    MAX_OPERATIONS_PER_SANDBOX,
    MIN_OPERATIONS_PER_SANDBOX,
    OpsError,
    build_center_config,
    build_host_config,
    init_deployment,
    validate_center_config,
    validate_host_config,
)
from verinest.protocol import (  # noqa: E402
    ACCESS_TOKEN_HEADER,
    CONNECT_FLAG_DATA,
    CONNECT_FLAG_END_STREAM,
    IDLE_TIMEOUT_ACTIONS,
    LIFECYCLE_VERSION_HEADER,
    U64_MAX,
    _parse_retry_after,
    encode_connect_frame,
)


def make_header_aware_handler(state: MockVeriNestState, extra_responses: dict[tuple[str, str], list[tuple[int, dict[str, str], bytes]]]):
    """Wrap ``make_handler`` so tests can inject custom response headers (e.g. Retry-After, lifecycle headers)."""
    base_cls = make_handler(state)

    class HeaderAwareHandler(base_cls):  # type: ignore[valid-type, misc]
        def _dispatch(self, method: str):
            parsed_url = urlsplit(self.path)
            path = parsed_url.path
            with state.lock:
                queue = extra_responses.get((method, path))
                if queue:
                    length = int(self.headers.get("Content-Length") or 0)
                    raw_body = self.rfile.read(length) if length else b""
                    state.requests.append(
                        {
                            "method": method,
                            "path": path,
                            "query": parse_qs(parsed_url.query),
                            "headers": {k.lower(): v for k, v in self.headers.items()},
                            "body": raw_body,
                        }
                    )
                    status, hdrs, body = queue.pop(0)
                    self.send_response(status)
                    for k, v in hdrs.items():
                        self.send_header(k, v)
                    if "content-length" not in {k.lower() for k in hdrs}:
                        self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    if body:
                        self.wfile.write(body)
                    return
            super()._dispatch(method)

    return HeaderAwareHandler


def _ok_exec_bytes(stdout_bytes: bytes = b"ok\n") -> bytes:
    import base64

    out = bytearray()
    out.extend(encode_connect_frame({"event": {"start": {"pid": 100}}}, flags=CONNECT_FLAG_DATA))
    out.extend(
        encode_connect_frame(
            {"event": {"data": {"stdout": base64.b64encode(stdout_bytes).decode("ascii")}}},
            flags=CONNECT_FLAG_DATA,
        )
    )
    out.extend(encode_connect_frame({"event": {"end": {"exited": True}}}, flags=CONNECT_FLAG_DATA))
    out.extend(encode_connect_frame({}, flags=CONNECT_FLAG_END_STREAM))
    return bytes(out)


class IdlePolicyTests(unittest.TestCase):
    def test_idle_policy_validation_and_conversions(self):
        self.assertEqual(IDLE_TIMEOUT_ACTIONS, ("pause", "destroy"))

        p = IdlePolicy(idle_timeout_ms=15000)
        self.assertEqual(p.idle_timeout_ms, 15000)
        self.assertEqual(p.on_timeout, "pause")
        self.assertTrue(p.auto_resume)
        self.assertEqual(
            p.to_dict(),
            {"idle_timeout_ms": 15000, "on_timeout": "pause", "auto_resume": True},
        )

        p2 = IdlePolicy.from_seconds(30, on_timeout="destroy", auto_resume=False)
        self.assertEqual(p2.idle_timeout_ms, 30000)
        self.assertEqual(p2.on_timeout, "destroy")
        self.assertFalse(p2.auto_resume)
        self.assertEqual(IdlePolicy.from_dict(p2.to_dict()), p2)

        # Minimal dict uses defaults
        self.assertEqual(
            IdlePolicy.from_dict({"idle_timeout_ms": 5000}),
            IdlePolicy(idle_timeout_ms=5000, on_timeout="pause", auto_resume=True),
        )

        # u64::MAX upper bound
        self.assertEqual(IdlePolicy(idle_timeout_ms=U64_MAX).idle_timeout_ms, U64_MAX)
        with self.assertRaises(ValueError):
            IdlePolicy(idle_timeout_ms=U64_MAX + 1)
        with self.assertRaises(ValueError):
            IdlePolicy.from_seconds(10**18)
        with self.assertRaises(ValueError):
            IdlePolicy.from_dict({"idle_timeout_ms": U64_MAX + 1})

        # Reject invalid inputs
        for bad_ms in (0, -1, True, False, "1000", 1.5, None):
            with self.assertRaises(ValueError):
                IdlePolicy(idle_timeout_ms=bad_ms)  # type: ignore[arg-type]

        for bad_s in (0, -10, True, False, "15", 1.5, None):
            with self.assertRaises(ValueError):
                IdlePolicy.from_seconds(bad_s)  # type: ignore[arg-type]

        for bad_action in ("kill", "hibernate", "", 123):
            with self.assertRaises(ValueError):
                IdlePolicy(idle_timeout_ms=1000, on_timeout=bad_action)  # type: ignore[arg-type]

        for bad_resume in ("true", 1, 0, None):
            with self.assertRaises(ValueError):
                IdlePolicy(idle_timeout_ms=1000, auto_resume=bad_resume)  # type: ignore[arg-type]

        # Reject unknown keys, missing required key, non-dict in from_dict
        with self.assertRaises(ValueError):
            IdlePolicy.from_dict({"idle_timeout_ms": 1000, "extra": 1})
        with self.assertRaises(ValueError):
            IdlePolicy.from_dict({"on_timeout": "pause"})
        with self.assertRaises(ValueError):
            IdlePolicy.from_dict(["not-a-dict"])  # type: ignore[arg-type]


class IdleClientAndRetryTests(unittest.TestCase):
    def setUp(self):
        self.state = MockVeriNestState()
        self.extra_responses: dict[tuple[str, str], list[tuple[int, dict[str, str], bytes]]] = {}
        self.server = ThreadingHTTPServer(
            ("127.0.0.1", 0),
            make_header_aware_handler(self.state, self.extra_responses),
        )
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        self.addCleanup(self._stop_server)
        self.base_url = f"http://127.0.0.1:{self.server.server_port}"
        self.sleeps: list[float] = []
        self.client = VeriNestClient(
            self.base_url,
            TEST_API_KEY,
            retry_config=RetryConfig(
                max_retries=3,
                base_delay_s=0.01,
                max_delay_s=0.25,
                jitter=0.0,
            ),
            poll_interval=0.001,
            sleep=self.sleeps.append,
        )

    def _stop_server(self):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=5)

    def test_create_payload_with_and_without_idle_policy(self):
        # 1. Without idle_timeout_s or idle_policy -> backward compatible (no idle_policy key)
        sb_plain = self.client.create(template="base")
        self.assertFalse(sb_plain.auto_resume)
        self.assertIsNone(sb_plain.idle_policy)
        self.assertNotIn("auto_resume", sb_plain.to_dict())
        self.assertNotIn("idle_policy", sb_plain.to_dict())
        req_plain = json.loads(
            [r for r in self.state.requests if r["method"] == "POST" and r["path"] == "/v2/sandboxes"][0]["body"]
        )
        self.assertNotIn("idle_policy", req_plain)

        # 2. With idle_timeout_s
        sb_s = self.client.create(
            template="base",
            idle_timeout_s=15,
            on_timeout="pause",
            auto_resume=True,
        )
        self.assertTrue(sb_s.auto_resume)
        self.assertEqual(sb_s.idle_policy, IdlePolicy(15000, "pause", True))
        self.assertTrue(sb_s.to_dict()["auto_resume"])
        self.assertEqual(sb_s.to_dict()["idle_policy"], sb_s.idle_policy.to_dict())
        req_s = json.loads(
            [r for r in self.state.requests if r["method"] == "POST" and r["path"] == "/v2/sandboxes"][1]["body"]
        )
        self.assertEqual(
            req_s["idle_policy"],
            {"idle_timeout_ms": 15000, "on_timeout": "pause", "auto_resume": True},
        )

        # 3. With explicit IdlePolicy or dict
        policy = IdlePolicy(idle_timeout_ms=45000, on_timeout="destroy", auto_resume=False)
        sb_p = self.client.create(template="base", idle_policy=policy)
        self.assertFalse(sb_p.auto_resume)
        self.assertEqual(sb_p.idle_policy, policy)
        self.assertIn("auto_resume", sb_p.to_dict())
        self.assertFalse(sb_p.to_dict()["auto_resume"])

        sb_d = self.client.create(
            template="base",
            idle_policy={"idle_timeout_ms": 20000, "on_timeout": "pause", "auto_resume": True},
        )
        self.assertTrue(sb_d.auto_resume)
        self.assertEqual(sb_d.idle_policy, IdlePolicy(20000, "pause", True))

        # 4. Conflicting or dangling idle policy arguments raise ValueError
        with self.assertRaises(ValueError):
            self.client.create(
                template="base",
                idle_timeout_s=15,
                idle_policy=IdlePolicy(15000),
            )
        with self.assertRaises(ValueError):
            self.client.create(template="base", on_timeout="destroy")
        with self.assertRaises(ValueError):
            self.client.create(template="base", auto_resume=False)
        with self.assertRaises(ValueError):
            self.client.create(
                template="base",
                idle_policy=IdlePolicy(15000),
                on_timeout="pause",
            )
        with self.assertRaises(ValueError):
            self.client.create(
                template="base",
                idle_policy=IdlePolicy(15000),
                auto_resume=True,
            )

        # 5. lifecycle_parameters & direct create_lifecycle put idle_policy at top level (NOT in parameters)
        base_params = {
            "template_revision": "base-r1",
            "template_digest": [0] * 32,
            "resources": {"instances": 1, "cpu": 1, "memory_bytes": 134217728, "disk_bytes": 1073741824},
            "options": list(b"{}"),
            "startup_timeout_ms": 30000,
            "timeout_ms": 300000,
            "max_lifetime_ms": 3600000,
        }
        sb_lc = self.client.create(
            idle_timeout_s=10,
            on_timeout="pause",
            auto_resume=True,
            lifecycle_parameters=base_params,
        )
        self.assertNotIn("idle_policy", base_params)  # caller dict not mutated
        self.assertTrue(sb_lc.auto_resume)
        self.assertEqual(sb_lc.idle_policy, IdlePolicy(10000, "pause", True))
        lc_req = json.loads(
            [r for r in self.state.requests if r["method"] == "POST" and r["path"] == "/sandproof/lifecycle/create"][-1]["body"]
        )
        self.assertEqual(lc_req["idle_policy"], IdlePolicy(10000, "pause", True).to_dict())
        self.assertNotIn("idle_policy", lc_req["parameters"])

        # Direct create_lifecycle(..., idle_policy=...) also sets top-level idle_policy
        sb_lc_direct = self.client.create_lifecycle(
            base_params,
            idle_policy=IdlePolicy(20000, "destroy", False),
        )
        self.assertFalse(sb_lc_direct.auto_resume)
        self.assertEqual(sb_lc_direct.idle_policy, IdlePolicy(20000, "destroy", False))
        lc_direct_req = json.loads(
            [r for r in self.state.requests if r["method"] == "POST" and r["path"] == "/sandproof/lifecycle/create"][-1]["body"]
        )
        self.assertEqual(lc_direct_req["idle_policy"], IdlePolicy(20000, "destroy", False).to_dict())
        self.assertNotIn("idle_policy", lc_direct_req["parameters"])

        params_with_policy = dict(base_params, idle_policy=IdlePolicy(10000, "pause", True).to_dict())
        with self.assertRaises(ValueError):
            self.client.create(
                idle_timeout_s=20,
                lifecycle_parameters=params_with_policy,
            )
        with self.assertRaises(ValueError):
            self.client.create(lifecycle_parameters=params_with_policy)
        with self.assertRaises(ValueError):
            self.client.create_lifecycle(params_with_policy)

    def test_pause_token_retention_and_header_sync_on_data_plane(self):
        # auto_resume=True retains token across pause(); auto_resume=False clears it
        sb_no_ar = self.client.create(template="base", idle_timeout_s=15, auto_resume=False)
        self.assertIsNotNone(sb_no_ar.envd_access_token)
        sb_no_ar.pause()
        self.assertIsNone(sb_no_ar.envd_access_token)

        sb = self.client.create(template="base", idle_timeout_s=15, auto_resume=True)
        orig_token = sb.envd_access_token
        self.assertIsNotNone(orig_token)
        sb.pause()
        self.assertEqual(sb.phase, "unloaded")
        self.assertEqual(sb.current_version, 2)
        self.assertEqual(sb.envd_access_token, orig_token)

        # Simulate server-side transparent wake updating version & token via headers on exec()
        self.extra_responses[("POST", "/process.Process/Start")] = [
            (
                200,
                {
                    "Content-Type": "application/connect+json",
                    LIFECYCLE_VERSION_HEADER: "3",
                    ACCESS_TOKEN_HEADER: "tok-woken-v3",
                },
                _ok_exec_bytes(b"woken!\n"),
            )
        ]
        res = sb.exec("echo hi")
        self.assertEqual(res.stdout, "woken!\n")
        self.assertEqual(sb.current_version, 3)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sb.envd_access_token, "tok-woken-v3")

        # write_file() and read_file() also sync headers
        self.extra_responses[("POST", "/files")] = [
            (
                200,
                {
                    "Content-Type": "application/json",
                    LIFECYCLE_VERSION_HEADER: "5",
                    ACCESS_TOKEN_HEADER: "tok-woken-v5",
                },
                json.dumps([{"name": "x.txt", "path": "/tmp/x.txt", "type": "file"}]).encode("utf-8"),
            )
        ]
        sb.write_file("/tmp/x.txt", "abc")
        self.assertEqual(sb.current_version, 5)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sb.envd_access_token, "tok-woken-v5")

        self.extra_responses[("GET", "/files")] = [
            (
                200,
                {
                    "Content-Type": "application/octet-stream",
                    LIFECYCLE_VERSION_HEADER: "6",
                    ACCESS_TOKEN_HEADER: "tok-woken-v6",
                },
                b"abc",
            )
        ]
        self.assertEqual(sb.read_file("/tmp/x.txt"), "abc")
        self.assertEqual(sb.current_version, 6)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sb.envd_access_token, "tok-woken-v6")

        # health() syncs headers on 204 as well
        self.extra_responses[("GET", "/health")] = [
            (
                204,
                {
                    LIFECYCLE_VERSION_HEADER: "7",
                    ACCESS_TOKEN_HEADER: "tok-woken-v7",
                },
                b"",
            )
        ]
        self.assertTrue(sb.health())
        self.assertEqual(sb.current_version, 7)
        self.assertEqual(sb.envd_access_token, "tok-woken-v7")

        # Update mock server version to 7 so subsequent pause() and destroy() prove synced expected_version is sent!
        with self.state.lock:
            self.state.sessions[sb.sandbox_id]["version"] = 7
            self.state.sessions[sb.sandbox_id]["phase"] = "running"

        paused2 = sb.pause()
        self.assertEqual(paused2.current_version, 8)
        cleaned = sb.destroy()
        self.assertIsNotNone(cleaned)
        assert cleaned is not None
        self.assertEqual(cleaned.current_version, 9)

        unload_req = json.loads(
            [
                r
                for r in self.state.requests
                if r["method"] == "POST" and r["path"] == f"/sandproof/lifecycle/sessions/{sb.sandbox_id}/unload"
            ][-1]["body"]
        )
        self.assertEqual(unload_req["expected_version"], 7)
        destroy_req = json.loads(
            [
                r
                for r in self.state.requests
                if r["method"] == "POST" and r["path"] == f"/sandproof/lifecycle/sessions/{sb.sandbox_id}/destroy"
            ][-1]["body"]
        )
        self.assertEqual(destroy_req["expected_version"], 8)

    def test_sync_data_response_headers_monotonic_and_terminal_guard(self):
        sb = self.client.create(template="base", idle_timeout_s=15, auto_resume=True)
        sb.current_version = 5
        sb.phase = "unloaded"
        sb.envd_access_token = "tok-v5"

        # 1. Out-of-order lower version does not regress current_version, phase, or token
        sb._sync_data_response_headers(
            {
                LIFECYCLE_VERSION_HEADER: "3",
                ACCESS_TOKEN_HEADER: "tok-stale-v3",
            }
        )
        self.assertEqual(sb.current_version, 5)
        self.assertEqual(sb.phase, "unloaded")
        self.assertEqual(sb.envd_access_token, "tok-v5")

        # 2. Equal version on unloaded transitions phase to running without regressing version
        sb._sync_data_response_headers(
            {
                LIFECYCLE_VERSION_HEADER: "5",
                ACCESS_TOKEN_HEADER: "tok-v5-new",
            }
        )
        self.assertEqual(sb.current_version, 5)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sb.envd_access_token, "tok-v5-new")

        # 3. Equal version when transitioning ("unloading") does not force phase back to "running"
        sb.phase = "unloading"
        sb._sync_data_response_headers({LIFECYCLE_VERSION_HEADER: "5"})
        self.assertEqual(sb.phase, "unloading")

        # 4. Strictly advancing version updates version and sets phase to "running"
        sb._sync_data_response_headers(
            {
                LIFECYCLE_VERSION_HEADER: "6",
                ACCESS_TOKEN_HEADER: "tok-v6",
            }
        )
        self.assertEqual(sb.current_version, 6)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sb.envd_access_token, "tok-v6")

        # 5. After destroy() (cleaned/terminating), returning headers must not resurrect phase or token
        with self.state.lock:
            self.state.sessions[sb.sandbox_id]["version"] = 6
        sb.destroy()
        self.assertEqual(sb.phase, "cleaned")
        self.assertIsNone(sb.envd_access_token)
        destroyed_version = sb.current_version
        sb._sync_data_response_headers(
            {
                LIFECYCLE_VERSION_HEADER: "99",
                ACCESS_TOKEN_HEADER: "tok-resurrected",
            }
        )
        self.assertEqual(sb.phase, "cleaned")
        self.assertEqual(sb.current_version, destroyed_version)
        self.assertIsNone(sb.envd_access_token)

        sb.phase = "terminating"
        sb._sync_data_response_headers(
            {
                LIFECYCLE_VERSION_HEADER: "100",
                ACCESS_TOKEN_HEADER: "tok-resurrected-2",
            }
        )
        self.assertEqual(sb.phase, "terminating")
        self.assertEqual(sb.current_version, destroyed_version)
        self.assertIsNone(sb.envd_access_token)

    def test_parse_retry_after_strictness_and_case_insensitive_headers(self):
        self.assertEqual(_parse_retry_after("0.5"), 0.5)
        neg_zero = _parse_retry_after("-0.0")
        self.assertEqual(neg_zero, 0.0)
        assert neg_zero is not None
        self.assertGreater(math.copysign(1.0, neg_zero), 0.0)

        for bad in ("1_0", "0_5", "1_0.5", "", "   ", "-1", "nan", "inf", "abc", None):
            self.assertIsNone(_parse_retry_after(bad))

        # Case-insensitive lookup on plain dict response headers (e.g. "RETRY-AFTER")
        sb = self.client.create(template="base")
        resp_503 = mock.MagicMock(
            status=503,
            version=11,
            headers=mock.MagicMock(get_all=lambda k: ["keep-alive"] if k.lower() == "connection" else None),
        )
        resp_503.getheaders.return_value = [("RETRY-AFTER", "0.05")]
        resp_503.read.return_value = b'{"code":503,"message":"resuming"}'
        resp_503.isclosed.return_value = True

        resp_200 = mock.MagicMock(
            status=200,
            version=11,
            headers=mock.MagicMock(get_all=lambda k: ["keep-alive"] if k.lower() == "connection" else None),
        )
        resp_200.getheaders.return_value = [("Content-Type", "application/connect+json")]
        resp_200.read.return_value = _ok_exec_bytes(b"ok\n")
        resp_200.isclosed.return_value = True

        fake_conn = mock.MagicMock()
        fake_conn.sock = mock.MagicMock()
        fake_conn.getresponse.side_effect = [resp_503, resp_200]
        self.sleeps.clear()
        with mock.patch.object(
            self.client.transport,
            "_checkout_conn",
            return_value=(fake_conn, False),
        ):
            res = sb.exec("echo ok")
            self.assertEqual(res.stdout, "ok\n")
            self.assertEqual(self.sleeps, [0.05])

    def test_retry_after_503_on_exec_write_read_and_non_retry_plain_503(self):
        sb = self.client.create(template="base", idle_timeout_s=15, auto_resume=True)

        # 1. exec() retries 503 with Retry-After, capping sleep at max_delay_s (0.25) and honoring Retry-After: 0 fallback
        self.sleeps.clear()
        self.extra_responses[("POST", "/process.Process/Start")] = [
            (503, {"Retry-After": "10"}, b'{"code":503,"message":"resuming"}'),
            (503, {"Retry-After": "0"}, b'{"code":503,"message":"resuming"}'),
            (
                200,
                {
                    "Content-Type": "application/connect+json",
                    LIFECYCLE_VERSION_HEADER: "2",
                    ACCESS_TOKEN_HEADER: "tok-after-wake",
                },
                _ok_exec_bytes(b"resumed-ok\n"),
            ),
        ]
        res = sb.exec("echo hi")
        self.assertEqual(res.stdout, "resumed-ok\n")
        self.assertEqual(sb.current_version, 2)
        self.assertEqual(sb.envd_access_token, "tok-after-wake")
        # Attempt 0: Retry-After=10 capped at max_delay_s=0.25; Attempt 1: Retry-After=0 uses delay_for_attempt(1)=0.02
        self.assertEqual(self.sleeps, [0.25, 0.02])

        # 2. write_file() retries 503 with Retry-After
        self.sleeps.clear()
        self.extra_responses[("POST", "/files")] = [
            (503, {"Retry-After": "0.1"}, b'{"code":503,"message":"resuming"}'),
            (
                200,
                {"Content-Type": "application/json"},
                json.dumps([{"name": "f.txt", "path": "/tmp/f.txt", "type": "file"}]).encode("utf-8"),
            ),
        ]
        written = sb.write_file("/tmp/f.txt", "hello")
        self.assertEqual(written[0]["path"], "/tmp/f.txt")
        self.assertEqual(self.sleeps, [0.1])

        # 3. read_file() retries 503 with Retry-After using Retry-After sleep (capped at max_delay_s)
        self.sleeps.clear()
        self.extra_responses[("GET", "/files")] = [
            (503, {"Retry-After": "0.12"}, b'{"code":503,"message":"resuming"}'),
            (200, {"Content-Type": "application/octet-stream"}, b"hello"),
        ]
        self.assertEqual(sb.read_file("/tmp/f.txt"), "hello")
        self.assertEqual(self.sleeps, [0.12])

        # 4. Exceeding max_retries raises VeriNestUnavailableError with retry_after preserved
        self.sleeps.clear()
        self.extra_responses[("POST", "/process.Process/Start")] = [
            (503, {"Retry-After": "0.05"}, b'{"code":503,"message":"resuming"}')
            for _ in range(4)  # initial + 3 retries = 4 responses
        ]
        with self.assertRaises(VeriNestUnavailableError) as err_ctx:
            sb.exec("echo fail")
        self.assertEqual(err_ctx.exception.status_code, 503)
        self.assertEqual(err_ctx.exception.retry_after, 0.05)
        self.assertEqual(len(self.sleeps), 3)

        # 5. Plain 503 WITHOUT Retry-After (or negative/non-numeric Retry-After) MUST NOT retry on non-idempotent exec()/write_file()
        for bad_hdrs in ({}, {"Retry-After": "invalid"}, {"Retry-After": "-1"}):
            self.sleeps.clear()
            self.extra_responses[("POST", "/process.Process/Start")] = [
                (503, bad_hdrs, b'{"code":503,"message":"unavailable"}'),
            ]
            with self.assertRaises(VeriNestUnavailableError) as plain_ctx:
                sb.exec("echo nope")
            self.assertIsNone(plain_ctx.exception.retry_after)
            self.assertEqual(self.sleeps, [])

        self.sleeps.clear()
        self.extra_responses[("POST", "/files")] = [
            (503, {}, b'{"code":503,"message":"unavailable"}'),
        ]
        with self.assertRaises(VeriNestUnavailableError):
            sb.write_file("/tmp/f.txt", "nope")
        self.assertEqual(self.sleeps, [])

        # 6. idempotent health() also honors server Retry-After on 503
        self.sleeps.clear()
        self.extra_responses[("GET", "/health")] = [
            (503, {"Retry-After": "0.2"}, b'{"code":503,"message":"unloaded"}'),
            (204, {}, b""),
        ]
        self.assertTrue(sb.health())
        self.assertEqual(self.sleeps, [0.2])

        # Plain idempotent 503 without Retry-After uses standard RetryConfig backoff
        self.sleeps.clear()
        self.extra_responses[("GET", "/health")] = [
            (503, {}, b'{"code":503,"message":"unloaded"}'),
            (204, {}, b""),
        ]
        self.assertTrue(sb.health())
        self.assertEqual(self.sleeps, [0.01])

    def test_data_plane_retries_429_request_admission_limit_transparently(self):
        sb = self.client.create(template="base")
        admission_429 = json.dumps(
            {
                "code": 429,
                "reason": "request_admission_limit",
                "message": "too many concurrent requests",
            }
        ).encode("utf-8")

        self.sleeps.clear()
        self.extra_responses[("POST", "/process.Process/Start")] = [
            (429, {"Content-Type": "application/json"}, admission_429),
            (200, {"Content-Type": "application/connect+json"}, _ok_exec_bytes(b"ok-after-429\n")),
        ]
        res = sb.exec("echo ok")
        self.assertEqual(res.stdout, "ok-after-429\n")
        self.assertEqual(len(self.sleeps), 1)

        self.sleeps.clear()
        self.extra_responses[("POST", "/files")] = [
            (429, {"Content-Type": "application/json"}, admission_429),
            (
                200,
                {"Content-Type": "application/json"},
                json.dumps([{"name": "f.txt", "path": "/tmp/f.txt", "type": "file"}]).encode("utf-8"),
            ),
        ]
        written = sb.write_file("/tmp/f.txt", "hello")
        self.assertEqual(written[0]["path"], "/tmp/f.txt")
        self.assertEqual(len(self.sleeps), 1)

        self.sleeps.clear()
        self.extra_responses[("GET", "/files")] = [
            (429, {"Content-Type": "application/json"}, admission_429),
            (200, {"Content-Type": "application/octet-stream"}, b"hello"),
        ]
        self.assertEqual(sb.read_file("/tmp/f.txt"), "hello")
        self.assertEqual(len(self.sleeps), 1)


class CliMcpOpsIdleTests(unittest.TestCase):
    def test_cli_create_and_init_up_flags(self):
        parser = build_parser()
        args_create = parser.parse_args(
            [
                "create",
                "--template",
                "base",
                "--idle-timeout-s",
                "15",
                "--on-timeout",
                "pause",
                "--no-auto-resume",
            ]
        )
        self.assertEqual(args_create.idle_timeout_s, 15)
        self.assertEqual(args_create.on_timeout, "pause")
        self.assertFalse(args_create.auto_resume)

        args_create_default = parser.parse_args(["create"])
        self.assertIsNone(args_create_default.idle_timeout_s)
        self.assertIsNone(args_create_default.on_timeout)
        self.assertIsNone(args_create_default.auto_resume)

        args_init = parser.parse_args(
            ["init", "--operations-per-sandbox", "32", "--max-transfers-per-vm", "24"]
        )
        self.assertEqual(args_init.operations_per_sandbox, 32)
        self.assertEqual(args_init.max_transfers_per_vm, 24)
        init_kwargs = _collect_init_kwargs(args_init)
        self.assertEqual(init_kwargs["operations_per_sandbox"], 32)
        self.assertEqual(init_kwargs["max_transfers_per_vm"], 24)

        args_up = parser.parse_args(
            ["up", "--operations-per-sandbox", "64", "--max-transfers-per-vm", "32"]
        )
        self.assertEqual(args_up.operations_per_sandbox, 64)
        self.assertEqual(args_up.max_transfers_per_vm, 32)
        up_kwargs = _collect_init_kwargs(args_up)
        self.assertEqual(up_kwargs["operations_per_sandbox"], 64)
        self.assertEqual(up_kwargs["max_transfers_per_vm"], 32)

        # End-to-end CLI create forwarding to mock HTTP server
        state = MockVeriNestState()
        server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(state))
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(lambda: (server.shutdown(), server.server_close(), thread.join(timeout=5)))
        url = f"http://127.0.0.1:{server.server_port}"

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = cli_main(
                [
                    "--url",
                    url,
                    "--api-key",
                    TEST_API_KEY,
                    "create",
                    "--idle-timeout-s",
                    "15",
                    "--on-timeout",
                    "destroy",
                    "--no-auto-resume",
                    "--json",
                ]
            )
        self.assertEqual(code, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(
            parsed["idle_policy"],
            {"idle_timeout_ms": 15000, "on_timeout": "destroy", "auto_resume": False},
        )
        create_req = json.loads(
            [r for r in state.requests if r["method"] == "POST" and r["path"] == "/v2/sandboxes"][0]["body"]
        )
        self.assertEqual(
            create_req["idle_policy"],
            {"idle_timeout_ms": 15000, "on_timeout": "destroy", "auto_resume": False},
        )

        # CLI rejects --no-auto-resume or --on-timeout without --idle-timeout-s loudly
        for bad_flags in (["--no-auto-resume"], ["--on-timeout", "destroy"]):
            err_buf = io.StringIO()
            with contextlib.redirect_stderr(err_buf):
                bad_code = cli_main(
                    [
                        "--url",
                        url,
                        "--api-key",
                        TEST_API_KEY,
                        "create",
                        *bad_flags,
                    ]
                )
            self.assertEqual(bad_code, 1)
            self.assertIn("idle_timeout_s", err_buf.getvalue())

    def test_mcp_sandbox_create_schema_and_dispatch(self):
        schema_props = next(t for t in TOOL_DEFINITIONS if t["name"] == "sandbox_create")["inputSchema"]["properties"]
        self.assertEqual(schema_props["idle_timeout_s"], {"type": "integer", "minimum": 1})
        self.assertEqual(schema_props["on_timeout"], {"type": "string", "enum": ["pause", "destroy"]})
        self.assertEqual(schema_props["auto_resume"], {"type": "boolean"})

        state = MockVeriNestState()
        server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(state))
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(lambda: (server.shutdown(), server.server_close(), thread.join(timeout=5)))
        client = VeriNestClient(f"http://127.0.0.1:{server.server_port}", TEST_API_KEY, poll_interval=0.001)
        mcp = VeriNestMcpServer(client)

        res = mcp._call_tool(
            "sandbox_create",
            {
                "template": "base",
                "idle_timeout_s": 25,
                "on_timeout": "pause",
                "auto_resume": False,
                "name": "worker-1",
            },
        )
        self.assertEqual(res["name"], "worker-1")
        self.assertEqual(
            res["idle_policy"],
            {"idle_timeout_ms": 25000, "on_timeout": "pause", "auto_resume": False},
        )
        create_req = json.loads(
            [r for r in state.requests if r["method"] == "POST" and r["path"] == "/v2/sandboxes"][0]["body"]
        )
        self.assertEqual(
            create_req["idle_policy"],
            {"idle_timeout_ms": 25000, "on_timeout": "pause", "auto_resume": False},
        )

        with self.assertRaises(ValueError):
            mcp._call_tool("sandbox_create", {"on_timeout": "destroy"})
        with self.assertRaises(ValueError):
            mcp._call_tool("sandbox_create", {"auto_resume": False})

    def test_ops_operations_per_sandbox_bounds_and_validation(self):
        self.assertEqual(DEFAULT_OPERATIONS_PER_SANDBOX, 32)
        self.assertEqual(MIN_OPERATIONS_PER_SANDBOX, 8)
        self.assertEqual(MAX_OPERATIONS_PER_SANDBOX, 128)

        with tempfile.TemporaryDirectory(dir="/tmp", prefix="vn-ops-bound-") as tmp:
            root = Path(tmp)
            for valid_ops, slots, ret in ((8, 2, 4), (16, 2, 4), (32, 2, 4), (128, 1, 1)):
                host_cfg = build_host_config(
                    state_dir=root / f"st-{valid_ops}",
                    capture_layout_parent=root / f"cap-{valid_ops}",
                    deployment_id="dep-1",
                    center_id="ctr-1",
                    max_active=slots,
                    retention_slots=ret,
                    operations_per_sandbox=valid_ops,
                )
                self.assertEqual(host_cfg["native"]["maintenance"]["max_operations_per_sandbox"], valid_ops)
                self.assertEqual(host_cfg["inbox"]["max_operations_per_session"], valid_ops)
                center_cfg = build_center_config(
                    state_dir=root / f"st-{valid_ops}",
                    host_config=host_cfg,
                    api_key="a" * 32,
                    redis_password="b" * 32,
                )
                self.assertEqual(center_cfg["bounds"]["operations_per_sandbox"], valid_ops)
                validate_host_config(host_cfg)
                validate_center_config(center_cfg)

            # Oversized ops at inbox_sessions=64 (max supported = 113) fail fast with clear OpsError naming 64 MiB limit
            for oversized_ops in (114, 128):
                with self.assertRaises(OpsError) as ctx:
                    build_host_config(
                        state_dir=root / f"o{oversized_ops}",
                        capture_layout_parent=root / f"c{oversized_ops}",
                        deployment_id="dep-1",
                        center_id="ctr-1",
                        retention_slots=64,
                        operations_per_sandbox=oversized_ops,
                    )
                msg = str(ctx.exception)
                self.assertIn("64 MiB", msg)
                self.assertIn("67108864", msg)
                self.assertIn("maximum supported operations_per_sandbox for inbox_sessions=64 is", msg)

                with self.assertRaises(OpsError) as init_ctx:
                    with mock.patch.dict(os.environ, {"VERINEST_ALIAS_ROOT": str(root / "a")}):
                        init_deployment(
                            root / f"i{oversized_ops}",
                            firecracker=Path("/usr/bin/firecracker"),
                            prefer_bind_mount=False,
                            retention_slots=64,
                            operations_per_sandbox=oversized_ops,
                        )
                self.assertIn("64 MiB", str(init_ctx.exception))

            for invalid_ops in (7, 4, 129, True, False, "32"):
                with self.assertRaises(ValueError):
                    build_host_config(
                        state_dir=root / "bad",
                        capture_layout_parent=root / "cap-bad",
                        deployment_id="dep-1",
                        center_id="ctr-1",
                        operations_per_sandbox=invalid_ops,  # type: ignore[arg-type]
                    )

            # validate_host_config and validate_center_config reject out-of-range, bool, or 16 MiB overflow
            base_host = build_host_config(
                state_dir=root / "val",
                capture_layout_parent=root / "cap-val",
                deployment_id="dep-1",
                center_id="ctr-1",
            )
            base_center = build_center_config(
                state_dir=root / "val",
                host_config=base_host,
                api_key="a" * 32,
                redis_password="b" * 32,
            )
            for bad_val in (7, 4, 129, True):
                bad_h1 = json.loads(json.dumps(base_host))
                bad_h1["native"]["maintenance"]["max_operations_per_sandbox"] = bad_val
                with self.assertRaises(OpsError):
                    validate_host_config(bad_h1)

                bad_h2 = json.loads(json.dumps(base_host))
                bad_h2["inbox"]["max_operations_per_session"] = bad_val
                with self.assertRaises(OpsError):
                    validate_host_config(bad_h2)

                bad_c = json.loads(json.dumps(base_center))
                bad_c["bounds"]["operations_per_sandbox"] = bad_val
                with self.assertRaises(OpsError):
                    validate_center_config(bad_c)

            over_h = json.loads(json.dumps(base_host))
            over_h["inbox"]["max_sessions"] = 64
            over_h["native"]["maintenance"]["max_operations_per_sandbox"] = 128
            over_h["inbox"]["max_operations_per_session"] = 128
            with self.assertRaises(OpsError):
                validate_host_config(over_h)

            over_c = json.loads(json.dumps(base_center))
            over_c["bounds"]["max_sandboxes"] = 64
            over_c["bounds"]["operations_per_sandbox"] = 128
            with self.assertRaises(OpsError):
                validate_center_config(over_c)

            # init_deployment propagates operations_per_sandbox and new CLI-facing limits
            with mock.patch.dict(os.environ, {"VERINEST_ALIAS_ROOT": str(root / "a")}):
                meta = init_deployment(
                    root / "init-32",
                    firecracker=Path("/usr/bin/firecracker"),
                    prefer_bind_mount=False,
                    operations_per_sandbox=32,
                    result_retention_ms=600000,
                    max_options_bytes=8192,
                    max_templates=4,
                    max_timeout_secs=900,
                )
            init_host = json.loads(Path(meta["host_config"]).read_text(encoding="utf-8"))
            init_center = json.loads(Path(meta["center_config"]).read_text(encoding="utf-8"))
            self.assertEqual(init_host["native"]["maintenance"]["max_operations_per_sandbox"], 32)
            self.assertEqual(init_host["inbox"]["max_options_bytes"], 8192)
            self.assertEqual(init_host["native"]["max_timeout_secs"], 900)
            self.assertEqual(init_center["bounds"]["result_retention_ms"], 600000)
            self.assertEqual(init_center["bounds"]["max_options_bytes"], 8192)
            self.assertEqual(init_center["template_registry"]["max_templates_global"], 4)
            self.assertEqual(init_center["redis"]["max_block_bytes"], 64 * 1024 * 1024)
            self.assertEqual(
                init_center["redis"]["memory_bytes"], 64 * 1024 * 1024 * 4 + 16 * 1024 * 1024
            )
            self.assertEqual(init_host["inbox"]["max_operations_per_session"], 32)
            self.assertEqual(init_center["bounds"]["operations_per_sandbox"], 32)


if __name__ == "__main__":
    unittest.main()
