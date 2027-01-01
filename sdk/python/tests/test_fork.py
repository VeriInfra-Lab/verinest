"""Unit tests for Mode 1 live fork SDK client, Sandbox handle, and CLI."""

from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import io
import json
from pathlib import Path
import sys
import threading
import unittest
from contextlib import redirect_stdout
from urllib.parse import parse_qs, urlsplit

_SDK_ROOT = Path(__file__).resolve().parents[1]
if str(_SDK_ROOT) not in sys.path:
    sys.path.insert(0, str(_SDK_ROOT))

from verinest import (  # noqa: E402
    IdlePolicy,
    Sandbox,
    VeriNestCapacityError,
    VeriNestClient,
)
from verinest.cli import main as cli_main  # noqa: E402

TEST_API_KEY = "verinest-fork-test-api-key-000000000001"


class ForkMockState:
    def __init__(self, *, refuse_fork: bool = False) -> None:
        self.lock = threading.Lock()
        self.window = 1
        self.next_seq = 1
        self.fork_requests: list[tuple[str, dict[str, object]]] = []
        self.status_queries: list[dict[str, object]] = []
        self.child_polls = 0
        self.refuse_fork = refuse_fork
        self.child_id = "sandbox-2"


def make_handler(state: ForkMockState):
    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *_args):
            pass

        def _send_json(self, status: int, payload: object) -> None:
            raw = json.dumps(payload).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def do_GET(self) -> None:  # noqa: N802
            if self.headers.get("X-API-Key") != TEST_API_KEY:
                self._send_json(401, {"code": 401, "message": "Unauthorized"})
                return
            parsed = urlsplit(self.path)
            path = parsed.path
            query = parse_qs(parsed.query)
            if path == "/sandproof/lifecycle/request-window":
                with state.lock:
                    self._send_json(
                        200, {"window": state.window, "next_sequence": state.next_seq}
                    )
                return
            if path.startswith("/sandproof/lifecycle/sessions/"):
                session = path[len("/sandproof/lifecycle/sessions/") :]
                with state.lock:
                    state.status_queries.append(
                        {
                            "session": session,
                            "wait_ms": int(query["wait_ms"][0]) if "wait_ms" in query else 0,
                            "while_phase": query.get("while_phase", [None])[0],
                        }
                    )
                    if session == state.child_id:
                        state.child_polls += 1
                        if state.refuse_fork:
                            self._send_json(
                                200,
                                {
                                    "session": session,
                                    "operation": {
                                        "deployment": "dev",
                                        "owner": "1",
                                        "window": state.window,
                                        "sequence": 1,
                                    },
                                    "current_version": 2,
                                    "phase": "terminating",
                                    "unload_outcome": None,
                                    "create_refusal": "capacity",
                                },
                            )
                            return
                        phase = "creating" if state.child_polls == 1 else "running"
                        self._send_json(
                            200,
                            {
                                "session": session,
                                "operation": {
                                    "deployment": "dev",
                                    "owner": "1",
                                    "window": state.window,
                                    "sequence": 1,
                                },
                                "current_version": 1,
                                "phase": phase,
                                "unload_outcome": None,
                                "create_refusal": None,
                            },
                        )
                        return
                    self._send_json(404, {"code": 404, "message": "not found"})
                return
            if path == f"/sandboxes/{state.child_id}":
                self._send_json(
                    200,
                    {
                        "sandboxID": state.child_id,
                        "templateID": "base",
                        "clientID": "c-2",
                        "envdVersion": "1.0.0",
                        "envdAccessToken": "tok-child-secret",
                        "domain": "child.local",
                        "lifecycle": {"onTimeout": "pause", "autoResume": True},
                    },
                )
                return
            self._send_json(404, {"code": 404, "message": "unknown path"})

        def do_POST(self) -> None:  # noqa: N802
            if self.headers.get("X-API-Key") != TEST_API_KEY:
                self._send_json(401, {"code": 401, "message": "Unauthorized"})
                return
            length = int(self.headers.get("Content-Length", "0"))
            body = json.loads(self.rfile.read(length).decode("utf-8"))
            parsed = urlsplit(self.path)
            if parsed.path.startswith("/sandproof/lifecycle/sessions/") and parsed.path.endswith(
                "/fork"
            ):
                parent_id = parsed.path[len("/sandproof/lifecycle/sessions/") : -len("/fork")]
                with state.lock:
                    state.fork_requests.append((parent_id, body))
                    state.next_seq = max(state.next_seq, int(body["sequence"]) + 1)
                    self._send_json(
                        202,
                        {
                            "session": state.child_id,
                            "key": {
                                "deployment": "dev",
                                "owner": "1",
                                "window": body["window"],
                                "sequence": body["sequence"],
                            },
                            "accepted_version": 1,
                        },
                    )
                return
            self._send_json(404, {"code": 404, "message": "unknown path"})

    return Handler


class ForkSdkTests(unittest.TestCase):
    def _serve(self, state: ForkMockState):
        server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(state))
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.shutdown)
        self.addCleanup(server.server_close)
        port = server.server_address[1]
        return f"http://127.0.0.1:{port}"

    def test_client_fork_waits_for_running_and_fetches_child_token(self) -> None:
        state = ForkMockState()
        base_url = self._serve(state)
        client = VeriNestClient(base_url=base_url, api_key=TEST_API_KEY)
        policy = IdlePolicy.from_seconds(30, on_timeout="pause", auto_resume=True)

        child = client.fork(
            "sandbox-1",
            expected_parent_version=2,
            timeout=120,
            max_lifetime=600,
            startup_timeout=30,
            env_vars={"ROLE": "child"},
            metadata={"tag": "forked"},
            idle_policy=policy,
        )

        self.assertEqual(child.sandbox_id, "sandbox-2")
        self.assertEqual(child.phase, "running")
        self.assertEqual(child.current_version, 1)
        self.assertEqual(child.envd_access_token, "tok-child-secret")
        self.assertTrue(child.auto_resume)

        self.assertEqual(len(state.fork_requests), 1)
        parent_id, req = state.fork_requests[0]
        self.assertEqual(parent_id, "sandbox-1")
        self.assertEqual(req["window"], 1)
        self.assertEqual(req["sequence"], 1)
        self.assertEqual(req["expected_parent_version"], 2)
        self.assertEqual(req["timeout_ms"], 120_000)
        self.assertEqual(req["max_lifetime_ms"], 600_000)
        self.assertEqual(req["startup_timeout_ms"], 30_000)
        self.assertEqual(req["env_vars"], {"ROLE": "child"})
        self.assertEqual(req["metadata"], {"tag": "forked"})
        self.assertEqual(req["idle_policy"], policy.to_dict())

        self.assertGreaterEqual(len(state.status_queries), 2)
        self.assertEqual(state.status_queries[0]["while_phase"], "creating")
        self.assertGreater(state.status_queries[0]["wait_ms"], 0)

    def test_sandbox_fork_delegates_and_wait_false_returns_creating(self) -> None:
        state = ForkMockState()
        base_url = self._serve(state)
        client = VeriNestClient(base_url=base_url, api_key=TEST_API_KEY)
        parent = Sandbox(client, sandbox_id="sandbox-1", current_version=3, phase="unloaded")

        child = parent.fork(wait=False)
        self.assertEqual(child.sandbox_id, "sandbox-2")
        self.assertEqual(child.phase, "creating")
        self.assertIsNone(child.envd_access_token)
        self.assertEqual(state.fork_requests[0][1]["expected_parent_version"], 3)
        self.assertEqual(state.status_queries, [])

    def test_fork_refusal_raises_capacity_error(self) -> None:
        state = ForkMockState(refuse_fork=True)
        base_url = self._serve(state)
        client = VeriNestClient(base_url=base_url, api_key=TEST_API_KEY)
        with self.assertRaises(VeriNestCapacityError):
            client.fork("sandbox-1")

    def test_cli_fork_emits_json_and_forwards_flags(self) -> None:
        state = ForkMockState()
        base_url = self._serve(state)
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(
                [
                    "--url",
                    base_url,
                    "--api-key",
                    TEST_API_KEY,
                    "fork",
                    "sandbox-1",
                    "--expected-parent-version",
                    "2",
                    "--timeout",
                    "90",
                    "--max-lifetime",
                    "300",
                    "--startup-timeout",
                    "15",
                    "--env",
                    "K=V",
                    "--meta",
                    "M=N",
                    "--idle-timeout-s",
                    "60",
                    "--on-timeout",
                    "pause",
                    "--no-auto-resume",
                    "--json",
                ]
            )
        self.assertEqual(rc, 0)
        out = json.loads(buf.getvalue())
        self.assertEqual(out["sandbox_id"], "sandbox-2")
        self.assertEqual(out["phase"], "running")
        parent_id, req = state.fork_requests[0]
        self.assertEqual(parent_id, "sandbox-1")
        self.assertEqual(req["expected_parent_version"], 2)
        self.assertEqual(req["timeout_ms"], 90_000)
        self.assertEqual(req["max_lifetime_ms"], 300_000)
        self.assertEqual(req["startup_timeout_ms"], 15_000)
        self.assertEqual(req["env_vars"], {"K": "V"})
        self.assertEqual(req["metadata"], {"M": "N"})
        self.assertEqual(
            req["idle_policy"],
            {"idle_timeout_ms": 60_000, "on_timeout": "pause", "auto_resume": False},
        )


if __name__ == "__main__":
    unittest.main()
