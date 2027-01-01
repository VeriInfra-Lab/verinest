"""Unit tests for SDK -> Center long-poll status queries and polling fallback."""

from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import sys
import threading
import time
import unittest
from urllib.parse import parse_qs, urlsplit

_SDK_ROOT = Path(__file__).resolve().parents[1]
if str(_SDK_ROOT) not in sys.path:
    sys.path.insert(0, str(_SDK_ROOT))

from verinest import VeriNestClient  # noqa: E402

TEST_API_KEY = "verinest-unit-test-api-key-000000000001"


class LongPollMockState:
    def __init__(self, *, support_long_poll: bool) -> None:
        self.lock = threading.Lock()
        self.event = threading.Event()
        self.support_long_poll = support_long_poll
        self.phase = "running"
        self.version = 1
        self.window = 1
        self.sequence = 0
        self.status_queries: list[dict[str, object]] = []
        self.instant_countdown = 0


def make_handler(state: LongPollMockState):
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
                self._send_json(200, {"window": state.window})
                return
            if path.startswith("/sandproof/lifecycle/sessions/"):
                session = path[len("/sandproof/lifecycle/sessions/") :]
                wait_ms = int(query["wait_ms"][0]) if "wait_ms" in query else 0
                while_phase = query["while_phase"][0] if "while_phase" in query else None
                with state.lock:
                    state.status_queries.append(
                        {"session": session, "wait_ms": wait_ms, "while_phase": while_phase}
                    )
                    if not state.support_long_poll:
                        if state.instant_countdown > 0:
                            state.instant_countdown -= 1
                        else:
                            if state.phase == "unloading":
                                state.phase = "unloaded"
                            elif state.phase == "resuming":
                                state.phase = "running"
                            elif state.phase == "terminating":
                                state.phase = "cleaned"
                            elif state.phase == "creating":
                                state.phase = "running"
                        payload = _session_payload(session, state)
                        self._send_json(200, payload)
                        return

                    should_wait = wait_ms > 0 and while_phase == state.phase
                if should_wait:
                    state.event.wait(timeout=min(wait_ms, 15000) / 1000.0)
                with state.lock:
                    payload = _session_payload(session, state)
                self._send_json(200, payload)
                return
            if path.startswith("/sandboxes/"):
                sb_id = path[len("/sandboxes/") :]
                self._send_json(
                    200,
                    {
                        "sandboxID": sb_id,
                        "templateID": "base-r1",
                        "clientID": "tenant-1",
                        "envdVersion": "0.9.0",
                        "envdAccessToken": "tok-lp",
                        "domain": "verinest.local",
                        "state": "running",
                        "lifecycle": {"onTimeout": "kill", "autoResume": False},
                    },
                )
                return
            self._send_json(404, {"code": 404, "message": "Not Found"})

        def do_POST(self) -> None:  # noqa: N802
            if self.headers.get("X-API-Key") != TEST_API_KEY:
                self._send_json(401, {"code": 401, "message": "Unauthorized"})
                return
            length = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(length).decode("utf-8")) if length else {}
            path = urlsplit(self.path).path
            if path == "/sandproof/lifecycle/create":
                with state.lock:
                    state.phase = "creating"
                    state.version = 1
                    state.sequence = int(body["sequence"])
                    state.event.clear()
                    self._send_json(
                        202,
                        {
                            "session": "sb-lp-1",
                            "key": {
                                "deployment": "test",
                                "owner": "1",
                                "window": body["window"],
                                "sequence": body["sequence"],
                            },
                            "accepted_version": 1,
                        },
                    )
                return
            if path.startswith("/sandproof/lifecycle/sessions/"):
                rest = path[len("/sandproof/lifecycle/sessions/") :]
                session, action = rest.split("/", 1)
                with state.lock:
                    state.version += 1
                    state.sequence = int(body["sequence"])
                    state.phase = {
                        "unload": "unloading",
                        "resume": "resuming",
                        "destroy": "terminating",
                    }[action]
                    state.event.clear()
                    self._send_json(
                        202,
                        {
                            "session": session,
                            "key": {
                                "deployment": "test",
                                "owner": "1",
                                "window": body["window"],
                                "sequence": body["sequence"],
                            },
                            "accepted_version": state.version,
                        },
                    )
                return
            self._send_json(404, {"code": 404, "message": "Not Found"})

    return Handler


def _session_payload(session: str, state: LongPollMockState) -> dict[str, object]:
    return {
        "session": session,
        "operation": {
            "deployment": "test",
            "owner": "1",
            "window": state.window,
            "sequence": max(1, state.sequence),
        },
        "current_version": state.version,
        "phase": state.phase,
        "unload_outcome": None,
        "create_refusal": None,
    }


class TestSdkLongPoll(unittest.TestCase):
    def _start_server(self, state: LongPollMockState) -> ThreadingHTTPServer:
        server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(state))
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.shutdown)
        self.addCleanup(server.server_close)
        return server

    def test_status_explicit_wait_ms_and_while_phase_query_params(self) -> None:
        state = LongPollMockState(support_long_poll=True)
        state.phase = "unloading"
        server = self._start_server(state)
        client = VeriNestClient(f"http://127.0.0.1:{server.server_port}", TEST_API_KEY)

        def _transition() -> None:
            time.sleep(0.03)
            with state.lock:
                state.phase = "unloaded"
                state.event.set()

        t = threading.Thread(target=_transition, daemon=True)
        t.start()
        started = time.monotonic()
        view = client.status("sb-lp-1", wait_ms=2000, while_phase="unloading")
        elapsed = time.monotonic() - started
        t.join(timeout=1.0)

        self.assertEqual(view.phase, "unloaded")
        self.assertLess(elapsed, 0.5)
        self.assertEqual(len(state.status_queries), 1)
        self.assertEqual(state.status_queries[0]["wait_ms"], 2000)
        self.assertEqual(state.status_queries[0]["while_phase"], "unloading")

    def test_lifecycle_waits_wake_immediately_without_sleeping(self) -> None:
        state = LongPollMockState(support_long_poll=True)
        server = self._start_server(state)
        sleeps: list[float] = []
        client = VeriNestClient(
            f"http://127.0.0.1:{server.server_port}",
            TEST_API_KEY,
            poll_interval=0.05,
            sleep=sleeps.append,
        )

        # 1) create_lifecycle(wait_ready=True)
        def _finish_create() -> None:
            time.sleep(0.03)
            with state.lock:
                state.phase = "running"
                state.event.set()

        t = threading.Thread(target=_finish_create, daemon=True)
        t.start()
        sb = client.create_lifecycle({"template_revision": "base-r1"}, wait_ready=True, poll_timeout=10.0)
        t.join(timeout=1.0)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sleeps, [])
        self.assertEqual(state.status_queries[-1]["while_phase"], "creating")
        self.assertEqual(state.status_queries[-1]["wait_ms"], 5000)

        # 2) pause(wait=True)
        def _finish_pause() -> None:
            time.sleep(0.03)
            with state.lock:
                state.phase = "unloaded"
                state.event.set()

        t = threading.Thread(target=_finish_pause, daemon=True)
        t.start()
        paused = sb.pause(wait=True, poll_timeout=2.5)
        t.join(timeout=1.0)
        self.assertEqual(paused.phase, "unloaded")
        self.assertEqual(sleeps, [])
        self.assertEqual(state.status_queries[-1]["while_phase"], "unloading")
        self.assertLessEqual(int(state.status_queries[-1]["wait_ms"]), 2500)

        # 3) resume(wait=True)
        def _finish_resume() -> None:
            time.sleep(0.03)
            with state.lock:
                state.phase = "running"
                state.event.set()

        t = threading.Thread(target=_finish_resume, daemon=True)
        t.start()
        sb.resume(wait=True, poll_timeout=5.0)
        t.join(timeout=1.0)
        self.assertEqual(sb.phase, "running")
        self.assertEqual(sleeps, [])
        self.assertEqual(state.status_queries[-1]["while_phase"], "resuming")

        # 4) destroy(wait=True)
        def _finish_destroy() -> None:
            time.sleep(0.03)
            with state.lock:
                state.phase = "cleaned"
                state.event.set()

        t = threading.Thread(target=_finish_destroy, daemon=True)
        t.start()
        destroyed = sb.destroy(wait=True, poll_timeout=5.0)
        t.join(timeout=1.0)
        assert destroyed is not None
        self.assertEqual(destroyed.phase, "cleaned")
        self.assertEqual(sleeps, [])
        self.assertEqual(state.status_queries[-1]["while_phase"], "terminating")

    def test_instant_reply_legacy_server_falls_back_to_poll_interval_without_busy_spin(self) -> None:
        state = LongPollMockState(support_long_poll=False)
        state.phase = "running"
        state.version = 1
        state.instant_countdown = 3
        server = self._start_server(state)
        sleeps: list[float] = []
        fake_now = [0.0]

        def _fake_sleep(seconds: float) -> None:
            sleeps.append(seconds)
            fake_now[0] += seconds

        client = VeriNestClient(
            f"http://127.0.0.1:{server.server_port}",
            TEST_API_KEY,
            poll_interval=0.05,
            clock=lambda: fake_now[0],
            sleep=_fake_sleep,
        )
        view = client.pause("sb-legacy-1", expected_version=1, wait=True, poll_timeout=10.0)
        self.assertEqual(view.phase, "unloaded")
        # 3 instant "unloading" replies must trigger 3 bounded backoff sleeps (no busy spin).
        self.assertEqual(len(sleeps), 3)
        self.assertAlmostEqual(sleeps[0], 0.05)
        self.assertAlmostEqual(sleeps[1], 0.075)
        self.assertAlmostEqual(sleeps[2], 0.1125)
        self.assertEqual(len(state.status_queries), 4)


if __name__ == "__main__":
    unittest.main()
