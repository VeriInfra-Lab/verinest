"""High-level VeriNest Python client for Mode 1 sandbox lifecycle and data plane."""

from __future__ import annotations

import base64
import os
import time
from typing import Any, Callable, Iterable
import urllib.parse

from .protocol import (
    ACCESS_TOKEN_HEADER,
    LIFECYCLE_PREFIX,
    LIFECYCLE_VERSION_HEADER,
    READYZ_PATH,
    VeriNestAuthError,
    VeriNestCapacityError,
    VeriNestConflictError,
    VeriNestError,
    VeriNestExecError,
    VeriNestNotFoundError,
    VeriNestProtocolError,
    VeriNestUnsupportedError,
    ExecResult,
    HttpTransport,
    IdlePolicy,
    PublicAcceptance,
    ReadyStatus,
    RetryConfig,
    SandboxSummary,
    SessionStatus,
    WindowSequenceManager,
    encode_connect_frame,
    encode_list_metadata,
    parse_process_start_stream,
    poll_until,
)

DEFAULT_BASE_URL = "http://127.0.0.1:3000"


def _path_segment(value: str, label: str = "identifier") -> str:
    if not value or value in (".", "..") or "/" in value or "\0" in value:
        raise ValueError(f"invalid {label}: {value!r}")
    return urllib.parse.quote(value, safe="")


def _basic_auth_header(user: str) -> str:
    encoded = base64.b64encode(f"{user}:".encode("utf-8")).decode("ascii")
    return f"Basic {encoded}"


class Sandbox:
    """Handle to a VeriNest sandbox supporting Mode 1 lifecycle and data plane ops."""

    def __init__(
        self,
        client: VeriNestClient,
        *,
        sandbox_id: str,
        template_id: str = "",
        client_id: str = "",
        envd_version: str = "",
        envd_access_token: str | None = None,
        domain: str = "",
        current_version: int | None = None,
        phase: str | None = None,
        auto_resume: bool = False,
        idle_policy: IdlePolicy | None = None,
    ) -> None:
        self.client = client
        self.sandbox_id = sandbox_id
        self.template_id = template_id
        self.client_id = client_id
        self.envd_version = envd_version
        self.envd_access_token = envd_access_token
        self.domain = domain
        self.current_version = current_version
        self.phase = phase
        self.auto_resume = bool(auto_resume)
        self.idle_policy = idle_policy

    def __repr__(self) -> str:
        return (
            f"Sandbox(sandbox_id={self.sandbox_id!r}, phase={self.phase!r}, "
            f"version={self.current_version!r})"
        )

    def __enter__(self) -> Sandbox:
        return self

    def __exit__(self, _exc_type: Any, _exc: Any, _tb: Any) -> None:
        if self.phase not in ("cleaned", "terminating"):
            try:
                self.destroy()
            except VeriNestNotFoundError:
                pass

    def _ensure_data_token(self) -> str:
        if self.envd_access_token:
            return self.envd_access_token
        refreshed = self.client.connect(
            self.sandbox_id,
            renew=self.sandbox_id.startswith("branch-"),
        )
        if not refreshed.envd_access_token:
            raise VeriNestProtocolError(
                f"sandbox {self.sandbox_id!r} has no active envdAccessToken "
                f"(current phase={refreshed.phase!r}); resume it first"
            )
        self.envd_access_token = refreshed.envd_access_token
        self.domain = refreshed.domain or self.domain
        self.envd_version = refreshed.envd_version or self.envd_version
        self.template_id = refreshed.template_id or self.template_id
        self.client_id = refreshed.client_id or self.client_id
        if refreshed.current_version is not None:
            self.current_version = refreshed.current_version
        if refreshed.phase is not None:
            self.phase = refreshed.phase
        return self.envd_access_token

    def _sync_data_response_headers(self, resp_headers: dict[str, str]) -> None:
        if self.phase in ("cleaned", "terminating"):
            return
        stale_version = False
        raw_version = resp_headers.get(LIFECYCLE_VERSION_HEADER)
        if raw_version is not None:
            try:
                parsed_version = int(str(raw_version).strip())
            except (TypeError, ValueError):
                parsed_version = 0
            if parsed_version > 0:
                if self.current_version is None or parsed_version >= self.current_version:
                    version_advanced = (
                        self.current_version is None or parsed_version > self.current_version
                    )
                    self.current_version = parsed_version
                    if self.phase in (None, "unloaded") or version_advanced:
                        self.phase = "running"
                else:
                    stale_version = True
        if not stale_version:
            raw_token = resp_headers.get(ACCESS_TOKEN_HEADER)
            if isinstance(raw_token, str):
                stripped_token = raw_token.strip()
                if stripped_token:
                    self.envd_access_token = stripped_token

    def exec(
        self,
        command: str,
        *,
        cwd: str | None = None,
        envs: dict[str, str] | None = None,
        user: str | None = None,
        timeout: float | None = None,
        shell: str = "/bin/bash",
        shell_args: list[str] | None = None,
        check: bool = False,
    ) -> ExecResult:
        """Execute a command via envd ConnectRPC ``POST /process.Process/Start``."""
        token = self._ensure_data_token()
        args = ["-l", "-c", command] if shell_args is None else [*shell_args, command]
        process_cfg: dict[str, Any] = {"cmd": shell, "args": args}
        if envs:
            process_cfg["envs"] = dict(envs)
        if cwd is not None:
            process_cfg["cwd"] = cwd
        payload = {"process": process_cfg, "stdin": False}
        body = encode_connect_frame(payload)

        headers = self.client._data_headers(
            token,
            user=user,
            extra={
                "Content-Type": "application/connect+json",
                "Connect-Protocol-Version": "1",
                "Connect-Accept-Encoding": "identity",
            },
        )
        effective_timeout = self.client.exec_timeout if timeout is None else timeout
        if effective_timeout is not None and effective_timeout > 0:
            headers["Connect-Timeout-Ms"] = str(int(effective_timeout * 1000))
            socket_timeout: float | None = float(effective_timeout) + 10.0
        else:
            socket_timeout = effective_timeout

        status, resp_headers, raw = self.client.transport.request_raw(
            "POST",
            "/process.Process/Start",
            headers=headers,
            body=body,
            idempotent=False,
            timeout=socket_timeout,
            retry_on_retry_after_503=True,
        )
        if status != 200:
            raise VeriNestProtocolError(
                f"unexpected HTTP {status} from /process.Process/Start",
                status_code=status,
            )
        self._sync_data_response_headers(resp_headers)
        result = parse_process_start_stream(raw)
        if check and result.exit_code != 0:
            raise VeriNestExecError(
                f"command exited with status {result.exit_code}: {result.stderr.strip() or command}",
                exit_code=result.exit_code,
                stdout=result.stdout,
                stderr=result.stderr,
            )
        return result

    def read_file(
        self,
        path: str,
        *,
        user: str | None = None,
        binary: bool = False,
        timeout: float | None = None,
    ) -> str | bytes:
        """Read a file from the sandbox via ``GET /files?path=...``."""
        token = self._ensure_data_token()
        params: dict[str, str] = {"path": path}
        if user is not None:
            params["username"] = user
        query = urllib.parse.urlencode(params)
        headers = self.client._data_headers(token, user=user)
        status, resp_headers, data = self.client.transport.request_raw(
            "GET",
            f"/files?{query}",
            headers=headers,
            idempotent=True,
            timeout=timeout,
            retry_on_retry_after_503=True,
        )
        if status != 200:
            raise VeriNestProtocolError(
                f"unexpected HTTP {status} reading file {path!r}",
                status_code=status,
            )
        self._sync_data_response_headers(resp_headers)
        return data if binary else data.decode("utf-8", errors="replace")

    def write_file(
        self,
        path: str,
        content: str | bytes,
        *,
        user: str | None = None,
        timeout: float | None = None,
    ) -> list[dict[str, Any]]:
        """Write a file in the sandbox via ``POST /files?path=...`` (octet-stream)."""
        token = self._ensure_data_token()
        raw = content.encode("utf-8") if isinstance(content, str) else bytes(content)
        params: dict[str, str] = {"path": path}
        if user is not None:
            params["username"] = user
        query = urllib.parse.urlencode(params)
        headers = self.client._data_headers(
            token,
            user=user,
            extra={"Content-Type": "application/octet-stream"},
        )
        status, resp_headers, data = self.client.transport.request_raw(
            "POST",
            f"/files?{query}",
            headers=headers,
            body=raw,
            idempotent=False,
            timeout=timeout,
            retry_on_retry_after_503=True,
        )
        if status != 200:
            raise VeriNestProtocolError(
                f"unexpected HTTP {status} writing file {path!r}",
                status_code=status,
            )
        self._sync_data_response_headers(resp_headers)
        if not data:
            return [{"name": path.rsplit("/", 1)[-1], "path": path, "type": "file"}]
        import json

        parsed = json.loads(data.decode("utf-8"))
        return parsed if isinstance(parsed, list) else [parsed]

    def health(self, *, timeout: float | None = None) -> bool:
        """Check guest envd liveness via ``GET /health``; returns ``False`` on 4xx/5xx."""
        token = self._ensure_data_token()
        headers = self.client._data_headers(token)
        try:
            status, resp_headers, _ = self.client.transport.request_raw(
                "GET",
                "/health",
                headers=headers,
                idempotent=True,
                timeout=timeout,
            )
        except VeriNestError as exc:
            if exc.status_code is not None and 400 <= exc.status_code < 600:
                return False
            raise
        if status in (200, 204):
            self._sync_data_response_headers(resp_headers)
            return True
        return False

    def status(self) -> SessionStatus:
        """Fetch current lifecycle status and synchronize local version."""
        view = self.client.status(self.sandbox_id)
        self.current_version = view.current_version
        self.phase = view.phase
        return view

    def pause(self, *, wait: bool = True, poll_timeout: float | None = None) -> SessionStatus:
        """Persistently unload/pause this sandbox (snapshot RAM + disk)."""
        view = self.client.pause(
            self.sandbox_id,
            expected_version=self.current_version,
            wait=wait,
            poll_timeout=poll_timeout,
        )
        self.current_version = view.current_version
        self.phase = view.phase
        # Unload revokes the previous incarnation's data token unless auto_resume keeps it valid.
        if not self.auto_resume:
            self.envd_access_token = None
        return view

    def _auto_pause_enabled(self) -> bool:
        return bool(self.auto_resume or self.idle_policy is not None)

    def resume(self, *, wait: bool = True, poll_timeout: float | None = None) -> Sandbox:
        """Resume an unloaded sandbox and refresh its envd access token."""
        resumed = self.client.resume(
            self.sandbox_id,
            expected_version=self.current_version,
            wait=wait,
            poll_timeout=poll_timeout,
            _auto_pause_retry=self._auto_pause_enabled(),
        )
        self.current_version = resumed.current_version
        self.phase = resumed.phase
        self.envd_access_token = resumed.envd_access_token
        self.domain = resumed.domain or self.domain
        self.envd_version = resumed.envd_version or self.envd_version
        return self

    def fork(
        self,
        *,
        expected_parent_version: int | None = None,
        timeout: int | None = None,
        max_lifetime: int | None = None,
        startup_timeout: int | None = None,
        env_vars: dict[str, str] | None = None,
        metadata: dict[str, str] | None = None,
        idle_policy: IdlePolicy | dict[str, Any] | None = None,
        wait: bool = True,
        poll_timeout: float | None = None,
    ) -> Sandbox:
        """Mode 1: fork this committed, unloaded sandbox into a fresh sandbox."""
        return self.client.fork(
            self.sandbox_id,
            expected_parent_version=(
                self.current_version
                if expected_parent_version is None
                else expected_parent_version
            ),
            timeout=timeout,
            max_lifetime=max_lifetime,
            startup_timeout=startup_timeout,
            env_vars=env_vars,
            metadata=metadata,
            idle_policy=idle_policy,
            wait=wait,
            poll_timeout=poll_timeout,
        )

    def destroy(
        self,
        *,
        wait: bool = True,
        poll_timeout: float | None = None,
        force_e2b_delete: bool = False,
    ) -> SessionStatus | None:
        """Terminate and clean up this sandbox."""
        result = self.client.destroy(
            self.sandbox_id,
            expected_version=self.current_version,
            wait=wait,
            poll_timeout=poll_timeout,
            force_e2b_delete=force_e2b_delete,
            _auto_pause_retry=self._auto_pause_enabled(),
        )
        self.envd_access_token = None
        if result is not None:
            self.current_version = result.current_version
            self.phase = result.phase
        else:
            self.phase = "cleaned"
        return result

    def set_timeout(self, seconds: int) -> None:
        """Update remaining sandbox lifetime in seconds."""
        self.client.set_timeout(self.sandbox_id, seconds)

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "sandbox_id": self.sandbox_id,
            "template_id": self.template_id,
            "client_id": self.client_id,
            "envd_version": self.envd_version,
            "domain": self.domain,
            "current_version": self.current_version,
            "phase": self.phase,
        }
        if self.auto_resume or self.idle_policy is not None:
            out["auto_resume"] = self.auto_resume
        if self.idle_policy is not None:
            out["idle_policy"] = self.idle_policy.to_dict()
        return out


class VeriNestClient:
    """Official stdlib-only client for ``sandproof-center`` management, lifecycle, and envd APIs."""

    def __init__(
        self,
        base_url: str | None = None,
        api_key: str | None = None,
        *,
        timeout: float = 30.0,
        exec_timeout: float = 300.0,
        default_poll_timeout: float = 300.0,
        retry_config: RetryConfig | None = None,
        transport: HttpTransport | None = None,
        poll_interval: float = 0.02,
        clock: Callable[[], float] = time.monotonic,
        sleep: Callable[[float], None] = time.sleep,
    ) -> None:
        resolved_url = (
            base_url
            or os.environ.get("VERINEST_URL")
            or os.environ.get("SANDPROOF_URL")
            or DEFAULT_BASE_URL
        )
        resolved_key = (
            api_key
            if api_key is not None
            else (
                os.environ.get("VERINEST_API_KEY")
                or os.environ.get("SANDPROOF_API_KEY")
                or ""
            )
        )
        self.base_url = resolved_url.rstrip("/")
        self.api_key = resolved_key
        self.timeout = float(timeout)
        self.exec_timeout = float(exec_timeout)
        self.default_poll_timeout = float(default_poll_timeout)
        self.poll_interval = poll_interval
        self._clock = clock
        self._sleep = sleep
        self.transport = transport or HttpTransport(
            self.base_url,
            timeout=self.timeout,
            retry_config=retry_config,
            sleep=sleep,
        )
        self.window_manager = WindowSequenceManager()
        self._last_server_window: tuple[int, int | None] | None = None

    def close(self) -> None:
        """Close idle keep-alive connections held by the underlying transport."""
        self.transport.close()

    def __enter__(self) -> VeriNestClient:
        return self

    def __exit__(self, _exc_type: Any, _exc: Any, _tb: Any) -> None:
        self.close()

    def _effective_poll_timeout(self, poll_timeout: float | None) -> float:
        return self.default_poll_timeout if poll_timeout is None else float(poll_timeout)

    def _submit_with_409_retry(
        self,
        submit: Callable[[int, int, int | None], Any],
        *,
        target_version: int | None,
        sandbox_id: str | None,
        explicit_version: bool,
        auto_pause_retry: bool = False,
    ) -> Any:
        """Submit a lifecycle mutation with strict single-retry handling for real HTTP 409.

        ``sandproof-center`` emits generic ``{"code": 409, "message": "Conflict"}``
        with no reason enum. Retry AT MOST ONCE and ONLY when read-only server state
        proves a safe transient skew:
          1. Request window rotated (``fresh_window != used_window``) OR server
             ``next_sequence > used_seq + 1`` (concurrent client advanced sequence).
          2. For auto-pause-enabled ``Sandbox`` handles (``resume`` / ``destroy`` /
             ``__exit__``), read-only ``status()`` shows
             ``phase in ("unloaded", "paused") and current_version == target_version + 1``.
        All other 409s (altered replay, ``fork()`` on a ``Running`` parent, F11
        ``Pause`` vs ``Destroy`` races) raise ``VeriNestConflictError`` immediately
        without sending a second mutation request.
        """
        used_window, used_seq = self._allocate_key()
        try:
            return submit(used_window, used_seq, target_version)
        except VeriNestConflictError as exc:
            self._last_server_window = None
            try:
                fresh_window = self.request_window()
            except VeriNestError:
                raise exc from None
            server_next_seq: int | None = None
            if (
                self._last_server_window is not None
                and self._last_server_window[0] == fresh_window
            ):
                server_next_seq = self._last_server_window[1]
            if fresh_window != used_window or (
                server_next_seq is not None and server_next_seq > used_seq + 1
            ):
                retry_window, retry_seq = self._allocate_key()
                return submit(retry_window, retry_seq, target_version)
            if (
                auto_pause_retry
                and sandbox_id is not None
                and target_version is not None
            ):
                try:
                    st = self.status(sandbox_id)
                except VeriNestError:
                    raise exc from None
                if (
                    st.phase in ("unloaded", "paused")
                    and st.current_version == target_version + 1
                ):
                    retry_window, retry_seq = self._allocate_key()
                    return submit(retry_window, retry_seq, st.current_version)
            raise

    def _mgmt_headers(self) -> dict[str, str]:
        if not self.api_key:
            raise VeriNestAuthError(
                "missing API key: pass api_key=... or set VERINEST_API_KEY / SANDPROOF_API_KEY"
            )
        return {"X-API-Key": self.api_key}

    def _data_headers(
        self,
        token: str,
        *,
        user: str | None = None,
        extra: dict[str, str] | None = None,
    ) -> dict[str, str]:
        headers = {
            "X-Access-Token": token,
            "Accept-Encoding": "identity",
        }
        if user is not None:
            headers["Authorization"] = _basic_auth_header(user)
        if extra:
            headers.update(extra)
        return headers

    # ------------------------------------------------------------------
    # Readiness & Window management
    # ------------------------------------------------------------------

    def readyz(self) -> ReadyStatus:
        """Query ``GET /sandproof/readyz`` (PR 1 readiness contract)."""
        try:
            _, _, data = self.transport.request_json(
                "GET",
                READYZ_PATH,
                headers=self._mgmt_headers(),
                idempotent=True,
                expected_statuses=(200,),
            )
        except VeriNestNotFoundError as exc:
            raise VeriNestUnsupportedError(
                "server does not expose GET /sandproof/readyz",
                status_code=404,
            ) from exc
        return ReadyStatus.from_dict(data)

    def wait_ready(
        self,
        *,
        timeout: float = 30.0,
        required_templates: Iterable[str] | None = None,
    ) -> ReadyStatus:
        """Poll ``GET /sandproof/readyz`` until ``ready`` is True (and required templates are cached)."""
        req = tuple(str(r) for r in required_templates if r) if required_templates else ()

        def _check() -> tuple[bool, ReadyStatus | None]:
            status = self.readyz()
            if not req:
                return status.ready, status
            req_set = set(req)
            ok = status.ready and any(
                node.healthy
                and node.role == "runtime"
                and node.mode == "accepting"
                and node.templates is not None
                and req_set.issubset(node.templates)
                for node in status.nodes
            )
            return ok, status

        desc = (
            f"cluster readiness with templates {list(req)} (/sandproof/readyz)"
            if req
            else "cluster readiness (/sandproof/readyz)"
        )
        return poll_until(
            _check,
            timeout_s=timeout,
            interval_s=self.poll_interval,
            description=desc,
            clock=self._clock,
            sleep=self._sleep,
        )

    def request_window(self) -> int:
        """Query ``GET /sandproof/lifecycle/request-window`` and return the active window."""
        _, _, data = self.transport.request_json(
            "GET",
            f"{LIFECYCLE_PREFIX}/request-window",
            headers=self._mgmt_headers(),
            idempotent=True,
            expected_statuses=(200,),
        )
        if not isinstance(data, dict) or "window" not in data:
            raise VeriNestProtocolError("malformed request-window response", body=data)
        window = data["window"]
        if window is None:
            raise VeriNestProtocolError(
                "owner request window is exhausted (window=null); cannot issue new mutations",
                body=data,
            )
        raw_next_seq = data.get("next_sequence")
        next_seq = int(raw_next_seq) if isinstance(raw_next_seq, int) and not isinstance(raw_next_seq, bool) else None
        resolved_window = self.window_manager.set_window(int(window), next_sequence=next_seq)
        self._last_server_window = (resolved_window, next_seq)
        return resolved_window

    def _allocate_key(self) -> tuple[int, int]:
        return self.window_manager.allocate(self.request_window)

    # ------------------------------------------------------------------
    # Mode 1: Sandbox lifecycle & E2B-compatible management
    # ------------------------------------------------------------------

    def create(
        self,
        template: str = "base",
        *,
        timeout: int | None = None,
        allow_internet_access: bool | None = False,
        network: dict[str, Any] | None = None,
        metadata: dict[str, str] | None = None,
        env_vars: dict[str, str] | None = None,
        idle_timeout_s: int | None = None,
        on_timeout: str | None = None,
        auto_resume: bool | None = None,
        idle_policy: IdlePolicy | dict[str, Any] | None = None,
        lifecycle_parameters: dict[str, Any] | None = None,
        template_digest: list[int] | None = None,
        resources: dict[str, Any] | None = None,
        prefer_lifecycle: bool = True,
        wait_ready: bool = True,
        poll_timeout: float | None = None,
    ) -> Sandbox:
        """Create a sandbox, preferring idempotent ``create_lifecycle()`` when parameters are available."""
        effective_poll_timeout = self._effective_poll_timeout(poll_timeout)
        resolved_idle_policy: IdlePolicy | None = None
        if idle_policy is not None and idle_timeout_s is not None:
            raise ValueError("cannot specify both idle_policy and idle_timeout_s")
        if idle_policy is not None and (on_timeout is not None or auto_resume is not None):
            raise ValueError("cannot specify on_timeout or auto_resume alongside idle_policy")
        if idle_timeout_s is None and idle_policy is None and (
            on_timeout is not None or auto_resume is not None
        ):
            raise ValueError("on_timeout and auto_resume require idle_timeout_s or idle_policy")
        if idle_policy is not None:
            if isinstance(idle_policy, IdlePolicy):
                resolved_idle_policy = idle_policy
            elif isinstance(idle_policy, dict):
                resolved_idle_policy = IdlePolicy.from_dict(idle_policy)
            else:
                raise ValueError(
                    f"idle_policy must be IdlePolicy or dict, got {type(idle_policy).__name__}"
                )
        elif idle_timeout_s is not None:
            resolved_idle_policy = IdlePolicy.from_seconds(
                idle_timeout_s,
                on_timeout="pause" if on_timeout is None else on_timeout,
                auto_resume=True if auto_resume is None else auto_resume,
            )

        if lifecycle_parameters is not None:
            if not isinstance(lifecycle_parameters, dict):
                raise ValueError(
                    f"lifecycle_parameters must be a dict, got {type(lifecycle_parameters).__name__}"
                )
            if "idle_policy" in lifecycle_parameters:
                raise ValueError(
                    "idle_policy must be passed via idle_policy=... or idle_timeout_s=..., "
                    "not inside lifecycle_parameters"
                )
            return self.create_lifecycle(
                lifecycle_parameters,
                idle_policy=resolved_idle_policy,
                wait_ready=wait_ready,
                poll_timeout=effective_poll_timeout,
            )

        if prefer_lifecycle and template_digest is not None and resources is not None:
            # Build exact CreateParameters required by POST /sandproof/lifecycle/create.
            import json as _json

            opts_obj: dict[str, Any] = {}
            if allow_internet_access is not None:
                opts_obj["allow_internet_access"] = bool(allow_internet_access)
            if network is not None:
                opts_obj["network"] = network
            if metadata is not None:
                opts_obj["metadata"] = dict(metadata)
            if env_vars is not None:
                opts_obj["envVars"] = dict(env_vars)
            timeout_ms = int(timeout if timeout is not None else 300) * 1000
            lc_params: dict[str, Any] = {
                "template_revision": template,
                "template_digest": list(template_digest),
                "resources": dict(resources),
                "options": list(_json.dumps(opts_obj, separators=(",", ":")).encode("utf-8")),
                "startup_timeout_ms": min(timeout_ms, 300_000),
                "timeout_ms": timeout_ms,
                "max_lifetime_ms": timeout_ms,
            }
            return self.create_lifecycle(
                lc_params,
                idle_policy=resolved_idle_policy,
                wait_ready=wait_ready,
                poll_timeout=effective_poll_timeout,
            )

        body: dict[str, Any] = {"templateID": template}
        if timeout is not None:
            body["timeout"] = int(timeout)
        if allow_internet_access is not None:
            body["allow_internet_access"] = bool(allow_internet_access)
        if network is not None:
            body["network"] = network
        if metadata is not None:
            body["metadata"] = dict(metadata)
        if env_vars is not None:
            body["envVars"] = dict(env_vars)
        if resolved_idle_policy is not None:
            body["idle_policy"] = resolved_idle_policy.to_dict()

        _, _, session = self.transport.request_json(
            "POST",
            "/v2/sandboxes",
            headers=self._mgmt_headers(),
            json_body=body,
            idempotent=False,
            expected_statuses=(201,),
        )
        sandbox_id = str(session["sandboxID"])
        return Sandbox(
            self,
            sandbox_id=sandbox_id,
            template_id=str(session.get("templateID", template)),
            client_id=str(session.get("clientID", "")),
            envd_version=str(session.get("envdVersion", "")),
            envd_access_token=str(session["envdAccessToken"]),
            domain=str(session.get("domain", "")),
            current_version=1,
            phase="running",
            auto_resume=resolved_idle_policy.auto_resume if resolved_idle_policy is not None else False,
            idle_policy=resolved_idle_policy,
        )

    def create_lifecycle(
        self,
        parameters: dict[str, Any],
        *,
        idle_policy: IdlePolicy | dict[str, Any] | None = None,
        wait_ready: bool = True,
        poll_timeout: float | None = None,
    ) -> Sandbox:
        """Idempotent lifecycle create via ``POST /sandproof/lifecycle/create``."""
        effective_poll_timeout = self._effective_poll_timeout(poll_timeout)
        if not isinstance(parameters, dict):
            raise ValueError(f"parameters must be a dict, got {type(parameters).__name__}")
        if "idle_policy" in parameters:
            raise ValueError(
                "idle_policy must be passed via idle_policy=... (top-level PublicCreateRequest field), "
                "not inside parameters"
            )
        resolved_idle_policy: IdlePolicy | None = None
        if idle_policy is not None:
            if isinstance(idle_policy, IdlePolicy):
                resolved_idle_policy = idle_policy
            elif isinstance(idle_policy, dict):
                resolved_idle_policy = IdlePolicy.from_dict(idle_policy)
            else:
                raise ValueError(
                    f"idle_policy must be IdlePolicy or dict, got {type(idle_policy).__name__}"
                )

        def _submit_create(window: int, sequence: int, _ver: int | None) -> Any:
            payload: dict[str, Any] = {
                "window": window,
                "sequence": sequence,
                "parameters": parameters,
            }
            if resolved_idle_policy is not None:
                payload["idle_policy"] = resolved_idle_policy.to_dict()
            _, _, accepted_raw = self.transport.request_json(
                "POST",
                f"{LIFECYCLE_PREFIX}/create",
                headers=self._mgmt_headers(),
                json_body=payload,
                idempotent=True,
                expected_statuses=(202,),
            )
            return accepted_raw

        accepted_raw = self._submit_with_409_retry(
            _submit_create,
            target_version=None,
            sandbox_id=None,
            explicit_version=True,
        )
        accepted = PublicAcceptance.from_dict(accepted_raw)
        sb = Sandbox(
            self,
            sandbox_id=accepted.session,
            current_version=accepted.accepted_version,
            phase="creating",
            auto_resume=resolved_idle_policy.auto_resume if resolved_idle_policy is not None else False,
            idle_policy=resolved_idle_policy,
        )
        if not wait_ready:
            return sb

        deadline = self._clock() + effective_poll_timeout
        expected_phase = ["creating"]

        def _poll_create() -> tuple[bool, SessionStatus | None]:
            view = self.status(
                accepted.session,
                wait_ms=self._long_poll_wait_ms(deadline),
                while_phase=expected_phase[0],
            )
            if view.create_refusal is not None:
                raise VeriNestCapacityError(
                    f"sandbox create refused: {view.create_refusal}",
                    status_code=429,
                    reason="capacity_exhausted",
                    body=view.to_dict(),
                )
            if view.phase == "running":
                return True, view
            if view.phase in ("creating", "renewing"):
                expected_phase[0] = view.phase
                return False, None
            raise VeriNestError(
                f"sandbox {accepted.session!r} entered unexpected phase {view.phase!r} during create",
                body=view.to_dict(),
            )

        view = poll_until(
            _poll_create,
            timeout_s=effective_poll_timeout,
            interval_s=self.poll_interval,
            long_poll=True,
            description=f"sandbox {accepted.session} creation",
            clock=self._clock,
            sleep=self._sleep,
        )
        sb.current_version = view.current_version
        sb.phase = view.phase
        detail = self.get_detail(accepted.session)
        sb.envd_access_token = detail.get("envdAccessToken")
        sb.domain = str(detail.get("domain", ""))
        sb.envd_version = str(detail.get("envdVersion", ""))
        sb.template_id = str(detail.get("templateID", ""))
        sb.client_id = str(detail.get("clientID", ""))
        lifecycle = detail.get("lifecycle")
        if isinstance(lifecycle, dict) and "autoResume" in lifecycle:
            sb.auto_resume = bool(lifecycle["autoResume"])
        return sb

    def connect(
        self,
        sandbox_id: str,
        *,
        timeout: int | None = None,
        renew: bool = False,
    ) -> Sandbox:
        """Attach to an existing sandbox (or branch) and obtain a fresh data token.

        Because ``GET /sandboxes/{id}`` does not currently echo ``idle_policy``,
        keeping the :class:`Sandbox` handle returned by :meth:`create` is required
        for transparent auto-resume after :meth:`pause`; :meth:`connect` on an
        already ``unloaded`` sandbox requires an explicit :meth:`resume`.
        """
        seg = _path_segment(sandbox_id, "sandbox_id")
        is_branch = sandbox_id.startswith("branch-")
        detail: dict[str, Any] | None = None
        if renew or is_branch:
            req_body: dict[str, Any] = {}
            if timeout is not None:
                req_body["timeout"] = int(timeout)
            _, _, detail = self.transport.request_json(
                "POST",
                f"/v2/sandboxes/{seg}/connect",
                headers=self._mgmt_headers(),
                json_body=req_body,
                idempotent=is_branch,
                expected_statuses=(200,),
            )
        else:
            try:
                detail = self.get_detail(sandbox_id)
            except VeriNestNotFoundError:
                # A paused (unloaded) sandbox has no active data route, so GET /sandboxes/{id}
                # returns 404 while GET /sandproof/lifecycle/sessions/{id} succeeds.
                view = self.status(sandbox_id)
                return Sandbox(
                    self,
                    sandbox_id=sandbox_id,
                    current_version=view.current_version,
                    phase=view.phase,
                    auto_resume=view.auto_resume,
                )

        lifecycle = detail.get("lifecycle") if isinstance(detail, dict) else None
        auto_resume_flag = bool(lifecycle.get("autoResume", False)) if isinstance(lifecycle, dict) else False
        sb = Sandbox(
            self,
            sandbox_id=str(detail.get("sandboxID", sandbox_id)),
            template_id=str(detail.get("templateID", "")),
            client_id=str(detail.get("clientID", "")),
            envd_version=str(detail.get("envdVersion", "")),
            envd_access_token=detail.get("envdAccessToken"),
            domain=str(detail.get("domain", "")),
            phase=str(detail.get("state", "running")),
            auto_resume=auto_resume_flag,
        )
        if not is_branch:
            try:
                view = self.status(sandbox_id)
                sb.current_version = view.current_version
                sb.phase = view.phase
                if view.auto_resume:
                    sb.auto_resume = True
            except (VeriNestNotFoundError, VeriNestUnsupportedError):
                pass
        return sb

    def get_detail(self, sandbox_id: str) -> dict[str, Any]:
        """Fetch owner-authorized sandbox details via ``GET /sandboxes/{sandbox_id}``."""
        seg = _path_segment(sandbox_id, "sandbox_id")
        _, _, data = self.transport.request_json(
            "GET",
            f"/sandboxes/{seg}",
            headers=self._mgmt_headers(),
            idempotent=True,
            expected_statuses=(200,),
        )
        if not isinstance(data, dict):
            raise VeriNestProtocolError("malformed sandbox detail response", body=data)
        return data

    def _long_poll_wait_ms(self, deadline: float, max_wait_ms: int = 5000) -> int | None:
        remaining_s = deadline - self._clock()
        if remaining_s <= 0:
            return None
        socket_budget_s = max(0.0, float(self.transport.timeout) - 0.5)
        wait_ms = min(max_wait_ms, int(min(remaining_s, socket_budget_s) * 1000))
        return wait_ms if wait_ms > 0 else None

    def status(
        self,
        sandbox_id: str,
        *,
        wait_ms: int | None = None,
        while_phase: str | None = None,
    ) -> SessionStatus:
        """Query authoritative lifecycle state via ``GET /sandproof/lifecycle/sessions/{id}``."""
        seg = _path_segment(sandbox_id, "sandbox_id")
        params: dict[str, str] = {}
        if wait_ms is not None:
            params["wait_ms"] = str(max(0, int(wait_ms)))
        if while_phase is not None:
            params["while_phase"] = str(while_phase)
        path = f"{LIFECYCLE_PREFIX}/sessions/{seg}"
        if params:
            path = f"{path}?{urllib.parse.urlencode(params)}"
        _, _, data = self.transport.request_json(
            "GET",
            path,
            headers=self._mgmt_headers(),
            idempotent=True,
            expected_statuses=(200,),
        )
        view = SessionStatus.from_dict(data)
        self.window_manager.observe_operation(view.operation.window, view.operation.sequence)
        return view

    def list(
        self,
        *,
        limit: int | None = None,
        next_token: str | None = None,
        metadata: dict[str, str] | None = None,
        state: str | None = None,
        started_after: str | None = None,
        template: str | None = None,
        order: str | None = None,
    ) -> tuple[list[SandboxSummary], str | None, int | None]:
        """List sandboxes via ``GET /v2/sandboxes``; returns ``(items, next_token, total_running)``."""
        params: dict[str, str] = {}
        if limit is not None:
            params["limit"] = str(int(limit))
        if next_token is not None:
            params["nextToken"] = next_token
        if metadata:
            params["metadata"] = encode_list_metadata(metadata)
        if state is not None:
            params["state"] = state
        if started_after is not None:
            params["startedAfter"] = started_after
        if template is not None:
            params["template"] = template
        if order is not None:
            params["order"] = order
        path = "/v2/sandboxes"
        if params:
            path = f"{path}?{urllib.parse.urlencode(params)}"
        _, resp_headers, data = self.transport.request_json(
            "GET",
            path,
            headers=self._mgmt_headers(),
            idempotent=True,
            expected_statuses=(200,),
        )
        if not isinstance(data, list):
            raise VeriNestProtocolError("GET /v2/sandboxes must return a JSON list", body=data)
        items = [SandboxSummary.from_dict(row) for row in data]
        returned_next = resp_headers.get("x-next-token")
        raw_total = resp_headers.get("x-total-running")
        total_running = int(raw_total) if raw_total is not None and raw_total.isdigit() else None
        return items, returned_next, total_running

    def _resolve_expected_version(self, sandbox_id: str, expected_version: int | None) -> int:
        if expected_version is not None:
            return int(expected_version)
        view = self.status(sandbox_id)
        return view.current_version

    def pause(
        self,
        sandbox_id: str,
        *,
        expected_version: int | None = None,
        wait: bool = True,
        poll_timeout: float | None = None,
    ) -> SessionStatus:
        """Persistently pause/unload a sandbox via ``POST /sandproof/lifecycle/sessions/{id}/unload``."""
        effective_poll_timeout = self._effective_poll_timeout(poll_timeout)
        seg = _path_segment(sandbox_id, "sandbox_id")
        version = self._resolve_expected_version(sandbox_id, expected_version)

        def _submit_unload(window: int, sequence: int, target_version: int | None) -> Any:
            body = {
                "window": window,
                "sequence": sequence,
                "expected_version": target_version,
            }
            _, _, raw = self.transport.request_json(
                "POST",
                f"{LIFECYCLE_PREFIX}/sessions/{seg}/unload",
                headers=self._mgmt_headers(),
                json_body=body,
                idempotent=True,
                expected_statuses=(202,),
            )
            return raw

        accepted_raw = self._submit_with_409_retry(
            _submit_unload,
            target_version=version,
            sandbox_id=sandbox_id,
            explicit_version=expected_version is not None,
        )
        accepted = PublicAcceptance.from_dict(accepted_raw)
        if not wait:
            return SessionStatus(
                session=accepted.session,
                operation=accepted.key,
                current_version=accepted.accepted_version,
                phase="unloading",
                unload_outcome={"state": "pending"},
            )

        deadline = self._clock() + effective_poll_timeout

        def _poll_unload() -> tuple[bool, SessionStatus | None]:
            view = self.status(
                sandbox_id,
                wait_ms=self._long_poll_wait_ms(deadline),
                while_phase="unloading",
            )
            if view.phase == "unloaded":
                return True, view
            if view.phase == "unloading":
                return False, None
            if (
                view.phase == "running"
                and isinstance(view.unload_outcome, dict)
                and view.unload_outcome.get("state") == "original_continued"
            ):
                raise VeriNestError(
                    f"pause aborted and original sandbox {sandbox_id!r} continued running",
                    body=view.to_dict(),
                )
            raise VeriNestError(
                f"sandbox {sandbox_id!r} entered unexpected phase {view.phase!r} during pause",
                body=view.to_dict(),
            )

        return poll_until(
            _poll_unload,
            timeout_s=effective_poll_timeout,
            interval_s=self.poll_interval,
            long_poll=True,
            description=f"sandbox {sandbox_id} pause/unload",
            clock=self._clock,
            sleep=self._sleep,
        )

    def resume(
        self,
        sandbox_id: str,
        *,
        expected_version: int | None = None,
        wait: bool = True,
        poll_timeout: float | None = None,
        _auto_pause_retry: bool = False,
    ) -> Sandbox:
        """Resume an unloaded sandbox via ``POST /sandproof/lifecycle/sessions/{id}/resume``."""
        effective_poll_timeout = self._effective_poll_timeout(poll_timeout)
        seg = _path_segment(sandbox_id, "sandbox_id")
        version = self._resolve_expected_version(sandbox_id, expected_version)

        def _submit_resume(window: int, sequence: int, target_version: int | None) -> Any:
            body = {
                "window": window,
                "sequence": sequence,
                "expected_version": target_version,
            }
            _, _, raw = self.transport.request_json(
                "POST",
                f"{LIFECYCLE_PREFIX}/sessions/{seg}/resume",
                headers=self._mgmt_headers(),
                json_body=body,
                idempotent=True,
                expected_statuses=(202,),
            )
            return raw

        accepted_raw = self._submit_with_409_retry(
            _submit_resume,
            target_version=version,
            sandbox_id=sandbox_id,
            explicit_version=expected_version is not None,
            auto_pause_retry=_auto_pause_retry,
        )
        accepted = PublicAcceptance.from_dict(accepted_raw)
        if not wait:
            return Sandbox(
                self,
                sandbox_id=accepted.session,
                current_version=accepted.accepted_version,
                phase="resuming",
            )

        deadline = self._clock() + effective_poll_timeout

        def _poll_resume() -> tuple[bool, SessionStatus | None]:
            view = self.status(
                sandbox_id,
                wait_ms=self._long_poll_wait_ms(deadline),
                while_phase="resuming",
            )
            if view.phase == "running":
                return True, view
            if view.phase == "resuming":
                return False, None
            raise VeriNestError(
                f"sandbox {sandbox_id!r} failed to resume (phase={view.phase!r})",
                body=view.to_dict(),
            )

        view = poll_until(
            _poll_resume,
            timeout_s=effective_poll_timeout,
            interval_s=self.poll_interval,
            long_poll=True,
            description=f"sandbox {sandbox_id} resume",
            clock=self._clock,
            sleep=self._sleep,
        )
        sb = Sandbox(
            self,
            sandbox_id=sandbox_id,
            current_version=view.current_version,
            phase=view.phase,
            auto_resume=view.auto_resume,
        )
        detail = self.get_detail(sandbox_id)
        sb.envd_access_token = detail.get("envdAccessToken")
        sb.domain = str(detail.get("domain", ""))
        sb.envd_version = str(detail.get("envdVersion", ""))
        sb.template_id = str(detail.get("templateID", ""))
        sb.client_id = str(detail.get("clientID", ""))
        lifecycle = detail.get("lifecycle")
        if isinstance(lifecycle, dict) and "autoResume" in lifecycle:
            sb.auto_resume = bool(lifecycle["autoResume"])
        return sb

    def fork(
        self,
        parent_sandbox_id: str,
        *,
        expected_parent_version: int | None = None,
        timeout: int | None = None,
        max_lifetime: int | None = None,
        startup_timeout: int | None = None,
        env_vars: dict[str, str] | None = None,
        metadata: dict[str, str] | None = None,
        idle_policy: IdlePolicy | dict[str, Any] | None = None,
        wait: bool = True,
        poll_timeout: float | None = None,
    ) -> Sandbox:
        """Fork a committed, unloaded Mode 1 sandbox via ``POST /sandproof/lifecycle/sessions/{id}/fork``."""
        effective_poll_timeout = self._effective_poll_timeout(poll_timeout)
        seg = _path_segment(parent_sandbox_id, "parent_sandbox_id")
        resolved_idle_policy: IdlePolicy | None = None
        if idle_policy is not None:
            if isinstance(idle_policy, IdlePolicy):
                resolved_idle_policy = idle_policy
            elif isinstance(idle_policy, dict):
                resolved_idle_policy = IdlePolicy.from_dict(idle_policy)
            else:
                raise ValueError(
                    f"idle_policy must be IdlePolicy or dict, got {type(idle_policy).__name__}"
                )

        def _submit_fork(window: int, sequence: int, parent_ver: int | None) -> Any:
            payload: dict[str, Any] = {
                "window": window,
                "sequence": sequence,
            }
            if parent_ver is not None:
                ver = int(parent_ver)
                if ver <= 0:
                    raise ValueError(f"expected_parent_version must be positive, got {ver!r}")
                payload["expected_parent_version"] = ver
            if timeout is not None:
                secs = int(timeout)
                if secs <= 0:
                    raise ValueError(f"timeout must be positive seconds, got {secs!r}")
                payload["timeout_ms"] = secs * 1000
            if max_lifetime is not None:
                secs = int(max_lifetime)
                if secs <= 0:
                    raise ValueError(f"max_lifetime must be positive seconds, got {secs!r}")
                payload["max_lifetime_ms"] = secs * 1000
            if startup_timeout is not None:
                secs = int(startup_timeout)
                if secs <= 0:
                    raise ValueError(f"startup_timeout must be positive seconds, got {secs!r}")
                payload["startup_timeout_ms"] = secs * 1000
            if env_vars is not None:
                payload["env_vars"] = dict(env_vars)
            if metadata is not None:
                payload["metadata"] = dict(metadata)
            if resolved_idle_policy is not None:
                payload["idle_policy"] = resolved_idle_policy.to_dict()

            _, _, raw = self.transport.request_json(
                "POST",
                f"{LIFECYCLE_PREFIX}/sessions/{seg}/fork",
                headers=self._mgmt_headers(),
                json_body=payload,
                idempotent=True,
                expected_statuses=(202,),
            )
            return raw

        accepted_raw = self._submit_with_409_retry(
            _submit_fork,
            target_version=expected_parent_version,
            sandbox_id=parent_sandbox_id,
            explicit_version=expected_parent_version is not None,
        )
        accepted = PublicAcceptance.from_dict(accepted_raw)
        sb = Sandbox(
            self,
            sandbox_id=accepted.session,
            current_version=accepted.accepted_version,
            phase="creating",
            auto_resume=resolved_idle_policy.auto_resume if resolved_idle_policy is not None else False,
            idle_policy=resolved_idle_policy,
        )
        if not wait:
            return sb

        deadline = self._clock() + effective_poll_timeout
        expected_phase = ["creating"]

        def _poll_fork() -> tuple[bool, SessionStatus | None]:
            view = self.status(
                accepted.session,
                wait_ms=self._long_poll_wait_ms(deadline),
                while_phase=expected_phase[0],
            )
            if view.create_refusal is not None:
                raise VeriNestCapacityError(
                    f"sandbox fork refused: {view.create_refusal}",
                    status_code=429,
                    reason="capacity_exhausted",
                    body=view.to_dict(),
                )
            if view.phase == "running":
                return True, view
            if view.phase in ("creating", "renewing"):
                expected_phase[0] = view.phase
                return False, None
            raise VeriNestError(
                f"sandbox {accepted.session!r} entered unexpected phase {view.phase!r} during fork",
                body=view.to_dict(),
            )

        view = poll_until(
            _poll_fork,
            timeout_s=effective_poll_timeout,
            interval_s=self.poll_interval,
            long_poll=True,
            description=f"sandbox {accepted.session} fork from {parent_sandbox_id}",
            clock=self._clock,
            sleep=self._sleep,
        )
        sb.current_version = view.current_version
        sb.phase = view.phase
        if view.auto_resume:
            sb.auto_resume = True
        detail = self.get_detail(accepted.session)
        sb.envd_access_token = detail.get("envdAccessToken")
        sb.domain = str(detail.get("domain", ""))
        sb.envd_version = str(detail.get("envdVersion", ""))
        sb.template_id = str(detail.get("templateID", ""))
        sb.client_id = str(detail.get("clientID", ""))
        lifecycle = detail.get("lifecycle")
        if isinstance(lifecycle, dict) and "autoResume" in lifecycle:
            sb.auto_resume = bool(lifecycle["autoResume"])
        return sb

    def destroy(
        self,
        sandbox_id: str,
        *,
        expected_version: int | None = None,
        wait: bool = True,
        poll_timeout: float | None = None,
        force_e2b_delete: bool = False,
        _auto_pause_retry: bool = False,
    ) -> SessionStatus | None:
        """Destroy a sandbox via lifecycle ``/destroy`` or ``DELETE /sandboxes/{id}``."""
        effective_poll_timeout = self._effective_poll_timeout(poll_timeout)
        seg = _path_segment(sandbox_id, "sandbox_id")
        if force_e2b_delete or sandbox_id.startswith("branch-"):
            self.transport.request_json(
                "DELETE",
                f"/sandboxes/{seg}",
                headers=self._mgmt_headers(),
                idempotent=True,
                expected_statuses=(204,),
            )
            return None

        version = self._resolve_expected_version(sandbox_id, expected_version)

        def _submit_destroy(window: int, sequence: int, target_version: int | None) -> Any:
            body = {
                "window": window,
                "sequence": sequence,
                "expected_version": target_version,
            }
            _, _, raw = self.transport.request_json(
                "POST",
                f"{LIFECYCLE_PREFIX}/sessions/{seg}/destroy",
                headers=self._mgmt_headers(),
                json_body=body,
                idempotent=True,
                expected_statuses=(202,),
            )
            return raw

        accepted_raw = self._submit_with_409_retry(
            _submit_destroy,
            target_version=version,
            sandbox_id=sandbox_id,
            explicit_version=expected_version is not None,
            auto_pause_retry=_auto_pause_retry,
        )
        accepted = PublicAcceptance.from_dict(accepted_raw)
        if not wait:
            return SessionStatus(
                session=accepted.session,
                operation=accepted.key,
                current_version=accepted.accepted_version,
                phase="terminating",
            )

        deadline = self._clock() + effective_poll_timeout

        def _poll_destroy() -> tuple[bool, SessionStatus | None]:
            view = self.status(
                sandbox_id,
                wait_ms=self._long_poll_wait_ms(deadline),
                while_phase="terminating",
            )
            if view.phase == "cleaned":
                return True, view
            if view.phase == "terminating":
                return False, None
            raise VeriNestError(
                f"sandbox {sandbox_id!r} entered unexpected phase {view.phase!r} during destroy",
                body=view.to_dict(),
            )

        return poll_until(
            _poll_destroy,
            timeout_s=effective_poll_timeout,
            interval_s=self.poll_interval,
            long_poll=True,
            description=f"sandbox {sandbox_id} destroy",
            clock=self._clock,
            sleep=self._sleep,
        )

    def set_timeout(self, sandbox_id: str, seconds: int) -> None:
        """Set sandbox remaining lifetime via ``POST /sandboxes/{id}/timeout``."""
        seg = _path_segment(sandbox_id, "sandbox_id")
        self.transport.request_json(
            "POST",
            f"/sandboxes/{seg}/timeout",
            headers=self._mgmt_headers(),
            json_body={"timeout": int(seconds)},
            idempotent=False,
            expected_statuses=(204,),
        )
