"""Unit tests for S4 template_worker updates: any Linux amd64 distro, empty-pw root, /dev/shm, log truncation."""

from __future__ import annotations

import io
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

from tools.template_worker import BOOT, Commands, LogBudget, install_platform


class TemplateWorkerS4Tests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.work = Path(self.tmp.name)
        self.envd = self.work / "envd"
        self.envd.write_bytes(b"#!/bin/sh\n")
        self.envd.chmod(0o755)
        self.busybox = self.work / "busybox"
        self.busybox.write_bytes(b"#!/bin/sh\n")
        self.busybox.chmod(0o755)

    def test_dev_shm_has_no_hard_64m_cap(self):
        self.assertIn("mount -t tmpfs -o nosuid,nodev,noexec,mode=1777 tmpfs /dev/shm", BOOT)
        self.assertNotIn("size=64m", BOOT)

    def test_install_platform_accepts_any_linux_distro_and_empty_password_root(self):
        for os_id, passwd_line in (
            ("alpine", "root::0:0:root:/root:/bin/sh\n"),
            ("fedora", "root:x:0:0:root:/root:/bin/bash\n"),
            ("arch", "root:*:0:0:root:/root:/bin/sh\n"),
        ):
            with self.subTest(os_id=os_id, passwd_line=passwd_line):
                root = self.work / f"root-{os_id}"
                for d in ("etc", "sbin", "run", "proc", "sys", "dev", "tmp"):
                    (root / d).mkdir(parents=True)
                (root / "etc/os-release").write_text(f'ID="{os_id}"\n')
                (root / "etc/passwd").write_text(passwd_line)
                install_platform(root, self.envd, self.busybox)
                self.assertTrue((root / "opt/sandproof/boot").is_file())

    def test_oversized_logs_truncate_without_failing_command(self):
        budget = LogBudget(5)
        log = io.BytesIO()
        runner = Commands(time.monotonic() + 10, log, 5, budget=budget)
        with patch("tools.template_worker.terminate", side_effect=lambda child: child.wait(timeout=2)):
            runner.run(["/bin/sh", "-c", "printf 0123456789abcdef"])
        self.assertEqual(log.getvalue(), b"01234")
        self.assertTrue(budget.truncated)
        self.assertEqual(budget.remaining, 0)


if __name__ == "__main__":
    unittest.main()
