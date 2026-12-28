"""Check the Stage1 host's input admission without running a compiler."""
from contextlib import chdir
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools import stage1_host


class ManagedHostBuildTests(unittest.TestCase):
    def test_promotion_entrance_transfers_one_locked_fd_to_both_phases(self):
        with tempfile.TemporaryDirectory() as tmp:
            lock = Path(tmp).resolve()/'shared.lock'
            lock.touch(mode=0o600)
            args = ['--candidate', 'approved.json', '--output', 'new-output']
            env = dict(SANDPROOF_LOCK_FILE=str(lock), SANDPROOF_PROOF_HEAVY_LOCK=str(lock))
            probe = """from tools.ci_promotion_acceptance import operator_lock
import os
with operator_lock(os.environ, 'SANDPROOF_PROOF_HEAVY_LOCK', 'SANDPROOF_PROOF_HEAVY_LOCK_FD') as native:
    with operator_lock(os.environ, 'SANDPROOF_LOCK_FILE', 'SANDPROOF_LOCK_FD') as formal:
        assert native == formal and os.path.samestat(os.fstat(native), os.stat(os.environ['SANDPROOF_LOCK_FILE']))
"""

            def observe_exec(executable, argv, child_env):
                self.assertEqual(argv[1:], ['-B', '-m', 'tools.ci_promotion_acceptance', 'run', *args])
                fd = int(child_env['SANDPROOF_LOCK_FD'])
                self.assertTrue(os.get_inheritable(fd))
                # Exercise actual exec inheritance and the original gate in a fresh interpreter.
                subprocess.run([executable, '-B', '-c', probe], env=child_env, close_fds=False, check=True,
                               cwd=Path(__file__).resolve().parents[2])
                with lock.open('r+') as other:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return 0

            with (patch.dict(os.environ, env), patch.object(stage1_host, 'cgroup') as group,
                  patch.object(sys, 'argv', ['stage1_host.py', 'promotion', *args]),
                  patch.object(os, 'execve', side_effect=observe_exec) as executable):
                self.assertEqual(stage1_host.main(), 0)
                group.assert_called_once_with('promotion')
                with lock.open('r+') as other:
                    fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    self.assertEqual(stage1_host.main(), 75)
                executable.assert_called_once()

    def test_managed_native_approval_requires_completed_retirement(self):
        with tempfile.TemporaryDirectory() as tmp:
            native = Path(tmp).resolve()
            commit = 'a' * 40
            (native/'native-task.json').write_text('{}')
            seal = native/'complete.json'
            seal.write_text(json.dumps(dict(complete=True, exit_code=0, scope='stage1-protocol',
                                            repository_sha256=stage1_host.acceptance_receipts.digest({}))))
            work = native/'run-test'
            work.mkdir()
            (work/'native-complete.json').write_bytes(seal.read_bytes())
            (work/'build-targets.json').write_text(json.dumps(dict(kind='native-cargo-targets-v1',
                candidate=commit, completion_sha256=stage1_host.digest(seal))))
            retired = native/'native-task-retired.json'
            retired.write_text(json.dumps(dict(candidate=commit, returncode=0, remaining_build_bytes=4096)))
            for path in (seal, work/'native-complete.json', work/'build-targets.json', retired):
                path.chmod(0o600)
            with (patch.dict(os.environ, {'SANDPROOF_NATIVE_EVIDENCE': str(native)}),
                  patch.object(stage1_host.acceptance_receipts, 'repository_inputs', return_value={})):
                with self.assertRaisesRegex(ValueError, 'retirement'):
                    stage1_host.original_native_approval(commit)
                retired.write_text(json.dumps(dict(candidate=commit, returncode=0, remaining_build_bytes=0)))
                self.assertEqual(stage1_host.original_native_approval(commit)['sha256'], stage1_host.digest(seal))

    def test_formal_worker_keeps_original_exit_and_marks_unfinished_closeout(self):
        for code, expected in ((0, 75), (-15, 143), (17, 17)):
            with self.subTest(code=code), tempfile.TemporaryDirectory() as tmp:
                run = Path(tmp).resolve()/'run'
                run.mkdir(mode=0o700)
                target = run/'formal-cargo-target'
                observer = run.parent/'observer'
                observer.touch()
                with (patch.dict(os.environ, dict(SANDPROOF_NATIVE_OBSERVER=str(observer),
                                                 CARGO_TARGET_DIR=str(target), SANDPROOF_LOCK_FD='9')),
                      patch.object(stage1_host.formal_builds, 'enroll') as enroll,
                      patch.object(stage1_host.formal_builds, 'execute', return_value={'returncode': code}) as execute,
                      patch.object(stage1_host, 'closeout_formal', side_effect=ValueError('live reference'))):
                    self.assertEqual(stage1_host.formal_worker('a' * 40, run), expected)
                enroll.assert_called_once_with(run, candidate='a' * 40, observer=observer, targets=(target.name,))
                execute.assert_called_once_with(
                    run, list(stage1_host.ci_promotion_acceptance.FORMAL_COMMAND), pass_fds=(9,))
                self.assertTrue(target.is_dir())


class IndependentReferenceTests(unittest.TestCase):
    def test_accepts_pinned_qedup_manifest_and_rejects_incomplete_result(self):
        with tempfile.TemporaryDirectory() as temporary:
            result = Path(temporary) / 'qedup-verify.json'
            with patch.dict(os.environ, {'SANDPROOF_QEDUP_MANIFEST_RESULT': str(result)}):
                result.write_text(json.dumps({
                    'status': 'passed',
                    'pinned': {'manifest': 'a' * 64},
                }))
                ref = stage1_host.independent_reference()
                self.assertEqual(ref['manifest'], 'a' * 64)
                self.assertEqual(ref['scope'], 'qedup-pinned-manifest')
                result.write_text(json.dumps({'status': 'failed'}))
                with self.assertRaisesRegex(ValueError, 'incomplete'):
                    stage1_host.independent_reference()
