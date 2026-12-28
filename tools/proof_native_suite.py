"""Run proof-batch native obligations on the test host for the proof host."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import stat

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.acceptance_receipts import (ROOT, digest, native_case, native_run,
    rules, rust_inputs, sha, write_json, tree_digest, locked, repository_inputs, load_success,
    contract_inputs, source_archive_inputs, NATIVE_SCHEMA, NATIVE_SCOPES,
    check_native_scope, check_native_components, convergence_reuse_publication,
    native_test_configuration)
from tools.ci_retention import NativeBuildRun

JSON_NEGATIVE_DRIVERS = ('check_json_request_negative.py',
                         'check_json_identifiers_negative.py',
                         'check_json_counter_negative.py')


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def runtime(*, temporary_parent=None):
    result = {}
    for name, arguments in [('rustc', ['-vV']), ('cargo', ['-V']),
                            ('rustfmt', ['--version']), ('clippy-driver', ['--version']),
                            ('cc', ['--version'])]:
        path = shutil.which(name)
        if path is None:
            raise ValueError('missing native tool: ' + name)
        # rustup proxies are not the actual compiler binaries.
        if name in ('rustc', 'cargo', 'rustfmt', 'clippy-driver'):
            path = subprocess.check_output(['rustup', 'which', name], text=True).strip()
        result[name] = dict(sha256=sha(path), version=subprocess.check_output([path, *arguments], text=True))
    toolchain = tomllib.loads((ROOT / 'rust-toolchain.toml').read_text())['toolchain']['channel']
    host_triple = next(
        line.split(':', 1)[1].strip()
        for line in subprocess.check_output(['rustc', '-vV'], text=True).splitlines()
        if line.startswith('host:')
    )
    if toolchain not in result['rustc']['version'].splitlines()[0]:
        raise ValueError(f'native compiler differs from rust-toolchain.toml channel {toolchain}')
    result['target_cfg'] = subprocess.check_output(['rustc', '--print', 'cfg', '--target', host_triple], text=True)
    redis = Path(os.environ['SANDPROOF_REDIS_SERVER']).resolve()
    result['redis'] = dict(sha256=sha(redis), version=subprocess.check_output([redis, '--version'], text=True))
    result['python'] = sys.version
    result['platform'] = sys.platform
    result['uid'] = os.getuid()
    result['gid'] = os.getgid()
    result['test_configuration'] = native_test_configuration(os.environ)
    if temporary_parent is not None:
        result['temporary_parent'] = temporary_parent_identity(temporary_parent)
    cargo_home=Path(os.environ.get('CARGO_HOME',str(Path.home()/'.cargo')))
    result['registry']=tree_digest(cargo_home/'registry/src')
    result['cargo_config']={str(p):sha(p) for p in
        (cargo_home/'config',cargo_home/'config.toml') if p.is_file()}
    sysroot=Path(subprocess.check_output(['rustc','--print','sysroot'],text=True).strip())
    result['rust_libraries']=tree_digest(sysroot/'lib')
    return result


def command(command, source=ROOT, label='command', expected=0, env=None):
    fd, name = tempfile.mkstemp(prefix='native-log-', dir=os.environ['SANDPROOF_NATIVE_EVIDENCE'])
    os.close(fd)
    path = Path(name)
    native_run(label, command, source, path, env, expected)
    sys.stdout.write(path.read_text())
    path.unlink()


def trusted_checkout(root):
    names=subprocess.check_output(['git','ls-files','-z'],cwd=root).decode().split('\0')
    directories={root,*root.parents}
    for name in names:
        if name:
            directory=(root/name).parent
            while directory.is_relative_to(root):
                directories.add(directory)
                if directory==root:break
                directory=directory.parent
    for path in directories:
        info=path.lstat()
        writes_ok=not info.st_mode&0o022 or (info.st_uid==0 and info.st_mode&stat.S_ISVTX)
        if (not stat.S_ISDIR(info.st_mode) or info.st_uid not in (0,os.getuid()) or not writes_ok):
            raise ValueError('untrusted checkout ancestry; prepare a private checkout with umask 077: '+str(path))



def temporary_parent_identity(parent):
    info = parent.lstat()
    return dict(path=str(parent), device=info.st_dev, inode=info.st_ino,
                uid=info.st_uid, gid=info.st_gid, mode=oct(info.st_mode & 0o7777))


def private_temporary_root():
    """Keep the configured filesystem and the original trusted-parent policy."""
    configured = os.environ.get('TMPDIR')
    parent = Path('/tmp') if configured is None else Path(configured)
    if configured == '' or not parent.is_absolute() or '..' in parent.parts:
        raise ValueError('native temporary parent must be an absolute nonempty path')
    for path in (parent, *parent.parents):
        info = path.lstat()
        writes_ok = not info.st_mode & 0o022 or (info.st_uid == 0 and info.st_mode & stat.S_ISVTX)
        if (not stat.S_ISDIR(info.st_mode) or info.st_uid not in (0, os.getuid()) or not writes_ok):
            raise ValueError('untrusted native temporary ancestry: ' + str(path))
    if parent == Path('/tmp'):
        info = parent.lstat()
        if info.st_uid != 0 or not info.st_mode & stat.S_ISVTX:
            raise ValueError('native fixture requires the normal root-owned sticky /tmp')
    return Path(tempfile.mkdtemp(prefix='sandproof-native-', dir=parent))


def run_suite(output, *, scope='all'):
    check_native_scope(scope)
    output.mkdir(parents=True,exist_ok=True,mode=0o700)
    with locked(output/'batch-lock'):
        return run_locked_suite(output, scope=scope)


def _archived_pre_qedup(scope):
    raise RuntimeError(
        f'pre-qedup experiment scope {scope!r} was archived in Git tag '
        'archive/legacy-pre-qedup-20261227; use qedup verify --full --pin'
    )


def stage1_source_admission(scope, *, prepare=False):
    del prepare
    if scope in ('all', 'stage1-protocol', 'stage1-create-delivery',
                 'stage1-protocol-convergence'):
        for rel in ('qedup.toml', 'proofs/lakefile.toml', 'rust-toolchain.toml'):
            if not (ROOT / rel).is_file():
                raise ValueError(f'missing active verification file: {rel}')


def run_locked_suite(output, *, scope='all'):
    check_native_scope(scope)
    if (os.environ.get('SANDPROOF_CONVERGENCE_REUSE_FIXED17') == '1'
            and scope != 'stage1-protocol-convergence'):
        raise ValueError('fixed convergence reuse requires its exact native scope')
    trusted_checkout(ROOT)
    os.umask(0o077)
    output.mkdir(parents=True, exist_ok=True)
    # A private child keeps protected-file tests strict while retaining the
    # operator's configured filesystem (the CoW cases require qualified XFS).
    private_tmp = private_temporary_root()
    os.environ['TMPDIR']=str(private_tmp);tempfile.tempdir=None
    write_json(output/'temporary-root.json',dict(path=str(private_tmp),parent=str(private_tmp.parent),
        uid=private_tmp.stat().st_uid,mode=oct(private_tmp.stat().st_mode&0o777)))
    os.environ['SANDPROOF_NATIVE_EVIDENCE'] = str(output)
    os.environ['SANDPROOF_ACCEPTANCE_ROLE'] = 'native'
    stage1_source_admission(scope, prepare=True)
    initial = dict(rust=rust_inputs(ROOT), rules=rules(), runtime=runtime(temporary_parent=Path(os.environ['TMPDIR']).parent),repository=repository_inputs(ROOT),
                   contracts=contract_inputs(ROOT),source_archives=source_archive_inputs())
    write_json(output / 'runtime.json', initial['runtime'])
    started = time.monotonic()
    work = Path(tempfile.mkdtemp(prefix='run-', dir=output))
    builds = NativeBuildRun(work, subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip())
    previous=work/'previous-complete.json'
    if (output/'complete.json').exists():
        previous.write_bytes((output/'complete.json').read_bytes())
    (output / 'complete.json').unlink(missing_ok=True)
    os.environ['SANDPROOF_NATIVE_PREVIOUS']=str(previous)
    os.environ['SANDPROOF_NATIVE_BATCH']=str(time.time_ns())+'-'+str(os.getpid())
    os.environ['SANDPROOF_NATIVE_USED']=str(work/'commands-used.jsonl')
    def call(args):
        subprocess.run([sys.executable, *map(str, args)], cwd=ROOT, check=True)
    if scope == 'stage1-protocol-convergence' and os.environ.get('SANDPROOF_CONVERGENCE_REUSE_FIXED17') == '1':
        # Admit unchanged originals and finish the missing components first.
        # Each of the fixed 22 appears once; a failure cannot start functional.
        run_stage1_native(work, scope=scope)
        native_case('functional', ROOT, work/'functional', lambda: functional(work), scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    # Full Linux functional gate is still required, including every tool test,
    # no-default and diagnostics features, doctests, strict Clippy and docs.
    native_case('functional', ROOT, work / 'functional', lambda: functional(work), scope=scope)
    if scope in ('stage1-protocol', 'stage1-create-delivery', 'stage1-protocol-convergence'):
        run_stage1_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'stage1-source-live':
        run_source_live_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'stage1-v3-transaction-source':
        run_v3_slice_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'capture-caller':
        run_capture_caller_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'pause-publication':
        run_pause_publication_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'pause-stop':
        run_pause_stop_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'pause-dispatch':
        run_capture_caller_native(work, scope=scope)
        run_pause_publication_native(work, scope=scope)
        run_pause_stop_native(work, scope=scope)
        run_pause_dispatch_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    if scope == 'pause-receipt':
        run_capture_caller_native(work, scope=scope)
        run_pause_publication_native(work, scope=scope)
        run_pause_stop_native(work, scope=scope)
        run_pause_dispatch_native(work, scope=scope)
        run_pause_receipt_native(work, scope=scope)
        return publish_suite(output, work, initial, started, scope=scope, builds=builds)
    # These are the exact commands previously embedded in proof shell entries.
    # Identical commands/inputs execute once even when several modules ask.
    for cmd in [['cargo','fmt','--all','--','--check'],['cargo','test','--workspace'],
                ['cargo','clippy','--workspace','--all-targets','--','-D','warnings']]:
        command(cmd)
    _archived_pre_qedup(scope)


def run_capture_caller_native(work, *, scope='all'):
    target = work / 'capture-caller'
    def original_component():
        subprocess.run([sys.executable, 'tools/check_capture_caller_components.py',
                        'native', '--output', str(target)], cwd=ROOT, check=True)
    native_case('capture-caller', ROOT, target, original_component, scope=scope)


def run_pause_publication_native(work, *, scope='all'):
    target = work / 'pause-publication'
    def original_component():
        subprocess.run([sys.executable, 'tools/check_pause_publication_components.py',
                        'native', '--output', str(target)], cwd=ROOT, check=True)
    native_case('pause-publication', ROOT, target, original_component, scope=scope)


def run_pause_stop_native(work, *, scope='all'):
    target = work / 'pause-stop'
    def original_component():
        subprocess.run([sys.executable, 'tools/check_pause_stop_components.py',
                        'native', '--output', str(target)], cwd=ROOT, check=True)
    native_case('pause-stop', ROOT, target, original_component, scope=scope)


def run_pause_dispatch_native(work, *, scope='all'):
    target = work / 'pause-dispatch'
    def original_component():
        subprocess.run([sys.executable, 'tools/check_pause_dispatch_components.py',
                        'native', '--output', str(target)], cwd=ROOT, check=True)
    native_case('pause-dispatch', ROOT, target, original_component, scope=scope)


def run_pause_receipt_native(work, *, scope='all'):
    target = work / 'pause-receipt'
    def original_component():
        subprocess.run([sys.executable, 'tools/check_pause_receipt_components.py',
                        'native', '--output', str(target)], cwd=ROOT, check=True)
    native_case('pause-receipt', ROOT, target, original_component, scope=scope)


def run_source_live_native(work, *, scope='all'):
    target = work / 'source-live'
    def original_component():
        subprocess.run([sys.executable, 'tools/check_source_live_components.py',
                        'native', '--output', str(target)], cwd=ROOT, check=True)
    native_case('source-live', ROOT, target, original_component, scope=scope)


def run_v3_slice_native(work, *, scope):
    del work
    _archived_pre_qedup(scope)


def run_stage1_native(work, *, scope='all'):
    if scope != 'stage1-protocol':
        _archived_pre_qedup(scope)
    target = work / 'stage1-protocol'
    def active_checks():
        subprocess.run(['bash', 'scripts/check-v03-core.sh'], cwd=ROOT, check=True)
        subprocess.run([sys.executable, 'tools/check_external_tcb.py'], cwd=ROOT, check=True)
        subprocess.run([sys.executable, 'tools/check_verified_roots_wired.py'], cwd=ROOT, check=True)
    native_case('stage1-protocol', ROOT, target, active_checks, scope=scope)


def publish_suite(output, work, initial, started, *, scope='all', builds=None):
    check_native_scope(scope)
    stage1_source_admission(scope)
    if dict(rust=rust_inputs(ROOT), rules=rules(), runtime=runtime(temporary_parent=Path(os.environ['TMPDIR']).parent),repository=repository_inputs(ROOT),
            contracts=contract_inputs(ROOT),source_archives=source_archive_inputs()) != initial:
        raise ValueError('source, rules or native tools changed during the suite')
    trusted_checkout(ROOT)
    commands={};uses=[];keys={}
    for line in (work/'commands-used.jsonl').read_text().splitlines():
        row=json.loads(line);identity=row['identity'];value=row['sha256']
        uses.append(row)
        if identity in commands and commands[identity]!=value:
            raise ValueError('native evidence changed between uses')
        entry=output/'commands'/identity
        receipt=json.loads((entry/'receipt.json').read_text())
        if sha(entry/'receipt.json')!=value or load_success(entry,receipt['key']) is None:
            raise ValueError('native evidence lost before complete publication')
        commands[identity]=value
        keys[identity]=receipt['key']
    check_native_components(keys.values(), scope=scope)
    result = dict(schema=NATIVE_SCHEMA, scope=scope, scope_complete=True,
                  full_native_suite_complete=scope=='all',
                  complete=True, exit_code=0, rules=initial['rules'],
                  rust=initial['rust'], runtime=initial['runtime'], commands=commands,uses=uses,
                  contracts=initial['contracts'],source_archives=initial['source_archives'],
                  repository_sha256=digest(initial['repository']))
    if scope in ('stage1-create-delivery', 'stage1-protocol-convergence'):
        _archived_pre_qedup(scope)
    reused = convergence_reuse_publication(output, keys, scope=scope)
    if reused is not None:
        result['convergence_reuse'] = reused
    # Keep the original completion plus a precise target inventory. Publication
    # never moves/deletes build bytes or guesses resource cleanup from exit 0.
    original = work / 'native-complete.json'
    write_json(original, result)
    if builds is not None:
        builds.finish(original)
    write_json(output / 'complete.json', result)
    print(json.dumps(dict(scope=scope, scope_complete=True, full_native_suite_complete=scope=='all',
                         native_suite_complete=scope=='all', seconds=round(time.monotonic()-started,3),
                         commands=len(commands), evidence=str(output))))


def functional(work):
    target = work / 'functional'
    target.mkdir()
    environment = dict(os.environ, SANDPROOF_CHECK_EVENTS=str(target/'events.jsonl'))
    # This outer receipt-admission option must not change ordinary test fixtures.
    environment.pop('SANDPROOF_CONVERGENCE_REUSE_FIXED17', None)
    with (target / 'check-function.log').open('wb') as log:
        subprocess.run(['bash','scripts/check-function.sh'], cwd=ROOT, stdout=log,
                       stderr=subprocess.STDOUT, check=True,
                       env=environment)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='mode', required=True)
    run = sub.add_parser('run'); run.add_argument('--output', type=Path, required=True)
    run.add_argument('--scope', choices=NATIVE_SCOPES, default='all')
    req = sub.add_parser('require'); req.add_argument('case', choices=['functional','task','revocation','owned-message','notify','joinset','std-mutex','condvar','tokio-rwlock','sqlite-correct','schema-domains','loop-callbacks','sqlite-statements','child-observation','callback-state','bounded-writer','btree-set-binding','protected-directory','tokio-mutex','capture-caller','pause-publication','pause-stop','pause-dispatch','pause-receipt','source-live','stage1-protocol'])
    req.add_argument('--scope', choices=NATIVE_SCOPES, default='all')
    cmd = sub.add_parser('command'); cmd.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    if args.mode == 'run':
        run_suite(args.output.resolve(), scope=args.scope)
    elif args.mode == 'require':
        native_case(args.case, ROOT, None, scope=args.scope)
    else:
        if not args.command:
            parser.error('missing native command')
        command(args.command, Path.cwd())


if __name__ == '__main__':
    main()
