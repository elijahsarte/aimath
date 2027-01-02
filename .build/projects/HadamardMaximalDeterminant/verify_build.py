#!/usr/bin/env python3
"""Incremental, strict verifier; standard library only, uses global Lean/Elan."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from setup_dependencies import prepare

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'verification-manifest.json'
LOG = ROOT / 'verification-build-log.txt'
STATUS = ROOT / 'verification-status.json'
ENV = dict(os.environ, PYTHONUTF8='1', PYTHONIOENCODING='utf-8')


def emit(msg):
    print(msg, flush=True)
    with LOG.open('a', encoding='utf-8') as fp:
        fp.write(str(msg)+'\n')


def resolve(name):
    p = shutil.which(name)
    if p: return p
    candidate = Path.home()/'.elan'/'bin'/(name+('.exe' if os.name=='nt' else ''))
    return str(candidate) if candidate.is_file() else None


class BuildFailure(RuntimeError):
    def __init__(self, message, output, code):
        super().__init__(message)
        self.output, self.code = output, code


def run(args, strict=False):
    args = list(map(str,args))
    emit('> '+subprocess.list2cmdline(args))
    start=time.monotonic()
    lines=[]
    with subprocess.Popen(args,cwd=ROOT,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          text=True,encoding='utf-8',errors='replace',bufsize=1) as proc:
        try:
            for line in proc.stdout:
                line=line.rstrip('\r\n'); lines.append(line); emit(line)
            code=proc.wait()
        except KeyboardInterrupt:
            proc.terminate()
            try: proc.wait(timeout=5)
            except subprocess.TimeoutExpired: proc.kill(); proc.wait()
            raise
    emit(f'EXIT CODE: {code} ({time.monotonic()-start:.2f}s)')
    output = '\n'.join(lines)
    if code: raise BuildFailure(f'Command failed: {args[0]} ({code})', output, code)
    if strict and any(re.search(r'\b(?:warning|error):',l,re.I) for l in lines):
        raise BuildFailure('Warning/error detected; verification is strict.', output, code)
    return output


def check_sources(data, emit_fn=emit):
    expected=data['files']
    for rel,digest in expected.items():
        path=ROOT/rel
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
            raise RuntimeError(f'Missing/modified manifest file: {rel}')
    actual={p.relative_to(ROOT).as_posix() for p in (ROOT/'Hadamard').rglob('*.lean')}|{'Hadamard.lean'}
    if actual != {x for x in expected if x.endswith('.lean') and x!='lakefile.lean'}:
        raise RuntimeError('Unexpected Lean sources; apply a complete matching revision.')
    for rel in actual:
        text=(ROOT/rel).read_text(encoding='utf-8')
        # Remove comments to avoid matching explanatory prose. No local axioms/unsafe proofs.
        text=re.sub(r'/\-.*?\-/', '',text,flags=re.S)
        text=re.sub(r'--[^\n]*','',text)
        if re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe)\b|\bdecide\s+[^\n]*\+native\b',text):
            raise RuntimeError(f'Forbidden proof shortcut in {rel}')
    emit_fn(f'PASS: {len(actual)} Lean sources match the manifest; no forbidden shortcuts')


def project_modules(data):
    """Topological order used only during emergency module-by-module recovery."""
    modules = {rel[:-5].replace('/', '.'): ROOT / rel for rel in data['files']
               if rel.endswith('.lean') and rel != 'lakefile.lean'}
    visited, visiting, ordered = set(), set(), []
    def visit(name):
        if name in visited:
            return
        if name in visiting:
            raise RuntimeError(f'Import cycle at {name}')
        visiting.add(name)
        source = modules[name].read_text(encoding='utf-8')
        for dep in re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)', source, re.M):
            if dep in modules:
                visit(dep)
        visiting.remove(name)
        visited.add(name)
        ordered.append(name)
    for name in sorted(modules):
        visit(name)
    return ordered


def check_mathlib_imports(data, mathlib_root):
    """Fail early on missing direct Mathlib imports, without changing the checkout."""
    imports = {}
    for rel in data['files']:
        if not rel.endswith('.lean'):
            continue
        text = (ROOT / rel).read_text(encoding='utf-8')
        for name in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(Mathlib(?:\.[\w]+)*)', text, re.M):
            imports.setdefault(name, []).append(rel)
    missing = []
    for name, users in sorted(imports.items()):
        path = mathlib_root / (name.replace('.', '/') + '.lean')
        if not path.is_file():
            missing.append(f'{name} ({path}; imported by {", ".join(users)})')
    if missing:
        raise RuntimeError('Missing direct Mathlib imports in pinned shared checkout:\n' + '\n'.join(missing))
    emit(f'PASS: {len(imports)} direct Mathlib import paths exist in the shared checkout')


def resource_failure(exc):
    # Do not disguise a mathematical proof error or a warning as a retryable failure.
    return isinstance(exc, BuildFailure) and exc.code != 0 and bool(re.search(
        r'out of memory|bad_alloc|allocation failed|failed to allocate|cannot allocate memory|memory allocation|paging file is too small|not enough memory|0xc0000017|0xc000012d',
        exc.output, re.I))


def choose_threads(requested=None):
    if requested is not None:
        return requested
    # Modest default for the known memory-constrained host; explicit override below.
    return max(1, min(2, os.cpu_count() or 1))


def snapshot_modules(data):
    result = {}
    for name in project_modules(data):
        path = ROOT / '.lake' / 'build' / 'lib' / 'lean' / (name.replace('.', '/') + '.olean')
        try:
            stat = path.stat()
            result[name] = (stat.st_mtime_ns, stat.st_size)
        except FileNotFoundError:
            result[name] = None
    return result


def sequential_recovery(lake, data):
    emit('RECOVERY MODE: sequential module requests; LEAN_NUM_THREADS=1')
    failed, blocked = {}, {}
    outputs = []
    for name in project_modules(data):
        source = ROOT / (name.replace('.', '/') + '.lean')
        deps = re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)', source.read_text(encoding='utf-8'), re.M)
        bad = [dep for dep in deps if dep in failed or dep in blocked]
        if bad:
            blocked[name] = bad
            emit('SKIP (failed dependency): ' + name + ' <- ' + ', '.join(bad))
            continue
        try:
            outputs.append(run([lake, 'build', '+' + name], strict=True))
        except BuildFailure as exc:
            failed[name] = str(exc)
            emit('MODULE FAILED: ' + name)
    if failed:
        raise RuntimeError('Failed modules: ' + ', '.join(failed) + '; blocked modules: ' + ', '.join(blocked))
    outputs.append(run([lake, 'build', 'Hadamard'], strict=True))
    return '\n'.join(outputs)


def build_project(lake, data, threads=2, force_recovery=False):
    before = snapshot_modules(data)
    start = time.monotonic()
    ENV['LEAN_NUM_THREADS'] = str(threads)
    try:
        if force_recovery:
            ENV['LEAN_NUM_THREADS'] = '1'
            return sequential_recovery(lake, data)
        emit(f'BUILD MODE: one incremental Lake build; LEAN_NUM_THREADS={threads}')
        try:
            return run([lake, 'build', 'Hadamard'], strict=True)
        except BuildFailure as exc:
            if not resource_failure(exc):
                raise
            if threads > 1:
                emit('RESOURCE FAILURE: retrying the whole incremental build with one Lean thread')
                ENV['LEAN_NUM_THREADS'] = '1'
                try:
                    return run([lake, 'build', 'Hadamard'], strict=True)
                except BuildFailure as retry:
                    if not resource_failure(retry):
                        raise
            ENV['LEAN_NUM_THREADS'] = '1'
            return sequential_recovery(lake, data)
    finally:
        after = snapshot_modules(data)
        changed = [m for m in after if after[m] is not None and after[m] != before[m]]
        unchanged = [m for m in after if after[m] is not None and after[m] == before[m]]
        missing = [m for m in after if after[m] is None]
        emit(f'BUILD ARTIFACTS: {len(changed)} new/updated, {len(unchanged)} unchanged, {len(missing)} absent (project .olean files; timestamp/size comparison)')
        if changed: emit('NEW/UPDATED: ' + ', '.join(changed))
        if missing: emit('ABSENT: ' + ', '.join(missing))
        emit(f'BUILD WALL TIME: {time.monotonic()-start:.2f}s')


def validate_audit(output, expected):
    allowed = {'propext','Classical.choice','Quot.sound'}
    missing = []
    for name in expected:
        pat = re.escape(name)+r"'?(?:\s+does not depend on any axioms|\s+depends on axioms:\s*\[([^\]]*)\])"
        matches = list(re.finditer(pat, output))
        if not matches:
            missing.append(name)
        for m in matches:
            dependencies = {x.strip() for x in (m.group(1) or '').split(',') if x.strip()}
            if not dependencies <= allowed:
                raise RuntimeError(f'Unexpected axioms for {name}: {dependencies-allowed}')
    return missing


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--offline',action='store_true',help='Do not fetch toolchain, packages or cache')
    parser.add_argument('--check-only',action='store_true',help='Exact Python tests and integrity only; never certification')
    parser.add_argument('--parallel-build', action='store_true', help='Compatibility flag; parallel is now the default')
    parser.add_argument('--threads', type=int, help='Lean thread-pool size (default: 2, bounded by CPU count)')
    parser.add_argument('--sequential-recovery', action='store_true', help='Explicit emergency module-by-module recovery')
    args=parser.parse_args()
    if args.threads is not None and args.threads < 1:
        parser.error('--threads must be positive')
    ENV['LEAN_NUM_THREADS'] = str(choose_threads(args.threads))
    LOG.write_text('',encoding='utf-8')
    state={'revision':1,'lean_verified':False,'conjecture_proved':False,'status':'FAILED'}
    try:
        data=json.loads(MANIFEST.read_text(encoding='utf-8'))
        state['revision']=data['revision']
        emit(f"=== HADAMARD RESEARCH / REVISION {data['revision']} ===")
        from verify_python import verify_exact
        verify_exact(data, check_sources, run, emit)
        run([sys.executable,'-X','utf8',ROOT/'tests'/'build_flow_checks.py'])
        if args.check_only:
            state['status']='PYTHON_CHECKS_ONLY'
            emit('UNVERIFIED: Lean was not run. No kernel-certified result.')
            return 0
        lake=resolve('lake'); elan=resolve('elan')
        if not lake:
            if args.offline: raise RuntimeError('Lake is missing (offline mode).')
            if os.name=='nt' and shutil.which('winget'):
                run(['winget','install','--id','Lean.Elan','--exact','--accept-package-agreements','--accept-source-agreements'])
                elan=resolve('elan'); lake=resolve('lake')
            if not lake:
                raise RuntimeError('Install Elan from https://github.com/leanprover/elan/releases, then rerun.')
        if elan:
            toolchain=(ROOT/'lean-toolchain').read_text().strip()
            installed=run([elan,'toolchain','list'])
            if not any(line.split() and line.split()[0]==toolchain for line in installed.splitlines()):
                if args.offline: raise RuntimeError('Pinned global Lean toolchain unavailable in offline mode.')
                run([elan,'toolchain','install',toolchain])
        if not shutil.which('git'):
            if not args.offline and os.name=='nt' and shutil.which('winget'):
                run(['winget','install','--id','Git.Git','--exact','--accept-package-agreements','--accept-source-agreements'])
                gitdir=Path(os.environ.get('ProgramFiles',r'C:\Program Files'))/'Git'/'cmd'
                os.environ['PATH']=str(gitdir)+os.pathsep+os.environ.get('PATH','')
                ENV['PATH']=os.environ['PATH']
            if not shutil.which('git'):
                raise RuntimeError('Git is required; install Git globally and rerun.')
        store=prepare(args.offline,emit)
        run([lake,'--version'])
        manifest_path=ROOT/'lake-manifest.json'
        missing_packages=[]
        if manifest_path.is_file():
            resolved=json.loads(manifest_path.read_text(encoding='utf8'))
            missing_packages=[p['name'] for p in resolved.get('packages',[]) if not (store/'packages'/p['name']).is_dir()]
        if not manifest_path.is_file() or missing_packages:
            if args.offline: raise RuntimeError('Missing Lake manifest or shared packages: '+', '.join(missing_packages))
            run([lake,'update'])
            if missing_packages:
                (store/'cache-ready').unlink(missing_ok=True)
        resolved=json.loads(manifest_path.read_text(encoding='utf8'))
        for pkg in resolved.get('packages',[]):
            if not (store/'packages'/pkg['name']).is_dir():
                raise RuntimeError('Missing shared dependency: '+pkg['name'])
        emit('PASS: all '+str(len(resolved.get('packages',[])))+' resolved dependency directories are present in the shared store')
        check_mathlib_imports(data, store/'packages'/'mathlib')
        run([lake,'env','lean','--version'])
        cache_marker=store/'cache-ready'
        if not args.offline and not cache_marker.is_file():
            run([lake,'exe','cache','get'])
            cache_marker.write_text('ready\n',encoding='utf-8')
        output = build_project(lake, data, choose_threads(args.threads), args.sequential_recovery)
        expected = data['audit']
        # The successful Lake build normally contains the fresh or replayed audit.
        # If Lake omits cached messages, run exactly one explicit audit instead.
        missing = validate_audit(output, expected)
        if missing:
            emit(f'AUDIT: {len(missing)} declarations not present in Lake output; running one direct audit')
            missing = validate_audit(run([lake,'env','lean','Hadamard/Reports/Audit.lean'], strict=True), expected)
        else:
            emit('AUDIT: validated complete axiom output from the single Lake build')
        if missing:
            raise RuntimeError('Missing axiom audit: ' + ', '.join(missing))
        state['lean_verified']=True
        state['status']='PASS'
        emit(f'PASS: {len(expected)} declarations audited; standard Lean axioms only')
        emit('=== CERTIFIED STATUS ===')
        emit('General Hadamard maximal determinant problem: OPEN.')
        emit('Hadamard existence conjecture: OPEN.')
        emit('Order 23: certified lower bound 2779447296000000 (normalized 662671875).')
        emit('Order 23: certified classical lattice upper bound 4569515069276160 (normalized 1089457290).')
        emit('Order 23: certified projected lattice upper bound 4475393650196480 (normalized 1067016995).')
        emit('Order 23: certified block-projected lattice upper bound 4475389816602624 (normalized 1067016081).')
        emit('Order 23 optimality: OPEN; sharper literature upper bounds are not kernel-certified by this revision.')
        emit('Certified exact squared maximum at every power-of-two order; odd-order projected trace bound; two-way binary maximum equivalence.')
        emit('All 16 conditional scalar modular-moment certificates audited; full nonsingular (5,5,5,8) Gram exclusion and general weighted-label inverse profile bridge audited.')
        emit('Order 23: certified unrestricted exceptional-dichotomy upper bound 4441601858338816 (normalized 1058960404).')
        emit('Order 23: certified unrestricted energy-dichotomy upper bound 4341624607866880 (normalized 1035123970).')
        emit('Order 23: certified unrestricted spectral-variance upper bound 4184532861321216 (normalized 997670379).')
        emit('Order 23: certified refined spectral-variance upper bound 4175087561342976 (normalized 995418444).')
        emit('Order 23: certified unrestricted parity-variance upper bound 3933895678492672 (normalized 937913818).')
        emit('Order 23: certified unrestricted fourth-root variance upper bound 3774320400662528 (normalized 899868107).')
        emit('Order 23: certified unrestricted eighth-root variance upper bound 3709639753465856 (normalized 884447039).')
        emit('R28: general odd-order parity normalization, exact parity lattice energy and arbitrary certified seed-list product induction; order-23 exact lattice budget 809.')
        emit('Above-record matrices: coupled column energy caps 919 when a correlation square is at least 289 and 983 when at least 225; parity-normalized graded budget 2*S+32*E+64*H <= 2086 with severe count H <= 19.')
        emit('Above-record matrices: each off-diagonal Gram square at most 289; parity-normalized ordered exceptional entries at most 59 and 2*S+32*E <= 2086. Weighted projection conditional ceiling 613960831 normalized for squared correlation >=361.')
        emit('Above-record matrices: squared Gram sum at most 14713; off-diagonal budget 2546; parity-normalized total at most 1039. Tensor monoid 12^a*20^b*28^c*2^k attains the classical bound.')
        emit('All 16 nonsingular concrete pure-template Gram exclusions and relabeling transport audited; sorted partition scalar square sieve audited; sorted pure-template determinant formula and record-level exclusion audited.')
        emit('Above-record matrices: every Gram column energy at most 1039; non-template structural dichotomy audited.')
        emit('Pure-template bound for occupied equivalence-class labels audited; above-record parity-normalized matrices require a defect. Local three-row defect bounds audited. Grouped inverse compression and thirty-seven edited-template matrix exclusions audited; all 72 representative single-pair exclusions independently checked in Python, not all Lean-certified. Unrestricted non-template search remains open.')
        emit('Above-record matrices: global squared Gram sum at most 16057; off-diagonal squared sum at most 3890. Paley prime-power seed family 28*2^k attains the classical bound.')
        emit('Record-level pruning: total Gram sum at most 86 forces normalized score at most 662527823; an above-record matrix has total Gram sum at least 87.')
        emit('Record-level total Gram interval: 87 <= S <= 1583 and S congruent to 7 modulo 8 for any above-record sign matrix.')
        emit('Every signed Gram direction of an above-record matrix lies in [87,1583] and is 7 modulo 8; Paley seed families 12*2^k, 20*2^k and 240*2^k attain the classical global bound.')
        emit('Verified: Gram identities, parity, necessary order, tensor closure, finite maxima, scalar upper-bound reductions, odd-order parity normalization, pentagonal cuts, row-sign determinant invariance, exact rational LU witness, two-row principal-minor restrictions, determinant divisibility, binary bordering, balanced-template square obstruction, Sylvester power-of-two construction, binary bordering determinant identity, normalized upper reduction, three-row Gram-minor bounds, reverse binary reduction, PSD trace/determinant inequality and the classical Hadamard bound.')
        return 0
    except KeyboardInterrupt:
        state['status']='ABORTED'; emit('ABORTED by user'); return 130
    except Exception as exc:
        emit(f'VERIFICATION FAILED: {exc}'); return 1
    finally:
        STATUS.write_text(json.dumps(state,indent=2)+'\n',encoding='utf-8')
        emit('FINAL STATUS: '+state['status'])

if __name__=='__main__':
    sys.exit(main())
