#!/usr/bin/env python3
"""Incremental, strict verifier; standard library only, uses global Lean/Elan."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tempfile

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'verification-manifest.json'
# Imported by build-flow tests as well as the command-line entry points.
# Child processes of a candidate gate must not default to workspace reports.
REPORT_ROOT = Path(os.environ.get('GOODMAN_PYTHON_REPORT_DIR', str(ROOT)))
LOG = REPORT_ROOT / 'verification-build-log.txt'
STATUS = REPORT_ROOT / 'verification-status.json'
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


def check_sources(data):
    expected=data['files']
    mismatches=[]
    for rel,digest in expected.items():
        path=ROOT/rel
        if not path.is_file():
            mismatches.append(f'{rel} (missing; expected SHA-256 {digest})')
            continue
        actual_digest=hashlib.sha256(path.read_bytes()).hexdigest()
        if actual_digest!=digest:
            mismatches.append(f'{rel} (expected SHA-256 {digest}; actual {actual_digest})')
    if mismatches:
        raise RuntimeError('Missing/modified manifest file(s): '+ '; '.join(mismatches))
    actual={p.relative_to(ROOT).as_posix() for p in (ROOT/'Goodman').rglob('*.lean')}|{'Goodman.lean'}
    if actual != {x for x in expected if x.endswith('.lean') and x!='lakefile.lean'}:
        raise RuntimeError('Unexpected Lean sources; apply a complete matching revision.')
    for rel in actual:
        text=(ROOT/rel).read_text(encoding='utf-8')
        # Remove comments to avoid matching explanatory prose. No local axioms/unsafe proofs.
        text=re.sub(r'/\-.*?\-/', '',text,flags=re.S)
        text=re.sub(r'--[^\n]*','',text)
        if re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe)\b',text):
            raise RuntimeError(f'Forbidden proof shortcut in {rel}')
    emit(f'PASS: {len(actual)} Lean sources match the manifest; no forbidden shortcuts')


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
    outputs.append(run([lake, 'build', 'Goodman'], strict=True))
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
            return run([lake, 'build', 'Goodman'], strict=True)
        except BuildFailure as exc:
            if not resource_failure(exc):
                raise
            if threads > 1:
                emit('RESOURCE FAILURE: retrying the whole incremental build with one Lean thread')
                ENV['LEAN_NUM_THREADS'] = '1'
                try:
                    return run([lake, 'build', 'Goodman'], strict=True)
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


def check_python_coverage(data):
    # Check the declared audit coverage without claiming to validate any proof.
    audit_text=(ROOT/'Goodman'/'Reports'/'Audit.lean').read_text(encoding='utf-8')
    actual=re.findall(r'^#print axioms (\S+)',audit_text,re.M)
    if actual != data['audit'] or len(actual)!=len(set(actual)):
        raise RuntimeError('Static audit declaration coverage mismatch')
    # Every exact revision group must be invoked exactly once in the executable main block.
    tree=ast.parse((ROOT/'tests'/'exact_checks.py').read_text(encoding='utf-8'))
    groups={n.name for n in tree.body if isinstance(n,ast.FunctionDef)
            and (n.name=='run' or re.fullmatch(r'revision\d+_checks',n.name))}
    mains=[n for n in tree.body if isinstance(n,ast.If) and
           isinstance(n.test,ast.Compare) and isinstance(n.test.left,ast.Name)
           and n.test.left.id=='__name__' and len(n.test.comparators)==1
           and isinstance(n.test.comparators[0],ast.Constant)
           and n.test.comparators[0].value=='__main__']
    if len(mains)!=1 or not groups:
        raise RuntimeError('Exact check entry point coverage missing')
    calls=[n.value.func.id for n in mains[0].body if isinstance(n,ast.Expr)
           and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name)]
    if any(calls.count(g)!=1 for g in groups):
        raise RuntimeError('Exact revision group missing or duplicated')
    emit(f'PASS: static coverage: {len(groups)} exact check groups; {len(actual)} scheduled audit declarations (not kernel audit)')


def python_preflight(data):
    if sys.flags.optimize:
        raise RuntimeError('Python assertions must be enabled for exact checks')
    # An inherited optimization flag must not disable assertions in child processes.
    ENV.pop('PYTHONOPTIMIZE',None)
    check_sources(data)
    check_python_coverage(data)
    run([sys.executable,'-X','utf8',ROOT/'tests'/'exact_checks.py'])
    run([sys.executable,'-X','utf8',ROOT/'tests'/'build_flow_checks.py'])
    run([sys.executable,'-X','utf8',ROOT/'tests'/'python_readonly_checks.py'])


def main(argv=None, *, python_only=False):
    global LOG, STATUS
    parser=argparse.ArgumentParser()
    parser.add_argument('--offline',action='store_true',help='Do not fetch toolchain, packages or cache')
    parser.add_argument('--check-only',action='store_true',help='Exact Python tests and integrity only; never certification')
    parser.add_argument('--parallel-build', action='store_true', help='Compatibility flag; parallel is now the default')
    parser.add_argument('--threads', type=int, help='Lean thread-pool size (default: 2, bounded by CPU count)')
    parser.add_argument('--sequential-recovery', action='store_true', help='Explicit emergency module-by-module recovery')
    args=parser.parse_args(argv)
    if args.threads is not None and args.threads < 1:
        parser.error('--threads must be positive')
    candidate = python_only or args.check_only
    if candidate:
        # Report files are transient. The dashboard already captures stdout.
        # Do not touch tracked reports or even create untracked files in ROOT.
        tmp_root = Path(tempfile.gettempdir()).resolve()
        if tmp_root.is_relative_to(ROOT.resolve()):
            print('VERIFICATION FAILED: system temporary directory is inside the project', flush=True)
            print('FINAL STATUS: FAILED', flush=True)
            return 1
        with tempfile.TemporaryDirectory(prefix='goodman-python-', dir=tmp_root) as directory:
            old_env = ENV.copy()
            old_log, old_status = LOG, STATUS
            old_bytecode = sys.dont_write_bytecode
            try:
                ENV['GOODMAN_PYTHON_REPORT_DIR'] = directory
                ENV['PYTHONDONTWRITEBYTECODE'] = '1'
                sys.dont_write_bytecode = True
                return _verify(args, candidate=True, report_root=Path(directory))
            finally:
                ENV.clear()
                ENV.update(old_env)
                sys.dont_write_bytecode = old_bytecode
                LOG, STATUS = old_log, old_status
    return _verify(args, candidate=False, report_root=REPORT_ROOT)


def _verify(args, *, candidate, report_root):
    global LOG, STATUS
    LOG = report_root / ('verification-python-log.txt' if candidate else 'verification-build-log.txt')
    STATUS = report_root / ('verification-python-status.json' if candidate else 'verification-status.json')
    ENV['LEAN_NUM_THREADS'] = str(choose_threads(args.threads))
    LOG.write_text('',encoding='utf-8')
    state={'revision':75,'lean_verified':False,'conjecture_proved':False,'status':'FAILED'}
    try:
        data=json.loads(MANIFEST.read_text(encoding='utf-8'))
        state['revision']=data['revision']
        emit(f"=== GOODMAN RESEARCH / REVISION {data['revision']} ===")
        python_preflight(data)
        if candidate:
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
        if not args.offline and elan:
            run([elan,'toolchain','install',(ROOT/'lean-toolchain').read_text().strip()])
        if not shutil.which('git') and not (ROOT/'lake-manifest.json').is_file():
            raise RuntimeError('Git is required for initial Mathlib setup.')
        run([lake,'env','lean','--version']) if (ROOT/'lake-manifest.json').is_file() else run([lake,'--version'])
        if not (ROOT/'lake-manifest.json').is_file():
            if args.offline: raise RuntimeError('No Lake manifest; first setup requires dependencies.')
            run([lake,'update'])
        # Do not update dependencies or refetch cache on ordinary revision builds.
        cache_marker=ROOT/'.lake'/'goodman-cache-ready'
        if not args.offline and not cache_marker.is_file():
            run([lake,'exe','cache','get'])
            cache_marker.parent.mkdir(exist_ok=True)
            cache_marker.write_text('ready\n',encoding='utf-8')
        output = build_project(lake, data, choose_threads(args.threads), args.sequential_recovery)
        expected = data['audit']
        # The successful Lake build normally contains the fresh or replayed audit.
        # If Lake omits cached messages, run exactly one explicit audit instead.
        missing = validate_audit(output, expected)
        if missing:
            emit(f'AUDIT: {len(missing)} declarations not present in Lake output; running one direct audit')
            missing = validate_audit(run([lake,'env','lean','Goodman/Reports/Audit.lean'], strict=True), expected)
        else:
            emit('AUDIT: validated complete axiom output from the single Lake build')
        if missing:
            raise RuntimeError('Missing axiom audit: ' + ', '.join(missing))
        state['lean_verified']=True
        state['status']='PASS'
        emit(f'PASS: {len(expected)} declarations audited; standard Lean axioms only')
        emit('=== CERTIFIED STATUS ===')
        emit('General Goodman conjecture: OPEN; no new unrestricted coefficient inequality certified.')
        emit('Verified: audited algebraic identities, restricted theorems and global reductions; uniform Taylor approximation, local multiplicity counting, polynomial-specific valence stability, the finite-series equivalence, local order bounds, exterior regular-fiber constraints and restricted rotational coefficient inequalities the exterior-root binomial envelope, and the finite-degree unweighted and weighted polynomial coefficient envelopes. The coefficientwise exterior-jet envelope and single-zero-fiber obstruction are also audited. R14 previously certified the exact finite-series equivalence. The direct polynomial-coefficient equivalence and all-fiber factor criterion are audited, as are the degree-p+2 two-root and degree-p+3 three-root Horner estimates. The bivalent quartic Goodman inequalities and bivalent quintic inequalities for n>=4 are included. The repeated-factor criterion counts interior roots with multiplicity. Sparse leading bounds and the balanced bivalent quintic region are included. Saturated fibers, affine quintic constraints at every interior center, and odd bivalent quintic inequalities are included. The full degree-five bivalent polynomial Goodman inequalities and general saturated-tuple quotient estimates are included. The arbitrary-degree opposite-pair constraints, complete power-fiber counting theorem, and restricted sextic coefficient estimates are included. The paired-block exterior envelope, strengthened sextic fourth/fifth rows, critical-origin sextic case, and analytic power-precomposition valence descent are included. Reciprocal-derivative constraints, the missing-fifth sextic third-coefficient case, and exact analytic power-precomposition valence equivalence are included. Zero-fiber factor classification, annular-zero and missing-third/fifth sextic fourth inequalities, and the conditional diagonal power-coefficient transfer are included. The general reciprocal-polar exterior-root transformation and complete missing-fifth bivalent sextic inequalities are included. Small-fifth sextic third-coefficient inequalities and arbitrary-degree polar gap bounds are included. Complete small-fifth sextic rows and simultaneous integer scaling of Goodman weights are included. Medium-fifth sextic third rows, balanced medium-fifth complete rows and conditional all-index power lifts are included. The complete medium-fifth sextic region and the arbitrary-valence degree-p+2 inequalities are included. The arbitrary-valence degree-p+3 rows (p>=3), exterior Newton-sum estimates and simple-zero sextic rows are included. The exterior Newton zero-pair inequality, outer-zero sextic result, sparse-leading Goodman row and unified near-degree theorem (p>=2, degree<=p+3) are included. The third exterior Newton sum, simple-zero degree-eight inequalities, saturated-origin degree-three-p inequalities, relative-zero sextic region and actual sparse polynomial power lifts are included. The fourth Newton sum, simple-zero degree-nine rows and total-degree-unrestricted saturated-origin polar gap theorem are included. The fourth zero-pair Newton bound, complete relative-zero sextic rows, and simple-zero small-polar-degree Goodman rows are included. The arbitrary-degree two-adjacent-tail Goodman theorem and seven-polar-degree simple-zero theorem are included. The zero-pair Newton ratio bounds, restricted small-quotient-first sextic inequalities and actual power lifts of the medium-fifth and seven-polar regions are included. The target recurrence and quadratic weight comparison, arbitrary-degree three-adjacent-tail rows, adaptive quotient-ratio sextic rows and degree-eight zero-pair exterior-quotient rows are included. The explicit four-factor paired-block rows, unrestricted degree-p+4 inequalities for p>=4, counterexample degree lower bound p+5 for p>=4, and the degree-nine zero-pair exterior-quotient rows are included. The trivalent degree-seven tail and balanced region, degree-ten zero-pair exterior class and sextic counterexample localization are included. The iterated exterior polar budget and saturated-origin arbitrary-degree theorem, trivalent simple-zero and two-zero regions, and small-radius sextic fourth-row exclusion are included. The four-adjacent sparse tail theorem, refined sextic fourth-row region and restricted trivalent triple-zero theorem are included. The five-factor paired-block envelope, degree-p+5 theorem for p>=6, degree-p+5 tail theorem for p>=4, generic centered polynomial and saturated critical-center bounds, and disjoint real-line crossing valence obstruction are included. The balanced low-valence five-factor regions, six-factor finite-valence rows at p=6,7,8, robust real-diameter crossing obstruction, and p=4,5 first-row counterexample localization are included. The finite valence-nine degree-sixteen theorem, valence-eight degree-fifteen tail and balanced rows, valence-six/seven/eight counterexample localization, uniform six-factor polynomial weight comparisons for p>=10, and open-interval boundary crossing obstruction are included. The general six-factor envelope identity, arbitrary-valence degree-p+6 theorem for p>=8, counterexample degree lower bound p+7 for p>=8, and aligned exterior-root crossing obstruction are included. The independent exterior-root crossing obstruction and general continuous real factor sample criterion are included. The six-extra-degree tail theorem for p>=6, missing-first-coefficient six-extra-degree theorem for p>=6, and two conjugate exterior pair crossing obstruction are included. The valence-ten degree-seventeen and valence-eleven degree-nineteen finite theorems, uniform seven-factor candidate-weight domination at p>=20 (not a general envelope identity), and wider conjugate-sector adaptive crossing criterion are included. The general seven-factor moment and envelope identity, degree-p+7 theorem and degree-p+8 counterexample lower bound for p>=20, mixed real/conjugate and wider real exterior-root exclusions are included. The bounded seven-factor weight comparison closes the intermediate valence range, and the degree-p+7 theorem for p>=9 and asymmetric conjugate-sector crossing obstruction are included. The eight-factor moment and envelope, uniform degree-p+8 bound for p>=11, and late real/mixed exterior-root crossing exclusions are included. The nine-factor moment and envelope, degree-p+9 bound for p>=12, and complex phase refinement of the sextic fourth-row counterexample region are included. The eight-extra-degree tail theorem for p>=8, nine-extra-degree tail theorem for p>=10, exact-degree first-row deficit localizations, and complex phase localization for both unresolved sextic rows are included. The extended seven-factor second-tail and eight/nine-factor third-tail bounds, missing-first eight/nine-factor results, and fourth-row complex angular cone are included. The further seven/eight/nine-factor deep-tail and missing-two rows, and sharpened complex sextic phase-radius bounds are included. The extended initial-zero-block all-row bounds and collective real and mixed exterior-root crossing exclusions are included. The exact two-row deficit regions and wider collective real and conjugate exclusions are included. The exact-degree low-valence tail and initial-zero results and the collective conjugate ratio threshold 93/50 are included. The low-valence exact exceptional-row deficits and the complex reciprocal dispersion constraints are included. The first-balance-only low-valence theorems and fourth-row reciprocal pair, second-moment and product gaps are included. The ten-factor envelope identity, finite degree-p+10 bound for 14<=p<=16, and aligned complex sextic boundary concentration are included. The uniform ten-factor degree-p+10 theorem for p>=14, general second-target valence ratio, and full-polynomial sextic boundary transfer are included. The ten-factor exact-degree exceptional input cutoffs for p>=7, positive-radius conjugate quarter-ratio crossing theorem, and normalized first-coefficient identity are included. The repaired cutoff and coefficient identities and the complementary normalized conjugate-pair fourth-row scalar bound are included. The exact first-row deficit balances at valences 11, 12 and 13 and exact degree p+10 are included. The ten-factor lower-valence exact signed row balances and conditional normalized conjugate fourth-row transfer are included. The first-balance-only tenth-factor reductions at valences 7 through 10 and associated strict counterexample restrictions are included. The eleven-factor envelope identity and finite degree-p+11 theorem for p=16 through 18, and the normalized conjugate-factorization fourth-row theorem are included. The uniform degree-p+11 result for p>=16 and its counterexample degree lower bound are included. Exact first-row balances, unconditional tail rows and counterexample regions for eleven-factor cases at p=13,14,15 are included. The sharp general target-index weight growth ratio is included. The iterated target-growth product and its whole-majorant transfer are included. Exact diagonal growth, cross-normalized weight and majorant comparisons, and the normalized signed conjugate fourth-row theorem are included. The sharp arbitrary-degree polynomial coefficient inequality remains open.')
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
