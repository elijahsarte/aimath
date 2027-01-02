from pathlib import Path
import argparse
import hashlib
from fractions import Fraction
import json
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOW_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_reported_axiom(name, theorem, registered):
    """Resolve Lean's namespace-relative pretty printing conservatively.

    Exact qualified names are preferred. For shortened names, only accept
    a unique registry entry reachable through the audited theorem's own
    namespace or its ancestors. Never accept arbitrary suffix matches.
    """
    if name in ALLOW_AXIOMS or name in registered:
        return name
    namespace = theorem.split('.')[:-1] if theorem else []
    matches = {'.'.join(namespace[:i] + [name])
               for i in range(1, len(namespace) + 1)} & set(registered)
    return next(iter(matches)) if len(matches) == 1 else None


def check_output(output, registered=()):
    reasons = []
    warnings = {line.strip() for line in output.splitlines()
                if re.search(r'(?i)(?:^|\s)warning:', line)}
    if warnings or re.search(r'(?m)^\s*⚠', output):
        reasons.append(f'compiler/build warnings present ({len(warnings)} distinct warning messages)')
    if re.search(r'(?im)^\s*error:', output):
        reasons.append('compiler/build error reported')
    if re.search(r'\bsorryAx\b|declaration uses [\'`]?sorry\b', output):
        reasons.append('reported admitted proof / sorryAx')
    for m in re.finditer(r'(?m)^([^\n]*?)depends on axioms:\s*\[([^\]]*)\]', output):
        owner = re.search(r"'([^']+)'\s*$", m.group(1))
        theorem = owner.group(1) if owner else None
        names = {v.strip() for v in m.group(2).split(',') if v.strip()}
        unexpected = {name for name in names
                      if resolve_reported_axiom(name, theorem, registered) is None}
        if unexpected:
            reasons.append('unregistered or ambiguous reported axioms (document their mathematical basis): ' + ', '.join(sorted(unexpected)))
    return reasons


def validate_registry(manifest):
    registry = manifest.get('external_axioms', {})
    if not isinstance(registry, dict):
        raise ValueError('external_axioms must be an object')
    for name, data in registry.items():
        if name in ALLOW_AXIOMS or name == 'sorryAx' or not re.fullmatch(r'[A-Za-z_][\w.]*', name):
            raise ValueError('Invalid external axiom name: ' + name)
        if data['kind'] not in {'published_theorem', 'classical_theorem', 'external_exact_certificate', 'research_hypothesis'}:
            raise ValueError('Invalid axiom classification: ' + name)
        if not data['basis'].strip() or not data['scope'].strip():
            raise ValueError('Missing mathematical justification/scope: ' + name)
        if data['file'] not in manifest['sha256'] or not data['file'].endswith('.lean'):
            raise ValueError('External axiom source not hash-registered: ' + name)
        if data['kind'] == 'external_exact_certificate':
            if data.get('checker') not in {'regional_certificate09.py', 'feasible11.py'} or data['checker'] not in manifest['sha256']:
                raise ValueError('Exact certificate lacks a supported hash-registered checker: ' + name)
    return registry


def verify_external_certificates(registry):
    # Run each distinct registered exact checker once per successful build.
    checkers = {data['checker'] for data in registry.values() if data['kind'] == 'external_exact_certificate'}
    if checkers and not __debug__:
        raise RuntimeError('Exact checker requires Python assertions enabled')
    for name in sorted(checkers):
        if name == 'regional_certificate09.py':
            from regional_certificate09 import certify
        elif name == 'feasible11.py':
            from feasible11 import certify
        else:
            raise ValueError('Unrecognized checker: ' + name)
        result = certify()
        print('External exact certificate PASS: ' + name, flush=True)
        print(json.dumps(result, sort_keys=True), flush=True)


def bounds_report(manifest):
    """Return the report for this revision, not a proof inferred from build success.

    Literature endpoints are explicit project metadata. A future independently
    established improvement needs a separate reviewed certificate/report update.
    """
    report = manifest['bounds_report']
    lower, upper = report['literature_lower'], report['literature_upper']
    lo, hi = Fraction(lower['decimal_outward']), Fraction(upper['decimal_outward'])
    # Validate outward rounding of the registered exact lower expression.
    if lower['exact'] != 'sqrt(3)/4 + 0.0153':
        raise ValueError('Unrecognized literature lower formula; update its rounding check')
    x = 4 * (lo - Fraction(153, 10000))
    if not (0 <= x and x*x <= 3 and 0 < lo < hi):
        raise ValueError('Invalid outward literature interval')
    if upper['strict'] is not True or hi != Fraction(471861652113, 10**12):
        raise ValueError('Unrecognized literature upper endpoint; review the source')
    if report['new_unconditional_improvement'] is not None:
        raise ValueError('New global improvement requires a reviewed proof-report integration')
    return '\n'.join([
        '=== BLOCH CONSTANT: GLOBAL BOUNDS ===',
        f"Established literature lower bound: {lower['decimal_outward']}",
        f"Exact literature lower bound: {lower['exact']}",
        f"Established literature upper bound (strict): {upper['decimal_outward']}",
        f"Global interval: {lower['decimal_outward']} <= B < {upper['decimal_outward']}",
        f"Lower source: {lower['source']} ({lower['url']})",
        f"Upper source: {upper['source']} ({upper['url']})",
        'New independently established global improvement in this project: NONE',
        'Literature premises have not been independently discharged in this project.',
    ])


def main():
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8', errors='backslashreplace')
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh', action='store_true', help='Rebuild local project artifacts only; keep dependency caches')
    args = parser.parse_args()
    manifest = json.loads((ROOT / 'verification-manifest.json').read_text(encoding='utf-8'))
    print('=== REVISION: ' + manifest['revision'] + ' ===', flush=True)
    try:
        report = bounds_report(manifest)
        registry = validate_registry(manifest)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        print('FAIL: invalid bounds report metadata:', exc, flush=True)
        return 1
    expected = manifest['sha256']
    actual_lean = {'BlochFresh.lean'} | {p.relative_to(ROOT).as_posix() for p in (ROOT / 'BlochFresh').rglob('*.lean')}
    expected_lean = {p for p in expected if p.endswith('.lean')}
    if actual_lean != expected_lean:
        print('FAIL: project module inventory differs from archive:', sorted(actual_lean ^ expected_lean))
        return 1
    for rel, sha in expected.items():
        p = ROOT / rel
        if not p.is_file() or digest(p) != sha:
            print('FAIL: missing or changed source:', rel)
            return 1
    print(f'PASS: {len(expected_lean)} Lean sources match the archive; toolchain and Lake config match.', flush=True)
    declared = set()
    for rel in sorted(expected_lean):
        source = (ROOT / rel).read_text(encoding='utf-8')
        # Conservative text check; the compiler's warnings and audit output are checked separately.
        if re.search(r'\b(?:sorry|admit)\b', source):
            print('FAIL: incomplete proof source:', rel)
            return 1
        for m in re.finditer(r'(?m)^\s*(?:(?:public|private|protected|noncomputable)\s+)*(?:axiom|constant)\s+([\w.]+)', source):
            matches = [name for name, data in registry.items() if data['file'] == rel and
                       (name == m.group(1) or name.rsplit('.', 1)[-1] == m.group(1))]
            if len(matches) != 1:
                print('FAIL: undocumented axiom declaration:', rel, m.group(1))
                return 1
            declared.add(matches[0])
    if declared != set(registry):
        print('FAIL: registry/source declaration mismatch:', sorted(set(registry) ^ declared))
        return 1
    print('=== DOCUMENTED EXTERNAL AXIOMS ===')
    for name, data in sorted(registry.items()):
        print(f"{name} [{data['kind']}]: {data['basis']}; scope: {data['scope']}")
    if not shutil.which('lake'):
        print('FAIL: lake not found on PATH; install Lean with elan first.')
        return 1
    if args.fresh:
        path = ROOT / '.lake' / 'build'
        if path.is_symlink() or (hasattr(path, 'is_junction') and path.is_junction()):
            print('FAIL: refusing to remove linked local build directory:', path)
            return 1
        if path.exists():
            shutil.rmtree(path)
        print('Cleared local build artifacts only; dependency packages untouched.', flush=True)
    else:
        print('Incremental mode: existing local and dependency build artifacts preserved.', flush=True)
    failures = []
    def run(label, argv):
        print('\n=== ' + label + ' ===', flush=True)
        try:
            p = subprocess.Popen(argv, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, encoding='utf-8', errors='replace')
            lines = []
            for line in p.stdout:
                lines.append(line)
                print(line, end='', flush=True)
            code = p.wait()
        except OSError as exc:
            print(exc)
            failures.append(label)
            return
        reasons = check_output(''.join(lines), registry)
        if code or reasons:
            failures.append(label)
        print('EXIT CODE:', code, flush=True)
        for reason in reasons:
            print('AUDIT FAIL:', reason, flush=True)
    run('LEAN VERSION', ['lean', '--version'])
    # One dependency graph for all inventoried sources and the library target.
    # Lake validates the trace and rebuilds stale targets, including dependents.
    # Replayed diagnostics remain visible and are subject to the same audit.
    targets = ['+' + rel[:-5].replace('/', '.') for rel in sorted(expected_lean)]
    if not failures:
        run('INCREMENTAL FULL BUILD (all inventoried modules)', ['lake', 'build', 'BlochFresh', *targets])
    if failures:
        print('\nBUILD GATE: FAIL; no numerical tests or new mathematical claims.', flush=True)
        print('Failed targets/checks:', ', '.join(failures))
        return 1
    try:
        verify_external_certificates(registry)
    except Exception as exc:
        print('BUILD GATE: FAIL; external certificate validation failed:', exc, flush=True)
        return 1
    from target_check10 import check as check_targets
    try:
        targets_result = check_targets()
    except Exception as exc:
        print('BUILD GATE: FAIL; target calculation failed:', exc, flush=True)
        return 1
    try:
        from critical_slit12 import check as check_slits
        slit_result = check_slits()
    except Exception as exc:
        print('BUILD GATE: FAIL; critical slit arithmetic failed:', exc, flush=True)
        return 1
    try:
        from research13 import check as check_research13
        result13 = check_research13()
    except Exception as exc:
        print('BUILD GATE: FAIL; revision 13 arithmetic failed:', exc, flush=True)
        return 1
    print('Signed shear and puncture arithmetic:', json.dumps(result13, sort_keys=True), flush=True)
    print('Critical-ray necessary conditions (not global lower bounds):', json.dumps(slit_result, sort_keys=True), flush=True)
    print('\nBUILD GATE: PASS — all inventoried modules built or validated by Lake with zero warnings and errors; reported axiom audits passed.', flush=True)
    print('Explicit hypotheses and external axiom dependencies retain their recorded scope; build success alone does not certify a new global bound.')
    print('Exact target calculation:', json.dumps(targets_result, sort_keys=True), flush=True)
    print('\n' + report, flush=True)
    print('Paper-derived project interval (published theorem dependencies): 0.448312701892 <= B <= 0.471861651863', flush=True)
    print('Not an independently reconstructed proof of the paper inputs; revision 10 upper gain is a scalar refinement only.', flush=True)
    print('Research-derived interval (signed-shear analytic bridge): 0.448312701892 <= B <= 0.471861627206', flush=True)
    print('New upper construction depends on the externally justified analytic bridge in RESEARCH13.md and published q_C/Gamma estimates; Lean checks the deductions, not the bridge itself.', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
