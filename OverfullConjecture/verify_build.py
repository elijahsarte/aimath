"""AIMath full verification gate. Never installs project-local dependencies."""
from __future__ import annotations
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
PIN = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
PACKAGE_URL = 'https://github.com/leanprover-community/mathlib4.git'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def log(s):
    print(s, flush=True)


def run(args, *, cwd=None, strict=False):
    log('[RUN] ' + subprocess.list2cmdline([str(a) for a in args]))
    p = subprocess.Popen([str(a) for a in args], cwd=cwd or ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, encoding='utf-8', errors='replace')
    lines = []
    for line in p.stdout:
        print(line, end='', flush=True)
        lines.append(line)
    code = p.wait()
    out = ''.join(lines)
    if code:
        raise RuntimeError(f'Command failed with exit code {code}: {args[0]}')
    if strict and re.search(r'(?im)(?:^|:\s|\s)(?:warning|error):', out):
        raise RuntimeError('Build or audit emitted warnings/errors; formal gate rejected')
    return out


def executable(name):
    found = shutil.which(name)
    if found:
        return found
    suffix = '.exe' if os.name == 'nt' else ''
    for base in (Path(os.environ.get('ELAN_HOME', str(Path.home()/'.elan')))/'bin',
                 Path.home()/'AppData/Local/Microsoft/WinGet/Links'):
        p = base / (name + suffix)
        if p.is_file():
            return str(p)
    raise RuntimeError(f'{name} not found; use the AIMath-installed global toolchain')


def git_head(path):
    return subprocess.check_output([executable('git'), '-C', str(path), 'rev-parse', 'HEAD'],
                                   encoding='utf-8', stderr=subprocess.STDOUT).strip()


def shared_candidates(root):
    env = os.environ.get('MATHGPT_LEAN_SHARED')
    if env:
        p = Path(env).expanduser()
        yield p
        yield p/'packages'
    local = os.environ.get('LOCALAPPDATA')
    if local:
        yield Path(local)/'MathGPT/Lean/v4.37.0-rc1/packages'
    yield Path.home()/'.local/share/MathGPT/Lean/v4.37.0-rc1/packages'
    for parent in (root.parent, root.parent/'.workspaces', root.parent.parent/'.workspaces'):
        if parent.is_dir():
            for sibling in sorted(parent.iterdir()):
                p = sibling/'.lake/packages'
                # Only borrow another project's dependency location if it is a link.
                if p.is_symlink() or (hasattr(p, 'is_junction') and p.is_junction()):
                    yield p.resolve()


def locate_packages(root):
    target = root/'.lake/packages'
    if target.exists():
        if not (target/'mathlib').is_dir():
            raise RuntimeError(f'Existing packages location lacks mathlib: {target}; not replacing it')
        return target.resolve()
    if target.is_symlink():
        raise RuntimeError(f'Broken packages link: {target}; repair it in AIMath')
    for p in shared_candidates(root):
        if (p/'mathlib/lake-manifest.json').is_file():
            try:
                if git_head(p/'mathlib') == PIN:
                    return p.resolve()
            except (OSError, subprocess.CalledProcessError):
                continue
    raise RuntimeError('No compatible shared mathlib found. Set MATHGPT_LEAN_SHARED to the existing packages directory; no local clone was attempted.')


def make_link(root, shared):
    target = root/'.lake/packages'
    if target.exists():
        if target.resolve() != shared.resolve():
            raise RuntimeError('Existing packages path differs from selected dependency store')
        return
    target.parent.mkdir(exist_ok=True)
    if os.name == 'nt':
        # cmd built-in; paths are passed as one command line, and shell metacharacters are rejected.
        if any(c in str(target)+str(shared) for c in '"%\r\n!&|<>^()'):
            raise RuntimeError('Unsupported character in junction path')
        subprocess.run(['cmd.exe', '/d', '/c', 'mklink', '/J', str(target), str(shared)], check=True)
    else:
        target.symlink_to(shared, target_is_directory=True)
    if target.resolve() != shared.resolve():
        raise RuntimeError('Dependency link did not resolve to selected store')


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def validate_manifest(manifest, shared):
    if manifest.get('packagesDir') != '.lake/packages':
        raise RuntimeError('Unexpected manifest packagesDir')
    entries = manifest['packages']
    by_name = {p['name']: p for p in entries}
    if len(by_name) != len(entries) or by_name.get('mathlib', {}).get('rev') != PIN:
        raise RuntimeError('Manifest does not pin the required mathlib revision')
    if by_name['mathlib'].get('inputRev') not in ('v4.37.0-rc1', PIN):
        raise RuntimeError('Manifest mathlib input revision differs from lakefile')
    for name, p in by_name.items():
        if not re.fullmatch(r'[A-Za-z0-9_.-]+', name) or name in ('.','..'):
            raise RuntimeError(f'Invalid package name: {name}')
        if p.get('type') != 'git' or not (shared/name).is_dir():
            raise RuntimeError(f'Shared git dependency is missing or unsupported: {name}')
        if git_head(shared/name) != p.get('rev'):
            raise RuntimeError(f'Shared dependency revision mismatch: {name}; refusing to change shared checkout')
    return manifest


def prepare_manifest(root, shared):
    dst = root/'lake-manifest.json'
    if dst.exists():
        validate_manifest(read_json(dst), shared)
        return
    # Reconstruct the root manifest from the exact Mathlib checkout's own
    # locked dependency closure, instead of running `lake update` against a shared store.
    source = read_json(shared/'mathlib/lake-manifest.json')
    entries = [dict(p, inherited=True) for p in source['packages']]
    entries.append({'url': PACKAGE_URL, 'type':'git', 'subDir':None, 'scope':'',
                    'rev':PIN, 'name':'mathlib', 'manifestFile':'lake-manifest.json',
                    'inputRev':'v4.37.0-rc1', 'inherited':False, 'configFile':'lakefile.lean'})
    manifest = {**source, 'name':'OverfullConjecture', 'packagesDir':'.lake/packages',
                'packages':entries, 'lakeDir':'.lake'}
    validate_manifest(manifest, shared)
    tmp = dst.with_suffix('.json.tmp')
    tmp.write_text(json.dumps(manifest, indent=2)+'\n', encoding='utf-8')
    tmp.replace(dst)
    log('[DEPENDENCIES] Created project manifest from pinned shared Mathlib dependency closure')


def audit_output(out, source):
    expected = set(re.findall(r'^\s*#print axioms\s+(\S+)\s*$', source, re.M))
    if not expected:
        raise RuntimeError('No audited declarations')
    seen = set()
    for match in re.finditer(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out):
        name, axioms = match.groups()
        if name not in expected:
            continue
        found = {s.strip() for s in (axioms or '').split(',') if s.strip()}
        if found - ALLOWED_AXIOMS:
            raise RuntimeError(f'Unapproved axioms in {name}: {sorted(found-ALLOWED_AXIOMS)}')
        seen.add(name)
    if expected != seen:
        raise RuntimeError(f'Missing audit output: {sorted(expected-seen)}')
    return len(seen)


def main():
    log('=== OVERFULL CONJECTURE R05 | FULL VERIFICATION ===')
    if (ROOT/'lean-toolchain').read_text().strip() != TOOLCHAIN:
        raise RuntimeError('Unexpected toolchain pin')
    cfg = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    if cfg.get('name') != 'OverfullConjecture' or cfg.get('require') != [{'name':'mathlib','git':PACKAGE_URL,'rev':'v4.37.0-rc1'}]:
        raise RuntimeError('Lake dependency declaration changed; review pinned manifest setup')
    lake = executable('lake')
    shared = locate_packages(ROOT)
    log(f'[DEPENDENCIES] Reusing {shared}')
    prepare_manifest(ROOT, shared)
    make_link(ROOT, shared)
    run([lake, '--version'])
    version = run([lake, 'env', 'lean', '--version'], strict=True)
    if '4.37.0-rc1' not in version:
        raise RuntimeError('Lean version mismatch')
    run([lake, 'build', 'OverfullConjecture'], strict=True)
    audit = ROOT/'OverfullConjecture/Audit.lean'
    out = run([lake, 'env', 'lean', str(audit.relative_to(ROOT))], strict=True)
    n = audit_output(out, audit.read_text(encoding='utf-8'))
    log(f'[FORMAL] {n} theorem axiom audits passed; unrestricted conjecture is still open')
    run([sys.executable, '-X', 'utf8', str(ROOT/'verify_python.py')])
    log('[PASS] Full configured verification passed (not a proof of the conjecture).')


if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        log(f'[FAIL] {exc}')
        sys.exit(1)
