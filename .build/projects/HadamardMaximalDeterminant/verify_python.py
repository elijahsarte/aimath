#!/usr/bin/env python3
"""Exact preflight only. No Lean invocation or formal certification."""
import json
import os
import re
import sys
import hashlib
from pathlib import Path
ROOT = Path(__file__).resolve().parent

def verify_exact(data, check_sources, run, emit):
    if sys.flags.optimize or os.environ.get('PYTHONOPTIMIZE','') not in ('','0'):
        raise RuntimeError('Assertions must be enabled for exact checks')
    check_sources(data)
    expected = data['python_inputs']
    actual = {p.relative_to(ROOT).as_posix() for folder in ('tests','data') for p in (ROOT/folder).rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix != '.pyc'}
    actual.update(('verify_python.py','verify_build.py'))
    if actual != set(expected):
        raise RuntimeError('Python certificate/checker input coverage mismatch')
    for rel, digest in expected.items():
        if hashlib.sha256((ROOT/rel).read_bytes()).hexdigest() != digest:
            raise RuntimeError('Modified exact-check input: '+rel)
    audit = re.findall(r'^#print axioms (\S+)', (ROOT/'Hadamard/Reports/Audit.lean').read_text(encoding='utf8'), re.M)
    if len(audit)!=len(set(audit)) or set(audit)!=set(data['audit']):
        raise RuntimeError('Declared audit coverage mismatch')
    output = run([sys.executable,'-X','utf8',ROOT/'tests'/'exact_checks.py'])
    if not re.search(r'^PASS: [1-9]\d* cumulative independent exact checks', output, re.M):
        raise RuntimeError('Missing exact-check completion marker')
    emit('PASS: exact input integrity and declared audit coverage; proof validity not checked by Python')

def main():
    import verify_build as v
    import subprocess
    def run(args):
        p = subprocess.run(list(map(str,args)), cwd=ROOT, env=v.ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
        print(p.stdout, end='', flush=True)
        p.check_returncode()
        return p.stdout
    try:
        data=json.loads((ROOT/'verification-manifest.json').read_text(encoding='utf8'))
        verify_exact(data, lambda d:v.check_sources(d, emit_fn=print), run, print)
        print('FINAL STATUS: PYTHON_CHECKS_ONLY (not formal certification)')
        return 0
    except Exception as exc:
        print(f'PYTHON VERIFICATION FAILED: {exc}', file=sys.stderr)
        return 1

if __name__=='__main__':
    sys.exit(main())
