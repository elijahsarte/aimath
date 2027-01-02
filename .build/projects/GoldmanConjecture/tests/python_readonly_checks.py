"""Regression: the real candidate entry points do not mutate a checkout.
The fixture uses tiny stand-in arithmetic/build-flow scripts, not Lean proofs.
The real project exact suite runs independently before this test.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def snapshot(root):
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob('*') if p.is_file()}


def fixture(root):
    (root/'tests').mkdir()
    (root/'Goodman'/'Reports').mkdir(parents=True)
    for name in ('verify_build.py', 'verify_python.py'):
        shutil.copyfile(ROOT/name, root/name)
    (root/'Goodman.lean').write_text('-- fixture\n', encoding='utf-8')
    (root/'Goodman'/'Reports'/'Audit.lean').write_text('#print axioms Goodman.example\n', encoding='utf-8')
    # Exercise child imports and logging, including the old default build log.
    (root/'tests'/'build_flow_checks.py').write_text(
        'import sys\nfrom pathlib import Path\nsys.path.insert(0,str(Path(__file__).resolve().parents[1]))\n'
        'import verify_build as v\nassert v.LOG.parent != v.ROOT\n'
        'assert sys.dont_write_bytecode\nv.emit("fixture child report")\n', encoding='utf-8')
    # Avoid recursion in the fixture only.
    (root/'tests'/'python_readonly_checks.py').write_text('print("fixture nested test")\n', encoding='utf-8')
    for name in ('verification-build-log.txt', 'verification-status.json',
                 'verification-python-log.txt', 'verification-python-status.json'):
        (root/name).write_text('existing report must stay byte-identical\n', encoding='utf-8')
    # Exercise existing bytecode file preservation as well as absence of new bytecode.
    (root/'__pycache__').mkdir()
    (root/'__pycache__'/'sentinel.pyc').write_bytes(b'existing bytecode sentinel')


def run():
    env = dict(os.environ)
    for key in ('PYTHONDONTWRITEBYTECODE', 'GOODMAN_PYTHON_REPORT_DIR', 'PYTHONOPTIMIZE'):
        env.pop(key, None)
    count = 0
    with tempfile.TemporaryDirectory(prefix='goodman-readonly-test-') as directory:
        root = Path(directory)
        fixture(root)
        for success in (True, False):
            exact = root/'tests'/'exact_checks.py'
            exact.write_text('def run():\n    assert '+str(success)+'\n\nif __name__=="__main__":\n    run()\n', encoding='utf-8')
            names = ['Goodman.lean', 'Goodman/Reports/Audit.lean', 'verify_build.py',
                     'verify_python.py', 'tests/exact_checks.py', 'tests/build_flow_checks.py',
                     'tests/python_readonly_checks.py']
            manifest = {'revision':75, 'files':{n:hashlib.sha256((root/n).read_bytes()).hexdigest() for n in names},
                        'audit':['Goodman.example']}
            (root/'verification-manifest.json').write_text(json.dumps(manifest), encoding='utf-8')
            for args in (['verify_python.py'], ['verify_build.py','--check-only']):
                before = snapshot(root)
                result = subprocess.run([sys.executable, '-X', 'utf8', *args], cwd=root, env=env,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                        encoding='utf-8', errors='replace', timeout=30)
                assert result.returncode == (0 if success else 1), result.stdout
                assert 'FINAL STATUS: '+('PYTHON_CHECKS_ONLY' if success else 'FAILED') in result.stdout, result.stdout
                if success:
                    assert 'fixture child report' in result.stdout, result.stdout
                assert snapshot(root) == before, 'candidate mutated checkout: '+str(args)
                count += 1
        # Missing/modified file failure before running any arithmetic.
        (root/'Goodman.lean').write_text('-- changed fixture\n', encoding='utf-8')
        before = snapshot(root)
        result = subprocess.run([sys.executable, '-X', 'utf8', 'verify_python.py'], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                encoding='utf-8', errors='replace', timeout=30)
        assert result.returncode == 1 and 'Missing/modified manifest file' in result.stdout, result.stdout
        assert snapshot(root) == before
        count += 1
    print(f'PASS: {count} read-only candidate CLI regression cases (fixture checkout, no Lean)')
    return count


if __name__ == '__main__':
    run()
