"""Run the published Arb sector verifier at a NEW threshold.
No reference checkpoints are copied. A successful run is evidence for review,
not an automatic promotion of a bound or insertion of a Lean axiom.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from decimal import Decimal
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
URL = 'https://zenodo.org/records/21975862/files/bloch-computations-1.0.0.zip?download=1'
SHA256 = 'bdaa1ff347043a00733ca40d5db46c5418810d1f4e5c472d0bcb9de48ef408e7'
TARGET = '0.01549'
SCRIPT = 'variable_radius_certificate.py'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def source_files(archive):
    """Select only published src inputs, never reference or checkpoint trees."""
    with zipfile.ZipFile(archive) as z:
        seen = set()
        files = {}
        for item in z.infolist():
            p = PurePosixPath(item.filename)
            if p.is_absolute() or '..' in p.parts or '\\' in item.filename or ':' in item.filename:
                raise ValueError('unsafe archive path: ' + item.filename)
            if item.is_dir() or len(p.parts) != 3 or p.parts[1] != 'src':
                continue
            if p.suffix not in {'.py', '.npz', '.md'}:
                continue
            if p.name in seen:
                raise ValueError('duplicate source filename')
            seen.add(p.name)
            files[p.name] = z.read(item)
    required = {SCRIPT, 'variable_radius_certificate.npz', 'dual_cert.py'}
    if not required <= files.keys():
        raise ValueError('published source inventory missing required inputs')
    return files


def prepare_archive(path):
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        temp = path.with_suffix('.partial')
        with urllib.request.urlopen(URL, timeout=60) as response, temp.open('wb') as out:
            shutil.copyfileobj(response, out)
        if digest(temp) != SHA256:
            raise ValueError('download SHA256 mismatch; refusing to execute')
        temp.replace(path)
    if digest(path) != SHA256:
        raise ValueError('archive SHA256 mismatch; refusing to execute')
    return source_files(path)


def source_fingerprint(files):
    return {k: hashlib.sha256(v).hexdigest() for k, v in sorted(files.items())}


def prepare_workspace(directory, files, target, fresh=False):
    identity = {'archive_sha256': SHA256, 'target': target, 'sources': source_fingerprint(files)}
    marker = directory / 'input_identity.json'
    if directory.exists():
        if fresh:
            raise ValueError('fresh run requires a new directory: ' + str(directory))
        if not marker.is_file() or json.loads(marker.read_text()) != identity:
            raise ValueError('existing workspace identity mismatch: ' + str(directory))
        for name, sha in identity['sources'].items():
            if not (directory / name).is_file() or digest(directory / name) != sha:
                raise ValueError('source modified: ' + name)
    else:
        directory.mkdir(parents=True)
        for name, content in files.items():
            (directory / name).write_bytes(content)
        marker.write_text(json.dumps(identity, indent=2) + '\n', encoding='utf-8')
    return identity


def sector_pass(log, sector, target):
    # The documented completion line contains the actual sector, threshold,
    # certified-box count and empty frontier. Exit code is checked separately.
    pattern = r'^\s*sector\s+(\d+)\s*:\s*PASS\s*>\s*([0-9.eE+-]+)\s*;\s*certified_boxes\s*=\s*(\d+)\s*,\s*open\s*=\s*(\d+)\b'
    for m in re.finditer(pattern, log, re.MULTILINE | re.IGNORECASE):
        if int(m[1]) == sector and Decimal(m[2]) >= Decimal(target) and int(m[3]) > 0 and int(m[4]) == 0:
            return True
    return False


def cached_pass(directory, sector, target):
    log = directory / 'sector.log'
    marker = directory / 'completion.json'
    if not log.is_file() or not marker.is_file():
        return False
    record = json.loads(marker.read_text())
    return (record == {'sector': sector, 'target': target, 'exit_code': 0, 'log_sha256': digest(log)}
            and sector_pass(log.read_text(encoding='utf-8', errors='replace'), sector, target))


def run_logged(directory, args, log_name):
    env = os.environ.copy()
    env.update(PYTHONUTF8='1', PYTHONUNBUFFERED='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    log = directory / log_name
    with log.open('w', encoding='utf-8') as out:
        return subprocess.call([sys.executable, '-X', 'utf8', SCRIPT, *args], cwd=directory,
                               stdout=out, stderr=subprocess.STDOUT, env=env)


def run_sector(root, files, sector, target):
    directory = root / f'sector_{sector:02d}'
    prepare_workspace(directory, files, target)
    if cached_pass(directory, sector, target):
        return sector, 'cached PASS'
    rc = run_logged(directory, ['rigorous', '--sector', str(sector), '--target', target], 'sector.log')
    log = directory / 'sector.log'
    if rc == 0 and sector_pass(log.read_text(encoding='utf-8', errors='replace'), sector, target):
        (directory / 'completion.json').write_text(json.dumps({'sector': sector, 'target': target,
            'exit_code': 0, 'log_sha256': digest(log)}, indent=2) + '\n', encoding='utf-8')
        return sector, 'PASS'
    return sector, f'NOT CERTIFIED (exit={rc}; inspect {log})'


def ensure_deps(install):
    missing = [dist for module, dist in [('numpy','numpy'), ('scipy','scipy'), ('flint','python-flint')]
               if importlib.util.find_spec(module) is None]
    if missing and install:
        subprocess.check_call([sys.executable, '-m', 'pip', 'install', *missing])
    elif missing:
        raise RuntimeError('Missing global packages: ' + ', '.join(missing) + '; rerun with --install-missing')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--workers', type=int, default=3)
    p.add_argument('--install-missing', action='store_true')
    p.add_argument('--archive', type=Path, default=ROOT/'research16-cache'/'published.zip')
    p.add_argument('--workdir', type=Path, default=ROOT/'research17-cache'/'target_01549')
    p.add_argument('--status', action='store_true')
    p.add_argument('--sectors', type=int, nargs='+', default=list(range(24)))
    args = p.parse_args()
    root = args.workdir.resolve()
    if args.status:
        done = [i for i in range(24) if cached_pass(root/f'sector_{i:02d}', i, TARGET)]
        print(f'Local completion records at target {TARGET}: {len(done)}/24: {done}')
        print('These are run records, not an independently replayable proof certificate.')
        return 0
    if not 1 <= args.workers <= 24 or any(not 0 <= j < 24 for j in args.sectors):
        p.error('workers must be 1..24 and sectors 0..23')
    from radial17 import certify
    print("Independent near-branch certificate:", json.dumps(certify()), flush=True)
    assert Decimal.from_float(float(TARGET)) >= Decimal(TARGET)
    root.mkdir(parents=True, exist_ok=True)
    lock = root / 'run.lock'
    try:
        lock.mkdir()
    except FileExistsError:
        raise RuntimeError(f'Run already locked: {lock}. Remove only after verifying no worker is active.')
    try:
        files = prepare_archive(args.archive.resolve())
        ensure_deps(args.install_missing)
        near = root / 'near'
        prepare_workspace(near, files, TARGET)
        near_log = near / 'verify.log'
        near_marker = near / 'verify.success.json'
        near_cached = near_marker.is_file() and near_log.is_file() and json.loads(near_marker.read_text()) == {'exit_code':0,'log_sha256':digest(near_log)}
        if not near_cached:
            rc = run_logged(near, ['verify'], 'verify.log')
            if rc:
                raise RuntimeError(f'Published near verification failed (exit={rc}): {near_log}')
            near_marker.write_text(json.dumps({'exit_code':0,'log_sha256':digest(near_log)}), encoding='utf-8')
        print('Published verify command completed; inspect original coefficient and certificate reconstruction:', near_log, flush=True)
        print(f'Running target {TARGET}; workers={args.workers}; sectors={sorted(set(args.sectors))}', flush=True)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = [pool.submit(run_sector, root, files, i, TARGET) for i in sorted(set(args.sectors))]
            for f in as_completed(futures):
                i, result = f.result()
                print(f'Sector {i:02d}: {result}', flush=True)
        done = [i for i in range(24) if cached_pass(root/f'sector_{i:02d}', i, TARGET)]
        print(f'Completed at new threshold: {len(done)}/24', flush=True)
        if len(done) == 24:
            print('All local sector run records passed; review the source, near log and all 24 logs before promotion.', flush=True)
            print('Proposed lower endpoint: sqrt(3)/4 + 0.01549 = 0.448502701892... (not auto-promoted)', flush=True)
            return 0
        print('No global lower improvement established by this run.', flush=True)
        return 1
    finally:
        lock.rmdir()

if __name__ == '__main__':
    sys.exit(main())
