"""Run this ZIP directly with Python to install only changed project files."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile
import zipfile


def install(archive, project):
    project = project.resolve()
    with zipfile.ZipFile(archive) as z:
        manifest = json.loads(z.read('verification-manifest.json'))
        names = [n for n in z.namelist() if not n.endswith('/') and n != '__main__.py']
        if len(names) != len(set(names)):
            raise ValueError('Duplicate archive entries')
        if z.testzip() is not None:
            raise ValueError('Archive integrity failure')
        payloads = {}
        for name in names:
            rel = PurePosixPath(name)
            if rel.is_absolute() or '..' in rel.parts or '\\' in name or ':' in name or not rel.parts:
                raise ValueError(f'Unsafe archive entry: {name}')
            if rel.parts[0].startswith('.'):
                raise ValueError(f'Unexpected hidden archive entry: {name}')
            target = project.joinpath(*rel.parts)
            if not target.resolve().is_relative_to(project) or target.is_symlink():
                raise ValueError(f'Unsafe destination: {target}')
            payloads[name] = (target, z.read(name))
        for name, expected in manifest['sha256'].items():
            if name not in payloads or hashlib.sha256(payloads[name][1]).hexdigest() != expected:
                raise ValueError(f'Source hash mismatch in archive: {name}')
        updated, kept = [], []
        for name, (target, data) in sorted(payloads.items()):
            if target.is_file() and target.read_bytes() == data:
                kept.append(name)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as tmp:
                tmp.write(data)
            try:
                os.replace(tmp.name, target)
            finally:
                Path(tmp.name).unlink(missing_ok=True)
            updated.append(name)
        print('=== INCREMENTAL INSTALL: ' + manifest['revision'] + ' ===', flush=True)
        print(f'Unchanged files preserved (including timestamps): {len(kept)}', flush=True)
        print(f'Changed/new files written: {len(updated)}', flush=True)
        for name in updated:
            print('UPDATED:', name, flush=True)
        print('Lake artifacts, dependency cache and existing Lake manifest untouched.', flush=True)
        return updated, kept


def main():
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8', errors='backslashreplace')
    p = argparse.ArgumentParser()
    p.add_argument('--project', type=Path, required=True)
    p.add_argument('--install-only', action='store_true')
    p.add_argument('--fresh', action='store_true', help='Explicitly request a full local rebuild')
    a = p.parse_args()
    install(Path(sys.argv[0]), a.project)
    if a.install_only:
        return 0
    argv = [sys.executable, '-X', 'utf8', str(a.project.resolve() / 'verify_build.py')]
    if a.fresh:
        argv.append('--fresh')
    return subprocess.call(argv, cwd=a.project.resolve())


if __name__ == '__main__':
    sys.exit(main())
