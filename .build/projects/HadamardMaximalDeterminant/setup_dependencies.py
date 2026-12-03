"""Install/reuse dependencies in the user-level shared store, never project-local."""
import json, os, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
REV = 'v4.37.0-rc1'

def shared_root():
    base = Path(os.environ.get('MATHGPT_LEAN_SHARED', str(Path(os.environ.get('LOCALAPPDATA', str(Path.home()/'.local/share')))/'MathGPT'/'Lean'))).expanduser().resolve()
    if base == ROOT or ROOT in base.parents:
        raise RuntimeError('Shared dependency store must be outside the research project.')
    return base / REV

def check_manifest(path):
    try:
        data = json.loads(path.read_text(encoding='utf8'))
        pkg = next(x for x in data['packages'] if x['name']=='mathlib')
        return pkg.get('inputRev') == REV and 'leanprover-community/mathlib4' in pkg.get('url','')
    except (OSError, ValueError, KeyError, StopIteration):
        return False

def is_link(p):
    return p.is_symlink() or (hasattr(p,'is_junction') and p.is_junction()) or (p.exists() and p.resolve()!=p.absolute())

def link_dir(link, target):
    if link.exists() or link.is_symlink():
        if link.resolve() == target.resolve(): return
        if link.is_dir() and not is_link(link) and not any(link.iterdir()): link.rmdir()
        else: raise RuntimeError(f'Refusing to replace existing package directory: {link}. Set MATHGPT_LEAN_SHARED appropriately or move it manually.')
    if os.name=='nt':
        subprocess.run(['cmd.exe','/d','/c','mklink','/J',str(link),str(target)],check=True)
    else:
        link.symlink_to(target,target_is_directory=True)
    if link.resolve()!=target.resolve(): raise RuntimeError('Shared package link could not be verified.')

def prepare(offline=False, emit=print):
    store=shared_root()
    packages=store/'packages'
    link=ROOT/'.lake'/'packages'
    # Preserve pre-existing project state, but never silently install dependencies there.
    if link.exists() and not is_link(link) and any(link.iterdir()):
        raise RuntimeError(f'Existing project-local dependencies at {link}; migrate them to {packages} before running.')
    store.mkdir(parents=True,exist_ok=True)
    packages.mkdir(exist_ok=True)
    # Reuse an existing compatible checkout from a previous research project, including compiled artifacts.
    # Copy only once if it lives in another project; do not mutate that project.
    candidates=[]
    extra=os.environ.get('MATHGPT_LEAN_REUSE')
    if extra: candidates.extend(Path(x).expanduser() for x in extra.split(os.pathsep) if x)
    for base in [ROOT.parent,Path.home()/'Documents',Path.home()]:
        for name in ['BlochResearch','GoodmanResearch','GoldmanResearch']:
            candidates.extend([base/name,base/name/'BlochWork'])
    if not any(packages.iterdir()):
        for c in candidates:
            try:
                valid=(c/'lean-toolchain').read_text().strip()==TOOLCHAIN and check_manifest(c/'lake-manifest.json')
            except OSError: valid=False
            src=c/'.lake'/'packages'
            if valid and (src/'mathlib'/'lean-toolchain').is_file() and src.resolve()!=packages.resolve():
                if (src/'mathlib'/'lean-toolchain').read_text().strip()!=TOOLCHAIN: continue
                emit(f'Reusing compatible package checkout/cache from {src} into {packages}')
                shutil.copytree(src,packages,dirs_exist_ok=True,symlinks=False)
                break
    if offline and not (packages/'mathlib').is_dir():
        raise RuntimeError('Shared Mathlib checkout unavailable in offline mode.')
    link.parent.mkdir(exist_ok=True)
    link_dir(link,packages)
    emit(f'SHARED DEPENDENCIES: {link} -> {packages.resolve()}')
    return store

if __name__=='__main__':
    prepare('--offline' in sys.argv)
