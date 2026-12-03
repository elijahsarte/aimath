"""Source-only transfer policy shared by Windows controller and Linux worker."""
import hashlib, os, re, stat, zipfile
from collections import Counter
from pathlib import Path, PurePosixPath

EXCLUDED={'.git','.lake','.venv','venv','__pycache__','node_modules','build','dist','logs','runs','.idea','.vscode','.ssh','.azure','.config','.elan','secrets','credentials','backups'}
EXT={'.lean','.py','.toml','.json','.md','.txt','.csv','.yaml','.yml','.sh','.ps1','.ipynb','.tex','.bib','.patch','.cfg','.ini','.tsv','.xml','.c','.h','.cpp','.hpp','.rs','.mk'}
NAMES={'lean-toolchain','makefile','license','readme','lakefile','dockerfile','.gitignore'}
MAX_BYTES=512*1024**2
MAX_FILES=30000

def allowed(rel):
    if not isinstance(rel,str) or PurePosixPath(rel).is_absolute() or PurePosixPath(rel).as_posix()!=rel: return False
    parts=PurePosixPath(rel).parts
    if not parts or any(p in ('','.','..') or any(ord(ch)<32 or ch in '<>:"|?*\\' for ch in p) or p.endswith((' ','.')) or re.match(r'(?i)^(con|prn|aux|nul|com[1-9]|lpt[1-9])(?:\.|$)',p) for p in parts): return False
    if any(p.casefold() in EXCLUDED or p.casefold().startswith(('.env','secret','credential','access-token','api-key','id_rsa','id_ed25519')) for p in parts): return False
    name=parts[-1].casefold()
    return name in NAMES or Path(name).suffix in EXT

def linked(p):
    s=p.lstat(); return p.is_symlink() or bool(getattr(s,'st_file_attributes',0)&getattr(stat,'FILE_ATTRIBUTE_REPARSE_POINT',1024))

def filehash(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''): h.update(b)
    return h.hexdigest()

def snapshot(root,check=lambda:None):
    root=Path(root); result={}; total=0; seen=set()
    if not root.exists(): return result
    if linked(root): raise ValueError('Cloud source root cannot be a junction or symbolic link')
    for base,dirs,files in os.walk(root,followlinks=False):
        check(); b=Path(base)
        dirs[:]=[d for d in dirs if d.casefold() not in EXCLUDED and not d.startswith('.') and not linked(b/d)]
        for name in files:
            check(); p=b/name; rel=p.relative_to(root).as_posix()
            if not allowed(rel) or linked(p) or not p.is_file(): continue
            if rel.casefold() in seen: raise ValueError('Case-insensitive source collision: '+rel)
            seen.add(rel.casefold()); total+=p.stat().st_size
            if total>MAX_BYTES or len(result)>=MAX_FILES: raise ValueError('Cloud source transfer exceeds 512 MiB / 30000 file limit')
            result[rel]=filehash(p)
    return result

def pack(z,root,manifest,prefix='source/'):
    for rel in sorted(manifest): z.write(Path(root)/rel,prefix+rel)

def unpack(z,root,manifest,prefix='source/'):
    if len(manifest)>MAX_FILES: raise ValueError('Cloud manifest too large')
    names=Counter(z.namelist()); seen=set(); total=0
    for rel,digest in manifest.items():
        if not allowed(rel) or rel.casefold() in seen or not re.fullmatch('[a-f0-9]{64}',digest): raise ValueError('Invalid cloud manifest: '+rel)
        seen.add(rel.casefold()); key=prefix+rel
        if names[key]!=1: raise ValueError('Missing or duplicate cloud file: '+rel)
        info=z.getinfo(key); total+=info.file_size
        if total>MAX_BYTES: raise ValueError('Cloud transfer too large')
        p=Path(root)/rel; p.parent.mkdir(parents=True,exist_ok=True)
        with z.open(info) as src,p.open('wb') as dst:
            import shutil; shutil.copyfileobj(src,dst)
        if filehash(p)!=digest: raise ValueError('Cloud file hash mismatch: '+rel)
