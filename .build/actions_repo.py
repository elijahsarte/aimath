"""Mathematics repository layout and conservative serialized git publication."""
import json, os, shutil, subprocess, threading, hashlib, re, tempfile
from pathlib import Path
from cloud_files import snapshot, linked, filehash, allowed
NAMES=('BlochsConstant','GoldmanConjecture','HadamardMaximalDeterminant')
ALL_NAMES=(*NAMES,'OverfullConjecture')
LOCK=threading.RLock()
ROOT=Path(__file__).resolve().parent

def classify(c):
    text=(c.get('name','')+' '+c.get('local','')).casefold()
    matches=[n for n, terms in zip(ALL_NAMES,('bloch','goldman','hadamard','overfull')) if terms in text or (terms=='goldman' and 'goodman' in text)]
    return matches[0] if len(matches)==1 else None

def run(args,cwd=None,timeout=180):
    r=subprocess.run([str(x) for x in args],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),env={**os.environ,'GIT_TERMINAL_PROMPT':'0','GCM_INTERACTIVE':'Never'})
    if r.returncode: raise RuntimeError(f'{args[0]} {args[1]} failed ({r.returncode}): '+re.sub(r'(https?://)[^\s/@]+@',r'\1[redacted]@',(r.stderr+r.stdout).decode(errors='replace'))[-4000:])
    return r.stdout.decode('utf-8',errors='replace').rstrip('\r\n')

def git(repo,*args): return run(['git','-C',repo,*args],timeout=900 if args and args[0] in ('push','pull','fetch') else 180)
def gh(repo,*args):
    if args[:2]==('repo','view'): return run(['gh','repo','view',repo,*args[2:]])
    return run(['gh',*args,'-R',repo])
def read_json(p): return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def write_json(p,x):
    p=Path(p); p.parent.mkdir(parents=True,exist_ok=True); p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n',encoding='utf-8')

def source_path(repo,name,rel):
    # The existing Overfull repository is self-contained. Preserve that layout.
    # Older split-layout Overfull installations remain supported.
    if name=='OverfullConjecture' and (Path(repo)/name/'lean-toolchain').is_file():
        return Path(repo)/name/rel
    # Lake configuration is build support, even though lakefile.lean is Lean syntax.
    return Path(repo)/(name if rel.lower().endswith('.lean') and rel!='lakefile.lean' else '.build/projects/'+name)/rel

def manifest(repo,name):
    out={}
    for base in (Path(repo)/name,Path(repo)/'.build/projects'/name):
        for rel,h in snapshot(base).items():
            if source_path(repo,name,rel)!=base/rel: raise ValueError('Misplaced research file: '+str(base/rel))
            if rel in out: raise ValueError('Duplicate research path: '+rel)
            out[rel]=h
    return out

def put(repo,name,root,base):
    old=manifest(repo,name)
    for rel in old.keys()-base.keys(): source_path(repo,name,rel).unlink()
    for rel,h in base.items():
        dest=source_path(repo,name,rel)
        if old.get(rel)!=h:
            dest.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(Path(root)/rel,dest)
    if manifest(repo,name)!=base: raise ValueError('Repository snapshot mismatch')

def restore(repo,name,root,previous):
    """Three-way merge; fail before any writes on conflicting edits/deletions."""
    root=Path(root); local=snapshot(root); remote=manifest(repo,name)
    changes={k:remote.get(k) for k in previous.keys()|remote.keys() if previous.get(k)!=remote.get(k)}
    conflicts=[k for k,h in changes.items() if local.get(k) not in (previous.get(k),h)]
    if conflicts: raise ValueError('Conflicting workspace/repository edits: '+', '.join(conflicts[:10]))
    # Workspaces never receive links from the repository; reject existing linked ancestors.
    for k in changes:
        p=root/k
        for a in (p,*p.parents):
            if a==root: break
            if a.exists() and linked(a): raise ValueError('Linked workspace source: '+str(a))
    with tempfile.TemporaryDirectory(prefix='research-sync-',dir=root.parent) as td:
        stage=Path(td); written=[]
        try:
            for k,h in changes.items():
                p=root/k
                if local.get(k)==h: continue
                if p.exists():
                    backup=stage/'old'/k; backup.parent.mkdir(parents=True,exist_ok=True); shutil.copy2(p,backup)
                if h is not None:
                    new=stage/'new'/k; new.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(source_path(repo,name,k),new)
                    if filehash(new)!=h: raise ValueError('Repository changed during synchronization: '+k)
            for k,h in changes.items():
                p=root/k
                if local.get(k)==h: continue
                if (filehash(p) if p.is_file() else None)!=local.get(k): raise ValueError('Workspace changed during synchronization: '+k)
                if h is None:
                    if p.exists(): p.unlink()
                else:
                    p.parent.mkdir(parents=True,exist_ok=True); os.replace(stage/'new'/k,p)
                written.append(k)
        except BaseException:
            for k in reversed(written):
                p=root/k; backup=stage/'old'/k
                if backup.exists(): os.replace(backup,p)
                elif p.exists(): p.unlink()
            raise
    return remote

def syncfile(data,name): return Path(data)/'actions-sync'/f'{name}.json'
def request_path(repo,name): return Path(repo)/'.build/requests'/f'{name}.json'
def patch_path(repo,name): return Path(repo)/'.build/requests'/f'{name}.zip'

