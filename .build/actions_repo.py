"""AIMath repository layout and conservative serialized git publication."""
import json, os, shutil, subprocess, threading, hashlib, re, tempfile
from pathlib import Path
from cloud_files import snapshot, linked, filehash, allowed
NAMES=('BlochsConstant','GoldmanConjecture','HadamardMaximalDeterminant')
LOCK=threading.RLock()
ROOT=Path(__file__).resolve().parent

def classify(c):
    text=(c.get('name','')+' '+c.get('local','')).casefold()
    matches=[n for n, terms in zip(NAMES,('bloch','goldman','hadamard')) if terms in text or (terms=='goldman' and 'goodman' in text)]
    return matches[0] if len(matches)==1 else None

def run(args,cwd=None,timeout=180):
    r=subprocess.run([str(x) for x in args],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),env={**os.environ,'GIT_TERMINAL_PROMPT':'0'})
    if r.returncode: raise RuntimeError(f'{args[0]} {args[1]} failed ({r.returncode}): '+r.stderr.decode(errors='replace')[-4000:])
    return r.stdout.decode('utf-8',errors='replace').rstrip('\r\n')

def git(repo,*args): return run(['git','-C',repo,*args],timeout=900 if args and args[0] in ('push','pull','fetch') else 180)
def gh(repo,*args):
    if args[:2]==('repo','view'): return run(['gh','repo','view',repo,*args[2:]])
    return run(['gh',*args,'-R',repo])
def read_json(p): return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def write_json(p,x):
    p=Path(p); p.parent.mkdir(parents=True,exist_ok=True); p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n',encoding='utf-8')

def source_path(repo,name,rel):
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
    with tempfile.TemporaryDirectory(prefix='aimath-sync-',dir=root.parent) as td:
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

def preflight(s):
    repo=Path(s['actions_root']); slug=s['actions_repo']
    if not repo.is_dir() or not (repo/'.git').is_dir(): raise ValueError('Run Setup-Actions.ps1 first')
    if gh(slug,'repo','view','--json','visibility','--jq','.visibility') not in ('PUBLIC','PRIVATE'): raise ValueError('Unknown repository visibility')
    expected=(f'https://github.com/{slug}.git',f'https://github.com/{slug}',f'git@github.com:{slug}.git')
    if git(repo,'remote','get-url','origin') not in expected or git(repo,'remote','get-url','--push','origin') not in expected: raise ValueError('Unexpected AIMath origin')
    if git(repo,'branch','--show-current')!='main': raise ValueError('AIMath checkout must be on main')
    return repo

def pull(repo):
    if git(repo,'status','--porcelain'): raise ValueError('AIMath contains uncommitted edits; commit/push them first (or let the dashboard source watcher do so)')
    git(repo,'pull','--ff-only','origin','main')
    if git(repo,'rev-parse','HEAD')!=git(repo,'rev-parse','origin/main'): raise ValueError('AIMath contains unpublished commits; push/reconcile before proceeding')

def commit(repo,message,paths,before_push=None):
    git(repo,'add','-f','-A','--',*paths)
    if not git(repo,'diff','--cached','--name-only'): return git(repo,'rev-parse','HEAD')
    git(repo,'commit','-m',message); sha=git(repo,'rev-parse','HEAD')
    if before_push: before_push(sha)
    git(repo,'push','origin','main'); return sha

def settings_meta(c):
    from cloud import portable,bash_command
    # Preserve Windows verifier semantics if portability is not explicitly established.
    linux=portable(c,{'item':{} } if c['zip_mode']=='extract' else {'item':{'zip':1}}) and (bool(c.get('cloud_build','').strip()) or c['build'].strip().startswith('lake build') or c.get('cloud_python_zip',False))
    return dict(os='ubuntu-latest' if linux else 'windows-latest',build=bash_command(c) if linux else c['build'],report=c.get('cloud_report','') if linux else c['report'],report_on_failure=c['report_on_failure'])
