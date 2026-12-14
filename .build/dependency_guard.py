"""v52: pinned dependency resolution and compiler admission, not log-based policing.
No dependency source compilation is authorized, including during cache retrieval.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time, uuid
from pathlib import Path
from lean_cache_guard import CacheBlocked, held

PREFIX='[DEPENDENCY GUARD] '
NAME=re.compile(r'[A-Za-z0-9_.-]+\Z')
REV=re.compile(r'[0-9a-fA-F]{40}\Z')
TOOLS=('lean','leanir','leanc','clang','llvm-ar','lake')
SUFFIX='.exe' if os.name=='nt' else ''

def inside(path,root):
    try: Path(path).resolve().relative_to(Path(root).resolve()); return True
    except (ValueError,OSError): return False

def manifest(root):
    root=Path(root).resolve(); pin=root/'lean-toolchain'; mf=root/'lake-manifest.json'
    if not pin.exists() and not mf.exists():
        if any((root/n).exists() for n in ('lakefile.lean','lakefile.toml')): raise CacheBlocked('Unpinned Lake workspace; no compilation authorized')
        return None
    if not pin.is_file() or not mf.is_file(): raise CacheBlocked('Missing pinned toolchain or dependency manifest')
    tool=pin.read_text(encoding='utf-8-sig').strip(); version=tool.rsplit(':',1)[-1]
    if not NAME.fullmatch(version) or version in ('.','..'): raise CacheBlocked('Invalid toolchain pin')
    data=json.loads(mf.read_text(encoding='utf-8-sig')); pkgs=data.get('packages')
    if not isinstance(pkgs,list) or data.get('packagesDir','.lake/packages')!='.lake/packages': raise CacheBlocked('Unsupported dependency manifest layout')
    names=set()
    for p in pkgs:
        n=p.get('name',''); url=p.get('url','')
        if not NAME.fullmatch(n) or n in ('.','..') or n.lower() in names or p.get('type')!='git' or not REV.fullmatch(p.get('rev','')) or not re.match(r'https://[^\s]+\Z',url) or p.get('subDir') not in (None,''):
            raise CacheBlocked('Unsupported/unpinned dependency: '+n)
        names.add(n.lower())
    return tool,version,pkgs

def git(path,*args):
    return subprocess.run(['git','-C',str(path),*args],capture_output=True,text=True,timeout=120,env={**os.environ,'GIT_TERMINAL_PROMPT':'0'})

def matches(path,p,tool):
    path=Path(path)
    if not path.is_dir(): return False
    try:
        r=git(path,'rev-parse','HEAD'); top=git(path,'rev-parse','--show-toplevel')
        if r.returncode or r.stdout.strip().lower()!=p['rev'].lower() or top.returncode or not Path(top.stdout.strip()).samefile(path): return False
        if git(path,'diff','--quiet','HEAD','--').returncode: return False
        untracked=git(path,'ls-files','--others','--exclude-standard')
        if untracked.returncode or any(x.endswith(('.lean','.toml')) for x in untracked.stdout.splitlines()): return False
        pin=path/'lean-toolchain'
        if pin.is_file() and pin.read_text(encoding='utf-8-sig').strip()!=tool: return False
        return True
    except (OSError,subprocess.SubprocessError): return False

def candidates(root,store,version,env,deep=False):
    """Search known caches first, then bounded machine roots only on a cache miss."""
    home=Path.home(); roots=[root/'.lake'/'packages',*list((root/'.lake').glob('packages-v52-backup-*')),store,home/'.lake'/'packages',home/'MathResearch',home/'Documents',home/'source',home/'repos',Path('/workspaces')]
    for k in ('MATHGPT_LEAN_SHARED','LOCALAPPDATA','MATHGPT_DEPENDENCY_SEARCH_ROOTS'):
        for x in env.get(k,'').split(os.pathsep):
            if x:
                p=Path(x); roots.extend([p/version/'packages',p/'MathGPT'/'Lean'/version/'packages',p])
    if deep:
        if os.name=='nt':
            import ctypes
            mask=ctypes.windll.kernel32.GetLogicalDrives()
            for i in range(26):
                d=Path(chr(65+i)+':\\')
                if mask&(1<<i) and ctypes.windll.kernel32.GetDriveTypeW(str(d))==3: roots.append(d)
        else: roots.extend([Path('/home'),Path('/opt'),Path('/mnt'),Path('/srv')])
    seen=set(); deadline=time.monotonic()+(60 if deep else 10); count=0
    for base in roots:
        if not base.is_dir(): continue
        for current,dirs,files in os.walk(base,followlinks=False):
            if time.monotonic()>deadline or count>100000: return
            count+=1; q=Path(current)
            dirs[:]=[d for d in dirs if d.lower() not in {'.git','node_modules','windows','program files','program files (x86)','$recycle.bin','system volume information','venv','.venv','build','lib','site-packages','proc','sys','dev','cache','caches','temp'} and not (q/d).is_symlink()]
            if q.name=='packages' or q.name.startswith('packages-v52-backup-'):
                try: key=str(q.resolve())
                except OSError: continue
                if key not in seen: seen.add(key); yield q
                dirs[:]=[]
            elif q==base and (q/'mathlib').is_dir():
                key=str(q.resolve())
                if key not in seen: seen.add(key); yield q

def link(local,target):
    local.parent.mkdir(parents=True,exist_ok=True)
    if os.path.lexists(local):
        if local.is_dir() and local.samefile(target): return
        # Preserve old private cache or junction, never delete it.
        backup=local.with_name('packages-v52-backup-'+uuid.uuid4().hex[:10]); local.rename(backup)
    if os.name=='nt': subprocess.run(['cmd.exe','/d','/c','mklink','/J',str(local),str(target)],check=True,stdout=subprocess.DEVNULL)
    else: local.symlink_to(target,target_is_directory=True)
    if not local.samefile(target): raise CacheBlocked('Shared package link failed')

def resolve(root,info,env,log=print):
    root=Path(root).resolve(); tool,version,pkgs=info
    local=root/'.lake'/'packages'
    shared=Path(env.get('MATHGPT_LEAN_SHARED') or (Path(env.get('LOCALAPPDATA',str(Path.home()/'.local/share')))/'MathGPT'/'Lean')).resolve()
    store=shared/version/'packages'; store.mkdir(parents=True,exist_ok=True)
    # Do not mutate incompatible checkouts. Use a separate graph only when the canonical store conflicts.
    if any((store/p['name']).exists() and not matches(store/p['name'],p,tool) for p in pkgs):
        key=hashlib.sha256(json.dumps([tool,sorted(pkgs,key=lambda p:p['name'])],sort_keys=True).encode()).hexdigest()[:24]
        shared=shared/'graphs'/key; store=shared/version/'packages'; store.mkdir(parents=True,exist_ok=True)
    env={**env,'MATHGPT_LEAN_SHARED':str(shared)}
    return store,env

def provision(root,store,info,env,log=print):
    tool,version,pkgs=info; missing=[p for p in pkgs if not matches(store/p['name'],p,tool)]
    if missing:
        for source in candidates(root,store,version,env,deep=True):
            for p in missing[:]:
                src=source/p['name']; dst=store/p['name']
                if dst.exists(): raise CacheBlocked('Conflicting pinned package at '+str(dst))
                if matches(src,p,tool):
                    stage=store/('.import-'+uuid.uuid4().hex)
                    try: shutil.copytree(src,stage,symlinks=True); stage.rename(dst)
                    finally:
                        if stage.exists(): shutil.rmtree(stage)
                    log(PREFIX+'Recovered local pinned package '+p['name']+' from '+str(src)); missing.remove(p)
            if not missing: break
    for p in missing:
        dst=store/p['name']; stage=store/('.fetch-'+uuid.uuid4().hex)
        if dst.exists(): raise CacheBlocked('Conflicting pinned package at '+str(dst))
        log(PREFIX+'Downloading exact source revision (no compilation): '+p['name'])
        try:
            for args in (['git','init',str(stage)],['git','-C',str(stage),'remote','add','origin',p['url']],['git','-C',str(stage),'fetch','--depth=1','origin',p['rev']],['git','-C',str(stage),'checkout','--detach','FETCH_HEAD']):
                subprocess.run(args,check=True,timeout=300,env={**env,'GIT_TERMINAL_PROMPT':'0'},stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
            if not matches(stage,p,tool): raise CacheBlocked('Downloaded package identity mismatch: '+p['name'])
            stage.rename(dst)
        finally:
            if stage.exists(): shutil.rmtree(stage)
    for p in pkgs:
        if not matches(store/p['name'],p,tool): raise CacheBlocked('Invalid pinned dependency '+p['name'])
    link(Path(root)/'.lake'/'packages',store)

def recover_artifacts(root,store,info,env,log=print):
    """On a cache miss, merge absent files from other exact local checkouts; never overwrite a good file."""
    tool,version,pkgs=info; count=0
    for source in candidates(root,store,version,env,deep=True):
        if source.samefile(store): continue
        for p in pkgs:
            src=source/p['name']; dst=store/p['name']
            if not matches(src,p,tool): continue
            # Same-machine compiled artifacts only; never follow symlinks out of the checkout.
            build=src/'.lake'/'build'
            if not build.is_dir(): continue
            for f in build.rglob('*'):
                if not f.is_file() or f.is_symlink() or not inside(f,build): continue
                out=dst/'.lake'/'build'/f.relative_to(build)
                if not out.exists():
                    out.parent.mkdir(parents=True,exist_ok=True); shutil.copy2(f,out); count+=1
    log(PREFIX+f'Recovered {count} missing local compiled artifacts'); return count

def imports(root,store=None,pkgs=None):
    root=Path(root).resolve(); modules=set(); local=set(); files=[]
    for current,dirs,names in os.walk(root,followlinks=False):
        q=Path(current); dirs[:]=[d for d in dirs if not d.startswith('.') and d not in ('node_modules','__pycache__') and not (q/d).is_symlink()]
        if q!=root and (q/'lean-toolchain').exists() and any((q/n).exists() for n in ('lakefile.lean','lakefile.toml')): dirs[:]=[]; continue
        for n in names:
            if n.endswith('.lean') and n!='lakefile.lean':
                p=q/n; files.append(p); local.add('.'.join(p.relative_to(root).with_suffix('').parts))
    for p in files:
        text=p.read_text(encoding='utf-8-sig',errors='replace'); text=re.sub(r'/-.*?-/', '',text,flags=re.S); text=re.sub(r'--[^\n]*','',text)
        for m in re.finditer(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',text,re.M):
            for name in m.group(1).split():
                if re.fullmatch(r'[\w.]+',name) and name not in local and name.split('.')[0] not in ('Init','Lean','Std','Lake'): modules.add(name)
    if store is not None:
        # Never preflight project-local modules merely because they use a custom srcDir.
        # Unknown imports are left to the guarded compiler, not guessed as dependencies.
        deps=[Path(store)/p['name'] for p in pkgs]
        modules={m for m in modules if any((d/p/Path(*m.split('.')).with_suffix('.lean')).is_file() for d in deps for p in ('','src','lean','Lean'))}
    return sorted(modules)

# A shadow toolchain contains the real Lake executable under a different name and
# native launchers at every compiler entrypoint. Lake's co-location detection
# therefore resolves its compiler to the gate even inside nested `lake env`.
CS=r'''using System; using System.Diagnostics; using System.IO; using System.Text;
class Gate { static string Q(string s) { var b=new StringBuilder("\""); int n=0; foreach(char c in s){if(c=='\\'){n++;continue;} if(c=='\"'){b.Append('\\',2*n+1);b.Append(c);}else{b.Append('\\',n);b.Append(c);}n=0;}b.Append('\\',2*n);b.Append('\"');return b.ToString();}
static int Main(string[] a){try{string py=Environment.GetEnvironmentVariable("MATHGPT_GUARD_PYTHON"), script=Environment.GetEnvironmentVariable("MATHGPT_GUARD_SCRIPT");if(String.IsNullOrEmpty(py)||String.IsNullOrEmpty(script))return 97;string tool=Path.GetFileNameWithoutExtension(System.Reflection.Assembly.GetExecutingAssembly().Location);var p=new ProcessStartInfo(py,Q(script)+" --invoke "+Q(tool));foreach(string s in a)p.Arguments+=" "+Q(s);p.UseShellExecute=false;p.CreateNoWindow=true;using(var c=Process.Start(p)){c.WaitForExit();return c.ExitCode;}}catch(Exception e){Console.Error.WriteLine(e);return 97;}}}'''

def shadow(real,base):
    real=Path(real).resolve(); base=Path(base); key=hashlib.sha256((str(real)+str((real/'bin'/('lake'+SUFFIX)).stat().st_mtime_ns)+CS+'v52.3').encode()).hexdigest()[:20]
    dest=base/'guard-toolchains'/key
    if (dest/'ready').is_file():
        try:
            recorded=json.loads((dest/'ready').read_text()); assert recorded
            for n,h in recorded.items():
                if hashlib.sha256((dest/'bin'/n).read_bytes()).hexdigest()!=h: raise ValueError(n)
        except Exception as exc: raise CacheBlocked('Compiler gate installation damaged; no fallback to unguarded tools: '+str(dest)) from exc
        return dest
    dest.parent.mkdir(parents=True,exist_ok=True); stage=dest.with_name(key+'-'+uuid.uuid4().hex); (stage/'bin').mkdir(parents=True)
    try:
        for p in real.iterdir():
            if p.name=='bin': continue
            out=stage/p.name
            if p.is_dir():
                if os.name=='nt': subprocess.run(['cmd.exe','/d','/c','mklink','/J',str(out),str(p)],check=True,stdout=subprocess.DEVNULL)
                else: out.symlink_to(p,target_is_directory=True)
            else: shutil.copy2(p,out)
        for p in (real/'bin').iterdir():
            if p.is_dir(): continue
            name=p.stem if os.name=='nt' else p.name
            if name in TOOLS and name!='lake': continue
            out=stage/'bin'/('lake-real'+SUFFIX if name=='lake' else p.name)
            try: os.link(p.resolve(),out)
            except OSError: shutil.copy2(p,out)
        if os.name=='nt':
            csc=Path(os.environ.get('WINDIR','C:/Windows'))/'Microsoft.NET'/'Framework64'/'v4.0.30319'/'csc.exe'
            if not csc.is_file(): csc=Path(os.environ.get('WINDIR','C:/Windows'))/'Microsoft.NET'/'Framework'/'v4.0.30319'/'csc.exe'
            if not csc.is_file(): raise CacheBlocked('Windows .NET Framework compiler unavailable; cannot install mandatory compiler gate')
            source=stage/'gate.cs'; source.write_text(CS); exe=stage/'gate.exe'
            subprocess.run([str(csc),'/nologo','/target:exe','/out:'+str(exe),str(source)],check=True,capture_output=True)
            for tool in TOOLS:
                if tool in ('lake','clang','llvm-ar') or (real/'bin'/(tool+SUFFIX)).is_file(): shutil.copy2(exe,stage/'bin'/(tool+SUFFIX))
        else:
            for tool in TOOLS:
                if tool in ('lake','clang','llvm-ar') or (real/'bin'/tool).is_file():
                    p=stage/'bin'/tool; p.write_text('#!/bin/sh\nexec "$MATHGPT_GUARD_PYTHON" "$MATHGPT_GUARD_SCRIPT" --invoke '+tool+' "$@"\n'); p.chmod(0o755)
        (stage/'ready').write_text(json.dumps({p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (stage/'bin').iterdir() if p.name in {t+SUFFIX for t in TOOLS}|{'lake-real'+SUFFIX}})); stage.rename(dest)
    finally:
        if stage.exists(): shutil.rmtree(stage)
    return dest

def guarded_env(root,store,env,marker,log=print):
    env=dict(env); env.pop('LEAN_SYSROOT',None); env.pop('LAKE_OVERRIDE_LEAN',None); env.pop('ELAN_TOOLCHAIN',None)
    env['PATH']=env.get('PATH','')+os.pathsep+str(Path.home()/'.elan'/'bin')
    lean=shutil.which('lean',path=env.get('PATH'))
    if not lean: raise CacheBlocked('Pinned Lean executable unavailable; no build authorized')
    tool,version,_=manifest(root)
    actual=subprocess.check_output([lean,'--version'],cwd=root,env=env,text=True,timeout=60)
    if not re.search(r'(?<![\w.-])'+re.escape(version.removeprefix('v'))+r'(?![\w.-])',actual): raise CacheBlocked('Wrong Lean toolchain: '+actual.strip())
    real=Path(subprocess.check_output([lean,'--print-prefix'],cwd=root,env=env,text=True,timeout=60).strip()).resolve()
    if not (real/'bin'/('lake'+SUFFIX)).is_file(): raise CacheBlocked('Cannot identify real Lake toolchain')
    sh=shadow(real,store.parent); bin=sh/'bin'
    env.update(MATHGPT_GUARD_PYTHON=str(Path(sys.executable).with_name("python.exe")) if os.name=="nt" and Path(sys.executable).name.lower()=="pythonw.exe" else sys.executable,MATHGPT_GUARD_SCRIPT=str(Path(__file__).resolve()),MATHGPT_GUARD_ROOT=str(Path(root).resolve()),MATHGPT_GUARD_STORE=str(store.resolve()),MATHGPT_GUARD_REAL=str(real/'bin'),MATHGPT_GUARD_SHADOW=str(sh),MATHGPT_GUARD_MARKER=str(marker),PATH=str(bin)+os.pathsep+env.get('PATH',''),LEAN_SYSROOT=str(sh),LAKE_OVERRIDE_LEAN='true',LEAN=str(bin/('lean'+SUFFIX)),LAKE=str(bin/('lake'+SUFFIX)))
    # Avoid inherited custom compiler paths bypassing the gate.
    for k in ('LEAN_CC','LEAN_AR','CC','AR'): env.pop(k,None)
    if not (real/'bin'/('clang'+SUFFIX)).exists():
        cc=shutil.which('cc',path=os.environ.get('PATH')) or shutil.which('clang',path=os.environ.get('PATH'))
        if cc: env['MATHGPT_GUARD_SYSTEM_CC']=cc; env['LEAN_CC']=str(bin/('clang'+SUFFIX))
    if not (real/'bin'/('llvm-ar'+SUFFIX)).exists():
        ar=shutil.which('ar',path=os.environ.get('PATH'))
        if ar: env['MATHGPT_GUARD_SYSTEM_AR']=ar; env['LEAN_AR']=str(bin/('llvm-ar'+SUFFIX))
    tmp=Path(root)/'.lake'/'guard-tmp'; tmp.mkdir(parents=True,exist_ok=True)
    env.update(TMPDIR=str(tmp),TEMP=str(tmp),TMP=str(tmp))
    for t in ('lean','lake','clang','llvm-ar'):
        found=shutil.which(t,path=env['PATH'])
        if not found or not Path(found).samefile(bin/(t+SUFFIX)): raise CacheBlocked('Compiler gate PATH verification failed: '+t)
    log(PREFIX+'Compiler gate armed: '+str(sh)); return env

def deny(reason):
    msg=PREFIX+'BLOCKED BEFORE COMPILER: '+reason
    marker=os.environ.get('MATHGPT_GUARD_MARKER')
    if marker:
        with open(marker,'a',encoding='utf-8') as f: f.write(msg+'\n')
    print(msg,file=sys.stderr,flush=True); return 97

def allowed(path,root,store):
    p=Path(path).resolve()
    return inside(p,root) and not inside(p,store) and '.lake/packages' not in p.as_posix() and not any(x.startswith('packages-v52-backup-') for x in p.parts)

def gate(tool,args,env):
    root=Path(env['MATHGPT_GUARD_ROOT']); store=Path(env['MATHGPT_GUARD_STORE']); sh=Path(env['MATHGPT_GUARD_SHADOW']); real=Path(env['MATHGPT_GUARD_REAL'])
    if tool not in TOOLS: return deny('unknown tool '+tool)
    if tool=='lake':
        if any(a in ('update','clean','--update','--no-cache','--packages','-R','--reconfigure','--old') or a.startswith(('--packages=','--dir=','--file=')) for a in args) or any(a in ('-d','--dir','-f','--file') for a in args): return deny('unsafe Lake operation: '+str(args))
        if 'exe' in args and 'cache' in args and '--no-build' not in args: args=['--no-build',*args]
        if 'build' in args and '--no-build' not in args: args=['--fail-fast','--try-cache',*args]
        exe=sh/'bin'/('lake-real'+SUFFIX)
        env={**env,'LAKE_OVERRIDE_LEAN':'true','LEAN_SYSROOT':str(sh)}
    else:
        exe=real/(tool+SUFFIX)
        if not exe.exists() and tool in ('clang','llvm-ar'):
            fallback=env.get('MATHGPT_GUARD_SYSTEM_CC' if tool=='clang' else 'MATHGPT_GUARD_SYSTEM_AR')
            if not fallback: return deny('no compatible native tool '+tool)
            exe=Path(fallback)
        expanded=list(args)
        for a in args:
            if a.startswith('@'):
                try: expanded.extend(x.strip().strip('"') for x in Path(a[1:]).read_text().splitlines())
                except OSError: return deny('unreadable compiler response file')
        # Lean/LeanIR inputs and output paths must belong to the research workspace.
        # Native linking may read dependency objects, but may never produce a dependency output.
        paths=[]
        if tool in ('lean','leanir'):
            paths.extend(a for a in expanded if not a.startswith('-') and a.endswith(('.lean','.olean','.ilean','.ir','.c','.bc','.json')))
            for i,a in enumerate(expanded[:-1]):
                if a in ('-o','-i','-c','-b','--setup'): paths.append(expanded[i+1])
            paths.extend(a.split('=',1)[1] for a in expanded if a.startswith(('--setup=','-o=','-i=','-c=','-b=')))
            if tool=='lean' and not paths and not any(a in ('--version','-v','--githash','--print-prefix','--print-libdir','--help','-h','--features','--stdin') for a in args): return deny('unidentified Lean input')
        elif tool in ('clang','leanc'):
            for i,a in enumerate(expanded[:-1]):
                if a=='-o': paths.append(expanded[i+1])
            paths.extend(a[2:] for a in expanded if a.startswith('-o') and len(a)>2)
            if '-c' in expanded: paths.extend(a for a in expanded if a.endswith(('.c','.cpp','.cc','.bc','.ll')) and not a.startswith('-'))
            if not paths and not any(a in ('--version','-v','--help','-dumpmachine','-print-target-triple') for a in args): return deny('unidentified native compiler output')
        elif tool=='llvm-ar':
            paths=[a for a in expanded if a.endswith(('.a','.lib'))][:1]
            if not paths and '--version' not in args: return deny('unidentified archive output')
        for p in paths:
            if not allowed(p,root,store): return deny(tool+' '+str(p))
    return subprocess.call([str(exe),*args],env=env)

def prepare(root,store,info,env,run,log=print,force=False):
    """All checks/downloads use the gate. No fallback to a source build."""
    targets=imports(root,store,info[2]); checks=[['lake','--no-build','build',*['+'+m for m in targets[i:i+80]]] for i in range(0,len(targets),80)]
    def ready(): return all(run(a)==0 for a in checks)
    if not force and ready(): log(PREFIX+'All imported dependency targets ready; no download or rebuild'); return
    if not force:
        recover_artifacts(root,store,info,env,log)
        if ready(): return
    tool,version,pkgs=info
    if any(p['name']=='mathlib' for p in pkgs):
        # The cache downloader itself must already be precompiled. --no-build is mandatory.
        mode='get!' if force else 'get'
        run(['lake','--no-build','exe','cache',mode,*targets])
        if ready(): return
        cached=Path(store)/'mathlib'/'.lake'/'build'/'bin'/('cache'+SUFFIX)
        if cached.is_file():
            run(['lake','env',str(cached),mode,*targets])
            if ready(): return
    for p in pkgs:
        run(['lake','cache','get','--package='+p['name'],'--rev='+p['rev']]+(['--force-download'] if force else []))
    if any(p['name']=='mathlib' for p in pkgs): run(['lake','--no-build','exe','cache','get!',*targets])
    if not ready(): raise CacheBlocked('Published precompiled dependency artifacts unavailable or invalid. Source compilation is forbidden. No research build started.')
    log(PREFIX+'Downloaded and validated pinned precompiled dependencies')

def main():
    if len(sys.argv)>2 and sys.argv[1]=='--invoke':
        try: return gate(sys.argv[2],sys.argv[3:],os.environ)
        except Exception as e: return deny(str(e))
    p=argparse.ArgumentParser(); p.add_argument('project'); p.add_argument('--force',action='store_true'); a=p.parse_args(); root=Path(a.project).resolve(); info=manifest(root)
    if not info: raise CacheBlocked('No pinned Lean project')
    store,env=resolve(root,info,os.environ)
    with held(store):
        provision(root,store,info,env)
        marker=store.parent/('repair-'+uuid.uuid4().hex+'.blocked'); env=guarded_env(root,store,env,marker)
        def run(args):
            print(PREFIX+' '.join(args),flush=True); rc=subprocess.call([env['LAKE'],*args[1:]],env=env,cwd=root)
            if marker.exists(): raise CacheBlocked(marker.read_text())
            return rc
        prepare(root,store,info,env,run,force=a.force)
    return 0
if __name__=='__main__': sys.exit(main())
