"""Run from the Mathematics repository root. All build support stays outside source folders."""
import hashlib,json,os,re,shutil,subprocess,sys,zipfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'.build'))
from actions_repo import ALL_NAMES as NAMES,manifest,source_path,read_json,request_path,patch_path,write_json
from cloud_files import snapshot,pack,filehash
ROOT=Path(__file__).resolve().parent

def plan(before,after):
    if not before or set(before)=={'0'}:
        changed=None
    else:
        try: changed=subprocess.check_output(['git','diff','--name-only','--no-renames','-z',before,after],cwd=ROOT).decode().split('\0')
        except subprocess.CalledProcessError: changed=None
    result=[]
    shared=changed is None or any(x in ('build_research.py','.github/workflows/verification.yml','.build/actions_repo.py','.build/cloud_files.py') for x in changed)
    for name in NAMES:
        cfg=ROOT/'.build/config'/f'{name}.json'
        if not cfg.exists(): continue
        req=f'.build/requests/{name}.json'
        requested=changed is not None and req in changed and request_path(ROOT,name).exists()
        affected=shared or requested or any(x.startswith((name+'/',f'.build/projects/{name}/')) or x==f'.build/config/{name}.json' for x in (changed or []))
        if not affected: continue
        data=read_json(request_path(ROOT,name) if requested else cfg)
        if data['os'] not in ('ubuntu-latest','windows-latest'): raise ValueError('Unsupported runner')
        result.append(dict(name=name,os=data['os'],requested=requested,timeout=max(1,min(350,int(data.get('timeout',60))))))
    return result

def dispatch(project,request):
    if project and project not in NAMES: raise ValueError('Unknown research project')
    if request and (not project or not re.fullmatch('[a-f0-9]{32}',request)): raise ValueError('Invalid request identity')
    rows=[]
    for name in ([project] if project else NAMES):
        cfg=ROOT/'.build/config'/f'{name}.json'
        if not cfg.exists():
            if project: raise ValueError('Missing project configuration')
            continue
        data=read_json(request_path(ROOT,name) if request else cfg)
        if request and (data.get('job')!=request or data.get('backend','actions')!='actions'): raise ValueError('Request does not match published revision or is assigned to another backend')
        if data['os'] not in ('ubuntu-latest','windows-latest'): raise ValueError('Unsupported runner')
        rows.append(dict(name=name,os=data['os'],requested=bool(request),timeout=max(1,min(350,int(data.get('timeout',60))))))
    return rows

def prepare(name,requested,commit):
    root=ROOT/'.ci-work'/name; root.mkdir(parents=True,exist_ok=True)
    baseline=manifest(ROOT,name)
    for rel in baseline:
        dest=root/rel; dest.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(source_path(ROOT,name,rel),dest)
    if snapshot(root)!=baseline: raise ValueError('Reconstructed workspace mismatch')
    meta=read_json(request_path(ROOT,name) if requested else ROOT/'.build/config'/f'{name}.json')
    out=ROOT/'.ci-results'/name; out.mkdir(parents=True,exist_ok=True)
    write_json(out/'identity.json',dict(name=name,commit=commit,request=meta['job'] if requested else None))
    write_json(out/'baseline.json',baseline); write_json(out/'meta.json',meta)
    if not (root/'lean-toolchain').is_file(): raise ValueError('Missing pinned lean-toolchain')
    if not (root/'lakefile.lean').is_file() and not (root/'lakefile.toml').is_file(): raise ValueError('Missing Lake configuration')

def shared_packages(root):
    """Use the same toolchain-scoped dependency store as the Windows research verifier."""
    toolchain=(root/'lean-toolchain').read_text(encoding='utf-8-sig').strip()
    version=toolchain.rsplit(':',1)[-1]
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*',version):
        raise ValueError('Unsupported Lean toolchain name: '+toolchain)
    base=Path(os.environ.get('LOCALAPPDATA') or Path.home()/'.local'/'share')
    return base/'MathGPT'/'Lean'/version/'packages'

def link_dependencies(root):
    target=shared_packages(root); target.mkdir(parents=True,exist_ok=True)
    local=root/'.lake'/'packages'; local.parent.mkdir(parents=True,exist_ok=True)
    if os.path.lexists(local):
        if not local.is_dir() or not os.path.samefile(local,target):
            raise ValueError('Refusing to overwrite incompatible dependency directory: '+str(local))
    elif os.name=='nt':
        subprocess.run(['cmd.exe','/d','/c','mklink','/J',str(local),str(target)],check=True)
    else:
        local.symlink_to(target,target_is_directory=True)
    if not os.path.samefile(local,target): raise ValueError('Shared dependency link verification failed')
    print('Shared Lean dependencies: '+str(local)+' -> '+str(target),flush=True)
    return target

def utf8_console():
    # The parent interpreter must be configured too; child env does not affect it.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8', errors='backslashreplace')

def build(name):
    utf8_console()
    out=ROOT/'.ci-results'/name; root=ROOT/'.ci-work'/name; meta=read_json(out/'meta.json'); baseline=read_json(out/'baseline.json'); identity=read_json(out/'identity.json')
    env={**os.environ,'LEAN_NUM_THREADS':str(meta.get('threads',2)),'PYTHONUTF8':'1','PYTHONIOENCODING':'utf-8:backslashreplace'}
    from aimath_verification import environment, Cache
    run_id=identity.get('request') or os.environ.get('GITHUB_RUN_ID','manual')+'-'+name
    env=environment(env,meta.get('verification',{}),run_id,ROOT/'.build')
    elan_bin=Path(env.get('ELAN_HOME',str(Path.home()/'.elan')))/'bin'
    env['PATH']=str(elan_bin)+os.pathsep+env.get('PATH','')
    def resolve(name):
        path=shutil.which(name,path=env['PATH'])
        if not path: raise FileNotFoundError(f'Executable not found: {name}; Elan bin: {elan_bin}')
        return str(Path(path).resolve())
    # Resolve against the effective child PATH, not Windows CreateProcess parent PATH.
    lean=resolve('lean'); resolve('lake')
    subprocess.run([lean,'--version'],cwd=root,env=env,check=True)
    import dependency_guard as dg
    info=dg.manifest(root)
    import contextlib
    with contextlib.ExitStack() as locks, (out/'output.txt').open('w',encoding='utf-8',newline='') as f:
        def emit(text):
            f.write(text); f.flush()
            # A broken live-console stream must not truncate the canonical log.
            try: sys.stdout.write(text); sys.stdout.flush()
            except (OSError, UnicodeError): pass
        def log(s): emit(s+'\n')
        marker=None
        if info:
            store,env=dg.resolve(root,info,env,log); locks.enter_context(dg.held(store,log=log)); dg.provision(root,store,info,env,log)
            marker=out/'dependency-blocked.txt'; marker.unlink(missing_ok=True); env=dg.guarded_env(root,store,env,marker,log)
        def run(args):
            args=[resolve(args[0]),*args[1:]]
            p=subprocess.Popen(args,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            import codecs
            decoder=codecs.getincrementaldecoder('utf-8')('backslashreplace')
            with p.stdout:
                while True:
                    data=p.stdout.read1(4096)
                    if not data: break
                    emit(decoder.decode(data))
            emit(decoder.decode(b'',final=True)+'\n')
            rc=p.wait()
            if marker and marker.exists(): raise dg.CacheBlocked(marker.read_text(encoding="utf-8"))
            return rc
        def shell(command,stage):
            if os.name!='nt': return ['bash','-o','pipefail','-c',command]
            script=out/(stage+'.ps1')
            script.write_text("$ErrorActionPreference = 'Stop'\n[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)\n$OutputEncoding = [Console]::OutputEncoding\n$global:LASTEXITCODE = 0\ntry {\n"+command+"\n$ok = $?\nif ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }; if (-not $ok) { exit 1 }; exit 0\n} catch { Write-Error $_ -ErrorAction Continue; exit 1 }\n",encoding='utf-8-sig')
            return ['powershell.exe','-NoLogo','-NoProfile','-NonInteractive','-ExecutionPolicy','Bypass','-File',str(script)]
        if info: dg.prepare(root,store,info,env,run,log)
        report=None
        if identity['request'] and meta.get('python_zip'):
            patch=patch_path(ROOT,name)
            if filehash(patch)!=meta['patch_sha256']: raise ValueError('Executable ZIP hash mismatch')
            if os.name=='nt':
                quote=lambda v: "'"+str(v).replace("'","''")+"'"
                command="$env:PYTHONUTF8='1'; $env:PYTHONIOENCODING='utf-8:backslashreplace'; & "+quote(sys.executable)+" -X utf8 "+quote(patch)+" --project "+quote(root)+"; $code=$LASTEXITCODE; Write-Output \"VERIFICATION EXIT CODE: $code\"; exit $code"
                rc=run(shell(command,'build'))
            else: rc=run([sys.executable,'-X','utf8',str(patch),'--project',str(root)]); log(f'VERIFICATION EXIT CODE: {rc}')
        else: rc=run(shell(meta['build'],'build'))
        if meta.get('report') and (rc==0 or meta.get('report_on_failure')): report=run(shell(meta['report'],'report'))
        try: log('[VERIFICATION CACHE] '+json.dumps(Cache(run=run_id).stats(run_id),sort_keys=True))
        except Exception as exc: log('[VERIFICATION CACHE] statistics unavailable: '+str(exc))
        result=snapshot(root); changed={k:v for k,v in result.items() if baseline.get(k)!=v}
        with zipfile.ZipFile(out/'result.zip','w',zipfile.ZIP_DEFLATED) as z:
            z.writestr('result.json',json.dumps(dict(job=identity['request'],project=meta.get('project'),build_exit=rc,report_exit=report,source=result,changed=changed))); pack(z,root,changed)
        print(f'=== BUILD EXIT CODE: {rc} | REPORT EXIT CODE: {report} ===',flush=True)
    return 0 if rc==0 and report in (None,0) else 1

if __name__=='__main__':
    utf8_console()
    action=sys.argv[1]
    if action in ('plan','dispatch'):
        matrix=(plan if action=='plan' else dispatch)(sys.argv[2],sys.argv[3]); print(json.dumps(matrix))
        with open(os.environ['GITHUB_OUTPUT'],'a',encoding='utf-8') as f: f.write('matrix='+json.dumps({'include':matrix},separators=(',',':'))+'\nany='+str(bool(matrix)).lower()+'\n')
    else:
        name=sys.argv[2]; assert name in NAMES
        if action=='prepare': prepare(name,sys.argv[3].lower()=='true',sys.argv[4] if len(sys.argv)>4 else subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip())
        elif action=='dependencies':
            target=link_dependencies(ROOT/'.ci-work'/name)
            if os.environ.get('GITHUB_OUTPUT'):
                with open(os.environ['GITHUB_OUTPUT'],'a',encoding='utf-8') as f: f.write('packages='+target.as_posix()+'\n')
        elif action=='build':
            if os.environ.get('GITHUB_ACTIONS')=='true': link_dependencies(ROOT/'.ci-work'/name)
            sys.exit(build(name))
        else: raise ValueError(action)
