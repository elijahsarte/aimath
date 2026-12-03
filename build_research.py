"""Run from the AIMath repository root. All build support stays outside source folders."""
import hashlib,json,os,shutil,subprocess,sys,zipfile
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'.build'))
from actions_repo import NAMES,manifest,source_path,read_json,request_path,patch_path,write_json
from cloud_files import snapshot,pack,filehash
ROOT=Path(__file__).resolve().parent

def plan(before,after):
    if not before or set(before)=={'0'}:
        changed=None
    else:
        try: changed=subprocess.check_output(['git','diff','--name-only','--no-renames','-z',before,after],cwd=ROOT).decode().split('\0')
        except subprocess.CalledProcessError: changed=None
    result=[]
    shared=changed is None or any(x in ('build_research.py','.github/workflows/aimath.yml','.build/actions_repo.py','.build/cloud_files.py') for x in changed)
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

def build(name):
    out=ROOT/'.ci-results'/name; root=ROOT/'.ci-work'/name; meta=read_json(out/'meta.json'); baseline=read_json(out/'baseline.json'); identity=read_json(out/'identity.json')
    env={**os.environ,'LEAN_NUM_THREADS':str(meta.get('threads',2)),'PYTHONUTF8':'1','PYTHONIOENCODING':'utf-8:backslashreplace'}
    env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env.get('PATH','')
    with (out/'output.txt').open('w',encoding='utf-8') as f:
        def log(s): print(s,flush=True); f.write(s+'\n'); f.flush()
        def run(args):
            log('[COMMAND] '+repr(args)); p=subprocess.Popen(args,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
            with p.stdout:
                for line in p.stdout: log(line.rstrip('\r\n'))
            return p.wait()
        def shell(command):
            return ['powershell.exe','-NoProfile','-NonInteractive','-Command',command+'; if ($null -ne $LASTEXITCODE) { exit $LASTEXITCODE }'] if os.name=='nt' else ['bash','-o','pipefail','-c',command]
        log(f"=== AIMATH | {name} | {identity['commit']} ===")
        rc=run(['lean','--version']); report=None
        if rc==0:
            if identity['request'] and meta.get('python_zip'):
                patch=patch_path(ROOT,name)
                if filehash(patch)!=meta['patch_sha256']: raise ValueError('Executable ZIP hash mismatch')
                rc=run([sys.executable,'-X','utf8',str(patch),'--project',str(root)])
            else: rc=run(shell(meta['build']))
            if meta.get('report') and (rc==0 or meta.get('report_on_failure')): report=run(shell(meta['report']))
        result=snapshot(root); changed={k:v for k,v in result.items() if baseline.get(k)!=v}
        with zipfile.ZipFile(out/'result.zip','w',zipfile.ZIP_DEFLATED) as z:
            z.writestr('result.json',json.dumps(dict(job=identity['request'],project=meta.get('project'),build_exit=rc,report_exit=report,source=result,changed=changed))); pack(z,root,changed)
        log(f'=== BUILD EXIT CODE: {rc} | REPORT EXIT CODE: {report} ===')
    return 0 if rc==0 and report in (None,0) else 1

if __name__=='__main__':
    action=sys.argv[1]
    if action=='plan':
        matrix=plan(sys.argv[2],sys.argv[3]); print(json.dumps(matrix))
        with open(os.environ['GITHUB_OUTPUT'],'a',encoding='utf-8') as f: f.write('matrix='+json.dumps({'include':matrix},separators=(',',':'))+'\nany='+str(bool(matrix)).lower()+'\n')
    else:
        name=sys.argv[2]; assert name in NAMES
        if action=='prepare': prepare(name,sys.argv[3].lower()=='true',sys.argv[4])
        elif action=='build': sys.exit(build(name))
        else: raise ValueError(action)
