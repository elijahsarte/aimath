"""Fail-closed local Mathlib cache gate. Never repair by compiling Mathlib."""
import contextlib, json, os, re, subprocess, time
from pathlib import Path

class CacheBlocked(RuntimeError): pass

CHECK = ['lake','build','--no-build','+Mathlib']
FETCH = ['lake','exe','cache','get']
FORCE = ['lake','exe','cache','get!']


def project_store(root):
    root=Path(root); manifest=root/'lake-manifest.json'; pin=root/'lean-toolchain'
    if not manifest.is_file(): return None
    data=json.loads(manifest.read_text(encoding='utf-8-sig'))
    packages=data.get('packages',[])
    if not any(p.get('name')=='mathlib' for p in packages): return None
    if not pin.is_file(): raise CacheBlocked('Mathlib project has no pinned lean-toolchain')
    version=pin.read_text(encoding='utf-8-sig').strip().rsplit(':',1)[-1]
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*',version): raise CacheBlocked('Invalid Lean version')
    local=root/'.lake'/'packages'
    shared=Path(os.environ.get('MATHGPT_LEAN_SHARED') or (Path(os.environ.get('LOCALAPPDATA',str(Path.home()/'AppData/Local')))/'MathGPT'/'Lean'))/version/'packages'
    if not local.is_dir() or not shared.is_dir() or not local.samefile(shared):
        raise CacheBlocked('Expected existing shared dependency junction: '+str(local)+' -> '+str(shared)+'; no private dependency installation attempted')
    return shared.resolve(),packages,pin.read_text(encoding='utf-8-sig').strip()


def validate(store,packages,toolchain):
    for p in packages:
        name,rev=p.get('name',''),p.get('rev','')
        if not re.fullmatch(r'[A-Za-z0-9_.-]+',name) or name in ('.','..') or p.get('type')!='git' or not re.fullmatch(r'[0-9a-fA-F]{40,64}',rev):
            raise CacheBlocked('Unpinned or invalid dependency in manifest: '+name)
        dep=store/name
        if not dep.is_dir(): raise CacheBlocked('Missing pinned shared package: '+name)
        result=subprocess.run(['git','-C',str(dep),'rev-parse','HEAD'],capture_output=True,text=True,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0))
        if result.returncode or result.stdout.strip().lower()!=rev.lower(): raise CacheBlocked('Shared package revision mismatch: '+name+'; refusing to change dependency checkout')
    m=store/'mathlib'/'lean-toolchain'
    if not m.is_file() or m.read_text(encoding='utf-8-sig').strip()!=toolchain:
        raise CacheBlocked('Mathlib toolchain does not match the project pin')


@contextlib.contextmanager
def held(store,check=lambda:None,log=print):
    """One writer/verification at a time across dashboard processes, released on exit."""
    path=Path(store).parent/'dashboard-mathlib.lock'
    with path.open('a+b') as f:
        f.seek(0,2)
        if f.tell()==0: f.write(b'\0'); f.flush()
        announced=False
        while True:
            check(); f.seek(0)
            try:
                if os.name=='nt':
                    import msvcrt
                    msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
                else:
                    import fcntl
                    fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
                break
            except (OSError,BlockingIOError):
                if not announced: log('[MATHLIB CACHE] Waiting for shared-store verification lock'); announced=True
                time.sleep(.25)
        try: yield
        finally:
            f.seek(0)
            if os.name=='nt': msvcrt.locking(f.fileno(),msvcrt.LK_UNLCK,1)
            else: fcntl.flock(f,fcntl.LOCK_UN)


class Monitor:
    # Detect actual source build status, not replayed cache messages or command arguments.
    pattern=re.compile(r'(?:^|[\r\n])[^\r\n]*?\b(?:Built|Building)\s+(?:mathlib/)?Mathlib(?:\.[A-Za-z0-9_\u0080-\uffff]+)*\b',re.I)
    def __init__(self): self.tail=''
    def feed(self,chunk):
        self.tail=(self.tail+chunk)[-16384:]
        m=self.pattern.search(self.tail)
        return m.group(0).strip() if m else None


def prepare(run,log=print,force=False):
    """run(args, guard) returns exit status; never fall through to source build."""
    if not force:
        log('[MATHLIB CACHE] Checking cached Mathlib import closure (Lake --no-build)')
        if run(CHECK,False)==0:
            log('[MATHLIB CACHE] Reusing validated precompiled dependencies'); return
        log('[MATHLIB CACHE] Cache missing/stale; fetching published artifacts, not building Mathlib')
    else: log('[MATHLIB CACHE] Explicit forced refresh of published artifacts')
    if run(FORCE if force else FETCH,True)!=0: raise CacheBlocked('Mathlib cache download failed; no research build started')
    if run(CHECK,False)!=0: raise CacheBlocked('Mathlib cache still fails Lake --no-build. Stop other Lean users and run Repair-MathlibCache.ps1; no source rebuild allowed.')
    log('[MATHLIB CACHE] Precompiled dependencies validated')


def main():
    # Compatibility entrypoint; all real repair requests use the v52 gate.
    from dependency_guard import main as strict_main
    return strict_main()

if __name__=='__main__': main()
