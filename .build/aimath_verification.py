"""Shared exact verification cache. Explicit complete dependency contracts; no implicit trust of old logs."""
import argparse, contextlib, hashlib, importlib.metadata, inspect, json, marshal, os, platform, sqlite3, sys, time, types, uuid
from fractions import Fraction
from pathlib import Path

SCHEMA=1
COUNTERS=('hits','misses','newly_validated','invalidated','reused','checker_hits','certificate_hits','coverage_hits','certificates_validated','certificates_reused','certificates_invalidated','checkers_validated','coverage_validated','bypassed','saved_seconds')

def directory():
    return Path(os.environ.get('MATHGPT_VERIFICATION_CACHE') or (Path(os.environ.get('LOCALAPPDATA') or os.environ.get('XDG_DATA_HOME') or Path.home()/'.local/share')/'MathGPT'/'VerificationCache')).expanduser().resolve()

def encode(x):
    if isinstance(x,Fraction): return ['r',hex(x.numerator),hex(x.denominator)]
    if x is None: return ['n']
    if type(x) is bool: return ['b',x]
    if type(x) is int: return ['i',hex(x)]
    if type(x) is str: return ['s',x]
    if type(x) in (list,tuple): return ['l' if type(x) is list else 't',[encode(v) for v in x]]
    if type(x) is dict and all(type(k) is str for k in x): return ['d',[[k,encode(x[k])] for k in sorted(x)]]
    raise TypeError('Exact canonical values only (no float, arbitrary objects or pickle)')

def decode(x):
    t=x[0]
    if t=='r': return Fraction(int(x[1],16),int(x[2],16))
    if t=='n': return None
    if t=='b' or t=='s': return x[1]
    if t=='i': return int(x[1],16)
    if t=='l': return [decode(v) for v in x[1]]
    if t=='t': return tuple(decode(v) for v in x[1])
    if t=='d': return {k:decode(v) for k,v in x[1]}
    raise ValueError('Unknown exact result encoding')

def canonical(x): return json.dumps(encode(x),ensure_ascii=True,separators=(',',':')).encode('ascii')
def sha(data): return hashlib.sha256(data).hexdigest()
def filehash(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''): h.update(chunk)
    return h.hexdigest()

def dependency_fingerprint(files):
    # Logical role names distinguish distinct files; absolute paths and timestamps do not enter keys.
    if not isinstance(files,dict) or not files: raise ValueError('Declare the complete verification dependency closure')
    return {role:filehash(path) for role,path in sorted(files.items())}

def callable_fingerprint(fn):
    # Fingerprint loaded code as well as on-disk source; avoid conflating two callables
    # from the same file or a stale imported code object with newly edited source.
    def normalize(code):
        constants=tuple(normalize(x) if isinstance(x,types.CodeType) else x for x in code.co_consts)
        return code.replace(co_consts=constants,co_filename='',co_firstlineno=1,**({'co_linetable':b''} if hasattr(code,'co_linetable') else {'co_lnotab':b''}))
    return {'qualname':fn.__qualname__,'source':sha(inspect.getsource(fn).encode('utf-8')),'loaded_code':sha(marshal.dumps(normalize(fn.__code__)))}

def runtime(libraries):
    return dict(python=sys.version,implementation=platform.python_implementation(),platform=sys.platform,machine=platform.machine(),optimization=sys.flags.optimize,python_binary=filehash(sys.executable),libraries={name:importlib.metadata.version(name) for name in sorted(set(libraries))})

def environment(env,settings,run_id,support=None,cache_dir=None):
    e=dict(env); e['MATHGPT_VERIFICATION_MODE']='force' if settings.get('verification_force_full') else 'incremental' if settings.get('verification_incremental',True) else 'off'
    e['MATHGPT_VERIFICATION_RUN']=str(run_id)
    if support: e['PYTHONPATH']=str(Path(support).resolve())+(os.pathsep+e['PYTHONPATH'] if e.get('PYTHONPATH') else '')
    if cache_dir: e['MATHGPT_VERIFICATION_CACHE']=str(Path(cache_dir).resolve())
    return e

def policy(settings): return {k:bool(settings.get(k,d)) for k,d in [('verification_incremental',True),('verification_force_full',False)]}

class Cache:
    def __init__(self,root=None,run=None,mode=None):
        self.root=Path(root or directory()).resolve(); self.root.mkdir(parents=True,exist_ok=True)
        self.db=self.root/f'verification-v{SCHEMA}.sqlite3'; self.run=str(run or os.environ.get('MATHGPT_VERIFICATION_RUN') or uuid.uuid4().hex)
        self.mode=mode or os.environ.get('MATHGPT_VERIFICATION_MODE','incremental')
        if self.mode not in ('incremental','force','off'): raise ValueError('Invalid verification mode')
        with self.connection() as c:
            c.execute('PRAGMA journal_mode=WAL'); c.executescript('''CREATE TABLE IF NOT EXISTS entries (key TEXT PRIMARY KEY, kind TEXT NOT NULL, result BLOB NOT NULL, digest TEXT NOT NULL, seconds REAL NOT NULL);
            CREATE TABLE IF NOT EXISTS labels (label TEXT NOT NULL, kind TEXT NOT NULL, key TEXT NOT NULL, PRIMARY KEY(label,kind));
            CREATE TABLE IF NOT EXISTS metrics (run TEXT NOT NULL, name TEXT NOT NULL, value REAL NOT NULL, PRIMARY KEY(run,name));
            CREATE TABLE IF NOT EXISTS state (id INTEGER PRIMARY KEY CHECK(id=1), generation INTEGER NOT NULL);
            INSERT OR IGNORE INTO state VALUES(1,0);''')
    @contextlib.contextmanager
    def connection(self):
        c=sqlite3.connect(self.db,timeout=60,isolation_level=None); c.execute('PRAGMA busy_timeout=60000'); c.execute('PRAGMA synchronous=FULL')
        try: yield c
        finally: c.close()
    @contextlib.contextmanager
    def transaction(self):
        with self.connection() as c:
            c.execute('BEGIN IMMEDIATE')
            try: yield c; c.commit()
            except BaseException: c.rollback(); raise
    def metric(self,c,**values):
        for k,v in values.items(): c.execute('INSERT INTO metrics VALUES(?,?,?) ON CONFLICT(run,name) DO UPDATE SET value=value+excluded.value',(self.run,k,v))
    def stats(self,run=None):
        with self.connection() as c:
            result={k:0 for k in COUNTERS}
            rows=c.execute('SELECT name,SUM(value) FROM metrics GROUP BY name') if run is None else c.execute('SELECT name,value FROM metrics WHERE run=?',(str(run),))
            result.update(dict(rows)); result['entries']=c.execute('SELECT COUNT(*) FROM entries').fetchone()[0]
            result['database']=str(self.db); size=0
            for p in self.root.glob(self.db.name+'*'):
                try: size+=p.stat().st_size
                except FileNotFoundError: pass
            result['database_bytes']=size; return result
    def clear(self):
        # No deleting the file while another process is using SQLite. In-flight misses cannot repopulate cleared entries.
        with self.transaction() as c:
            c.execute('UPDATE state SET generation=generation+1 WHERE id=1'); c.execute('DELETE FROM entries'); c.execute('DELETE FROM labels'); c.execute('DELETE FROM metrics')
    def verify(self,kind,label,inputs,compute,*,files,assumptions,configuration,libraries=(),complete=False,validate=None):
        """compute() returns exact structured result or raises. Caller explicitly declares complete deterministic closure.
        validate(result) must raise on invalid results; called both on cache hit and fresh result.
        Keep target comparisons outside a target-independent bound calculation.
        """
        if kind not in ('checker','certificate','coverage'): raise ValueError('Unknown verification kind')
        if not complete or self.mode=='off':
            with self.transaction() as c: self.metric(c,bypassed=1)
            result=compute()
            if validate and validate(result) is False: raise ValueError('Verification result rejected')
            return result
        if validate is None: raise ValueError('Explicit success/result validation required')
        if sys.flags.optimize: raise RuntimeError('Optimized Python disables assertions; refusing cached verification')
        # Explicit dependencies must contain all relevant transitive code, data, theorem statements and native library inputs.
        # Also hash the actual computation and validator source files (not only their names).
        files=dict(files); functions={}
        for role,fn in [('compute',compute),('validate',validate)]:
            path=inspect.getsourcefile(fn)
            if not path or not Path(path).is_file(): raise ValueError('Cannot fingerprint '+role+' source')
            files['@'+role]=path
            functions[role]=callable_fingerprint(fn)
        rt=runtime(libraries)
        def key_now(): return sha(canonical(dict(schema=SCHEMA,api=filehash(__file__),kind=kind,functions=functions,inputs=inputs,dependencies=dependency_fingerprint(files),assumptions=assumptions,configuration=configuration,runtime=rt)))
        start=time.monotonic(); key=key_now()
        with self.transaction() as c:
            generation=c.execute('SELECT generation FROM state WHERE id=1').fetchone()[0]
            old=c.execute('SELECT key FROM labels WHERE label=? AND kind=?',(label,kind)).fetchone()
            row=c.execute('SELECT result,digest,seconds FROM entries WHERE key=? AND kind=?',(key,kind)).fetchone() if self.mode=='incremental' else None
            if not row:
                invalid=int(bool(old and old[0]!=key)); self.metric(c,misses=1,invalidated=invalid,certificates_invalidated=invalid if kind=='certificate' else 0)
                # Failed forced replay must never silently fall back to an old entry for that same key.
                if self.mode=='force': c.execute('DELETE FROM entries WHERE key=?',(key,))
        if row:
            raw,checksum,seconds=row
            if sha(raw)!=checksum: raise RuntimeError('Verification cache integrity failure; clear cache or force revalidation')
            result=decode(json.loads(raw))
            if validate(result) is False: raise ValueError('Cached verification result rejected')
            if key_now()!=key: raise RuntimeError('Verification inputs changed during cache lookup')
            with self.transaction() as c:
                if c.execute('SELECT generation FROM state WHERE id=1').fetchone()[0]!=generation: raise RuntimeError('Cache cleared during lookup; retry verification')
                self.metric(c,hits=1,reused=1,saved_seconds=max(0,seconds-(time.monotonic()-start)),**{kind+'_hits':1,'certificates_reused':int(kind=='certificate')}); c.execute('INSERT OR REPLACE INTO labels VALUES(?,?,?)',(label,kind,key))
            return result
        result=compute()
        if validate(result) is False: raise ValueError('Verification result rejected')
        raw=canonical(result); elapsed=time.monotonic()-start
        if key_now()!=key: raise RuntimeError('Verification inputs changed during computation; no result cached')
        with self.transaction() as c:
            if c.execute('SELECT generation FROM state WHERE id=1').fetchone()[0]==generation:
                prior=c.execute('SELECT result FROM entries WHERE key=?',(key,)).fetchone()
                if prior and prior[0]!=raw: raise RuntimeError('Non-deterministic verification result for identical inputs')
                c.execute('INSERT OR IGNORE INTO entries VALUES(?,?,?,?,?)',(key,kind,raw,sha(raw),elapsed)); c.execute('INSERT OR REPLACE INTO labels VALUES(?,?,?)',(label,kind,key))
                self.metric(c,newly_validated=1,**{dict(certificate='certificates_validated',checker='checkers_validated',coverage='coverage_validated')[kind]:1})
        return result

def run_checker(cache,label,script,*,inputs,files,assumptions,configuration,libraries=(),arguments=(),validate,complete=False):
    """Adapter for pure, explicitly audited subprocess checkers. The child must write
    an exact result with write_checker_result(). Never wrap the whole verify_build.py,
    a compiler, or any checker with required external side effects.
    """
    import tempfile, subprocess
    script=Path(script).resolve(); deps={**files,'@checker_script':script}
    def compute():
        with tempfile.TemporaryDirectory(prefix='aimath-checker-') as temp:
            target=Path(temp)/'result.json'; env=os.environ.copy(); env['MATHGPT_CHECKER_RESULT']=str(target)
            env['MATHGPT_VERIFICATION_MODE']=cache.mode; env['MATHGPT_VERIFICATION_RUN']=cache.run; env['MATHGPT_VERIFICATION_CACHE']=str(cache.root)
            # Force the installed support path into the child. Python project source is trusted executable code.
            env['PYTHONPATH']=str(Path(__file__).resolve().parent)+(os.pathsep+env['PYTHONPATH'] if env.get('PYTHONPATH') else '')
            p=subprocess.run([sys.executable,'-X','utf8',str(script),*arguments],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            output=p.stdout.decode('utf-8','backslashreplace')
            if p.returncode or not target.is_file():
                print(output,end='',flush=True)
                raise RuntimeError('Checker failed or did not emit an exact result: '+str(p.returncode))
            try: result=decode(json.loads(target.read_bytes()))
            except Exception:
                print(output,end='',flush=True); raise
            return {'exact':result,'output':output}
    def valid(result):
        if not isinstance(result,dict) or set(result)!={'exact','output'} or type(result['output']) is not str: raise ValueError('Invalid checker result')
        return validate(result['exact'])
    # Include the caller's actual validation algorithm; the wrapper is not the entire validation dependency.
    path=inspect.getsourcefile(validate)
    if not path or not Path(path).is_file(): raise ValueError('Cannot fingerprint checker validation source')
    deps['@checker_validator']=path
    key_inputs={'certificate_inputs':inputs,'arguments':list(arguments),'validator':callable_fingerprint(validate)}
    r=cache.verify('checker',label,key_inputs,compute,files=deps,assumptions=assumptions,configuration=configuration,libraries=libraries,complete=complete,validate=valid)
    print(r['output'],end='',flush=True)
    return r['exact']

def write_checker_result(result):
    """Call only at the successful end of a structured subprocess checker."""
    path=os.environ.get('MATHGPT_CHECKER_RESULT')
    if path: Path(path).write_bytes(canonical(result))
    return result

def require_lower(result,target):
    if not isinstance(result,dict) or type(result.get('lower')) not in (int,Fraction) or type(target) not in (int,Fraction): raise TypeError('Exact rational lower bound and target required')
    if result['lower']<target: raise ValueError('Certified lower bound does not meet target')
    return result['lower']

def report(run=None):
    s=Cache(run=run).stats(run); return '[VERIFICATION CACHE] '+json.dumps(s,sort_keys=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('action',choices=['stats','clear']); p.add_argument('--run'); a=p.parse_args(); c=Cache()
    if a.action=='clear': c.clear()
    print(json.dumps(c.stats(a.run),indent=2))
