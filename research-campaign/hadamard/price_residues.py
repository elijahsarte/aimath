"""OpenAI Codex. Filter complete noncubic leaves by determinant residues."""
from price_bracket import CDLL,Path,TemporaryDirectory,run,c_int,POINTER,Counter,experiment
from price_unique import determinant

def build():
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'residues.so'
        run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',
             str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)],check=True)
        f=CDLL(str(lib)).witness
        f.argtypes=[POINTER(c_int)]
        f.restype=c_int
        return f

def test(c,t,audit=False):
    assert __debug__
    f=build()
    stats=Counter()
    squares={p:{i*i%p for i in range(p)}
             for p in (101,103,107,109,113,127,131,137,139,149,151,157)}
    assert all(all(p%i for i in range(2,p)) for p in squares)
    def reject(edges):
        assert len(edges)==len({tuple(sorted(e)) for e in edges})==30
        assert all(0<=i<23 and 0<=j<23 and i!=j for i,j in edges)
        p,d=divmod(f((c_int*60)(*(i for e in edges for i in e))),1000)
        stats[p]+=1
        if not p:return False
        assert 0<=d<p and d not in squares[p]
        if audit:assert determinant(edges)%p==d
        return True
    result=experiment(c,t,audit=audit,reject=reject)
    print('residues',stats,flush=True)
    if c==(1,3,2,15) and t==9706000:
        assert sum(stats.values())==35656 and stats[0]==40
    return result

if __name__=='__main__':
    assert __debug__
    assert not test((0,4,3,14),9672500,True)
    assert not test((1,3,2,15),9701300,True)
    assert not test((1,3,2,15),9706000)
    assert not test((0,4,3,14),9676000)
    assert not test((1,3,2,15),9707000)
    assert not test((0,4,3,14),9677000)
    assert not test((1,3,2,15),9708000)
