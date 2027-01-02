"""OpenAI Codex. Check Schur brackets against Bareiss before larger searches."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from ctypes import CDLL,c_int,POINTER
from collections import Counter
from price_extend import positive
from price_tail import screen

def build():
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'bracket.so'
        run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',
             str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)],check=True)
        f=CDLL(str(lib)).bracket
        f.argtypes=[POINTER(c_int),POINTER(c_int),c_int,c_int]
        f.restype=c_int
        return f

def experiment(c,t,audit=False,reject=None):
    assert __debug__
    f=build()
    stats=Counter()
    def prune(d,edges,level):
        n=len(edges)
        assert len(d)==23 and sum(d)==2*(30-n) and level==t
        x=f((c_int*23)(*d),(c_int*(2*n))(*(v for e in edges for v in e)),n,t)
        assert x in (-1,0,1)
        stats[x]+=1
        if audit or not x:
            result=positive(d,edges,t)
            assert not x or result==(x==1)
            return result
        return x==1
    squares=screen(c,t,prune=prune,reject=reject)
    print('brackets',stats,flush=True)
    return squares

if __name__=='__main__':
    assert not experiment((0,4,3,14),9672500,True)
    assert not experiment((1,3,2,15),9701300,True)
