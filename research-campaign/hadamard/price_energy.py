"""OpenAI Codex. Intersect the profile 14 energy and residual-price screens."""
from pair_price import TemporaryDirectory,Path,subprocess,ctypes
from fixed30 import assignments,checkrow
from price30 import verify
from corner30 import inputs,contents,json,options
from stub_exact import records,accept
import sys

def priced(test):
    r,K,b,vs=list(inputs(30))[14]
    labels=tuple(i for i,(t,*_)in enumerate(K)for j in range(t))
    rhs=[4*K[i][3]-1 for i in labels]
    vec=ctypes.c_int*23
    nr=0
    for idx,L,rows in json.loads(contents(30)):
        if idx!=14 or not tuple(options(r,K,vs,L,30)):continue
        for row in rows:
            nr+=1
            if nr==1:verify(labels,row,rhs)
            for f in assignments(labels,row):
                d=checkrow(labels,row,f)
                B=(ctypes.c_int*529)(*(24*(i==j)-1+4*(j in f[i]) for i in range(23)for j in range(23)))
                if not test(B,vec(*rhs),vec(*d)):break
            else:yield nr
    assert nr==3871

def run(cross=False):
    assert __debug__
    with TemporaryDirectory()as t:
        src=Path(__file__).with_name('pair_price.cpp')
        dest=Path(t)/'screen.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-shared','-fPIC',str(src),'-o',str(dest)],check=True)
        test=ctypes.CDLL(str(dest)).deep
        test.argtypes=[ctypes.POINTER(ctypes.c_int)]*3
        test.restype=ctypes.c_int
        removed=set(priced(test))
    print('priced exclusions',len(removed),sorted(removed)[:5],flush=True)
    assert len(removed)>=1368
    if not cross:return
    nr=0
    new=[]
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if i!=14 or not dual:continue
        nr+=1
        if nr not in removed:continue
        if any(accept(exc,o,w,A,leaf,h,lo,hi,False,3)for A in graphs for w in dual):
            new.append(nr)
            if len(new)%25==1:print('new',len(new),nr,flush=True)
    assert nr==3871
    print('PASS',len(new),3424-len(new),flush=True)
if __name__=='__main__':
    assert sys.argv[1:] in ([],['--cross'])
    run(bool(sys.argv[1:]))
