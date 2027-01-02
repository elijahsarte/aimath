"""OpenAI Codex. Finite witnesses for small even shores and two missing patterns."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from ctypes import CDLL,c_int,POINTER
from cyclic import partitions

def cases(n):
    m=n//2
    pairs=set(combinations(range(n),2))
    if n%2:
        assert n in (1,3,5)
        for p in partitions(n,n,n):
            for f in range(len(pairs)+1):
                for missing in combinations(sorted(pairs),f):
                    if any(x>1+sum(i in e for e in missing) for i,x in enumerate(p)):continue
                    edges=pairs-set(missing)
                    if any(sum(p[i] for i in group)+sum(i in group and j in group for i,j in edges)>n*k//2
                           for k in range(2,n,2) for group in combinations(range(n),k)):continue
                    yield 'odd',p,edges
        return
    if n<=6:
        # For F<=m add ports to capacity. For F>m fill the apex.
        for f in range(len(pairs)+1):
            for p in partitions(min(n,m+f),n,n):
                if max(p)>1+f:continue
                for missing in combinations(sorted(pairs),f):
                    if any(x>1+sum(i in e for e in missing) for i,x in enumerate(p)):continue
                    edges=pairs-set(missing)
                    if any(p[i]+p[j]>=n for i,j in edges):continue
                    yield 'small',p,edges
        return
    for shape in ('matching','path'):
        missing={(i,i+1) for i in range(0,n,2)}
        if shape=='path':
            missing.remove((2,3))
            missing.add((1,2))
        assert len(missing)==m
        for p in product(*(range(2+sum(i in e for e in missing)) for i in range(n))):
            if sum(p)!=n:continue
            yield shape,p,pairs-missing

def check(n,fill):
    stats=Counter()
    most=0
    for shape,p,E in cases(n):
        edges=sorted(E)
        m=len(edges)
        assert len(p)==n and 0<=min(p) and sum(p)<=n
        assert 2*(sum(p)+m)<=n*(n+n%2) and all(0<=i<j<n for i,j in edges)
        assert all(p[i]+sum(i in e for e in edges)<=n for i in range(n))
        assert all(p[i]+p[j]<n for i,j in edges)
        word=(c_int*m)()
        attempts=fill(n,(c_int*n)(*p),m,(c_int*(2*m))(*(i for e in edges for i in e)),word)
        assert attempts,(n,p,edges)
        most=max(most,attempts)
        used=[set(range(sum(p[:i]),sum(p[:i+1]))) for i in range(n)]
        for (i,j),mask in zip(edges,word):
            assert 0<mask<1<<n and mask.bit_count()==1
            k=mask.bit_length()-1
            assert k not in used[i] and k not in used[j]
            used[i].add(k)
            used[j].add(k)
        stats[shape]+=1
    print(n,stats,most,flush=True)
    return stats

if __name__=='__main__':
    assert __debug__
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'fill.so'
        run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-shared','-fPIC',
             str(Path(__file__).with_name('dense_apex.cpp')),'-o',str(lib)],check=True)
        fn=CDLL(str(lib)).fill
        fn.argtypes=[c_int,POINTER(c_int)]*2+[POINTER(c_int)]
        fn.restype=c_int
        for n in (1,2,3,4,5,6,8,10):
            check(n,fn)
