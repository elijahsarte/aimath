"""OpenAI Codex. Saturated apex with palette equal to odd shore order."""
from itertools import combinations
from collections import Counter
from cyclic import partitions

def covers(p):
    n=len(p)
    pairs=list(combinations(range(n),2))
    zero=[i for i,x in enumerate(p) if not x]
    start=frozenset((i,j) for i,j in pairs if p[i]+p[j]==n)
    seen=set()
    def visit(f):
        if f in seen:return
        seen.add(f)
        adj=[set() for i in p]
        for i,j in f:
            adj[i].add(j)
            adj[j].add(i)
        gap=[x-1-len(a) for x,a in zip(p,adj)]
        if max(gap)>0:
            i=gap.index(max(gap))
            choices=[e for e in pairs if i in e and e not in f]
        else:
            w=next((v for v in zero if all(v in e for e in f)),None)
            if w is None:
                yield set(pairs)-f
                return
            choices=[e for e in pairs if w not in e and e not in f]
        # Equal signatures allow arbitrary permutations of twins.
        sig=[(x,tuple(sorted(a))) for x,a in zip(p,adj)]
        used=set()
        for i,j in choices:
            key=tuple(sorted((sig[i],sig[j])))
            if key in used:continue
            used.add(key)
            yield from visit(f|{(i,j)})
    yield from visit(start)

def check(n,paint):
    counts=Counter()
    for p in partitions(n,n,n):
        seen=0
        for edges in covers(p):
            assert sum(p)==n
            assert all(x+sum(i in e for e in edges)<=n for i,x in enumerate(p))
            assert all(p[i]+p[j]<n for i,j in edges)
            assert all(p[i] or sum(i not in e for e in edges)<(n-1)*(n-2)//2 for i in range(n))
            paint(n,p,edges)
            seen+=1
        assert seen
        counts['partitions']+=1
        counts['graphs']+=seen
    print(n,counts,flush=True)
    return counts

def run(orders):
    from tempfile import TemporaryDirectory
    from pathlib import Path
    import subprocess
    from ctypes import c_int,CDLL,POINTER
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'witness.so'
        subprocess.run(['g++','-fPIC','-shared','-Wall','-Wextra','-Werror',
                        '-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)],check=True)
        fn=CDLL(str(lib)).fill
        fn.argtypes=[c_int,POINTER(c_int)]*2+[POINTER(c_int)]
        fn.restype=c_int
        def paint(n,p,edges):
            nonlocal most
            assert len(p)==n and n<=15 and min(p)>=0
            m=len(edges)
            pairs=sorted(edges)
            word=(c_int*m)()
            attempts=fn(n,(c_int*n)(*p),m,(c_int*(2*m))(*(x for e in pairs for x in e)),word)
            assert attempts,(n,p,pairs)
            most=max(most,attempts)
            used=[set(range(sum(p[:i]),sum(p[:i+1]))) for i in range(n)]
            for (i,j),mask in zip(pairs,word):
                assert 0<mask<1<<n and mask.bit_count()==1
                c=mask.bit_length()-1
                assert c not in used[i] and c not in used[j]
                used[i].add(c)
                used[j].add(c)
        for n in orders:
            most=0
            assert n in (7,9,11,13,15)
            counts=check(n,paint)
            if n in (7,9,11,13):
                assert (counts["partitions"],counts["graphs"])=={7:(15,147),9:(30,1398),11:(56,15098),13:(101,206453)}[n]
            print('maximum attempts',most,flush=True)

if __name__=='__main__':
    import sys
    assert __debug__
    run([int(t) for t in sys.argv[1:]] or [7,9,11])
