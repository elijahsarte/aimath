"""OpenAI Codex. The (2,3,3) profile partitioned by shared major neighbors."""
from itertools import permutations,combinations
from math import factorial,prod
from collections import Counter
from functools import lru_cache
from cycle_census import census,core
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import ctypes

def internal(types):
    n=len(types)
    pairs=list(combinations(range(n),2))
    group=[p for p in permutations(range(n)) if tuple(types[i] for i in p) in
           (types,tuple({2:4,4:2}.get(t,t) for t in types))]
    moves={p:[1<<pairs.index(tuple(sorted((p[u],p[v])))) for u,v in pairs] for p in group}
    todo=set(range(1<<len(pairs)))
    for mask in range(1<<len(pairs)):
        if mask not in todo:
            continue
        ids=[i for i in range(len(pairs)) if mask>>i&1]
        images={p:sum(bits[i] for i in ids) for p,bits in moves.items()}
        orbit=set(images.values())
        assert orbit<=todo
        todo-=orbit
        stab=[p for p,x in images.items() if x==mask]
        assert len(stab)*len(orbit)==len(group)
        edges=[pairs[i] for i in ids]
        needs=tuple(5-t.bit_count()-d for t,d in zip(types,core.degrees(n,edges)))
        if min(needs)>=0 and max(needs)<=10-n:
            yield edges,needs,len(orbit),stab
    assert not todo

@lru_cache(maxsize=16384)
def fill(rows,cols):
    if not rows:
        assert not any(cols)
        return ((),)
    out=[]
    for js in combinations(range(len(cols)),rows[0]):
        new=tuple(d-(j in js) for j,d in enumerate(cols))
        if min(new)>=0 and max(new)<len(rows):
            m=sum(1<<j for j in js)
            out.extend((m,)+rest for rest in fill(rows[1:],new))
    return tuple(out)

def stratum(j,propose):
    singles=(2,)*(3-j)+(4,)*(3-j)
    left=singles+((1,1) if j else ())+((6,)*j if j>=2 else ())
    right=((1,1) if j==0 else ())+((6,) if j==1 else ())+ (0,)*(2+j)
    assert set(singles)<=set(left)
    return cut(j,propose,left,right,(2,3,3))

def cut(j,propose,left,right,ds,exceptions=None):
    seed=left+right
    k=len(left)
    assert len(seed)==10 and not (set(left)&set(right))
    cross=[(i,3+v) for v,x in enumerate(seed) for i in range(3) if x>>i&1]
    rights=list(internal(right))
    reps=graphs=fallback=0
    for a,rows,ma,ga in internal(left):
        for b,cols,mb,gb in rights:
            if sum(rows)!=sum(cols):
                continue
            todo=set(fill(rows,cols))
            if not todo:
                continue
            maps=[tuple(sum(1<<q[t] for t in range(len(q)) if m>>t&1)
                        for m in range(1<<len(q))) for q in gb]
            base=cross+[(u+3,v+3) for u,v in a]+[(u+3+k,v+3+k) for u,v in b]
            for x in sorted(todo):
                if x not in todo:
                    continue
                orb={tuple(f[x[i]] for i in p) for p in ga for f in maps}
                assert orb<=todo
                todo-=orb
                e=tuple(sorted(base+[(i+3,t+3+k) for i,m in enumerate(x) for t in range(len(cols)) if m>>t&1]))
                d=core.degrees(13,e)
                assert d==list(ds)+[5]*10 and core.val(13,e,d,5)
                out=(ctypes.c_uint8*len(e))()
                if propose(len(e),bytes(y for edge in e for y in edge),out):
                    col=tuple(out)
                else:
                    fallback+=1
                    col=core.matching_color(13,e,5)
                    if col is None:
                        col=core.checked_coloring(13,e,5)
                if col is None and exceptions is not None:
                    assert ds==(2,4,4) and j==4
                    exceptions(e,ma*mb*len(orb))
                else:
                    assert col is not None and core.verify_coloring(13,e,5,col)
                graphs+=ma*mb*len(orb)
                reps+=1
            assert not todo
    mult=factorial(10)//prod(factorial(t) for t in Counter(seed).values())
    assert graphs==core.degree_count(tuple(sorted(5-t.bit_count() for t in seed)))
    print(j,seed,reps,graphs,graphs*mult,fallback,flush=True)
    return reps,graphs,graphs*mult

def dispatch(fn,n):
    assert __debug__
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'hint.so'
        subprocess.run(['g++','-O3','-Wall','-Wextra','-Werror','-std=c++17','-fPIC','-shared',
                        str(Path(__file__).with_name('matching_hint.cpp')),'-o',str(lib)],check=True)
        propose=ctypes.CDLL(str(lib)).propose
        propose.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.POINTER(ctypes.c_uint8)]
        propose.restype=ctypes.c_int
        return [fn(j,propose) for j in range(n)]

def run():
    reps,graphs,labels=map(sum,zip(*dispatch(stratum,4)))
    assert (labels,reps)==census((2,3,3),()) and reps==764932
    print('PASS',reps,graphs,labels)

if __name__=='__main__':
    run()
