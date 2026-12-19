"""OpenAI Codex. All equality patterns on cuts of up to five edges."""
from seven_ports import graphs,combinations,permutations,Counter
from itertools import combinations_with_replacement
from ctypes import CDLL,c_int,c_uint64,POINTER
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

def build():
    with TemporaryDirectory() as tmp:
        lib=Path(tmp)/'patterns.so'
        run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror','-shared','-fPIC',
             str(Path(__file__).with_suffix('.cpp')),'-o',str(lib)],check=True)
        f=CDLL(str(lib)).patterns
        f.argtypes=[c_int,POINTER(c_int)]*3
        f.restype=c_uint64
        return f

def partitions(c,row=()):
    if len(row)==c:
        yield row
        return
    for i in range(max(row,default=-1)+2):
        yield from partitions(c,row+(i,))

def rename(m,p):
    return sum(1<<p[j] for j in range(len(p)) if m>>j&1)

def permutation(rows,p):
    result=[]
    for row in rows:
        new=[0]*len(p)
        for i,j in enumerate(p):new[j]=row[i]
        d={}
        r=tuple(d.setdefault(x,len(d)) for x in new)
        result.append(rows.index(r))
    assert sorted(result)==list(range(len(rows)))
    return result

def verify(c,reps,f):
    rows=list(partitions(c))
    assert len(rows)=={2:2,3:5,4:15,5:52}[c]
    flat=(c_int*(c*len(rows)))(*(x for row in rows for x in row))
    assert rows[-1]==tuple(range(c))
    pairs=list(combinations(range(c),2))
    pool={}
    total=weak=0
    for g in reps:
        deg=[sum(v in e for e in g) for v in range(7)]
        if len(g)>14 or max(deg)>5:continue
        assert all(0<=i<j<7 for i,j in g)
        edges=(c_int*(2*len(g)))(*(x for e in g for x in e))
        cuts=[]
        for n in range(1,8):
            for s in combinations(range(7),n):
                h=5*(n//2)-sum(i in s and j in s for i,j in g)
                if h<c:cuts.append((n%2,set(s),h))
        for ports in combinations_with_replacement([i for i in range(7) if deg[i]<5],c):
            if any(deg[i]+ports.count(i)>5 for i in ports):continue
            ok=f(len(g),edges,c,(c_int*c)(*ports),len(rows),flat)
            assert ok
            total+=1
            simple=sum(1<<k for k,(i,j) in enumerate(pairs) if ports[i]==ports[j])
            bad=not (ok>>(len(rows)-1))
            weak+=bad
            # For odd/even sets keep the cheapest matching slack for each port mask.
            key=(simple,ok,bad)
            mins=[{},{}]
            for parity,vs,h in cuts:
                m=sum(1<<i for i,v in enumerate(ports) if v in vs)
                if m.bit_count()>h:mins[parity][m]=min(mins[parity].get(m,h),h)
            assert bool(mins[0])==bad
            pool.setdefault(key,set()).add(tuple(tuple(sorted(x.items())) for x in mins))
    counts=(total,weak,len(pool))
    print('table',c,counts,flush=True)
    assert counts=={2:(19406,1,4),3:(49097,11,14),4:(99487,110,71),
                    5:(170904,3654,438)}[c]
    def blocked(a,b):
        return any((m&n).bit_count()>x+y for m,x in a for n,y in b)
    checked=0
    seen=set()
    for perm in permutations(range(c)):
        idx=permutation(rows,perm)
        pairidx=[pairs.index(tuple(sorted((perm[a],perm[b])))) for a,b in pairs]
        remap=[rename(i,perm) for i in range(1<<c)]
        def shift(t):
            return tuple(sorted((remap[m],h) for m,h in t))
        for (col,ok,bad),data in pool.items():
            if not bad:continue
            x=rename(col,pairidx)
            y=rename(ok,idx)
            for e,o in data:
                a,b=shift(e),shift(o)
                key=x,y,a,b
                if key in seen:continue
                seen.add(key)
                for (other,success,_),opposite in pool.items():
                    if x&other or y&success:continue
                    for u,v in opposite:
                        checked+=1
                        assert blocked(a,v) or blocked(u,b),(c,key,other,success,u,v)
    print('oriented signatures and obstruction checks',len(seen),checked,flush=True)
    assert (len(seen),checked)=={2:(1,2),3:(13,40),4:(185,1603),5:(6515,134079)}[c]
    return counts,len(seen),checked

if __name__=='__main__':
    assert __debug__
    reps=list(graphs())
    f=build()
    for c in range(2,6):verify(c,reps,f)
