"""OpenAI Codex. Test six-edge cuts by simultaneous signature comparison."""
from port_patterns import (build,graphs,partitions,combinations,permutation,
                           combinations_with_replacement,c_int,rename)
from collections import Counter
from itertools import chain
C=6
rows=[r for r in partitions(C) if max(r)<5]
pairs=list(combinations(range(C),2))
assert len(rows)==202 and len(pairs)==15

def signatures():
    f=build()
    blocks=[]
    for start in range(0,len(rows),52):
        chunk=rows[start:start+52]
        blocks.append((start,len(chunk),(c_int*(C*len(chunk)))(*chain.from_iterable(chunk))))
    pool=Counter()
    for g in graphs():
        deg=[sum(v in e for e in g) for v in range(7)]
        if len(g)>14 or max(deg)>5:continue
        assert all(0<=i<j<7 for i,j in g)
        edges=(c_int*(2*len(g)))(*chain.from_iterable(g))
        cuts=[]
        for n in range(1,8):
            for s in combinations(range(7),n):
                h=5*(n//2)-sum(i in s and j in s for i,j in g)
                assert h>=0
                if h<C:cuts.append((n%2,set(s),h))
        for ports in combinations_with_replacement([i for i in range(7) if deg[i]<5],C):
            if any(deg[i]+ports.count(i)>5 for i in ports):continue
            ends=(c_int*C)(*ports)
            ok=sum(f(len(g),edges,C,ends,size,flat)<<start for start,size,flat in blocks)
            assert ok and ok.bit_length()<=len(rows)
            simple=sum(1<<k for k,(i,j) in enumerate(pairs) if ports[i]==ports[j])
            mins={}
            for parity,vs,h in cuts:
                m=sum(1<<i for i,v in enumerate(ports) if v in vs)
                if m.bit_count()>h:mins[parity,m]=min(mins.get((parity,m),h),h)
            sig=tuple(sorted((p,m,h) for (p,m),h in mins.items()))
            pool[ok,simple,sig]+=1
    print('assignments and signatures',sum(pool.values()),len(pool),flush=True)
    assert (sum(pool.values()),len(pool))==(257749,20195)
    return list(pool)
if __name__=='__main__':
    assert __debug__
    signatures()
