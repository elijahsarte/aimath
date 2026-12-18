"""OpenAI Codex. Sharp completion test with homogeneous ordinary mask classes."""
from itertools import product
from functools import lru_cache
from isolated_corner import internal,across

def balanced(count,total):
    assert count>0 and total>=0
    q,r=divmod(total,count)
    return (q+1,)*r+(q,)*(count-r)

def simple(counts,totals):
    return internal((0,)*5+sum((balanced(n,t)for n,t in zip(counts,totals)),()))

def binary(left,u,right,v):
    return across((0,)*5+sum((balanced(n,t)for n,t in zip(left,u)),()),
                  (0,)*5+sum((balanced(n,t)for n,t in zip(right,v)),()))

def remainders(available,bins):
    if not bins:
        yield available
        return
    for row in bins[0]:
        rest=tuple(v-u for v,u in zip(available,row))
        if min(rest)>=0:
            yield from remainders(rest,bins[1:])

@lru_cache(8192)
def complete(cols,isolated,groups):
    keys=tuple(sorted(set(cols)))
    counts=tuple(cols.count(m)for m in keys)
    signed=isolated is not None
    signs=(-1,1) if signed else (0,)
    ids={s:tuple(j for j,m in enumerate(keys)if not signed or (2*(m>>isolated&1)-1)==s)for s in signs}
    sizes={s:tuple(counts[i]for i in ids[s])for s in signs}
    choices={}
    for s,bins in zip(signs,groups):
        cap=tuple(n*((2*m.bit_count()-3+s)//2 if s else 2*m.bit_count()-3)
                  for n,m in zip(counts,keys))
        choices[s]=set()
        for rest in remainders(cap,sorted(bins,key=len)):
            own=tuple(rest[i]for i in ids[s])
            if not simple(sizes[s],own):continue
            if not signed:return True
            choices[s].add(tuple(rest[i]for i in ids[-s]))
        if not choices[s]:return False
    return any(binary(sizes[1],u,sizes[-1],v)for u,v in product(choices[-1],choices[1]))
