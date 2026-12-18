"""OpenAI Codex. A graph realization retaining a prescribed second-walk norm."""
from functools import lru_cache
from itertools import combinations
from corner_transfer import pairs
from slot_paired import normalized

def goal(extra,A,target):
    head,dot,lo,hi=extra
    h=head+tuple(x for a,x in lo+hi)
    p=target-24*sum(x*x for x in h)+sum(h)**2
    if p%8:return None
    return p//8-sum(head[i]*head[j]for (i,j),b in zip(pairs,A,strict=True)if b)

@lru_cache(65536)
def weighted(rows,target):
    if not rows:return target==0
    n,traits,wants,h=rows[0]
    if n==0:return weighted(tuple(r for r in rows if r[0]),target)
    if target<0 or sum(r[0]for r in rows)%2:return False
    for j in range(len(traits)):
        if sum(r[2][j]for r in rows)!=sum(r[0]*r[1][j]for r in rows):return False
    # Twice the price lies between the directed row price bounds.
    lo=hi=0
    for i,(d,b,w,z)in enumerate(rows):
        values=sorted(r[3]for j,r in enumerate(rows)if i!=j)
        if d>len(values):return False
        lo+=z*sum(values[:d])
        hi+=z*sum(values[-d:])
    if not lo<=2*target<=hi:return False
    rest=rows[1:]
    pool=[]
    for i,(d,b,w,z)in enumerate(rest):
        nxt=normalized(d-1,b,tuple(x-y for x,y in zip(w,traits)))
        if nxt is not None:pool.append((i,nxt+(z,)))
    seen=set()
    for sel in combinations(pool,n):
        sig=tuple(rest[i]for i,r in sel)
        if sig in seen:continue
        seen.add(sig)
        if any(sum(r[1][j]for r in sig)!=x for j,x in enumerate(wants)):continue
        z=list(rest)
        for i,r in sel:z[i]=r
        if weighted(tuple(sorted(z)),target-h*sum(r[3]for r in sig)):return True
    return False
