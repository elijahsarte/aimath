"""OpenAI Codex. Local neighbor-weight demands with a common edge product."""
from functools import lru_cache
from collections import Counter

@lru_cache(8192)
def sums(seq,k):
    if k<0 or k>len(seq):return frozenset()
    levels=[{0}]+[set() for _ in range(k)]
    for i,v in enumerate(seq):
        for j in range(min(k,i+1),0,-1):
            levels[j].update(v+u for u in levels[j-1])
    return frozenset(levels[k])

@lru_cache(8192)
def ordinary(extra,exc,y,m,q,v):
    head,dot,lo,hi=extra
    signs=tuple(s*(2*(m>>i&1)-1)for i,(s,d) in enumerate(exc))
    size=13-signs.count(1)
    amount=v-sum(a*d for a,(_,d) in zip(signs,exc))+len(lo)+3*len(hi)
    if (amount-2*size)%4:return ()
    b=(amount-2*size)//4
    shift=sum(a*z for a,z in zip(signs,head))+dot-60-sum(z for _,z in lo+hi)
    shift-=sum(z for i,z in enumerate(y)if q>>i&1)
    return tuple(sorted({shift+2*(x+z)for x in sums(tuple(u for _,u in lo),size-b)
                                     for z in sums(tuple(u for _,u in hi),b)}))

def reduce_rows(rows):
    out=[]
    for row in rows:
        s,v,a,b,goal=row
        if not goal or min(a,b)<0:return None
        if not (a or b):
            if 0 not in goal:return None
        else:out.append(row)
    return tuple(sorted(out))

def neighbors(pool,s,v,a,b,needs,rest=(),cost=0):
    if not a+b:
        if cost in needs:
            yield rest+tuple(r for r,n in pool for _ in range(n)),cost
        return
    if not pool:return
    (t,w,c,d,goal),n=pool[0]
    orig=(t,w,c,d,goal)
    new=(t,w,c-(1-s),d-s,tuple(z-v for z in goal))
    cap=(a,b)[t] if (c,d)[s] else 0
    if not (new[2] or new[3]) and 0 not in new[4]:cap=0
    for k in range(min(cap,n)+1):
        yield from neighbors(pool[1:],s,v,a-(1-t)*k,b-t*k,needs,
                             rest+(orig,)*(n-k)+(new,)*k,cost+w*k)

@lru_cache(16384)
def solve(rows,target):
    if not rows:return not target
    pool=Counter(rows)
    site=min(pool,key=lambda r:(len(r[4]),r[2]+r[3],pool[r]))
    s,v,a,b,needs=site
    pool[site]-=1
    if not pool[site]:del pool[site]
    for tail,total in neighbors(tuple(pool.items()),s,v,a,b,needs):
        nxt=reduce_rows(tail)
        if nxt is not None and solve(nxt,target-v*total):return True
    return False

def hit(rows,target):
    data=reduce_rows(rows)
    return data is not None and solve(data,target)
