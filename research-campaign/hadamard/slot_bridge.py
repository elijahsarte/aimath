"""OpenAI Codex. Simultaneous A margins from viable central sign rows."""
from itertools import combinations
from functools import lru_cache
from ordinary_bank import bank
from corner_transfer import adjacent

def margins(exc,c,X,B,pins,y,m,group,h,options,keep=False):
    # pins ordered by the B solver, each entry gives (mask, y value, attachments)
    d=2*m.bit_count()-3
    n=d-len(group)
    head=tuple(t*(2*(m>>j&1)-1)for j,(t,b)in enumerate(c))
    need=24*d-60+4*h-sum(a*b for a,b in zip(head,y))
    shift=[]
    support=[]
    for j,((t,b),adj)in enumerate(zip(c,adjacent(B))):
        base=t+sum(head[k]for k in adj)-sum(exc[k][0]*X[k][j] for k in group)
        mask=sum(1<<i for i,(_,v,q)in enumerate(pins)if q>>j&1)
        shift.append(base-mask.bit_count())
        support.append(mask)
    result=set()
    for z in options:
        if sum(v*(2*(z>>i&1)-1)for i,(_,v,q)in enumerate(pins))!=need:continue
        counters=tuple(n+t*(k+2*(z&w).bit_count())
                       for (t,_),k,w in zip(c,shift,support))
        if all(0<=x<=2*n and x%2==0 for x in counters):
            v=tuple(x//2 for x in counters)
            result.add((z,v)if keep else v)
    return tuple(sorted(result))

@lru_cache(16384)
def bridge(exc,c,X,B,pins,y,m,group,h):
    cols=tuple(p for p,v,q in pins)
    options=bank(exc,c,X,cols,m,group)
    return margins(exc,c,X,B,pins,y,m,group,h,options)

@lru_cache(65536)
def solve(rows,target):
    if not rows:return target==0
    n,traits,choices,h=rows[0]
    if n==0:return solve(tuple(r for r in rows if r[0]),target)
    if target<0 or sum(r[0]for r in rows)%2:return False
    rest=rows[1:]
    pool=[]
    for i,(d,b,w,z)in enumerate(rest):
        nxt=tuple(tuple(x-y for x,y in zip(a,traits))for a in w
                  if all(0<=x-y<d for x,y in zip(a,traits)))
        if nxt:pool.append((i,(d-1,b,nxt,z)))
    seen=set()
    for sel in combinations(pool,n):
        sig=tuple(rest[i]for i,r in sel)
        if sig in seen:continue
        seen.add(sig)
        if tuple(map(sum,zip(*(r[1] for r in sig))))not in choices:continue
        z=list(rest)
        for i,r in sel:z[i]=r
        if solve(tuple(sorted(z)),target-h*sum(r[3]for r in sig)):return True
    return False
