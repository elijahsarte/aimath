"""OpenAI Codex. Joint ordinary A graph with every isolated transpose column."""
from functools import lru_cache
from itertools import combinations
from paired_corner import transpose

def columns(exc,c,X):
    Y=transpose(exc,c,X)
    assert all(s==1 for s,d in c if d==0)
    return tuple((j,Y[j])for j,(_,d)in enumerate(c)if not d)

def row(exc,cols,d,h,m,group):
    n=d-len(group)
    u=h-sum(exc[i][1]for i in group)-n
    if u%2:return None
    bits=tuple(m>>j&1 for j,s in cols)
    wants=tuple((d+1)//2-sum(s[i]>0 for i in group)for j,s in cols)
    return normalized(n,((d-1)//2,)+bits,(u//2,)+wants)

def normalized(n,traits,wants):
    if n<0 or any(x<0 or x>n for x in wants):return None
    return n,traits,wants

@lru_cache(65536)
def complete(rows):
    # All input rows normalized. Each deletion has to close *all* its margins.
    if not rows:return True
    n,traits,wants=rows[0]
    if n==0:return complete(tuple(r for r in rows if r[0]))
    if sum(r[0]for r in rows)%2:return False
    for j in range(len(traits)):
        if sum(r[2][j]for r in rows)!=sum(r[0]*r[1][j]for r in rows):return False
    rest=rows[1:]
    pool=[]
    for i,(d,b,w)in enumerate(rest):
        nxt=normalized(d-1,b,tuple(x-y for x,y in zip(w,traits)))
        if nxt is not None:pool.append((i,nxt))
    seen=set()
    for sel in combinations(pool,n):
        sig=tuple(rest[i]for i,r in sel)
        if sig in seen:continue
        seen.add(sig)
        if any(sum(r[1][j]for r in sig)!=x for j,x in enumerate(wants)):continue
        z=list(rest)
        for i,r in sel:z[i]=r
        if complete(tuple(sorted(z))):return True
    return False
