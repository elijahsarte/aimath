"""Exhaust gap-one with excess, modulo permuting tips and completing edges."""
from itertools import combinations, combinations_with_replacement

def color(k,m,edges):
    # Fix all ports at the apex in consecutive colors.
    free=[(1<<k)-1 ^ (((1<<x)-1)<<sum(m[:i])) for i,x in enumerate(m)]
    word=[]
    def go(rest):
        if not rest: return True
        i,j=min(rest,key=lambda e:(free[e[0]]&free[e[1]]).bit_count())
        choices=free[i]&free[j]
        while choices:
            c=choices&-choices
            choices-=c
            free[i]^=c
            free[j]^=c
            word.append((i,j,c))
            if go(rest-{(i,j)}): return True
            word.pop()
            free[i]^=c
            free[j]^=c
        return False
    assert go(edges),(k,m,edges)
    assert {(i,j) for i,j,c in word}==edges
    used=set()
    for v,x in enumerate(m):
        used.update((v,1<<c) for c in range(sum(m[:v]),sum(m[:v])+x))
    for i,j,c in word:
        assert c.bit_count()==1 and 0<c<1<<k
        for v in (i,j):
            assert (v,c) not in used
            used.add((v,c))

for k in range(3,10):
    tips=range(k-1)
    pairs=set(combinations(tips,2))
    count=0
    for m in combinations_with_replacement(range(k+1),k-1):
        if sum(m)>k or max(m)<=2: continue
        allowed={e for e in pairs if sum(m[v] for v in e)<k}
        var=[e for e in allowed if max(m[v] for v in e)>2]
        # All other allowed pairs can be added: m<=2 pays for full tip degree.
        for mask in range(1<<len(var)):
            missing={e for i,e in enumerate(var) if mask>>i&1}
            edges=allowed-missing
            deg=list(m)
            for i,j in edges:
                deg[i]+=1
                deg[j]+=1
            if max(deg)>k or any(max(deg[i],deg[j])<k for i,j in missing):
                continue
            color(k,m,edges)
            count+=1
    print(k,count,flush=True)
