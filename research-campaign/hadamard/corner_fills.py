"""OpenAI Codex. Full pair-incidence factorization on five exceptional coordinates."""
from corner30 import Counter,product,pairs,lru_cache
from itertools import combinations_with_replacement

@lru_cache(2048)
def fill(pos,adj,ks):
    k2,k3,k4,k5=ks
    dev=[2*pos[i]-sum(z for p,z in zip(pairs,adj)if i in p) for i in range(5)]
    out=[]
    for missing in combinations_with_replacement(range(5),k4):
        f=[missing.count(i)for i in range(5)]
        p=[dev[i]+k4-f[i]+2*k5 for i in range(5)]
        if min(p)<0 or max(p)>k2:continue
        if sum(p)!=2*k2:continue
        q=[p[i]+k3+k4+k5-f[i]-pos[i] for i in range(5)]
        if min(q)<0 or max(q)>k3:continue
        tot=[z-pos[i]-pos[j]+k3+k4+k5+p[i]+p[j] for z,(i,j) in zip(adj,pairs)]
        if min(tot)<0 or sum(tot)!=k2+k3:continue
        cols=[31]*k5+[31^(1<<i)for i in missing]
        def visit(start):
            if start==len(pairs):
                if not any(p):
                    assert len(cols)==18
                    assert tuple(sum(c>>i&1 for c in cols)for i in range(5))==pos
                    assert tuple(sum((c>>i&1)*(c>>j&1)for c in cols)for i,j in pairs)==adj
                    out.append(tuple(sorted(cols)))
                return
            i,j=pairs[start]
            mask=(1<<i)|(1<<j)
            for z in range(min(tot[start],p[i],p[j])+1):
                p[i]-=z;p[j]-=z
                if j!=4 or not p[i]:
                    h=len(cols)
                    cols.extend([mask]*z+[31^mask]*(tot[start]-z))
                    visit(start+1)
                    del cols[h:]
                p[i]+=z;p[j]+=z
        visit(0)
    return tuple(out)
