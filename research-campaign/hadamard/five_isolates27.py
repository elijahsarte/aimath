"""OpenAI Codex. Degree compression of 27-edge graphs with five isolates."""
from collections import Counter
from itertools import product
from center_edge27 import (compression, patterns, label, solve, lists, graphic,
    isolates, cliques, candidates, dual_profiles, label_edge_test, known_degree_case,
    verify_graphs)
from math import lcm
D=(5,0,2,14,2)

def signed_walks(D,L):
    G=[[4*L[i][j]-a*b+(24*a+(a==0))*(i==j) for j,b in enumerate(D)] for i,a in enumerate(D)]
    rhs=[n*(4*label(i)-1) for i,n in enumerate(D)]
    x,N=solve(G,rhs)
    scale=lcm(*[24+s*i for i in range(len(D)) for s in (-4,4)])
    delta=scale*N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    groups=[]
    for i,t in enumerate(D):
        if not t: continue
        opts=[]
        for rows in lists(D,i,tuple(L[i])):
            residual=[24*x[i]-sum(a*b for a,b in zip(D,x))-N*(4*label(i)-1)
                      +4*sum(x[j] for j in r) for r in rows]
            assert sum(residual)==0
            norm=sum(y*y for y in residual)
            opts.append((norm*(scale//(24+4*i)),norm*(scale//(24-4*i)),[(i,tuple(sorted(r)),0) for r in rows]))
        groups.append(opts)
    for seq in product(*groups):
        if sum(l for l,h,g in seq)<=delta<=sum(h for l,h,g in seq):
            yield sum((g for l,h,g in seq),[])

def audit():
    K=[(n,i,0,label(i),i) for i,n in enumerate(D)]
    rows=tuple((i,label(i)) for i,t in enumerate(D) for _ in range(t))
    vs=(-1,)*9+(0,)*14
    stats=Counter()
    for pattern in patterns([(n,i,0,0) for i,n in enumerate(D)]):
        L = [[0]*len(D) for _ in D]
        for i,j,count in pattern:
            L[i][j]+=count
            L[j][i]+=count
        weighted=L[4][4]+L[2][2]+2*L[4][2]
        if not compression(D,L):continue
        duals=[p for p in dual_profiles(27,rows,vs,weighted) if label_edge_test(rows,p) and not known_degree_case(p)]
        if not duals:continue
        k=min(sum(d==0 for _,d in p) for p in duals)
        print(weighted,k,L[2],L[4],flush=True)
        stats['matrix']+=1
        for g in signed_walks(D,L):
            stats['walks']+=1
            if not graphic(K,g):continue
            stats['graphic']+=1
            a,opts=isolates(K,g,'match')
            if not opts:continue
            stats['mask']+=1
            if not cliques(a,opts,k):continue
            stats['clique']+=1
            for marked in candidates(g,a,opts,k):
                stats['marked']+=1
                verify_graphs(marked,stats)
        print(stats,flush=True)
    assert stats==dict(matrix=8,walks=132,graphic=113,mask=47,clique=21,marked=8,graphs=56,bareiss=56)
    return stats

if __name__=='__main__':print(audit())
