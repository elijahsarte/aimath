"""OpenAI Codex. Condition the last even edge, then compress paired centers."""
from collections import Counter
from itertools import combinations, product
from conditioned_gram import conditioned
from dual27 import compression, signature, patterns, label, solve
from dual_walk27 import lists
from walk_four import graphic
from isolate27 import isolates, cliques
from all_masks27 import candidates
from marked_graphs27 import step, graphs
from two_four_low import full_stars, dual_profiles, known_degree_case, label_edge_test

ROW = (4,1,3,13,2)


def condition():
    count=0
    for i,(rows,known,q,residual,s,vs) in enumerate(full_stars(27)):
        count+=1
        if i>=20:
            assert rows == [(d,label(d)) for d,n in enumerate((5,0,2,14,2)) for _ in range(n)]
            assert vs == [(-1,)*9 + (0,)*14]
        if i not in (10,12,17,18,19):
            continue
        assert rows == [(d,label(d)) for d,n in enumerate(ROW) for _ in range(n)]
        assert vs == [(-1,)*9 + (0,)*14]
        avail = [v for v,(_,u) in enumerate(rows) if u and residual[v]]
        assert avail == [5,6,7]
        assert sum(rows[a][1]*rows[b][1] for a,b in known) == int(i>=17)
        assert all((a,b)==(21,22) or (rows[a][0]==3 and b>=21) for a,b in known)
        d = [t for t,_ in rows]
        r = [4*u-1 for _,u in rows]
        assert conditioned(d,known,r)==(q,residual,s)
        excess = [conditioned(d,known+[edge],r)[2] for edge in combinations(avail,2)]
        assert max(excess)<0 and len(set(excess))==1
        print(i,excess[0],flush=True)


    assert count==44


def verify_graphs(marked,stats):
    before=stats['graphs']
    assert not list(step(marked,stats))
    assert len(marked)==23
    r=[4*label(len(h))-1 for _,_,h,_ in marked]
    for E in graphs(marked):
        C=[[24*(u==v)-1+4*(v in E[u]) for v in range(23)] for u in range(23)]
        x,N=solve(C,r)
        delta=23*N-sum(a*b for a,b in zip(r,x))
        assert delta!=0 and delta%1009
        stats['bareiss']+=1
    assert stats['bareiss']==stats['graphs']>before


def walks(D,L):
    G=[[4*L[i][j]-a*b+24*a*(i==j) for j,b in enumerate(D)] for i,a in enumerate(D)]
    rhs=[n*(4*label(i)-1) for i,n in enumerate(D)]
    x,N=solve(G,rhs)
    delta=N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    groups=[]
    for i,t in enumerate(D):
        opts=[]
        for rows in lists(D,i,tuple(L[i])):
            residual=[24*x[i]-sum(a*b for a,b in zip(D,x))-N*(4*label(i)-1)
                      +4*sum(x[j] for j in r) for r in rows]
            assert sum(residual)==0
            if i==4: assert not any(residual)
            opts.append((sum(y*y for y in residual),[(i,tuple(sorted(r)),0) for r in rows]))
        groups.append(opts)
    for seq in product(*groups):
        if 12*delta<=sum(s for s,g in seq)<=36*delta:
            yield sum((g for s,g in seq),[])


def check(D):
    rows = tuple((i,label(i)) for i,t in enumerate(D) for _ in range(t))
    vs = (-1,)*9+(0,)*14
    duals = [p for p in dual_profiles(27,rows,vs,2)
             if label_edge_test(rows,p) and not known_degree_case(p)]
    k = min(sum(d==0 for _,d in p) for p in duals)
    print('duals',list(map(Counter,duals)),k,flush=True)
    K = [(n,i,0,label(i),i) for i,n in enumerate(D)]
    stats = Counter()
    for pattern in patterns([(n,i,0,0) for i,n in enumerate(D)]):
        L = [[0]*len(D) for _ in D]
        for i,j,count in pattern:
            L[i][j]+=count
            L[j][i]+=count
        if L[4]!=[0,0,0,6,2] or L[2][2]: continue
        assert signature(D,L)[0]==162
        stats['input']+=1
        if not compression(D,L):continue
        stats['compressed']+=1
        for g in walks(D,L):
            stats['walks']+=1
            if not graphic(K,g):continue
            stats['graphic']+=1
            a,opts=isolates(K,g,'match')
            if not opts: continue
            stats['mask']+=1
            if not cliques(a,opts,k):continue
            stats['clique']+=1
            for marked in candidates(g,a,opts,k):
                stats['marked']+=1
                verify_graphs(marked,stats)
        print(L,stats,flush=True)
    assert stats == dict(input=2,compressed=2,walks=233,graphic=233,mask=15,clique=7,marked=2,graphs=144,bareiss=144)
    print('final',stats,flush=True)
    return stats


if __name__=='__main__':
    check(ROW)
    condition()
