"""R31 exact controls for third-batch consolidation; read-only, stdlib only."""
from itertools import product, combinations
from fractions import Fraction
from critical_checks import check, degrees
from oddset_checks import matchings


def run():
    stats=dict(disjoint_density=0,cutvertex_density=0,slack=0,toggle=0,
               dominance=0,weighted=0,rigidity=0,extraction_rows=0,
               extraction_strict=0,joint=0,strip=0,adjacency_mono=0,
               matching_capacity=0,graph_slack=0,minimal_loss=0,
               forced_stars=0,major_transport=0,core_removal=0,marginal_mean=0,
               stable_pruning=0)
    for k,a,b in product(range(1,9),range(1,17),range(1,17)):
        x,y=k*(a//2),k*(b//2)
        check(x+y<=k*((a+b)//2),'disjoint density'); stats['disjoint_density']+=1
        x0,y0=k*((a-1)//2),k*((b-1)//2)
        check(min(x+y,x0+y0+k)<=k*((a+b-1)//2),'cutvertex density'); stats['cutvertex_density']+=1
    for l,h in product(range(8),range(9)):
        for m in range((l+1)*h+1):
            for r in range(min(m,h)+1):
                t=(l+1)*h-m; X=h-r
                check((m<=l*h+r)==(X<=t),'slack iff'); stats['slack']+=1
    for a,m in product(range(30),range(20)):
        for r in (m,m+1):
            check(-1<=(a+1-2*r)-(a-2*m)<=1,'toggle'); stats['toggle']+=1
    for X,Y,t,u,d in product(range(6),repeat=5):
        if X<=Y+d and u+d<=t and Y<=u:
            check(X<=t,'dominance'); stats['dominance']+=1
    for w in product(range(4),repeat=3):
        for p in product(range(5),repeat=3):
            total=sum(a*b for a,b in zip(w,p)); W=sum(w)
            for B in range(5):
                if total<W*B:
                    check(any(a>0 and b<B for a,b in zip(w,p)),'mean witness'); stats['weighted']+=1
                if total==W*B and all(not a or b>=B for a,b in zip(w,p)):
                    check(all(not a or b==B for a,b in zip(w,p)),'rigidity'); stats['rigidity']+=1
    for k,b,h in product(range(1,8),range(2,12),range(7)):
        for a in range(1,b):
            if a*k>b: continue
            for m in range(k*h+1):
                for r in range(min(m,h)+1):
                    if a*k*(h-r)>b*(k*h-m): continue
                    check(Fraction(b*m-a*k*r,b*k-a*k)<=h,'extraction row'); stats['extraction_rows']+=1
    for W,a,B,p in product(range(2,12),range(1,11),range(1,7),range(2,12)):
        if a>=W or p<=B: continue
        q=W*B-a*p
        if q<0: continue
        check(Fraction(q,W-a)<B,'extraction strict'); stats['extraction_strict']+=1
    for X in product(range(5),repeat=3):
        for t in product(range(4),repeat=3):
            for s in range(3):
                if X[s]<=t[s]: continue
                d=tuple(abs(X[s]-x) for x in X)
                c=(1,2,3)
                check(sum(w*max(0,t[s]+1-r) for w,r in zip(c,d))<=sum(w*x for w,x in zip(c,X)),'joint'); stats['joint']+=1
    for s,D in product(range(12),range(12)):
        if 3*D<=s and D>=(3 if s%2 else 4):
            check(s in (9,11) and D==3,'strip'); stats['strip']+=1
    for k,d,dd,c,cc in product(range(1,8),range(8),range(8),range(8),range(8)):
        if d<=dd<=k and c<=cc and k-d+1<=c:
            check(k-dd+1<=cc,'adjacency monotonicity'); stats['adjacency_mono']+=1
    for k,h in product(range(1,6),range(6)):
        for w in product(range(1,4),repeat=3):
            W=sum(w)
            for a in product(range(h+1),repeat=3):
                numerator=k*sum(v*c for v,c in zip(w,a))
                if numerator%W: continue
                m=numerator//W; t=k*h-m
                check(k*sum(v*(h-c) for v,c in zip(w,a))==W*t,'marginal mean')
                stats['marginal_mean']+=1
    # All labeled graphs through order 4, all their matchings, all vertex sets,
    # and all edge-subgraphs. This tests graph-level statements independently
    # of the earlier atlas and of any known proper coloring.
    for n in range(5):
        pairs=tuple(combinations(range(n),2)); V=range(n)
        subsets=[{v for v in V if s>>v&1} for s in range(1<<n)]
        for mask in range(1<<len(pairs)):
            E=tuple(e for i,e in enumerate(pairs) if mask>>i&1); ES=set(E)
            deg=degrees(n,E); k=max(deg,default=0)
            Q=ES.copy()
            for _ in range(len(E)+1):
                dq=degrees(n,Q)
                def good(x,y):
                    return sum(z!=y and dq[z]==k and tuple(sorted((x,z))) in Q for z in V)>=k-dq[y]+1
                nxt={(u,v) for u,v in Q if good(u,v) and good(v,u)}
                if nxt==Q: break
                Q=nxt
            else: raise AssertionError('pruning failed to stabilize')
            stats['stable_pruning']+=1
            for M in matchings(n,E):
                MS=set(M); H=ES-MS
                for S in subsets:
                    es={e for e in ES if set(e)<=S}; cap=len(S)//2
                    r=len(es&MS); m=len(es)
                    check(r<=cap,'matching capacity'); stats['matching_capacity']+=1
                    if k and m<=k*cap:
                        check((len(es-MS)<=(k-1)*cap)==(cap-r<=k*cap-m),'graph slack'); stats['graph_slack']+=1
                if k:
                    over=[S for S in subsets if sum(set(e)<=S for e in H)>(k-1)*(len(S)//2)]
                    for S in over:
                        if any(T<S for T in over): continue
                        edges={e for e in H if set(e)<=S}; q=len(edges)-(k-1)*(len(S)//2)
                        for u,v in combinations(S,2):
                            T=S-{u,v}; lost=sum(not set(e)<=T for e in edges)
                            check(lost>=k-1+q,'minimal loss'); stats['minimal_loss']+=1
            for sub in range(1<<len(E)):
                Q={e for i,e in enumerate(E) if sub>>i&1}; dq=degrees(n,Q)
                for v in V:
                    if dq[v]==k:
                        check(all(e in Q for e in ES if v in e),'forced star'); stats['forced_stars']+=1
                    for y in V:
                        major=lambda A,ds:{z for z in V if z!=y and ds[z]==k and tuple(sorted((v,z))) in A}
                        check(major(Q,dq)<=major(ES,deg),'major transport'); stats['major_transport']+=1
                for M in matchings(n,E):
                    check((Q<=ES-set(M))==not_intersects(Q,M),'core removal'); stats['core_removal']+=1
    return stats


def not_intersects(Q,M): return not (Q & set(M))

if __name__=='__main__':
    import json
    print(json.dumps(run(),sort_keys=True))
