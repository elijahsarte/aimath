"""R48 independent finite controls of the fifth-batch theorem statements.
Read-only; no generated certificates or Lean proof shortcuts.
"""
from itertools import combinations, product
from critical_checks import check, degrees, checked_coloring
from oddset_checks import counts, matchings
from overfull_checks import verify_coloring


def run():
    stats = dict(graphs=0, odd_cut_rows=0, cubic_rows=0, cubic_witnesses=0,
                 deletion_budgets=0, branch_edges=0, cover_paths=0, cover_deletions=0,
                 maximal_extensions=0, tight_graphs=0, color_classes=0,
                 color_index_rows=0, prescribed_exposures=0, matching_candidates=0,
                 unique_exposures=0, explicit_lifts=0, low_capacity=0,
                 nested_budgets=0, parity_rows=0, matrix_instances=0,
                 incidence_columns=0, hall_lower_rows=0, hall_upper_rows=0,
                 hall_deficit_rows=0)
    def ck(key, ok):
        check(ok, 'R48 '+key)
        stats[key]+=1

    # Independent direct graph controls, no use of the R42 cut detector.
    for n in range(1,6):
        pairs=tuple(combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            e=tuple(p for j,p in enumerate(pairs) if bits>>j&1)
            d=degrees(n,e); D=max(d,default=0); stats['graphs']+=1
            for k in range(D,n):
                for S in range(1,1<<n):
                    size=S.bit_count()
                    if size%2==0:continue
                    internal=sum(bool(S>>u&1 and S>>v&1) for u,v in e)
                    cut=sum((S>>u&1)!=(S>>v&1) for u,v in e)
                    deficit=sum(k-d[v] for v in range(n) if S>>v&1)
                    ck('odd_cut_rows',deficit+cut+2*internal==k*size and
                       (internal>k*(size//2))==(deficit+cut+2<=k))
                    if k==3:
                        ck('cubic_rows',(internal>3*(size//2))==((deficit,cut) in ((1,0),(0,1))))
                        if internal>3*(size//2):ck('cubic_witnesses',size>=5)
            if n<=4:
                # Greedily add edges until degree-maximal, independent of density.
                for k in range(D,n):
                    H=set(e); deg=d[:]
                    for u,v in pairs:
                        if (u,v) not in H and deg[u]<k and deg[v]<k:
                            H.add((u,v));deg[u]+=1;deg[v]+=1
                    ck('maximal_extensions',set(e)<=H and max(deg,default=0)<=k and
                       all((u,v) in H or deg[u]>=k or deg[v]>=k for u,v in pairs))
                # Every subgraph of each small root, all palette values >= root degree.
                for sub in range(1<<len(e)):
                    h=tuple(p for j,p in enumerate(e) if sub>>j&1)
                    he=set(h); ec=counts(n,e); hc=counts(n,h)
                    for k in range(D,n):
                        if any(hc[S]>k*(S.bit_count()//2) for S in range(1<<n)):continue
                        for S in range(1<<n):
                            missing=[p for p in e if p not in he and all(S>>v&1 for v in p)]
                            ck('deletion_budgets',max(0,ec[S]-k*(S.bit_count()//2))<=len(missing))
                            if ec[S]>k*(S.bit_count()//2):
                                ck('branch_edges',bool(missing) and all(he<=set(e)-{p} for p in missing))
                        # Follow an actual branch in a full chosen-row cover down to a leaf.
                        J=set(e)
                        while True:
                            jc=counts(n,sorted(J))
                            S=next((s for s in range(1<<n) if jc[s]>k*(s.bit_count()//2)),None)
                            if S is None:break
                            missing=sorted(p for p in J-he if all(S>>v&1 for v in p))
                            check(bool(missing),'R48 missing branch')
                            J.remove(missing[0]);ck('cover_deletions',he<=J)
                        col=checked_coloring(n,sorted(J),k)
                        check(col is not None,'R48 leaf coloring missing')
                        lookup=dict(zip(sorted(J),col))
                        ck('cover_paths',verify_coloring(n,h,k,[lookup[p] for p in h]))
            if n%2 and n>1:
                for k in range(max(1,D),n):
                    if len(e)!=k*(n//2):continue
                    stats['tight_graphs']+=1
                    col=checked_coloring(n,e,k)
                    if col is not None:
                        for i in range(k):
                            M=[p for p,a in zip(e,col) if a==i]
                            H=[p for p,a in zip(e,col) if a!=i]
                            tail=[a-(a>i) for a in col if a!=i]
                            ck('color_classes',len(M)==n//2 and verify_coloring(n,H,k-1,tail))
                    for v in range(n):
                        if d[v]>=k:continue
                        good=False
                        for M in matchings(n,e):
                            if len(M)!=n//2 or any(v in p for p in M):continue
                            ck('unique_exposures',{w for p in M for w in p}==set(range(n))-{v})
                            H=tuple(p for p in e if p not in M)
                            tail=checked_coloring(n,H,k-1)
                            stats['matching_candidates']+=1
                            if tail is not None:
                                good=True; lookup=dict(zip(H,tail))
                                ck('explicit_lifts',verify_coloring(n,e,k,[k-1 if p in M else lookup[p] for p in e]))
                        ck('prescribed_exposures',good==(col is not None))
    for k in range(1,11):
        for i in range(k):
            for a,b in product(range(k),repeat=2):
                if a==i or b==i:continue
                f=lambda t:t-(t>i)
                ck('color_index_rows',0<=f(a)<k-1 and 0<=f(b)<k-1 and (f(a)==f(b))==(a==b))
    for k,d,e,h in product(range(2,9),range(2,9),range(2,9),range(9)):
        p=d-h
        if e<=k and p>=k-e+1:
            ck('low_capacity',h+k+1<=d+e and all(d-H<=p for H in range(h,d+1)))
    for cap in range(8):
        for cols in product(range(cap+1),repeat=3):
            N=[sum(s<=t for s in cols) for t in range(cap)]
            ck('nested_budgets',sum(cols)+sum(N)==cap*len(cols))
    for T,e in product(range(31),repeat=2):
        ck('parity_rows',(T+2*e)%2==T%2 and T<=T+2*e)

    # Concrete binary matrices, direct column counts and every row subset.
    # All row degrees up to four, sizes r,c<=3. No flow or histogram DP reused.
    for r,c in product(range(1,4),repeat=2):
        for bits in range(1<<(r*c)):
            X=[[bits>>(i*c+j)&1 for j in range(c)] for i in range(r)]
            s=[sum(X[i][j] for i in range(r)) for j in range(c)]
            row=[sum(x) for x in X];T=sum(s)
            for d in product(range(1,5),repeat=r):
                if any(row[i]>d[i] for i in range(r)) or any(X[i][j] and s[j]>=d[i] for i in range(r) for j in range(c)):continue
                stats['matrix_instances']+=1
                for A in range(1<<r):
                    selected=[i for i in range(r) if A>>i&1]
                    outside=[i for i in range(r) if not A>>i&1]
                    C=0
                    for j in range(c):
                        bound=min(s[j],sum(s[j]<d[i] for i in selected));C+=bound
                        ck('incidence_columns',sum(X[i][j] for i in selected)<=bound)
                    ck('hall_lower_rows',sum(row[i] for i in selected)<=C)
                    ck('hall_upper_rows',T<=sum(d[i] for i in outside)+C)
                    ck('hall_deficit_rows', (T<=sum(d[i] for i in outside)+C)==
                       (max(0,sum(d[i] for i in selected)-C)<=sum(d)-T))
    return stats
