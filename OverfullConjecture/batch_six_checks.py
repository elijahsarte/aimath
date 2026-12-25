"""R57 independent exact controls for the sixth-batch Lean candidates.
Read-only. No Lean promotion or cached verdict is inferred from these tests.
"""
from itertools import combinations, permutations, product
from critical_checks import check, degrees, checked_coloring
from overfull_checks import verify_coloring


def subsets(xs):
    xs=tuple(xs)
    return (frozenset(t) for r in range(len(xs)+1) for t in combinations(xs,r))


def list_union(L,S):
    return frozenset(c for i in S for c in L[i])


def hall_controls(ck):
    # Independent exhaustive assignment oracle, with every possible hole.
    for k in range(1,4):
        colors=tuple(range(k)); pool=tuple(subsets(colors))
        for r in range(1,5):
            N=tuple(range(r)); sets=tuple(subsets(N))
            assignments=tuple(permutations(colors,r))
            for L in product(pool,repeat=r):
                full=any(all(c in L[i] for i,c in enumerate(a)) for a in assignments)
                bad=[S for S in sets if len(list_union(L,S))<len(S)]
                ck('hall_existence',full==(not bad))
                holes=[]
                for y in N:
                    J=tuple(i for i in N if i!=y)
                    f=next((a for a in permutations(colors,len(J)) if all(c in L[i] for i,c in zip(J,a))),None)
                    if f is None:continue
                    holes.append(y);f=dict(zip(J,f))
                    for S in sets:
                        U=list_union(L,S);im={f[i] for i in S if i!=y}
                        ck('one_hole_rows',len(im)==len(S-{y}) and im<=U)
                        if S in bad:ck('one_hole_deficient',y in S and len(U)+1==len(S))
                if bad and holes:
                    R=frozenset.intersection(*bad)
                    ck('least_obstructions',R in bad and all(R<=S for S in bad) and len(list_union(L,R))+1==len(R))
                    ck('hole_sets',set(holes)==R)
                    for A in bad:
                        for B in bad:
                            UA=list_union(L,A);UB=list_union(L,B)
                            UI=list_union(L,A&B);UU=list_union(L,A|B)
                            ck('submodular_rows',len(UI)+len(UU)<=len(UA)+len(UB))
                            ck('deficient_intersections',A&B in bad)


def components(e,col,a,b):
    # Independent edge-component construction by transitive closure on touching edges.
    todo={j for j,c in enumerate(col) if c in (a,b)}
    while todo:
        C={min(todo)}
        while True:
            verts={v for j in C for v in e[j]}
            more=C|{j for j in todo if verts.intersection(e[j])}
            if more==C:break
            C=more
        todo-=C
        yield C


def graph_controls(ck):
    for n in range(1,6):
        pairs=tuple(combinations(range(n),2)); shores=tuple(subsets(range(n)))
        for mask in range(1<<len(pairs)):
            e=tuple(p for j,p in enumerate(pairs) if mask>>j&1)
            d=degrees(n,e);k=max(1,max(d)); colors=set(range(k))
            ck('graphs',True)
            # R51: exact disjoint decomposition into low/cross/major edge sets.
            for A in shores:
                L=[p for p in e if set(p)<=A];C=[p for p in e if len(set(p)&A)==1];M=[p for p in e if not set(p)&A]
                dl=degrees(n,L);dc=degrees(n,C);dm=degrees(n,M)
                D=sum(d[v] for v in A);P=sum(d[v] for v in range(n) if v not in A);T=len(C)
                ck('joint_handshakes',D==2*len(L)+T and P==2*len(M)+T and D%2==P%2 and D+P==2*(len(L)+len(M)+T))
                for v in range(n):ck('degree_splits',d[v]==dl[v]+dc[v]+dm[v])
            col=checked_coloring(n,e,k)
            if col is not None:
                sizes=[col.count(a) for a in range(k)];exp=[n-2*s for s in sizes]
                ck('exposure_mass',sum(exp)==sum(k-z for z in d))
                if max(sizes)-min(sizes)<=1:
                    q,r=divmod(len(e),k)
                    ck('balanced_quotas',sizes.count(q)==k-r and sizes.count(q+1)==r)
                    if n%2==0 and sum(exp)<=2*k:
                        ck('even_pair_quotas',all(s in (0,2) for s in exp) and exp.count(2)==sum(exp)//2)
            for uv in e:
                H=tuple(p for p in e if p!=uv);c=checked_coloring(n,H,k)
                if c is None:continue
                u,v=uv;missing=[colors-{a for p,a in zip(H,c) if x in p} for x in range(n)]
                ck('deletion_colorings',True)
                linked=True
                for a,b in product(sorted(missing[u]),sorted(missing[v])):
                    if a==b:
                        linked=False
                        lift=dict(zip(H,c));lift[uv]=a
                        ck('direct_lifts',verify_coloring(n,e,k,tuple(lift[p] for p in e)))
                        continue
                    comps=tuple(components(H,c,a,b))
                    U=next((C for C in comps if any(u in H[j] for j in C)),set())
                    if not any(v in H[j] for j in U):
                        linked=False
                        nxt=tuple(b if j in U and z==a else a if j in U and z==b else z for j,z in enumerate(c))
                        lift=dict(zip(H,nxt));lift[uv]=b
                        ck('separated_component_lifts',verify_coloring(n,e,k,tuple(lift[p] for p in e)))
                for a,b in combinations(range(k),2):
                    for C in components(H,c,a,b):
                        ck('component_boundary',all(c[j] not in (a,b) for i in C for j in range(len(H)) if j not in C and set(H[i])&set(H[j])))
                        nxt=tuple(b if j in C and z==a else a if j in C and z==b else z for j,z in enumerate(c))
                        ck('component_swaps',verify_coloring(n,H,k,nxt))
                if linked:
                    for X in shores:
                        if (u in X)==(v in X):continue
                        cross=[sum(z==i and len(set(p)&X)==1 for p,z in zip(H,c)) for i in range(k)]
                        for i in range(k):
                            covered=sum(i not in missing[x] for x in X)
                            ck('cut_parity',cross[i]%2==covered%2)
                        A=missing[u];B=missing[v]
                        ck('linked_palette',all(cross[i]>0 for i in A) or all(cross[i]>0 for i in B))
                        bound=sum(z%2 for z in cross)+2*min(sum(cross[i]%2==0 for i in A),sum(cross[i]%2==0 for i in B))
                        ck('simultaneous_cut',sum(cross)>=bound)
                # R56: actual fixed-exterior star injections and their Hall obstructions.
                for x in uv:
                    N=tuple(w if z==x else z for z,w in e if x in (z,w))
                    ext={p:a for p,a in zip(H,c) if x not in p}; L=[colors-{a for p,a in ext.items() if w in p} for w in N]
                    bad=[S for S in subsets(range(len(N))) if len(list_union(L,S))<len(S)]
                    count=0
                    for a in permutations(range(k),len(N)):
                        valid=all(z in L[i] for i,z in enumerate(a))
                        lift=dict(ext);lift.update({tuple(sorted((x,w))):z for w,z in zip(N,a)})
                        proper=verify_coloring(n,e,k,tuple(lift[p] for p in e))
                        ck('star_injection_rows',proper==valid)
                        count+=proper
                    ck('fixed_star_hall',bool(count)==(not bad))
                    if not count:
                        R=frozenset.intersection(*bad);U=list_union(L,R);p=k-len(U)
                        ck('graph_star_obstructions',R in bad and len(U)+1==len(R))
                        for i in R:
                            ck('star_degree_budget',len(L[i])+d[N[i]]==k+1 and d[N[i]]+len(R)>=k+2)
                        for S in subsets(N[i] for i in R):
                            if len(S)%2:
                                cut=sum(len(set(edge)&S)==1 for edge in ext)
                                ck('star_odd_cut',cut>=p)


def run():
    stats={key:0 for key in ('graphs','joint_handshakes','degree_splits','exposure_mass','balanced_quotas','even_pair_quotas','deletion_colorings','direct_lifts','separated_component_lifts','component_boundary','component_swaps','cut_parity','linked_palette','simultaneous_cut','star_injection_rows','fixed_star_hall','graph_star_obstructions','star_degree_budget','star_odd_cut','hall_existence','one_hole_rows','one_hole_deficient','least_obstructions','hole_sets','submodular_rows','deficient_intersections','quota_arithmetic','positive_even_rows')}
    def ck(key,ok):
        check(ok,'R57 '+key);stats[key]+=1
    for k in range(1,13):
        for q in range(10):
            for b in range(k+1):
                a=k-b;m=a*q+b*(q+1)
                if b<k:ck('quota_arithmetic',divmod(m,k)==(q,b))
    for c in range(1,101):
        if c%2==0:ck('positive_even_rows',c>=2)
    hall_controls(ck)
    graph_controls(ck)
    return stats

if __name__=='__main__':
    import json
    print(json.dumps(run(),sort_keys=True),flush=True)
