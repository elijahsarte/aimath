"""R52: balanced matching recursion and efficient quintic orbit traversal."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from critical_checks import ROOT,check,degrees,checked_coloring,connected_support
from overfull_checks import overfull_witness,verify_coloring
from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
from quartic_profile_checks import multiplicity,val
from strip_checks import degree_count,degree_graphs
from quintic_orbit_checks import perms,image,nested_budget,fast_color
NEW_TARGETS={(2,2,3)}

def order_twelve_new():
    n=12;out=[]
    for ds,c,caps in profiles(5,n):
        if ds not in NEW_TARGETS:continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            independent=ordered_count(ds,c,target);row['independent_ordered']+=independent
            masks_all=set(incidence(ds,c,target));row['incidences']+=len(masks_all)
            row['ordered']+=sum(multiplicity(m) for m in masks_all)
            row['independent_labeled']+=sum(multiplicity(m)*degree_count(tuple(sorted(5-x.bit_count() for x in m))) for m in masks_all)
            if not nested_budget(5,ds,c,target):
                check(not masks_all,'nested budget excluded incidence');row['nested_excluded']+=1;continue
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low));maps=tuple(tuple(image(m,p) for m in range(1<<r)) for p in autos)
            todo=set(masks_all)
            while todo:
                m=min(todo);orb={tuple(sorted(p[x] for x in m)) for p in maps}
                check(orb<=todo,'low orbit partition');todo-=orb;row['incidence_orbits']+=1
                mult=multiplicity(m);check(all(multiplicity(x)==mult for x in orb),'mask multiplicity')
                pairs=tuple(combinations(range(c),2));index={e:i for i,e in enumerate(pairs)}
                transforms=tuple(tuple(1<<index[tuple(sorted((p[u],p[v])))] for u,v in pairs) for p in perms(m))
                deg=tuple(5-x.bit_count() for x in m);graphs={sum(1<<index[e] for e in E) for E in degree_graphs(deg)}
                check(len(graphs)==degree_count(tuple(sorted(deg))),'major graph count')
                cross=tuple((i,r+j) for j,x in enumerate(m) for i in range(r) if x>>i&1)
                for bits in sorted(graphs):
                    if bits not in graphs:continue
                    ids=tuple(i for i in range(len(pairs)) if bits>>i&1)
                    orbit={sum(t[i] for i in ids) for t in transforms}
                    check(orbit<=graphs,'major orbit partition');graphs-=orbit
                    count=len(orb)*len(orbit);row['graphs']+=count;row['labeled']+=count*mult;row['graph_orbits']+=1
                    e=tuple(sorted(low+cross+tuple((pairs[i][0]+r,pairs[i][1]+r) for i in ids)))
                    d=degrees(n,e);check(d==list(ds)+[5]*c and val(n,e,d,5),'orbit graph invalid')
                    col=fast_color(n,e,5)
                    if col is not None:row['colorings']+=1;row['covered_colorable']+=count;continue
                    row['negative_checks']+=1
                    if not connected_support(n,e,d):row['covered_disconnected']+=count;continue
                    S=overfull_witness(n,e,5)
                    if S is None:
                        check(balanced_factor(n,e,5) is not None and checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 12: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[R52 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out





def balanced_sizes(n,e,k):
    """(exposure size, number of classes); from balanced matching sizes."""
    q,r=divmod(e,k)
    if q+(r>0)>n//2:return ()
    return tuple((s,a) for s,a in ((n-2*q,k-r),(n-2*q-2,r)) if a)


def exposure_options(n,edges,k,forbidden=None):
    """Each possible exposed set of a balanced class, with a matching witness."""
    a=tuple(k-d for d in degrees(n,edges))
    sizes=balanced_sizes(n,len(edges),k)
    if min(a,default=0)<0 or not sizes:return a,sizes,{}
    adj=[0]*n
    for u,v in edges:adj[u]|=1<<v;adj[v]|=1<<u
    @lru_cache(None)
    def pm(free):
        if not free:return ()
        v=min((i for i in range(n) if free>>i&1),key=lambda i:((adj[i]&free).bit_count(),i))
        for w in range(n):
            if adj[v]&free&(1<<w):
                tail=pm(free^(1<<v)^(1<<w))
                if tail is not None:return ((min(v,w),max(v,w)),)+tail
        return None
    low=[i for i,x in enumerate(a) if x];full=(1<<n)-1
    ans={}
    for s,quota in sizes:
        for S in combinations(low,s):
            if forbidden is not None and all(v in S for v in forbidden):continue
            mask=sum(1<<i for i in S);M=pm(full^mask)
            if M is not None:
                check(len(M)*2==n-s and len({v for e in M for v in e})==n-s and all(e in edges for e in M),'invalid exposure matching')
                ans[mask]=M
    return a,sizes,ans


def exposure_cover(a,sizes,opts):
    """Exact integer relaxed exposure cover. No edge-disjointness asserted."""
    if min(a,default=0)<0 or not sizes:return None
    masks=tuple(sorted(opts));slots=tuple(s for s,_ in sizes);quota=tuple(q for _,q in sizes)
    options=tuple((m,slots.index(m.bit_count())) for m in masks)
    @lru_cache(None)
    def go(left,Q):
        if sum(left)!=sum(s*q for s,q in zip(slots,Q)) or max(left,default=0)>sum(Q):return None
        if not sum(Q):return () if not any(left) else None
        if not any(left):return (0,)*sum(Q) if 0 in masks and all(s==0 or q==0 for s,q in zip(slots,Q)) else None
        active=sum(1<<i for i,x in enumerate(left) if x)
        choices=[(m,t) for m,t in options if m and Q[t] and m&active==m]
        v=min((i for i,x in enumerate(left) if x),key=lambda i:(sum(bool(m>>i&1) for m,t in choices),-left[i],i))
        for m,t in choices:
            if not m>>v&1:continue
            nq=list(Q);nq[t]-=1
            tail=go(tuple(x-(m>>i&1) for i,x in enumerate(left)),tuple(nq))
            if tail is not None:return (m,)+tail
        return None
    return go(tuple(a),quota)


def subset_bound(a,sizes,opts):
    """Necessary subset capacity; independent of the integer cover search."""
    if min(a,default=0)<0 or not sizes:return False
    groups=[(tuple(m for m in opts if m.bit_count()==s),q) for s,q in sizes]
    if any(not g for g,q in groups if q):return False
    for A in range(1<<len(a)):
        if sum(x for i,x in enumerate(a) if A>>i&1)>sum(q*max((A&m).bit_count() for m in g) for g,q in groups):return False
    return True


def balanced_factor(n,edges,k):
    """Complete recursive factorization, using balancing at each residual."""
    e=tuple(edges);full=(1<<n)-1
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(e):adj[u].append((v,1<<j));adj[v].append((u,1<<j))
    @lru_cache(None)
    def solve(bits,p):
        if not bits:return ()
        if not p:return None
        d=tuple(sum(bool(bits&b) for w,b in a) for a in adj)
        sizes=balanced_sizes(n,bits.bit_count(),p)
        if max(d,default=0)>p or not sizes:return None
        low=tuple(i for i,x in enumerate(d) if x<p)
        v=min(low,key=lambda i:(d[i],i)) if low else None
        def matches(free,M):
            if not free:yield M;return
            u=min((i for i in range(n) if free>>i&1),key=lambda i:(sum(bool(free>>w&1 and bits&b) for w,b in adj[i]),i))
            for w,b in adj[u]:
                if free>>w&1 and bits&b:yield from matches(free^(1<<u)^(1<<w),M|b)
        for s,q in sizes:
            if v is None and s:continue
            if v is not None and not s:continue
            for S in combinations(low,s):
                if v is not None and v not in S:continue
                for M in matches(full^sum(1<<i for i in S),0):
                    tail=solve(bits^M,p-1)
                    if tail is not None:return (M,)+tail
        return None
    masks=solve((1<<len(e))-1,k)
    if masks is None:return None
    col=tuple(next(i for i,m in enumerate(masks) if m>>j&1) for j in range(len(e)))
    check(verify_coloring(n,e,k,col),'balanced factorization witness')
    return col


def direct_options(n,e,k,forbidden):
    # Independent enumerate all matching edge subsets, not vertex-deletion PM.
    sizes=balanced_sizes(n,len(e),k);ss={s for s,q in sizes};full=(1<<n)-1
    a=tuple(k-d for d in degrees(n,e));ans=set()
    if min(a,default=0)<0:return ans
    def go(i,used):
        if i==len(e):
            S=full^used
            if S.bit_count() in ss and all(a[v] for v in range(n) if S>>v&1) and (forbidden is None or not all(S>>v&1 for v in forbidden)):ans.add(S)
            return
        go(i+1,used);u,v=e[i];m=(1<<u)|(1<<v)
        if not used&m:go(i+1,used|m)
    go(0,0);return ans


def direct_cover(a,sizes,opts):
    # Independent enumerate multisets per size and compare row sums.
    if min(a,default=0)<0 or not sizes:return False
    groups=[combinations_with_replacement(sorted(m for m in opts if m.bit_count()==s),q) for s,q in sizes]
    return any(tuple(sum(m>>i&1 for g in groupset for m in g) for i in range(len(a)))==a for groupset in product(*groups))


def run_exposures():
    from balanced_completion_checks import balance,fresh
    from strip_checks import make_core
    stats=dict(graphs=0,colors=0,noncolorable=0,relaxed=0,relaxation_false_positive=0,subset_only=0,option_checks=0,cover_checks=0,critical_graphs=0,critical_deletions=0,critical_relaxed=0,critical_option_checks=0,critical_cover_checks=0,boundary_critical=0,boundary_relaxation_accepts=0,critical_endpoint_disjoint=0,balanced_swaps=0,pair_graph_checks=0,ordinary_deletions=0,endpoint_relaxation_rejects=0)
    def inspect(n,e,k,forbidden=None,c=None,independent=True):
        a,sizes,opts=exposure_options(n,e,k,forbidden);got=exposure_cover(a,sizes,opts)
        coarse=subset_bound(a,sizes,opts)
        if independent:
            check(set(opts)==direct_options(n,e,k,forbidden),'independent exposed sets');check((got is not None)==direct_cover(a,sizes,opts),'independent cover')
            stats['critical_option_checks' if forbidden else 'option_checks']+=1
            stats['critical_cover_checks' if forbidden else 'cover_checks']+=1
        if n%2==0 and sizes and min(a,default=0)>=0 and sum(a)<=2*k:
            pairset={tuple(i for i in range(n) if m>>i&1) for m in opts if m.bit_count()==2}
            pair_ok=clone_pair_feasible(a,pairset) and (sum(a)==2*k or 0 in opts)
            check(pair_ok==(got is not None),'actual pair clone equivalence');stats['pair_graph_checks']+=1
        if got is not None:
            check(coarse and len(got)==k and all(m in opts for m in got) and tuple(sum(m>>i&1 for m in got) for i in range(n))==a,'invalid relaxed cover')
            check(all(sum(m.bit_count()==s for m in got)==q for s,q in sizes),'quota mismatch')
        if c is not None:
            row=fresh(n);_,missing,ms=balance(n,e,k,c,row);stats['balanced_swaps']+=row['swaps']
            actual=tuple(sum(1<<i for i in range(n) if j in missing[i]) for j in range(k))
            if forbidden is None or all(not all(m>>v&1 for v in forbidden) for m in actual):
                check(got is not None and all(m in opts for m in actual),'balanced coloring missing from relaxation')
            elif forbidden is not None:check(False,'critical endpoints share missing color')
        return got is not None,coarse
    for n in range(1,6):
        pairs=tuple(combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            e=tuple(f for i,f in enumerate(pairs) if bits>>i&1);d=degrees(n,e);base=max(d)
            for k in sorted({max(1,base),max(1,base+1)}):
                c=checked_coloring(n,e,k);new=balanced_factor(n,e,k)
                check((c is None)==(new is None),'exact balanced factor disagreement')
                ok,coarse=inspect(n,e,k,c=c);stats['graphs']+=1;stats['colors' if c is not None else 'noncolorable']+=1;stats['relaxed']+=ok;stats['relaxation_false_positive']+=ok and c is None;stats['subset_only']+=coarse and not ok
            if base and checked_coloring(n,e,base) is None:
                deletions=[(f,e[:j]+e[j+1:],checked_coloring(n,e[:j]+e[j+1:],base)) for j,f in enumerate(e)]
                if all(c is not None for f,H,c in deletions):
                    stats['critical_graphs']+=1
                    for f,H,c in deletions:
                        ok,_=inspect(n,H,base,f,c);check(ok,'critical deletion rejected');stats['critical_deletions']+=1;stats['critical_relaxed']+=ok;stats['critical_endpoint_disjoint']+=1
            # Negative controls: for every edge of a colorable graph, a failed
            # endpoint-disjoint relaxation rules out criticality, not colorability.
            if base and checked_coloring(n,e,base) is not None:
                for j,f in enumerate(e):
                    ok,_=inspect(n,e[:j]+e[j+1:],base,f);stats['ordinary_deletions']+=1;stats['endpoint_relaxation_rejects']+=not ok
    rows=json.loads((ROOT/'results/R29.json').read_text(encoding='utf-8'))['catalog']
    for row in rows:
        n=row['n']
        for pat in row['patterns']:
            e=make_core(n,tuple(tuple(x) for x in pat['direct']));check(checked_coloring(n,e,3) is None,'boundary not class two')
            check(balanced_factor(n,e,3) is None,'boundary falsely colored');stats['boundary_critical']+=1
            ok,_=inspect(n,e,3);stats['boundary_relaxation_accepts']+=ok
            for j,f in enumerate(e):
                H=e[:j]+e[j+1:];c=checked_coloring(n,H,3);check(c is not None,'boundary not critical')
                ok,_=inspect(n,H,3,f,c,independent=True);check(ok,'boundary critical deletion rejected');stats['critical_deletions']+=1;stats['critical_relaxed']+=ok;stats['critical_endpoint_disjoint']+=1
    return stats


def clone_pair_feasible(a,pairs):
    """Independent exact matching test on the deficiency-clone graph."""
    owners=tuple(i for i,x in enumerate(a) for _ in range(x));n=len(owners)
    adj=tuple(sum(1<<j for j,v in enumerate(owners) if tuple(sorted((u,v))) in pairs) for u in owners)
    @lru_cache(None)
    def pm(free):
        if not free:return True
        v=(free&-free).bit_length()-1
        return any(pm(free^(1<<v)^(1<<w)) for w in range(n) if adj[v]&free&(1<<w))
    return n%2==0 and pm((1<<n)-1)


def pair_component_bound(a,pairs):
    # Each connected component must contain an even total deficiency.
    # For a bipartite component, its two shores must have equal demands.
    unseen={i for i,x in enumerate(a) if x};nbr={v:{w for w in unseen if tuple(sorted((v,w))) in pairs} for v in unseen}
    while unseen:
        root=min(unseen);side={root:0};todo=[root];bip=True
        while todo:
            u=todo.pop()
            for v in nbr[u]:
                if v not in side:side[v]=1-side[u];todo.append(v)
                elif side[v]==side[u]:bip=False
        unseen-=side.keys()
        if sum(a[v] for v in side)%2:return False
        if bip and sum(a[v]*(1-2*t) for v,t in side.items()):return False
    return True


def pair_oracle():
    out=dict(instances=0,feasible=0,subset_pass=0,component_pass=0,subset_false_positive=0,component_extra_exclusion=0,combined_pass=0,combined_false_positive=0)
    def test(a,pairs):
        q=sum(a)//2;sizes=((2,q),);opts={sum(1<<v for v in e):() for e in pairs if all(a[v] for v in e)}
        ok=exposure_cover(a,sizes,opts) is not None
        check(ok==clone_pair_feasible(a,pairs)==direct_cover(a,sizes,opts),'pair clone equivalence')
        coarse=subset_bound(a,sizes,opts);comp=pair_component_bound(a,pairs)
        check(not ok or (coarse and comp),'invalid pair necessary conditions')
        out['instances']+=1;out['feasible']+=ok;out['subset_pass']+=coarse;out['component_pass']+=comp
        out['subset_false_positive']+=coarse and not ok;out['component_extra_exclusion']+=coarse and not comp
        out['combined_pass']+=coarse and comp;out['combined_false_positive']+=coarse and comp and not ok
    for r in range(2,5):
        edges=tuple(combinations(range(r),2))
        for bits in range(1<<len(edges)):
            pairs={e for j,e in enumerate(edges) if bits>>j&1}
            for a in product(range(3),repeat=r):
                if sum(a) and sum(a)%2==0:test(a,pairs)
    # Both odd triangle components satisfy all subset bounds but no integral pair cover exists.
    a=(1,)*6;pairs=set(combinations(range(3),2))|set(combinations(range(3,6),2))
    opts={sum(1<<v for v in e):() for e in pairs}
    check(subset_bound(a,((2,3),),opts) and not pair_component_bound(a,pairs),'odd component control')
    test(a,pairs)
    return out


def run():return dict(twelve=order_twelve_new(),exposure=run_exposures(),pairs=pair_oracle())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
