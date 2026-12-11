"""R59: partial quintic incidence-orbit coverage and paired Hall exposures."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from critical_checks import ROOT,check,degrees,checked_coloring,connected_support
from overfull_checks import overfull_witness,verify_coloring
from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
from quartic_profile_checks import multiplicity,val
from strip_checks import degree_count,degree_graphs
from quintic_orbit_checks import perms,image,nested_budget,fast_color
from balanced_factor_checks import balanced_factor
TARGET=(3,3,3)
# Complete low-permutation orbits, not individual configurations.
SELECTED=((0,0,0,1,2,3,4,5,6),)

def partial_twelve():
    n=12;out=[]
    for ds,c,caps in profiles(5,n):
        if ds != TARGET:continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            independent=ordered_count(ds,c,target)
            from math import factorial,prod
            from collections import Counter
            row['total_ordered']=independent
            all_masks=set(incidence(ds,c,target))
            selected={tuple(sorted(image(x,p) for x in m)) for m in SELECTED for p in perms(ds)}
            check(selected<=all_masks and not low,'partial incidence cover invalid')
            masks_all=selected;row['incidences']+=len(masks_all)
            row['total_incidences']=len(all_masks)
            row['total_graphs']=sum(degree_count(tuple(sorted(5-x.bit_count() for x in m))) for m in all_masks)
            row['selected']=[list(m) for m in SELECTED]
            row['ordered']+=sum(multiplicity(m) for m in masks_all)
            row['independent_ordered']+=sum(factorial(c)//prod(factorial(v) for v in Counter(m).values()) for m in masks_all)
            row['independent_labeled']+=sum(multiplicity(m)*degree_count(tuple(sorted(5-x.bit_count() for x in m))) for m in masks_all)
            if not nested_budget(5,ds,c,target):
                check(not masks_all,'nested budget excluded incidence');row['nested_excluded']+=1;continue
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low));maps=tuple(tuple(image(m,p) for m in range(1<<r)) for p in autos)
            todo=set(masks_all)
            for m in sorted(masks_all):
                if m not in todo:continue
                orb={tuple(sorted(p[x] for x in m)) for p in maps}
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
        out.append(row);print('[R59 PARTIAL TWELVE]',json.dumps(row),flush=True)
    return out







from star_rematch_checks import outside_star,lists_for,hole_closure,hall_bad
from kempe_closure_checks import start_partition
from paired_hall_checks import vertices_of,component
from collections import Counter

@lru_cache(None)
def trees(ds):
    # A simple tree of prescribed labeled degrees, enumerated independently
    # by degree-graph recursion and tested for connectedness.
    r=len(ds)
    if r<2 or min(ds)<1 or sum(ds)!=2*(r-1):return ()
    return tuple(tuple(E) for E in degree_graphs(ds) if connected_support(r,E,list(ds)))

def pm_oracle(adj,S):
    if not S:return True
    if S.bit_count()%2:return False
    u=(S&-S).bit_length()-1;rem=S^(1<<u);a=adj[u]&rem
    while a:
        b=a&-a;a^=b
        if pm_oracle(adj,rem^b):return True
    return False

def assign_exposures(rows,caps):
    # Each color gets exactly one outside exposed vertex; multiplicities exact.
    @lru_cache(None)
    def go(i,left):
        if i==len(rows):return not any(left)
        return any(go(i+1,left[:j]+(left[j]-1,)+left[j+1:]) for j in rows[i] if left[j])
    return sum(caps)==len(rows) and go(0,tuple(caps))

def tree_exposure(n,k,x,R,N,d,adj,stats):
    # Only used at both equalities, for even order, no isolates.
    outside=tuple(v for v in range(n) if v!=x and v not in R)
    caps=tuple(k-d[v]+(v in N) for v in outside)
    check(sum(caps)==k,'outside mass equality')
    allv=((1<<n)-1)^(1<<x)
    @lru_cache(None)
    def pm(S):
        if not S:return True
        if S.bit_count()%2:return False
        u=min((i for i in range(n) if S>>i&1),key=lambda i:(adj[i]&S).bit_count())
        rest=S^(1<<u);a=adj[u]&rest
        while a:
            b=a&-a;a^=b
            if pm(rest^b):return True
        return False
    def choices(P):
        row=[]
        for j,v in enumerate(outside):
            if not caps[j]:continue
            S=allv^P^(1<<v);ans=pm(S)
            check(ans==pm_oracle(adj,S),'independent perfect matching mismatch')
            stats['matching_checks']+=1
            if ans:row.append(j)
        return tuple(row)
    r=len(R);zero=choices(0);ds=tuple(k-d[v]+1 for v in R)
    for E in trees(ds):
        stats['tree_candidates']+=1
        rows=[zero]*(k-r+1)+[choices((1<<R[i])|(1<<R[j])) for i,j in E]
        ans=assign_exposures(tuple(sorted(rows,key=len)),caps)
        # Independent copy-clone bipartite augmenting-path matcher.
        clones=[v for v,c in enumerate(caps) for _ in range(c)];owner={}
        def augment(i,seen):
            for j,v in enumerate(clones):
                if v not in rows[i] or j in seen:continue
                seen.add(j)
                if j not in owner or augment(owner[j],seen):owner[j]=i;return True
            return False
        oracle=all(augment(i,set()) for i in range(k));stats['assignment_checks']+=1
        check(ans==oracle,'tree exposure quota disagreement')
        if ans:return True
    return False

def necessary_sets(n,e,k,x,y,d,adj,stats):
    N=tuple(v for v in range(n) if adj[x]>>v&1);D=sum(k-v for v in d);a=k-d[x]
    stage=[False,False,False];rest=tuple(v for v in N if v!=y)
    for m in range(1<<len(rest)):
        R=tuple(sorted((y,)+tuple(v for i,v in enumerate(rest) if m>>i&1)));r=len(R)
        if r<2:continue
        L=tuple(k-d[v]+1 for v in R);mass=sum(L)
        if max(L)>r-1 or mass%2 or mass<2*(r-1) or mass>(r-1)*(r-r%2):continue
        B=sum(1<<v for v in R);cut=sum((adj[v]&~(B|(1<<x))).bit_count() for v in R)
        if (r%2 and cut<k) or (not r%2 and cut%2):continue
        stage[0]=True;stats['paired_sets']+=1
        outside=[k-d[v]+(v in N) for v in range(n) if v!=x and v not in R]
        T=D-a-(mass-r)+d[x]-r
        check(T==sum(outside),'outside deficiency identity')
        if n%2==0:
            if T<k:continue
        elif T%2 or T<2*max(outside,default=0):continue
        stage[1]=True;stats['budget_sets']+=1
        if n%2==0 and T==k and mass==2*(r-1):
            stats['tight_sets']+=1
            if not tree_exposure(n,k,x,R,N,d,adj,stats):continue
        stage[2]=True;stats['tree_sets']+=1
    return stage

def graph_controls():
    stats=dict(graphs=0,val_graphs=0,critical=0,ordinary=0,noncritical_class2=0,orientations=0,paired_sets=0,budget_sets=0,tree_sets=0,tight_sets=0,tree_candidates=0,matching_checks=0,assignment_checks=0,paired_graphs=0,budget_graphs=0,tree_graphs=0,paired_orientations=0,budget_orientations=0,tree_orientations=0,critical_preserved=0,boundary=0)
    def inspect(n,e,boundary=False):
        d=degrees(n,e);k=max(d,default=0)
        if not k or not all(d) or not connected_support(n,e,d):return
        stats['graphs']+=1
        if not val(n,e,d,k):return
        stats['val_graphs']+=1
        c=checked_coloring(n,e,k);critical=c is None and all(checked_coloring(n,e[:j]+e[j+1:],k) is not None for j in range(len(e)))
        stats['critical' if critical else ('ordinary' if c is not None else 'noncritical_class2')]+=1
        adj=tuple(sum(1<<w for u,v in e for z,w in ((u,v),(v,u)) if z==i) for i in range(n))
        ok=[True]*3
        for a,b in e:
            for x,y in ((a,b),(b,a)):
                stats['orientations']+=1
                ans=necessary_sets(n,e,k,x,y,d,adj,stats)
                for i,key in enumerate(('paired','budget','tree')):ok[i]&=ans[i];stats[key+'_orientations']+=ans[i]
        for i,key in enumerate(('paired','budget','tree')):stats[key+'_graphs']+=ok[i]
        check(not critical or all(ok),'graph-only criticality obstruction rejected actual critical graph')
        if critical:stats['critical_preserved']+=1
        if boundary:check(critical,'boundary not critical');stats['boundary']+=1
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(2,9):
        pairs=tuple(combinations(range(n),2));masks=data[str(n)] if n<8 else json.loads((ROOT/'results/order8_candidates.json').read_text())
        # Complete coverage through order seven; deterministic sample of order eight.
        for bits in masks[::(1 if n<8 else 16)]:inspect(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    from strip_checks import make_core
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:inspect(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))),True)
    print('[R59 GRAPH HALL]',json.dumps(stats),flush=True);return stats

def actual_controls():
    stats=dict(stars=0,closed=0,even=0,odd=0,tree=0,tree_rows=0,outer_tight=0,both_tight=0,outer_colors=0,critical=0,critical_closed=0)
    def inspect(n,e,k,f,critical):
        H=tuple(z for z in e if z!=f);state=start_partition(n,H,k,f)
        if state is None:check(not critical,'critical linked partition absent');return
        if critical:stats['critical']+=1
        for x in f:
            G,N,root,F,out,partial=outside_star(n,H,k,f,state,x);L=lists_for(n,F,k,out,N);R,free=hole_closure(L,partial,root);stats['stars']+=1
            if free:check(not critical,'critical direct extension');continue
            V=tuple(N[i] for i in range(len(N)) if R>>i&1);W=set(V);r=len(V);U=set().union(*(set(c for c in range(k) if L[i]>>c&1) for i in range(len(N)) if R>>i&1))
            used=[vertices_of(F,M) for M in out];missing=[W-v for v in used];unused=set(range(k))-set(partial)
            # R58 closure: every missing-alpha endpoint paired internally for every unused beta.
            closed=all(vertices_of(F,component(n,F,out[a]|out[b],v)) & (missing[a]-{v}) for a in U for b in unused for v in missing[a])
            if not closed:check(not critical,'critical escaping path');continue
            stats['closed']+=1;stats['critical_closed']+=critical
            # Remove isolated original vertices from the support, not just the star center.
            d=degrees(n,G);support={i for i,v in enumerate(d) if v};O=support-W-{x};D=sum(k-d[v] for v in support);a=k-d[x];mass=sum(map(len,missing));T=sum(k-d[v]+(v in N) for v in O)
            check(T==D-a-(mass-r)+d[x]-r,'outside identity');check(all(len(s)%2==0 for s in missing),'paired exposure parity')
            ext=[O-v for v in used];check(sum(map(len,ext))==T and all(len(s)%2==(len(support)-1)%2 for s in ext),'outside exposure count')
            stats['outer_colors']+=k
            if len(support)%2==0:
                stats['even']+=1;check(T>=k and D>=2*a+r+(mass-r),'even exterior deficiency budget')
                if T==k:stats['outer_tight']+=1;check(all(len(s)==1 for s in ext),'outside singleton equality')
            else:
                stats['odd']+=1;check(T%2==0 and T>=2*max((k-d[v]+(v in N) for v in O),default=0),'odd exterior pairing budget')
            if mass==2*(r-1):
                check(all(len(missing[c])==2 for c in U),'minimum exposure mass');E=tuple(sorted(tuple(sorted(V.index(v) for v in missing[c])) for c in U));ds=tuple(k-d[v]+1 for v in V)
                check(len(set(E))==r-1 and E in trees(ds),'minimum mass incidence tree');stats['tree']+=1
                for i in range(r):check(sum(i in ed for ed in E)==ds[i],'tree degree count');stats['tree_rows']+=1
                if len(support)%2==0 and T==k:
                    stats['both_tight']+=1
                    # Explicit coloring itself certifies the required exposure-quota assignment.
                    check(all(len(ext[c])==1 for c in range(k)),'tree outside equality')
    def graph(n,e):
        k=max(degrees(n,e),default=0)
        if not k:return
        c=checked_coloring(n,e,k);critical=c is None and all(checked_coloring(n,e[:j]+e[j+1:],k) is not None for j in range(len(e)))
        if c is not None or critical:
            for f in e:inspect(n,e,k,f,critical)
    for n in range(2,6):
        pairs=tuple(combinations(range(n),2))
        for bits in range(1<<len(pairs)):graph(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in (6,7):
        pairs=tuple(combinations(range(n),2))
        for bits in data[str(n)][::(1 if n==6 else 16)]:graph(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    from strip_checks import make_core
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:graph(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))))
    check(stats['critical_closed']==2*stats['critical'],'critical orientation coverage')
    print('[R59 ACTUAL HALL]',json.dumps(stats),flush=True);return stats

def abstract_controls():
    from math import factorial,prod
    stats=dict(degree_sequences=0,trees=0,quota_cases=0,quota_positive=0,quota_negative=0,targeted_graphs=0,targeted_matching_checks=0)
    for r in range(2,8):
        for S in combinations(range(2*r-3),r-1):
            b=(-1,)+S+(2*r-3,);ds=tuple(b[i+1]-b[i] for i in range(r))
            if sum(ds)!=2*(r-1):continue
            actual=trees(ds);expected=factorial(r-2)//prod(factorial(d-1) for d in ds)
            check(len(actual)==len(set(actual))==expected,'Prufer degree sequence count')
            stats['degree_sequences']+=1;stats['trees']+=len(actual)
    for masks in product(range(8),repeat=3):
        rows=tuple(tuple(i for i in range(3) if m>>i&1) for m in masks)
        for caps in product(range(4),repeat=3):
            if sum(caps)!=3:continue
            ans=assign_exposures(rows,caps)
            oracle=any(tuple(a.count(i) for i in range(3))==caps for a in product(*rows))
            check(ans==oracle,'abstract quota oracle mismatch');stats['quota_cases']+=1;stats['quota_positive' if ans else 'quota_negative']+=1
    n=6;e=((0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4));k=3;d=degrees(n,e)
    adj=tuple(sum(1<<w for u,v in e for z,w in ((u,v),(v,u)) if z==i) for i in range(n));local=Counter()
    check(necessary_sets(n,e,k,3,1,d,adj,local)==[True,True,False],'targeted tree quota obstruction lost')
    stats['targeted_graphs']=1;stats['targeted_matching_checks']=local['matching_checks']
    print('[R59 ABSTRACT HALL]',json.dumps(stats),flush=True);return stats

def run():return dict(partial=partial_twelve(),graph=graph_controls(),actual=actual_controls(),abstract=abstract_controls())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
