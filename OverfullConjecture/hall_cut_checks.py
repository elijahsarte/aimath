"""R60: partial quintic incidence-orbit coverage and paired Hall exposures."""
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
SELECTED=((0,0,1,1,1,2,4,6,6),)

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
        out.append(row);print('[R60 PARTIAL TWELVE]',json.dumps(row),flush=True)
    return out







from hall_tree_checks import trees, assign_exposures
from collections import Counter
from oddset_checks import matchings

@lru_cache(maxsize=128)
def matching_rows(n,F):
    """All matchings, with endpoint masks; independent vertex recursion oracle."""
    index={e:i for i,e in enumerate(F)};adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(F):adj[u].append((v,1<<j));adj[v].append((u,1<<j))
    @lru_cache(None)
    def rec(S):
        if not S:return ((0,0),)
        u=S.bit_length()-1;rest=S^(1<<u);out=list(rec(rest))
        for v,b in adj[u]:
            if rest>>v&1:
                out.extend((m|b,V|(1<<u)|(1<<v)) for m,V in rec(rest^(1<<v)))
        return tuple(out)
    rows=rec((1<<n)-1)
    oracle={(sum(1<<index[e] for e in M),sum(1<<v for e in M for v in e)) for M in matchings(n,F)}
    check(len(rows)==len(oracle) and set(rows)==oracle,'independent exterior matching enumeration')
    return rows

def count_sum(domains,target):
    reach=1
    for D in domains:
        nxt=0
        for t in D:nxt|=reach<<t
        reach=nxt
    return bool(reach>>target&1)

def tree_cut(n,F,k,x,R,N,d,E,stats,actual=None):
    """Fixed tree, full color-matching domains, independent exact cut sums.
    Actual optional tuple of (R exposure mask, edge mask) witnesses.
    """
    r=len(R);B=sum(1<<v for v in R);V=((1<<n)-1)^(1<<x)
    outside=tuple(v for v in range(n) if V>>v&1 and not B>>v&1)
    caps=tuple(k-d[v]+(v in N) for v in outside);T=sum(caps)
    mandatory=sum(1<<v for v,a in zip(outside,caps) if not a)
    parity=(n-1)%2;maxouter=T-(k-1)*parity
    slots=(0,)*(k-r+1)+tuple((1<<R[i])|(1<<R[j]) for i,j in E)
    domains={}
    for P in sorted(set(slots)):
        rows=[]
        for m,W in matching_rows(n,F):
            if B&~W!=P or mandatory&~W:continue
            O=V&~B&~W
            if O.bit_count()>maxouter:continue
            rows.append((m,O))
        domains[P]=tuple(rows);stats['matching_domains']+=1;stats['matching_options']+=len(rows)
        if not rows:return 0
    if actual is not None:
        check(Counter(p for p,m in actual)==Counter(slots),'actual tree slots')
        for p,m in actual:check(any(z==m for z,o in domains[p]),'actual matching not in domain')
    if parity and T==k:
        rows=tuple(tuple(j for j,v in enumerate(outside) if any(O==1<<v for m,O in domains[p])) for p in slots)
        stats['quota_tests']+=1
        if not assign_exposures(rows,caps):return 0
    stats['domain_survivors']+=1
    # Each actual color contributes one matching. Uncovered or doubly forced edges are impossible.
    allowed=0;forced=0;full=(1<<len(F))-1
    for p in slots:
        common=full
        for m,O in domains[p]:allowed|=m;common&=m
        if common&forced:return 1
        forced|=common
    if allowed!=full:return 1
    stats['edge_survivors']+=1
    # All cuts, with the least exterior vertex fixed on the other shore.
    pivot=V&-V;rest=V^pivot;A=rest
    while True:
        cut=sum(1<<j for j,(u,v) in enumerate(F) if bool(A>>u&1)!=bool(A>>v&1));target=cut.bit_count()
        groups={p:{(m&cut).bit_count() for m,O in dom} for p,dom in domains.items()}
        # Tree identity for cuts contained in R, or complementary representatives.
        S=A if not A&~B else V^A
        if not S&~B:
            t=sum(bool(S>>R[i]&1)!=bool(S>>R[j]&1) for i,j in E)
            lower=t if S.bit_count()%2==0 else k-t
            check(lower==sum((S.bit_count()-(S&p).bit_count())%2 for p in slots),'tree cut parity identity')
            stats['tree_parity_rows']+=1
        D=tuple(groups[p] for p in slots)
        ans=count_sum(D,target);reach={0}
        for z in D:reach={a+b for a in reach for b in z}
        check(ans==(target in reach),'independent cut sum convolution')
        stats['cut_rows']+=1
        if actual is not None:
            check(sum((m&cut).bit_count() for p,m in actual)==target and ans,'actual cut witness')
        if not ans:return 2
        if not A:break
        A=(A-1)&rest
    stats['cut_survivors']+=1
    return 3

def necessary(n,e,k,x,y,d,adj,stats):
    N=tuple(v for v in range(n) if adj[x]>>v&1);D=sum(k-v for v in d);a=k-d[x];F=tuple(z for z in e if x not in z)
    stages=[False]*2;rest=tuple(v for v in N if v!=y)
    for m in range(1<<len(rest)):
        R=tuple(sorted((y,)+tuple(v for i,v in enumerate(rest) if m>>i&1)));r=len(R)
        if r<2:continue
        L=tuple(k-d[v]+1 for v in R);mass=sum(L)
        if max(L)>r-1 or mass%2 or mass<2*(r-1) or mass>(r-1)*(r-r%2):continue
        B=sum(1<<v for v in R);cut=sum((adj[v]&~(B|(1<<x))).bit_count() for v in R)
        if (r%2 and cut<k) or (not r%2 and cut%2):continue
        O=[k-d[v]+(v in N) for v in range(n) if v!=x and v not in R];T=D-a-mass+d[x]
        check(T==sum(O),'outside budget')
        if n%2==0:
            if T<k:continue
        elif T%2 or T<2*max(O,default=0):continue
        # Preserve R59; non-minimum-mass cases are not restricted further.
        if mass!=2*(r-1):stages=[True,True];continue
        if n%2==0 and T==k:
            from hall_tree_checks import tree_exposure
            if not tree_exposure(n,k,x,R,N,d,adj,Counter()):continue
        stages[0]=True;stats['min_sets']+=1
        for E in trees(L):
            stats['trees_tested']+=1
            stage=tree_cut(n,F,k,x,R,N,d,E,stats)
            stats['tree_result_'+str(stage)]+=1
            if stage==3:stages[1]=True;break
    return stages

def graph_controls():
    stats=Counter()
    def inspect(n,e,boundary=False):
        d=degrees(n,e);k=max(d,default=0)
        if not k or not all(d) or not connected_support(n,e,d):return
        stats['graphs']+=1
        if not val(n,e,d,k):return
        stats['val_graphs']+=1
        c=checked_coloring(n,e,k);critical=c is None and all(checked_coloring(n,e[:j]+e[j+1:],k) is not None for j in range(len(e)))
        stats['critical' if critical else ('ordinary' if c is not None else 'noncritical_class2')]+=1
        adj=tuple(sum(1<<w for u,v in e for z,w in ((u,v),(v,u)) if z==i) for i in range(n))
        ok=[True,True]
        for a,b in e:
            for x,y in ((a,b),(b,a)):
                stats['orientations']+=1
                ans=necessary(n,e,k,x,y,d,adj,stats)
                for i,key in enumerate(('old','new')):ok[i]&=ans[i];stats[key+'_orientations']+=ans[i]
        for i,key in enumerate(('old','new')):stats[key+'_graphs']+=ok[i]
        check(not critical or all(ok),'cut screen rejected actual critical graph')
        if critical:stats['critical_preserved']+=1
        if boundary:check(critical,'boundary not critical');stats['boundary']+=1
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(2,9):
        pairs=tuple(combinations(range(n),2));masks=data[str(n)] if n<8 else json.loads((ROOT/'results/order8_candidates.json').read_text())
        for bits in masks[::(1 if n<8 else 16)]:inspect(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    from strip_checks import make_core
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:inspect(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))),True)
    print('[R60 GRAPH HALL CUT]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

from star_rematch_checks import outside_star,lists_for,hole_closure
from kempe_closure_checks import start_partition
from paired_hall_checks import vertices_of,component
def actual_controls():
    stats=Counter()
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
                # Remove original isolated vertices, preserving exterior edge ordering.
                trans={v:i for i,v in enumerate(sorted(support))}; FF=tuple((trans[u],trans[v]) for u,v in F)
                RR=tuple(trans[v] for v in V);NN=tuple(trans[v] for v in N);dd=[d[v] for v in sorted(support)]
                actual=tuple((sum(1<<trans[v] for v in missing[c]),out[c]) for c in range(k))
                check(tree_cut(len(support),FF,k,trans[x],RR,NN,dd,E,stats,actual)==3,'actual minimum-mass tree failed matching-cut screen')
                stats['actual_tree_verified']+=1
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
    print('[R60 ACTUAL HALL CUT]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)


def targeted_controls():
    # This non-VAL example demonstrates a strict improvement over R59 at an orientation.
    n=6;e=((0,1),(1,4),(1,5),(2,3),(2,4),(2,5),(4,5));x,y=1,4;d=degrees(n,e);k=max(d)
    adj=tuple(sum(1<<w for u,v in e for z,w in ((u,v),(v,u)) if z==i) for i in range(n));stats=Counter()
    from hall_tree_checks import necessary_sets
    check(necessary_sets(n,e,k,x,y,d,adj,Counter())==[True,True,True],'target R59 baseline')
    check(necessary(n,e,k,x,y,d,adj,stats)==[True,False],'target R60 strict obstruction')
    # Exact crossing-count feasibility is not just an interval test. Independent product oracle.
    abstract=Counter()
    options=tuple(tuple(i for i in range(5) if b>>i&1) for b in range(1,32))
    for a,b in product(options,repeat=2):
        sums={x+y for x in a for y in b}
        for t in range(9):
            ans=count_sum((a,b),t);check(ans==(t in sums),'abstract cut sum')
            abstract['cases']+=1;abstract['positive']+=ans;abstract['interval_gap']+=not ans and min(sums)<=t<=max(sums)
    return dict(target=dict(stats),abstract=dict(abstract))

def run():return dict(partial=partial_twelve(),graph=graph_controls(),actual=actual_controls(),targeted=targeted_controls())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
