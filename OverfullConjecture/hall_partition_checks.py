"""R61: partial quintic incidence-orbit coverage and paired Hall exposures."""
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
SELECTED=((0,0,0,1,1,2,5,6,6),)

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
        out.append(row);print('[R61 PARTIAL TWELVE]',json.dumps(row),flush=True)
    return out







from collections import Counter
from hall_cut_checks import matching_rows,tree_cut
from hall_tree_checks import trees,tree_exposure
from star_rematch_checks import inject,lists_for
from kempe_closure_checks import valid_partition
from paired_hall_checks import component,vertices_of
from itertools import permutations


def domains_for(n,F,k,x,R,N,d,E):
    B=sum(1<<v for v in R);V=((1<<n)-1)^(1<<x)
    outside=tuple(v for v in range(n) if V>>v&1 and not B>>v&1)
    caps=tuple(k-d[v]+(v in N) for v in outside)
    mandatory=sum(1<<v for v,a in zip(outside,caps) if not a)
    maxouter=sum(caps)-(k-1)*((n-1)%2)
    slots=(0,)*(k-len(R)+1)+tuple((1<<R[i])|(1<<R[j]) for i,j in E)
    domains={p:tuple(m for m,W in matching_rows(n,F) if B&~W==p and not mandatory&~W and (V&~B&~W).bit_count()<=maxouter) for p in set(slots)}
    return slots,tuple(domains[p] for p in slots)


def star_stage(n,F,k,R,N,slots,state,stats):
    """Partition -> exterior partial star -> paired free-color closure."""
    check(valid_partition(n,F,k,state),'invalid exact exterior partition')
    Z=tuple(i for i,p in enumerate(slots) if not p);A=tuple(i for i,p in enumerate(slots) if p)
    Q=tuple(v for v in N if v not in R);L=lists_for(n,F,k,state,Q)
    L=tuple(t&sum(1<<i for i in Z) for t in L)
    plain=inject(L,k) is not None
    # A zero-slot color that fails an internal pairing must be consumed on Q.
    bad=0
    for b in Z:
        for a in A:
            v=(slots[a]&-slots[a]).bit_length()-1
            if not slots[a]&~sum(1<<w for w in vertices_of(F,component(n,F,state[a]|state[b],v))):continue
            bad|=1<<b;break
    @lru_cache(None)
    def go(i,used):
        if i==len(L):return not bad&~used
        return any(go(i+1,used|1<<c) for c in Z if L[i]>>c&1 and not used>>c&1)
    closed=go(0,0)
    # Independent graph component and permutation oracle.
    bad2=0
    for b in Z:
        for a in A:
            u,v=tuple(w for w in R if slots[a]>>w&1);seen={u}
            while True:
                nxt=seen|{j for h,(s,t) in enumerate(F) if (state[a]|state[b])>>h&1 for i,j in ((s,t),(t,s)) if i in seen}
                if nxt==seen:break
                seen=nxt
            if v not in seen:bad2|=1<<b;break
    check(bad==bad2,'free-palette component oracle')
    good=[p for p in permutations(Z,len(Q)) if all(L[i]>>c&1 for i,c in enumerate(p))]
    check(plain==bool(good) and closed==any(not bad&~sum(1<<c for c in p) for p in good),'outside star injection oracle')
    stats['partition_witnesses']+=1;stats['closure_pairs']+=len(Z)*len(A)
    return 3 if closed else 2 if plain else 1


def partition_stage(n,F,k,R,N,slots,domains,stats):
    full=(1<<len(F))-1;best=0;chosen=[0]*k
    def rec(left,used):
        nonlocal best
        stats['partition_nodes']+=1
        if not left:
            if used==full:best=max(best,star_stage(n,F,k,R,N,slots,tuple(chosen),stats))
            return best==3
        opts=[(tuple(m for m in domains[i] if not m&used),i) for i in left]
        allowed=used
        for D,i in opts:
            if not D:return False
            for m in D:allowed|=m
        if allowed!=full:return False
        D,i=min(opts,key=lambda t:(len(t[0]),t[1]));rest=tuple(j for j in left if j!=i)
        for m in D:
            chosen[i]=m
            if rec(rest,used|m):return True
        return False
    rec(tuple(range(k)),0)
    # Independent fixed-slot enumeration; no MRV or coverage pruning.
    oracle=0;state=[]
    def walk(i,used):
        nonlocal oracle
        stats['oracle_nodes']+=1
        if i==k:
            if used==full:oracle=max(oracle,star_stage(n,F,k,R,N,slots,tuple(state),Counter()))
            return oracle==3
        for m in domains[i]:
            if m&used:continue
            state.append(m);ans=walk(i+1,used|m);state.pop()
            if ans:return True
        return False
    walk(0,0)
    check(best==oracle,'independent exact partition disagreement')
    stats['partition_queries']+=1;stats['partition_stage_'+str(best)]+=1
    return best


def tree_partition(n,F,k,x,R,N,d,E,stats,actual=None):
    # R60 cut filter is kept unchanged and called with a separate counter.
    stage=3 if actual is not None else tree_cut(n,F,k,x,R,N,d,E,Counter())
    if stage!=3:return stage
    slots,domains=domains_for(n,F,k,x,R,N,d,E)
    if actual is not None:
        pending=list(actual);state=[]
        for p,D in zip(slots,domains):
            i=next(i for i,(q,m) in enumerate(pending) if p==q);q,m=pending.pop(i)
            check(m in D,'actual witness outside partition domain');state.append(m)
        check(star_stage(n,F,k,R,N,slots,tuple(state),stats)==3,'actual closed tree failed star closure')
        stats['actual_direct_partition']+=1
        return 6
    ans=partition_stage(n,F,k,R,N,slots,domains,stats)
    if actual is not None:check(ans==3,'actual tree failed joint partition search')
    return 3+ans

def necessary(n,e,k,x,y,d,adj,stats):
    N=tuple(v for v in range(n) if adj[x]>>v&1);D=sum(k-v for v in d);a=k-d[x];F=tuple(z for z in e if x not in z)
    stages=[False]*3;rest=tuple(v for v in N if v!=y)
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
        if mass!=2*(r-1):stages=[True,True,True];continue
        if n%2==0 and T==k:
            from hall_tree_checks import tree_exposure
            if not tree_exposure(n,k,x,R,N,d,adj,Counter()):continue
        stages[0]=True;stats['min_sets']+=1
        for E in trees(L):
            stats['trees_tested']+=1
            stage=tree_partition(n,F,k,x,R,N,d,E,stats)
            stats['tree_result_'+str(stage)]+=1
            if stage>=3:stages[1]=True
            if stage==6:stages[2]=True;break
    return stages

def graph_controls():
    stats=Counter()
    def inspect(n,e,boundary=False):
        d=degrees(n,e);k=max(d,default=0)
        if not k or k>4 or not all(d) or not connected_support(n,e,d):return
        stats['graphs']+=1
        if not val(n,e,d,k):return
        stats['val_graphs']+=1
        c=checked_coloring(n,e,k);critical=c is None and all(checked_coloring(n,e[:j]+e[j+1:],k) is not None for j in range(len(e)))
        stats['critical' if critical else ('ordinary' if c is not None else 'noncritical_class2')]+=1
        adj=tuple(sum(1<<w for u,v in e for z,w in ((u,v),(v,u)) if z==i) for i in range(n))
        ok=[True,True,True]
        for a,b in e:
            for x,y in ((a,b),(b,a)):
                stats['orientations']+=1
                ans=necessary(n,e,k,x,y,d,adj,stats)
                for i,key in enumerate(('old','cut','new')):ok[i]&=ans[i];stats[key+'_orientations']+=ans[i]
        for i,key in enumerate(('old','cut','new')):stats[key+'_graphs']+=ok[i]
        check(not critical or all(ok),'cut screen rejected actual critical graph')
        if critical:stats['critical_preserved']+=1
        if boundary:check(critical,'boundary not critical');stats['boundary']+=1
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(2,7):
        pairs=tuple(combinations(range(n),2));masks=data[str(n)] if n<8 else json.loads((ROOT/'results/order8_candidates.json').read_text())
        for bits in masks[::(1 if n<8 else 16)]:inspect(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    from strip_checks import make_core
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:inspect(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))),True)
    print('[R61 GRAPH HALL PARTITION]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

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
                check(tree_partition(len(support),FF,k,trans[x],RR,NN,dd,E,stats,actual)==6,'actual minimum-mass tree failed matching-cut screen')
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
    for n in range(2,5):
        pairs=tuple(combinations(range(n),2))
        for bits in range(1<<len(pairs)):graph(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in (5,6):
        pairs=tuple(combinations(range(n),2))
        for bits in data[str(n)][::4]:graph(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    from strip_checks import make_core
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:graph(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))))
    check(stats['critical_closed']==2*stats['critical'],'critical orientation coverage')
    print('[R61 ACTUAL HALL PARTITION]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)



def run():return dict(partial=partial_twelve(),graph=graph_controls(),actual=actual_controls())
if __name__=="__main__":print(json.dumps(run(),sort_keys=True),flush=True)
