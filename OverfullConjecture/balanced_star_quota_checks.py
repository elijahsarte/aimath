"""R65: order-thirteen orbit coverage and balanced exterior quotas."""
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
NEW_TARGETS={(2,2,2,4,4),(2,2,3,3,4),(2,2,3,4,4,4),(2,3,3,3,4,4),(3,3,3,3,3,4),(3,3,3,3,4,4,4),(2,3,4,4,4,4),(2,4,4,4,4,4,4),(3,3,4,4,4,4,4)}

def order_thirteen():
    n=13;out=[]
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
            for m in sorted(masks_all):
                if m not in todo:continue
                orb={tuple(sorted(p[x] for x in m)) for p in maps}
                check(orb<=todo,'low orbit partition');todo-=orb;row['incidence_orbits']+=1
                mult=multiplicity(m);check(all(multiplicity(x)==mult for x in orb),'mask multiplicity')
                pairs=tuple(combinations(range(c),2));index={e:i for i,e in enumerate(pairs)}
                # Map each low automorphism stabilizing the sorted mask multiset to a major permutation.
                # Compose with every permutation inside equal-mask blocks.
                from collections import defaultdict
                buckets=defaultdict(list)
                for j,v in enumerate(m):buckets[v].append(j)
                lifts=set()
                for a in maps:
                    if tuple(sorted(a[x] for x in m))!=m:continue
                    seen=defaultdict(int);lift=[]
                    for x in m:
                        z=a[x];lift.append(buckets[z][seen[z]]);seen[z]+=1
                    lifts.add(tuple(lift))
                transforms=tuple(sorted({tuple(1<<index[tuple(sorted((q[p[u]],q[p[v]])))] for u,v in pairs) for p in lifts for q in perms(m)}))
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
                        check(balanced_factor(n,e,5) is not None and checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 13: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[R65 QUINTIC THIRTEEN]',json.dumps(row),flush=True)
    return out






from collections import Counter
from hall_joint_packing_checks import joint_domains
from hall_hypergraph_checks import hypergraphs,parity_rows,domain_screen,expanding,primal
from hall_tree_checks import tree_exposure
from hall_cut_checks import matching_rows
from hall_free_palette_checks import vertices_of,component
from star_rematch_checks import outside_star,lists_for,hole_closure
from kempe_closure_checks import start_partition

def quota_sum(domains,target,large,full,stats):
    """Coupled sumset: cut size, large-class count, injective outside star assignment."""
    reach={(0,0,0)}
    for D in domains:
        reach={(a+c,b+l,Q|v) for a,b,Q in reach for c,l,v in D if not Q&v and a+c<=target and b+l<=large}
        if not reach:break
    ans=(target,large,full) in reach
    @lru_cache(None)
    def oracle(i,c,l,Q):
        if i==len(domains):return c==l==Q==0
        return any(oracle(i+1,c-a,l-b,Q^v) for a,b,v in domains[i] if a<=c and b<=l and v&Q==v)
    check(ans==oracle(0,target,large,full),'balanced cut quota oracle')
    stats['quota_rows']+=1;stats['quota_states']+=oracle.cache_info().currsize
    return ans

def balanced_screen(n,F,k,x,R,N,d,slots,stats,actual=None):
    # H is G minus one star edge. Every critical graph has a balanced H coloring.
    B=sum(1<<v for v in R);V=((1<<n)-1)^(1<<x);Q=sum(1<<v for v in N if v not in R)
    q=k-d[x]+1; p=Q.bit_count(); a,b=divmod(len(F)+d[x]-1,k)
    P=tuple(sum(1<<v for i,v in enumerate(R) if m>>i&1) for m in slots)
    check(len(P)+q+p==k,'slot count')
    mandatory=sum(1<<v for v in range(n) if v!=x and k-d[v]+(v in N)==0)
    rows=matching_rows(n,F)
    # each tuple has edge mask, large flag, and outside star assignment (if applicable)
    def domain(E,kind):
        out=[]
        for M,W in rows:
            if B&~W!=E or mandatory&~W:continue
            l=M.bit_count()+(kind!=0)-a
            if l not in (0,1) or l>b:continue
            choices=(0,) if kind!=2 else tuple(1<<v for v in range(n) if Q&~W&(1<<v))
            out.extend((M,l,v) for v in choices)
        return tuple(out)
    D=tuple(domain(E,1) for E in P)+(domain(0,0),)*q+(domain(0,2),)*p
    stats['balanced_queries']+=1
    if any(not z for z in D):
        check(actual is None,'actual balanced domain empty');stats['empty_domains']+=1;return False
    if actual is not None:
        out,partial,U,unused=actual
        used=set(partial)-{-1};Qcols={partial[i]:1<<v for i,v in enumerate(N) if Q>>v&1}
        exposed=[(sum(1<<v for v in R if v not in vertices_of(F,out[c])),c) for c in U]
        order=[]
        for E in P:
            j=next(j for j,(e,c) in enumerate(exposed) if e==E);order.append(exposed.pop(j)[1])
        order+=sorted(unused)+sorted(Qcols)
        witness=tuple((out[c],out[c].bit_count()+(c in used)-a,Qcols.get(c,0)) for c in order)
        check(len(order)==k and len(set(order))==k and all(t in z for t,z in zip(witness,D)) and sum(t[1] for t in witness)==b,'actual balanced quota witness')
    # All cuts within R, plus every singleton outside R. Independent feasibility
    # per cut, but each row couples its crossing quota to large-color and star quotas.
    cuts={0}|{sum(1<<v for i,v in enumerate(R) if S>>i&1) for S in range(1<<len(R))}|{1<<v for v in range(n) if V>>v&1}
    for S in sorted(cuts):
        C=sum(1<<j for j,(u,v) in enumerate(F) if (S>>u&1)!=(S>>v&1));target=C.bit_count()
        ds=tuple(tuple(sorted({((M&C).bit_count(),l,v) for M,l,v in z})) for z in D)
        if actual is not None:
            check(sum((M&C).bit_count() for M,l,v in witness)==target,'actual cut partition')
        if not quota_sum(ds,target,b,Q,stats):
            check(actual is None,'actual quota rejected');stats['quota_rejected']+=1;return False
    stats['balanced_feasible']+=1
    return True

def abstract_controls():
    from random import Random
    rng=Random(6501);stats=Counter()
    for _ in range(2400):
        k=rng.randrange(2,6);r=rng.randrange(0,min(3,k)+1);Q=(1<<r)-1
        D=tuple(tuple((c,b,v) for c,b,v in product(range(3),range(2), (0,) if i<k-r else tuple(1<<j for j in range(r))) if rng.randrange(3)==0) for i in range(k))
        target=rng.randrange(2*k+1);large=rng.randrange(k+1)
        # Baseline checks the three coordinates separately; row choices may differ.
        def possible(j,t):
            reach={0}
            for Z in D:reach={x+z[j] for x in reach for z in Z if x+z[j]<=t}
            return t in reach
        old=possible(0,target) and possible(1,large)
        masks={0}
        for Z in D:masks={m|v for m in masks for _,_,v in Z if not m&v}
        old=old and Q in masks
        new=quota_sum(D,target,large,Q,stats)
        check(not new or old,'quota monotonicity');stats['abstract_cases']+=1;stats['old_feasible']+=old;stats['joint_feasible']+=new;stats['strict']+=old and not new
    check(stats['strict']>0,'no strict quota controls')
    print('[R65 ABSTRACT QUOTAS]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

def graph_controls():
    stats=Counter()
    def inspect(n,e,boundary=False):
        d=degrees(n,e);k=max(d,default=0)
        if not k or k>5 or not all(d) or not connected_support(n,e,d):return
        stats['graphs']+=1
        if not val(n,e,d,k):return
        stats['val_graphs']+=1
        col=checked_coloring(n,e,k);critical=col is None and all(checked_coloring(n,e[:j]+e[j+1:],k) is not None for j in range(len(e)))
        stats['critical' if critical else ('ordinary' if col is not None else 'noncritical_class2')]+=1
        adj=tuple(sum(1<<w for u,v in e for z,w in ((u,v),(v,u)) if z==i) for i in range(n))
        good=[True]*7
        for x in range(n):
            N=tuple(v for v in range(n) if adj[x]>>v&1);F=tuple(z for z in e if x not in z)
            flags={v:[False]*7 for v in N}
            for r in range(2,len(N)+1):
                for R in combinations(N,r):
                    L=tuple(k-d[v]+1 for v in R);mass=sum(L)
                    if max(L)>r-1 or mass%2 or mass<2*(r-1) or mass>(r-1)*(r-r%2):continue
                    B=sum(1<<v for v in R);cut=sum((adj[v]&~(B|(1<<x))).bit_count() for v in R)
                    if (r%2 and cut<k) or (not r%2 and cut%2):continue
                    O=[k-d[v]+(v in N) for v in range(n) if v!=x and v not in R];T=sum(O)
                    if (n%2==0 and T<k) or (n%2 and (T%2 or T<2*max(O,default=0))):continue
                    if n%2==0 and T==k and mass==2*(r-1) and not tree_exposure(n,k,x,R,N,d,adj,Counter()):continue
                    stages=[True,False,False,False,False,False,False];stats['baseline_sets']+=1
                    if r>5:stats['bypassed_sets']+=1;stages=[True]*7
                    else:
                        stats['exact_sets']+=1;stats['nonminimum_sets']+=mass>2*(r-1)
                        cuts=[]
                        for S in range(1<<r):
                            A=sum(1<<v for i,v in enumerate(R) if S>>i&1)
                            cuts.append(sum((adj[v]&~(A|(1<<x))).bit_count() for v in R if A>>v&1))
                        for slots in hypergraphs(L):
                            stats['candidate_hypergraphs']+=1;stages[1]=True
                            if not parity_rows(r,k,slots,cuts):continue
                            stages[2]=True
                            if not domain_screen(n,F,k,x,R,N,d,slots,stats):continue
                            stages[3]=True
                            stage=joint_domains(n,F,k,x,R,N,d,slots,stats)
                            stats['free_result_'+str(stage)]+=1
                            if stage>=3:stages[4]=True
                            if stage==4:
                                stages[5]=True
                                if balanced_screen(n,F,k,x,R,N,d,slots,stats):stages[6]=True;break
                    for i,b in enumerate(stages):
                        stats['set_stage_'+str(i)]+=b
                        for y in R:flags[y][i]|=b
            for y,a in flags.items():
                stats['orientations']+=1
                for i,b in enumerate(a):stats['orientation_stage_'+str(i)]+=b;good[i]&=b
        for i,b in enumerate(good):stats['graph_stage_'+str(i)]+=b
        check(not critical or all(good),'hypergraph screen rejects critical graph')
        if critical:stats['critical_preserved']+=1
        if boundary:check(critical,'boundary not critical');stats['boundary']+=1
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(2,8):
        pairs=tuple(combinations(range(n),2));masks=data[str(n)] if n<8 else json.loads((ROOT/'results/order8_candidates.json').read_text())
        for bits in masks[::(1 if n<7 else 8)]:inspect(n,tuple(e for i,e in enumerate(pairs) if bits>>i&1))
    from strip_checks import make_core
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:inspect(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))),True)
    print('[R65 GRAPH BALANCED QUOTAS]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)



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
            slots=tuple(sorted(sum(1<<i for i,v in enumerate(V) if v in missing[c]) for c in U))
            Ls=tuple(k-d[v]+1 for v in V)
            check(len(slots)==r-1 and expanding(r,slots) and primal(r,slots),'actual dual Hall obstruction')
            check(tuple(sum(p>>i&1 for p in slots) for i in range(r))==Ls,'actual exposure degrees')
            stats['hypergraphs']+=1;stats['nonminimum']+=mass>2*(r-1)
            if r<=5:check(slots in hypergraphs(Ls),'actual exposure missing from catalog');stats['catalog_verified']+=1
            cuts=[]
            for S in range(1<<r):
                A={v for i,v in enumerate(V) if S>>i&1};cuts.append(sum((u in A)!=(v in A) for u,v in F))
                t=sum((S&p).bit_count()%2 for p in slots)
                lower=k-t if S.bit_count()%2 else t
                cross=[sum(bool(M>>j&1) and ((u in A)!=(v in A)) for j,(u,v) in enumerate(F)) for M in out]
                check(sum(cross)==cuts[-1] and sum(z%2 for z in cross)==lower,'actual hypergraph cut parity')
                stats['cut_rows']+=1
            check(parity_rows(r,k,slots,cuts),'actual hypergraph parity screen')
            # Preserve actual graph support; do not count original isolated vertices as exterior exposures.
            trans={v:i for i,v in enumerate(sorted(support))};FF=tuple((trans[u],trans[v]) for u,v in F)
            RR=tuple(trans[v] for v in V);NN=tuple(trans[v] for v in N);dd=[d[v] for v in sorted(support)]
            check(domain_screen(len(support),FF,k,trans[x],RR,NN,dd,slots,stats),'actual matching domains rejected')
            stats['domain_verified']+=1
            ex=tuple((sum(1<<trans[v] for v in missing[c]),out[c]) for c in U)
            free=tuple(out[c] for c in unused)
            check(joint_domains(len(support),FF,k,trans[x],RR,NN,dd,slots,stats,(ex,free))==4,'actual free palette rejected')
            stats['free_verified']+=1
            check(balanced_screen(len(support),FF,k,trans[x],RR,NN,dd,slots,stats,(out,partial,U,unused)),'actual balanced quota rejected')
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
    print('[R65 ACTUAL BALANCED QUOTAS]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)



def run():return dict(thirteen=order_thirteen(),abstract=abstract_controls(),graph=graph_controls(),actual=actual_controls())
if __name__=="__main__":print(json.dumps(run(),sort_keys=True),flush=True)
