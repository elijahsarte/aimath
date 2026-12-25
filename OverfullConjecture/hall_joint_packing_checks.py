"""R64: final order-twelve quintic orbit coverage and joint Hall-palette packing."""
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
NEW_TARGETS={(4,4,4,4)}

def order_twelve_final():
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
                        check(balanced_factor(n,e,5) is not None and checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 12: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[R64 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out






from collections import Counter
from hall_free_palette_checks import paired,paired_oracle,pack,free_domains,vertices_of,component
from hall_hypergraph_checks import hypergraphs,parity_rows,domain_screen,expanding,primal
from hall_tree_checks import tree_exposure
from hall_cut_checks import matching_rows
from star_rematch_checks import outside_star,lists_for,hole_closure
from kempe_closure_checks import start_partition


def joint_pack(free, domains, compatible, q, stats):
    """Joint disjoint free and exposed matching witnesses; free slots first only in the oracle."""
    D=tuple(free for _ in range(q))+tuple(domains)
    m=len(D); chosen={}
    def ok(i,a,j,b):
        if a&b:return False
        if i<q<=j:return compatible(j-q,b,a)
        if j<q<=i:return compatible(i-q,a,b)
        return True
    def search(left,opts):
        stats['joint_nodes']+=1
        if not left:return tuple(chosen[i] for i in range(m))
        i=min(left,key=lambda j:(len(opts[j]),j));rest=tuple(j for j in left if j!=i)
        for a in opts[i]:
            new={j:tuple(b for b in opts[j] if ok(i,a,j,b)) for j in rest}
            if any(not x for x in new.values()):continue
            chosen[i]=a;ans=search(rest,new)
            if ans is not None:return ans
            del chosen[i]
        return None
    ans=search(tuple(range(m)),dict(enumerate(D)))
    # Fixed-order independent exhaustive witness; separate compatibility and overlap checks.
    def oracle(i,used,state):
        stats['joint_oracle_nodes']+=1
        if i==m:return True
        for a in D[i]:
            if a&used:continue
            if i>=q and not all(compatible(i-q,a,b) for b in state[:q]):continue
            if oracle(i+1,used|a,state+(a,)):return True
        return False
    check((ans is not None)==oracle(0,0,()),'joint packing oracle disagreement')
    if ans is not None:
        check(all(ans[i] in D[i] for i in range(m)) and all(ok(i,ans[i],j,ans[j]) for i in range(m) for j in range(i)), 'joint packing witness invalid')
    stats['joint_queries']+=1;stats['joint_feasible']+=ans is not None
    return ans


def joint_domains(n,F,k,x,R,N,d,slots,stats,actual=None):
    old=free_domains(n,F,k,x,R,N,d,slots,stats,actual)
    if old!=3:return old
    B=sum(1<<v for v in R);V=((1<<n)-1)^(1<<x)
    O=tuple(v for v in range(n) if V>>v&1 and not B>>v&1)
    caps=tuple(k-d[v]+(v in N) for v in O);mandatory=sum(1<<v for v,a in zip(O,caps) if not a)
    maxouter=sum(caps)-(k-1)*((n-1)%2)
    P=tuple(sum(1<<v for i,v in enumerate(R) if m>>i&1) for m in slots)
    D={p:tuple(m for m,W in matching_rows(n,F) if B&~W==p and not mandatory&~W and (V&~B&~W).bit_count()<=maxouter) for p in set(P+(0,))}
    @lru_cache(None)
    def compatible(i,a,b):
        aa=paired(n,F,a,b,P[i]);bb=paired_oracle(n,F,a,b,P[i]);check(aa==bb,'joint component oracle');stats['joint_pair_checks']+=1
        return aa
    free=tuple(b for b in D[0] if all(any(compatible(i,a,b) for a in D[p]) for i,p in enumerate(P)))
    q=k-d[x]+1
    if actual is not None:
        ex,unused=actual;pending=list(ex);w=[]
        for p in P:
            j=next(j for j,(t,a) in enumerate(pending) if t==p);_,a=pending.pop(j);w.append(a)
        state=tuple(unused)+tuple(w)
        check(len(unused)==q and all(b in free for b in unused) and all(a in D[p] for a,p in zip(w,P)) and all(not a&b for i,a in enumerate(state) for b in state[:i]) and all(compatible(i,a,b) for i,a in enumerate(w) for b in unused),'actual joint packing invalid')
        stats['actual_joint']+=1
        # Direct witness proves feasibility; do not repeat expensive exact search on known positives.
        return 4
    return 4 if joint_pack(free,tuple(D[p] for p in P),compatible,q,stats) is not None else 3


def abstract_controls():
    # Deterministically sampled nonzero masks on a three-edge universe,
    # quotas 1 and 2 and one to three labeled exposure slots.
    from random import Random
    rng=Random(6401);stats=Counter()
    for _ in range(2400):
        q=rng.randrange(1,3);r=rng.randrange(1,4);U=tuple(range(1,8))
        D=tuple(tuple(a for a in U if rng.randrange(3)==0) for i in range(r))
        free=tuple(b for b in U if rng.randrange(2))
        pairs={(i,a,b) for i in range(r) for a in D[i] for b in free if not a&b and rng.randrange(3)}
        comp=lambda i,a,b:(i,a,b) in pairs
        good=tuple(b for b in free if all(any(comp(i,a,b) for a in D[i]) for i in range(r)))
        old=pack(good,q);new=joint_pack(good,D,comp,q,stats) is not None
        check(not new or old,'joint relaxation monotonicity');stats['old_feasible']+=old;stats['strict']+=old and not new;stats['cases']+=1
    # One free matching has a separate witness for each slot, but the witnesses conflict.
    check(pack((1,),1) and joint_pack((1,),((2,),(2,)),lambda i,a,b:True,1,Counter()) is None,'conflicting exposed witnesses')
    check(stats['strict']>0,'no strict abstract examples')
    print('[R64 ABSTRACT JOINT]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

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
        good=[True]*6
        for x in range(n):
            N=tuple(v for v in range(n) if adj[x]>>v&1);F=tuple(z for z in e if x not in z)
            flags={v:[False]*6 for v in N}
            for r in range(2,len(N)+1):
                for R in combinations(N,r):
                    L=tuple(k-d[v]+1 for v in R);mass=sum(L)
                    if max(L)>r-1 or mass%2 or mass<2*(r-1) or mass>(r-1)*(r-r%2):continue
                    B=sum(1<<v for v in R);cut=sum((adj[v]&~(B|(1<<x))).bit_count() for v in R)
                    if (r%2 and cut<k) or (not r%2 and cut%2):continue
                    O=[k-d[v]+(v in N) for v in range(n) if v!=x and v not in R];T=sum(O)
                    if (n%2==0 and T<k) or (n%2 and (T%2 or T<2*max(O,default=0))):continue
                    if n%2==0 and T==k and mass==2*(r-1) and not tree_exposure(n,k,x,R,N,d,adj,Counter()):continue
                    stages=[True,False,False,False,False,False];stats['baseline_sets']+=1
                    if r>5:stats['bypassed_sets']+=1;stages=[True]*6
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
                            if stage==4:stages[5]=True;break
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
    print('[R64 GRAPH JOINT PALETTE]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)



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
    print('[R64 ACTUAL JOINT PALETTE]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)


def targeted_controls():
    # A nonminimum-mass exterior coloring, not claimed to be critical.
    # Four Hall rows, three nonzero slots (one of size four), one free color.
    R=(1,2,3,4);x=0;k=4;N=R;n=13
    classes=(
        ((6,8),(1,9),(3,10)),
        ((7,8),(1,11),(2,12)),
        ((5,8),(6,7)),
        ((1,5),(2,6),(3,7),(4,8)),
    )
    F=tuple(sorted(e for c in classes for e in c));G=tuple(sorted(F+tuple((x,v) for v in R)))
    from kempe_closure_checks import valid_partition
    state=tuple(sum(1<<F.index(e) for e in c) for c in classes)
    check(valid_partition(n,F,k,state),'nonminimum synthetic partition invalid')
    d=degrees(n,G);check(max(d)==k and all(d),'synthetic degrees')
    slots=tuple(sum(1<<i for i,v in enumerate(R) if v not in vertices_of(F,M)) for M in state[:3])
    L=tuple(k-d[v]+1 for v in R)
    check(sum(L)>2*(len(R)-1) and expanding(len(R),slots) and primal(len(R),slots),'nonminimum Hall witness')
    check(tuple(sorted(slots)) in hypergraphs(L),'synthetic hypergraph catalog')
    stats=Counter()
    actual=(tuple((sum(1<<v for i,v in enumerate(R) if p>>i&1),M) for p,M in zip(slots,state[:3])),state[3:])
    check(joint_domains(n,F,k,x,R,N,d,slots,stats,actual)==4,'nonminimum free palette witness')
    result=dict(n=n,k=k,edges=[list(e) for e in G],exposure_slots=list(slots),list_sizes=list(L),metrics=dict(stats))
    print('[R64 NONMINIMUM CONTROL]',json.dumps(result,sort_keys=True),flush=True)
    return result



def run():return dict(twelve=order_twelve_final(),abstract=abstract_controls(),graph=graph_controls(),actual=actual_controls(),targeted=targeted_controls())
if __name__=="__main__":print(json.dumps(run(),sort_keys=True),flush=True)
