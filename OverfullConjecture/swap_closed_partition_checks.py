"""R67: balanced exact exterior partition and additional quintic coverage."""
from balanced_star_quota_checks import *
from random import Random
from hall_free_palette_checks import paired,paired_oracle
TARGETS={(2,2,2,3),(2,3,3,4,4)}
def order_thirteen():
    n=13;out=[]
    for ds,c,caps in profiles(5,n):
        if ds not in TARGETS:continue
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
        out.append(row);print('[R67 QUINTIC THIRTEEN]',json.dumps(row),flush=True)
    return out







from balanced_partition_checks import exact_screen as prior_screen
from star_rematch_checks import lists_for, inject, hall_bad, lift_star
from kempe_closure_checks import valid_partition
from paired_hall_checks import component

def swap_closed(n,F,k,x,N,state,stats):
    """Every single exterior Kempe swap must leave the full star unassignable.

    Returns False only with an independently verified full coloring lift.
    """
    check(valid_partition(n,F,k,state),'invalid exterior partition')
    G=tuple(sorted(F+tuple(tuple(sorted((x,v))) for v in N)))
    stats['closure_queries']+=1
    def test(T):
        L=lists_for(n,F,k,T,N);a=inject(L,k)
        check((a is None)==bool(hall_bad(L)),'independent Hall oracle')
        stats['hall_oracles']+=1
        if a is not None:
            lift_star(n,k,G,x,N,F,T,a);stats['extension_lifts']+=1;return False
        return True
    if not test(state):return False
    for i,j in combinations(range(k),2):
        union=state[i]|state[j];remaining=union;parts=[]
        while remaining:
            bit=remaining&-remaining;v=F[bit.bit_length()-1][0]
            C=component(n,F,union,v);check(C and C&remaining==C,'component partition');remaining^=C;parts.append(C)
        # Independent edge-intersection closure, not a vertex BFS.
        pending={t for t in range(len(F)) if union>>t&1};oracle=[]
        while pending:
            ids={min(pending)}
            while True:
                vertices={v for t in ids for v in F[t]}
                more={t for t in pending if vertices.intersection(F[t])}
                if more==ids:break
                ids=more
            pending-=ids;oracle.append(sum(1<<t for t in ids))
        check(sorted(parts)==sorted(oracle),'independent component oracle');stats['component_oracles']+=1
        for C in parts:
            T=list(state);T[i]^=C;T[j]^=C;T=tuple(T)
            check(valid_partition(n,F,k,T),'swap invalid');stats['swaps']+=1
            if not test(T):return False
    stats['closed_partitions']+=1;return True

def partition(domains, full, large, Q, linked, stats, terminal):
    """Exact MRV search: all edges once, size quota, outside-star injection and pairing."""
    k=len(domains)
    def go(left, used, count, assigned, chosen):
        stats['closed_nodes']+=1
        if not left:return chosen if (used,count,assigned)==(full,large,Q) and terminal(tuple(dict(chosen)[i][0] for i in range(k))) else None
        opts={i:tuple(t for t in domains[i] if not t[0]&used and not t[2]&assigned and count+t[1]<=large and all(linked(i,t[0],j,z[0]) for j,z in chosen)) for i in left}
        if any(not z for z in opts.values()):return None
        avail=0;ports=0
        for D in opts.values():
            for m,l,v in D:avail|=m;ports|=v
        if used|avail!=full or assigned|ports!=Q:return None
        if not count+sum(min(t[1] for t in D) for D in opts.values())<=large<=count+sum(max(t[1] for t in D) for D in opts.values()):return None
        i=min(left,key=lambda j:(len(opts[j]),j))
        for t in opts[i]:
            ans=go(tuple(j for j in left if j!=i),used|t[0],count+t[1],assigned|t[2],chosen+((i,t),))
            if ans is not None:return ans
        return None
    ans=go(tuple(range(k)),0,0,0,())
    # Independent fixed-order recursion; no MRV, no aggregate propagation.
    def oracle(i,used,count,assigned,chosen):
        stats['closed_oracle_nodes']+=1
        if i==k:return (used,count,assigned)==(full,large,Q) and terminal(chosen)
        return any(oracle(i+1,used|m,count+l,assigned|v,chosen+(m,)) for m,l,v in domains[i] if not m&used and not v&assigned and count+l<=large and all(linked(i,m,j,z) for j,z in enumerate(chosen)))
    check((ans is not None)==oracle(0,0,0,0,()),'balanced partition oracle')
    stats['closed_oracles']+=1
    if ans is not None:
        check({i for i,t in ans}==set(range(k)) and all(t in domains[i] for i,t in ans),'partition domain witness')
        used=assigned=0
        for i,(m,l,v) in ans:
            check(not used&m and not assigned&v,'partition overlap');used|=m;assigned|=v
        check(used==full and assigned==Q and sum(t[1] for i,t in ans)==large and all(linked(i,t[0],j,z[0]) for (i,t),(j,z) in combinations(ans,2)),'partition witness')
    return ans is not None

def closed_screen(n,F,k,x,R,N,d,slots,stats,actual=None):
    B=sum(1<<v for v in R);Q=sum(1<<v for v in N if v not in R)
    q=k-d[x]+1;p=Q.bit_count();a,b=divmod(len(F)+d[x]-1,k)
    P=tuple(sum(1<<v for i,v in enumerate(R) if m>>i&1) for m in slots)
    mandatory=sum(1<<v for v in range(n) if v!=x and k-d[v]+(v in N)==0)
    rows=matching_rows(n,F)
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
    check(len(D)==k,'partition slot count')
    @lru_cache(None)
    def linked(i,M,j,J):
        if i>j:return linked(j,J,i,M)
        if not (i<len(P)<=j<len(P)+q):return True
        E=P[i];ok=paired(n,F,M,J,E)
        check(ok==paired_oracle(n,F,M,J,E),'R66 independent alternating component oracle')
        stats['closed_pair_checks']+=1
        return ok
    stats['closed_partition_queries']+=1
    @lru_cache(None)
    def terminal(state):return swap_closed(n,F,k,x,N,state,stats)
    ok=partition(D,(1<<len(F))-1,b,Q,linked,stats,terminal)
    check(ok or actual is None,'actual critical partition rejected')
    stats['closed_partition_feasible']+=ok
    return ok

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
        good=[True]*9
        for x in range(n):
            N=tuple(v for v in range(n) if adj[x]>>v&1);F=tuple(z for z in e if x not in z)
            flags={v:[False]*9 for v in N}
            for r in range(2,len(N)+1):
                for R in combinations(N,r):
                    L=tuple(k-d[v]+1 for v in R);mass=sum(L)
                    if max(L)>r-1 or mass%2 or mass<2*(r-1) or mass>(r-1)*(r-r%2):continue
                    B=sum(1<<v for v in R);cut=sum((adj[v]&~(B|(1<<x))).bit_count() for v in R)
                    if (r%2 and cut<k) or (not r%2 and cut%2):continue
                    O=[k-d[v]+(v in N) for v in range(n) if v!=x and v not in R];T=sum(O)
                    if (n%2==0 and T<k) or (n%2 and (T%2 or T<2*max(O,default=0))):continue
                    if n%2==0 and T==k and mass==2*(r-1) and not tree_exposure(n,k,x,R,N,d,adj,Counter()):continue
                    stages=[True]+[False]*8;stats['baseline_sets']+=1
                    if r>5:stats['bypassed_sets']+=1;stages=[True]*9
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
                                if balanced_screen(n,F,k,x,R,N,d,slots,stats):
                                    stages[6]=True
                                    if prior_screen(n,F,k,x,R,N,d,slots,stats):
                                        stages[7]=True
                                        if closed_screen(n,F,k,x,R,N,d,slots,stats):stages[8]=True;break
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
    print('[R67 GRAPH CLOSURE]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)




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
            ok=swap_closed(len(support),FF,k,trans[x],NN,out,stats)
            check(ok or not critical,'critical exterior swap extends')
            stats['actual_closed']+=ok;stats['actual_critical_closed']+=ok and critical;stats['actual_recovered']+=not ok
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
    print('[R67 ACTUAL CLOSURE]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)





def run():return dict(thirteen=order_thirteen(),graph=graph_controls(),actual=actual_controls())
if __name__=="__main__":print(json.dumps(run(),sort_keys=True),flush=True)
