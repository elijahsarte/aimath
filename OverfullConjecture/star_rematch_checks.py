"""R56: quintic orbit cover and simultaneous critical matching constraints."""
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
NEW_TARGETS={(4,4,4,4,4,4)}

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
        out.append(row);print('[R56 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out






from kempe_closure_checks import (start_partition, incidence_masks, swaps,
                                  oracle_swaps, valid_partition)
from strip_checks import make_core


def lists_for(n, exterior, k, state, neighbors):
    inc=incidence_masks(n,exterior)
    return tuple(sum(1<<i for i,M in enumerate(state) if not (M&inc[v])) for v in neighbors)


def inject(lists,k):
    """Exact star extension via color-subset dynamic programming."""
    @lru_cache(None)
    def go(i,used):
        if i==len(lists):return ()
        avail=lists[i]&~used
        while avail:
            b=avail&-avail;avail^=b
            tail=go(i+1,used|b)
            if tail is not None:return (b.bit_length()-1,)+tail
        return None
    return go(0,0)


def hall_bad(lists):
    """Independent exhaustive Hall oracle: returns all deficient row masks."""
    bad=[]
    for S in range(1,1<<len(lists)):
        union=0
        for i,L in enumerate(lists):
            if S>>i&1:union|=L
        if union.bit_count()<S.bit_count():bad.append(S)
    return bad


def hole_closure(lists,partial,root):
    """Alternating search from the unique unassigned star edge."""
    owner={a:i for i,a in enumerate(partial) if a>=0}
    seen=1<<root;todo=[root];free=False
    while todo:
        i=todo.pop()
        for a in range(max((L.bit_length() for L in lists),default=0)):
            if not lists[i]>>a&1:continue
            if a not in owner:free=True;continue
            j=owner[a]
            if not seen>>j&1:seen|=1<<j;todo.append(j)
    return seen,free


def outside_star(n,e,k,f,state,x):
    """Project a coloring of G-f onto G-x (x retained as isolated)."""
    G=tuple(sorted(e+(f,)));N=tuple(v if u==x else u for u,v in G if x in (u,v))
    y=f[1] if x==f[0] else f[0];root=N.index(y)
    colors=tuple(next(i for i,M in enumerate(state) if M>>j&1) for j in range(len(e)))
    ext=tuple(edge for edge in e if x not in edge)
    out=tuple(sum(1<<j for j,edge in enumerate(ext) if colors[e.index(edge)]==i) for i in range(k))
    partial=tuple(-1 if v==y else colors[e.index(tuple(sorted((x,v))))] for v in N)
    check(valid_partition(n,ext,k,out),'exterior projection invalid')
    return G,N,root,ext,out,partial


def lift_star(n,k,G,x,N,ext,state,assignment):
    color={edge:next(i for i,M in enumerate(state) if M>>j&1) for j,edge in enumerate(ext)}
    color.update({tuple(sorted((x,v))):a for v,a in zip(N,assignment)})
    check(len(color)==len(G) and verify_coloring(n,G,k,tuple(color[e] for e in G)),'star lift invalid')


def obstruction(n,k,G,x,N,R,ext,state,lists,partial,root,stats):
    # R is the unique inclusion-minimal Hall obstruction under a one-hole matching.
    idx=tuple(i for i in range(len(N)) if R>>i&1);r=len(idx)
    C=0
    for i in idx:C|=lists[i]
    check(C==sum(1<<partial[i] for i in idx if i!=root) and C.bit_count()==r-1,'Hall deficiency identity')
    check(all(lists[i].bit_count()==k-degrees(n,G)[N[i]]+1 for i in idx),'list-degree identity')
    check(all(degrees(n,G)[N[i]]>=k-r+2 for i in idx),'fan degree lower bound')
    p=k-r+1;V={N[i] for i in idx}
    inc=incidence_masks(n,ext)
    outside_colors=[i for i in range(k) if not C>>i&1]
    check(len(outside_colors)==p and all(state[i]&inc[v] for i in outside_colors for v in V),'saturating color classes')
    stats['saturated_classes']+=p
    for size in range(1,r+1,2):
        for X0 in combinations(sorted(V),size):
            X=set(X0);cut=sum((u in X)!=(v in X) for u,v in ext)
            check(cut>=p,'star Hall odd cut bound');stats['odd_cut_rows']+=1
    # Every possible hole after reassigning the star (with same exterior) is in R.
    # Independent exact partial-injection oracle, not a traversal of the alternating graph.
    possible=sum(1<<i for i in range(len(N)) if inject(lists[:i]+lists[i+1:],k) is not None)
    check(possible==R,'hole reachability mismatch');stats['hole_oracle_rows']+=len(N)
    stats['obstructions']+=1;stats['obstruction_vertices']+=r


def star_query(n,e,k,f,state,x,stats):
    G,N,root,ext,out,partial=outside_star(n,e,k,f,state,x)
    L=lists_for(n,ext,k,out,N)
    check(len(set(a for a in partial if a>=0))==len(N)-1 and all(a<0 or L[i]>>a&1 for i,a in enumerate(partial)),'one-hole injection invalid')
    R,free=hole_closure(L,partial,root);bad=hall_bad(L);a=inject(L,k)
    stats['star_queries']+=1;stats['hall_subsets']+=(1<<len(N))-1
    check(free==(a is not None)==(not bad),'alternating/Hall disagreement')
    if a is not None:
        lift_star(n,k,G,x,N,ext,out,a);stats['direct_lifts']+=1;return True
    check(R in bad and all(S&R==R and S.bit_count()>=R.bit_count() for S in bad),'unique minimal Hall obstruction')
    obstruction(n,k,G,x,N,R,ext,out,L,partial,root,stats)
    inc=incidence_masks(n,ext);near=set(swaps(ext,inc,out));check(near==oracle_swaps(n,ext,out),'exterior swap neighborhood')
    # Test every distinct exterior swap (including identity if generated).
    success=False
    for nxt in sorted(near):
        check(valid_partition(n,ext,k,nxt),'exterior swap invalid')
        L2=lists_for(n,ext,k,nxt,N);a2=inject(L2,k);b2=hall_bad(L2)
        stats['exterior_swaps']+=1;stats['hall_subsets']+=(1<<len(N))-1
        check((a2 is None)==bool(b2),'exterior Hall oracle mismatch')
        if a2 is not None:
            lift_star(n,k,G,x,N,ext,nxt,a2);stats['swap_lifts']+=1;success=True
    return success


def star_controls(extended=False):
    stats=dict(ordinary=0,critical=0,boundary=0,ordinary_linked=0,critical_linked=0,
               star_queries=0,hall_subsets=0,direct_lifts=0,obstructions=0,obstruction_vertices=0,
               saturated_classes=0,odd_cut_rows=0,hole_oracle_rows=0,exterior_swaps=0,swap_lifts=0,
               ordinary_recovered=0,ordinary_remaining=0,critical_preserved=0)
    def inspect(n,e,k,f,critical):
        stats['critical' if critical else 'ordinary']+=1
        start=start_partition(n,e,k,f)
        if start is None:
            check(not critical,'critical linked witness absent');return
        stats['critical_linked' if critical else 'ordinary_linked']+=1
        answers=[star_query(n,e,k,f,start,x,stats) for x in f]
        check(not critical or not any(answers),'critical star extension')
        stats['critical_preserved' if critical else 'ordinary_recovered' if any(answers) else 'ordinary_remaining']+=1
    def graph(n,e):
        k=max(degrees(n,e));
        if not k:return
        col=checked_coloring(n,e,k);deletions=[(f,e[:j]+e[j+1:]) for j,f in enumerate(e)]
        if col is not None:
            for f,H in deletions:inspect(n,H,k,f,False)
        elif all(checked_coloring(n,H,k) is not None for f,H in deletions):
            for f,H in deletions:inspect(n,H,k,f,True)
    if extended:
        data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
        for n in (6,7):
            edges=tuple(combinations(range(n),2))
            for bits in data[str(n)][::(1 if n==6 else 16)]:graph(n,tuple(f for j,f in enumerate(edges) if bits>>j&1))
    else:
        for n in range(2,6):
            edges=tuple(combinations(range(n),2))
            for bits in range(1<<len(edges)):graph(n,tuple(f for j,f in enumerate(edges) if bits>>j&1))
        for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
            n=row['n']
            for pat in row['patterns']:
                e=make_core(n,tuple(tuple(x) for x in pat['direct']));check(checked_coloring(n,e,3) is None,'boundary class two');stats['boundary']+=1
                for j,f in enumerate(e):
                    H=e[:j]+e[j+1:];check(checked_coloring(n,H,3) is not None,'boundary critical');inspect(n,H,3,f,True)
    print('[R56 STAR]',json.dumps(stats),flush=True)
    return stats


def abstract_controls():
    from itertools import permutations
    stats=dict(instances=0,extendable=0,obstructions=0,hole_rows=0,hall_subsets=0)
    for k in range(1,5):
        for r in range(1,k+1):
            partial=tuple(range(r-1))+(-1,);root=r-1
            domains=[tuple(L for L in range(1<<k) if i==root or L>>i&1) for i in range(r)]
            full=tuple(permutations(range(k),r));short=tuple(permutations(range(k),r-1))
            for L in product(*domains):
                stats['instances']+=1;stats['hall_subsets']+=(1<<r)-1
                R,free=hole_closure(L,partial,root);bad=hall_bad(L)
                feasible=any(all(m>>a&1 for m,a in zip(L,t)) for t in full)
                check(feasible==free==(inject(L,k) is not None)==(not bad),'abstract Hall equivalence')
                if feasible:stats['extendable']+=1;continue
                stats['obstructions']+=1
                check(R in bad and all(S&R==R for S in bad),'abstract minimal obstruction')
                union=0
                for i,m in enumerate(L):
                    if R>>i&1:union|=m
                check(union.bit_count()==R.bit_count()-1,'abstract Hall deficiency')
                holes=0
                for i in range(r):
                    T=L[:i]+L[i+1:];stats['hole_rows']+=1
                    if any(all(m>>a&1 for m,a in zip(T,t)) for t in short):holes|=1<<i
                check(holes==R,'abstract reachable holes')
    print('[R56 ABSTRACT STAR]',json.dumps(stats),flush=True)
    return stats


def run():return dict(twelve=order_twelve_new(),star=star_controls(),extended=star_controls(True),abstract=abstract_controls())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
