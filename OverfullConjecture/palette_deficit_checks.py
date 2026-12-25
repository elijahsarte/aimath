"""R70: disjoint palette repair cover and further quintic incidence coverage."""
from palette_block_checks import *
SEEDS=((0,1,1,2,2,2,12,12,12),)

def order_thirteen():
    n=13;out=[]
    for ds,c,caps in profiles(5,n):
        if ds != TARGET:continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            all_masks=set(incidence(ds,c,target))
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
            selected={tuple(sorted(image(x,p) for x in seed)) for seed in SEEDS for p in autos} if not low else set()
            check(selected<=all_masks,'selected incidence outside admissible catalog')
            masks_all=selected;row['incidences']+=len(masks_all)
            row['independent_ordered']+=sum(multiplicity(m) for m in selected)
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
        out.append(row);print('[R70 PARTIAL QUINTIC THIRTEEN]',json.dumps(row),flush=True)
    return out








# For a fixed exterior coloring, all blocks increase (never decrease) the
# ordinary Hall capacity.  Only initially deficient subsets need attention.
def deficit_data(n,F,k,N,T):
    L=lists_for(n,F,k,T,N); rows=[]
    for S in range(1,1<<len(N)):
        ids=tuple(i for i in range(len(N)) if S>>i&1); U=0
        for i in ids:U|=L[i]
        d=len(ids)-U.bit_count()
        if d>0:rows.append((ids,U,d))
    gains={}
    for B in range(1,1<<k):
        labels=component_labels(n,F,T,B);g=[]
        for ids,U,d in rows:
            local={}
            for i in ids:
                root=labels[N[i]];local[root]=local.get(root,0)|(L[i]&B)
            h=min(B.bit_count(),sum(m.bit_count() for m in local.values()))
            z=h-(U&B).bit_count();check(z>=0,'negative block gain');g.append(z)
        gains[B]=tuple(g)
    return rows,gains

def repair_cover(k,demands,gains,stats,max_block=None):
    # Canonical partition recursion: choose the block containing the least
    # remaining color. Residual shortages are nonnegative, capped at zero.
    @lru_cache(None)
    def go(mask,need):
        if not any(need):return tuple(1<<i for i in range(k) if mask>>i&1)
        if not mask:return None
        pivot=mask&-mask;rest=mask^pivot;sub=rest
        while True:
            B=sub|pivot
            if max_block is None or B.bit_count()<=max_block:
                tail=go(mask^B,tuple(max(0,d-g) for d,g in zip(need,gains[B])))
                if tail is not None:return (B,)+tail
            if not sub:break
            sub=(sub-1)&rest
        return None
    p=go((1<<k)-1,tuple(demands));stats['repair_states']+=go.cache_info().currsize
    return p

def max_single_gain(k,gains,j):
    # Exact one-row optimization over all partitions, without enforcing
    # simultaneous feasibility of the remaining rows.
    @lru_cache(None)
    def go(mask):
        if not mask:return 0
        pivot=mask&-mask;rest=mask^pivot;sub=rest;best=0
        while True:
            B=sub|pivot;best=max(best,gains[B][j]+go(mask^B))
            if not sub:return best
            sub=(sub-1)&rest
    return go((1<<k)-1)

def test_case(n,F,k,x,N,T,stats,critical=False):
    rows,gains=deficit_data(n,F,k,N,T);demands=tuple(d for _,_,d in rows)
    stats['cases']+=1;stats['deficient_rows']+=len(rows);stats['direct']+=not rows
    if critical:check(rows and max(demands)==1,'critical shortage not one')
    # Compare every partition and every row against original R69 cut test.
    all_ok=pair_ok=False;cutstats=Counter()
    for p in palette_partitions(k):
        ok=all(sum(gains[B][j] for B in p)>=d for j,d in enumerate(demands))
        check(ok==block_cut_test(n,F,k,N,T,p,cutstats),'gain-cover equivalence');stats['partition_checks']+=1
        all_ok|=ok;pair_ok|=ok and all(B.bit_count()<=2 for B in p)
    stats['cut_rows']+=cutstats['hall_cut_rows']
    p=repair_cover(k,demands,gains,stats);q=repair_cover(k,demands,gains,stats,2)
    check((p is not None)==all_ok and (q is not None)==pair_ok,'partition DP disagrees')
    if rows:
        stats['obstructed']+=1;stats['recoverable']+=all_ok;stats['pair_recoverable']+=pair_ok
        stats['single_row_possible']+=all(max_single_gain(k,gains,j)>=d for j,d in enumerate(demands))
        if p is not None:
            check(sum(p)==(1<<k)-1 and sum(B.bit_count() for B in p)==k,'repair partition malformed')
            s=Counter();check(block_extend(n,F,k,x,N,T,p,s),'repair lift failed');stats['lifts']+=s['lifts']
    if critical:
        check(not all_ok,'critical repair');stats['critical_preserved']+=1

def controls():
    stats=Counter();rng=Random(70001)
    for n in range(3,8):
        P=tuple(combinations(range(n),2));masks=range(1<<len(P)) if n<=4 else sorted(rng.sample(range(1<<len(P)),96))
        for bits in masks:
            G=tuple(e for i,e in enumerate(P) if bits>>i&1);k=max(degrees(n,G),default=0)
            if not 2<=k<=5:continue
            for x in range(n):
                N=tuple(v for v in range(n) if tuple(sorted((x,v))) in G)
                if len(N)<2:continue
                F=tuple(e for e in G if x not in e);c=checked_coloring(n,F,k)
                if c is None:continue
                T=tuple(sum(1<<t for t,a in enumerate(c) if a==i) for i in range(k))
                test_case(n,F,k,x,N,T,stats)
    print('[R70 REPAIR CONTROLS]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

def critical_controls():
    stats=Counter()
    def graph(n,G):
        k=max(degrees(n,G),default=0)
        if not k or checked_coloring(n,G,k) is not None:return
        Hs=[G[:j]+G[j+1:] for j in range(len(G))];cs=[checked_coloring(n,H,k) for H in Hs]
        if any(c is None for c in cs):return
        stats['graphs']+=1
        for f,H,c in zip(G,Hs,cs):
            T=tuple(sum(1<<t for t,a in enumerate(c) if a==i) for i in range(k))
            for x in f:
                _,N,_,F,out,_=outside_star(n,H,k,f,T,x)
                test_case(n,F,k,x,N,out,stats,True)
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(3,7):
        P=tuple(combinations(range(n),2))
        for bits in data[str(n)]:graph(n,tuple(e for i,e in enumerate(P) if bits>>i&1))
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:graph(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))))
    check(stats['cases']==stats['critical_preserved'],'critical repair coverage')
    print('[R70 CRITICAL REPAIR]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

def abstract_controls():
    stats=Counter();rng=Random(70002)
    for k in range(2,7):
        for _ in range(300):
            demands=tuple(rng.randrange(1,4) for j in range(rng.randrange(1,6)))
            gains={B:tuple(rng.randrange(0,min(d,B.bit_count()-1)+1) for d in demands) for B in range(1,1<<k)}
            p=repair_cover(k,demands,gains,stats)
            oracle=any(all(sum(gains[B][j] for B in part)>=d for j,d in enumerate(demands)) for part in palette_partitions(k))
            check((p is not None)==oracle,'abstract simultaneous repair mismatch')
            possible=all(max_single_gain(k,gains,j)>=d for j,d in enumerate(demands))
            check(not oracle or possible,'single-row relaxation not necessary')
            stats['cases']+=1;stats['feasible']+=oracle;stats['single_row_possible']+=possible
    print('[R70 ABSTRACT REPAIR]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

def run():return dict(partial=order_thirteen(),oracle=controls(),critical=critical_controls(),abstract=abstract_controls())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
