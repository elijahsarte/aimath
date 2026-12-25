"""R71: exact capped Pareto partition certificates and minimal Hall-row cores.
Read-only; all comparisons use integers and actual R70 palette gain tables.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
import json
from palette_deficit_checks import (deficit_data, repair_cover, max_single_gain,
    palette_partitions, checked_coloring, degrees, outside_star, make_core, ROOT,
    TARGET, SEEDS, check)


def frontier(vectors):
    """Keep only componentwise maximal vectors, with deterministic order."""
    result=[]
    for v in sorted(set(vectors), key=lambda v:(-sum(v),v)):
        if not any(all(a<=b for a,b in zip(v,w)) for w in result):
            result.append(v)
    return tuple(sorted(result))


def pareto(k, demand, gains, stats):
    """Least-color decomposition; capped addition preserves dominance."""
    @lru_cache(None)
    def go(mask):
        if not mask:return ((0,)*len(demand),)
        pivot=mask&-mask; rest=mask^pivot; sub=rest; vals=[]
        while True:
            B=pivot|sub
            vals.extend(tuple(min(d,a+b) for d,a,b in zip(demand,gains[B],tail))
                        for tail in go(mask^B))
            if not sub:break
            sub=(sub-1)&rest
        stats['generated_vectors']+=len(vals)
        ans=frontier(vals);stats['retained_vectors']+=len(ans)
        return ans
    ans=go((1<<k)-1);stats['mask_states']+=go.cache_info().currsize
    return ans


def verify_case(k,demand,gains,stats,critical=False):
    stats['cases']+=1;stats['rows']+=len(demand)
    if not demand:
        stats['direct']+=1;return
    parts=palette_partitions(k)
    # Independent exhaustive partition vectors, with independent dominance test.
    raw={tuple(min(d,sum(gains[B][j] for B in p)) for j,d in enumerate(demand)) for p in parts}
    exact={v for v in raw if not any(v!=w and all(a<=b for a,b in zip(v,w)) for w in raw)}
    f=pareto(k,demand,gains,stats)
    check(set(f)==exact,'R71 Pareto oracle mismatch')
    stats['partition_checks']+=len(parts);stats['frontier_vectors']+=len(f)
    feasible=demand in raw
    check(feasible==(repair_cover(k,demand,gains,Counter()) is not None),'R71 previous repair mismatch')
    stats['feasible']+=feasible
    single=all(max_single_gain(k,gains,j)>=d for j,d in enumerate(demand))
    check(not feasible or single,'R71 invalid single-row relaxation')
    stats['single_possible']+=single
    # A projection is feasible iff some retained vector meets every selected demand.
    def good(ids):return any(all(v[j]==demand[j] for j in ids) for v in f)
    def oracle(ids):return any(all(v[j]==demand[j] for j in ids) for v in raw)
    if not feasible:
        core=list(range(len(demand)))
        for j in tuple(core):
            q=[i for i in core if i!=j]
            if not good(q):core=q
        check(core and not oracle(core),'R71 invalid obstruction core')
        for j in core:
            check(oracle([i for i in core if i!=j]),'R71 nonminimal core')
        stats['cores']+=1;stats['core_rows']+=len(core);stats['core_'+str(len(core))]+=1
        stats['strict_core']+=len(core)<len(demand)
        stats['joint_only_core']+=len(core)>1
        # Weighted capped projection: exact integer gap, witness is the retained vector maximum.
        cap=max(sum(v[j] for j in core) for v in f);need=sum(demand[j] for j in core)
        check(cap<need and cap==max(sum(v[j] for j in core) for v in raw),'R71 projected bound')
        stats['projection_gap']+=need-cap
        # Weaker additive upper bound: cap each block separately; still permits duplicate credit.
        upper=max(sum(min(demand[j],gains[B][j]) for B in p for j in core) for p in parts)
        check(upper>=cap,'R71 additive upper bound too small')
        stats['additive_obstruction']+=upper<need
        stats['capped_only_obstruction']+=upper>=need
    if critical:
        check(not feasible and all(d==1 for d in demand),'R71 critical repair or nonunit shortage')
        stats['critical_preserved']+=1


def graph_controls():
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
                rows,gains=deficit_data(n,F,k,N,T)
                verify_case(k,tuple(d for _,_,d in rows),gains,stats)
    return dict(stats)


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
                rows,gains=deficit_data(n,F,k,N,out)
                verify_case(k,tuple(d for _,_,d in rows),gains,stats,True)
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(3,7):
        P=tuple(combinations(range(n),2))
        for bits in data[str(n)]:graph(n,tuple(e for i,e in enumerate(P) if bits>>i&1))
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:graph(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))))
    return dict(stats)


def abstract_controls():
    stats=Counter();rng=Random(70002)
    for k in range(2,7):
        for _ in range(300):
            demand=tuple(rng.randrange(1,4) for j in range(rng.randrange(1,6)))
            gains={B:tuple(rng.randrange(0,min(d,B.bit_count()-1)+1) for d in demand) for B in range(1,1<<k)}
            verify_case(k,demand,gains,stats)
    return dict(stats)


def arithmetic():
    s=Counter()
    for u,h,b,r in product(range(9),repeat=4):
        if u<=min(h,b):
            g=min(h,b)-u
            check(u+g==min(h,b) and (r<=min(h,b))==(max(0,r-u)<=g),'capacity/gain identity')
            s['gain_rows']+=1
    for d,a,b in product(range(16),repeat=3):
        check((d<=a+b)==(max(0,d-a)<=b)==(d<=min(d,a)+min(d,b)),'residual/cap identity')
        check(min(d,min(d,a)+b)==min(d,a+b),'capped accumulation')
        s['residual_rows']+=1
    for d,a,b,c in product(range(9),repeat=4):
        if a<=b:
            check(min(d,a+c)<=min(d,b+c),'capped dominance')
            s['dominance_rows']+=1
    for a,b,w,x,y,z in product(range(4),repeat=6):
        if a<=x and b<=y:
            check(w*a+z*b<=w*x+z*y,'weighted demand')
            s['weighted_rows']+=1
    return dict(s)


def run():
    result=dict(arithmetic=arithmetic(),oracle=graph_controls(),critical=critical_controls(),abstract=abstract_controls())
    prev=json.loads((ROOT/'results/R70.json').read_text())
    for key in ('oracle','critical','abstract'):
        a=result[key];b=prev[key]
        check(a['cases']==b['cases'] and a.get('feasible',0)==b.get('recoverable',b.get('feasible',0)),'R71 historical classification mismatch')
        check(a.get('single_possible',0)==b['single_row_possible'],'R71 historical single-row mismatch')
        if key!='abstract':check(a['rows']==b['deficient_rows'],'R71 historical row mismatch')
        if key=='critical':check(a['critical_preserved']==b['critical_preserved'] and a['graphs']==b['graphs'],'R71 critical count mismatch')
    return result

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
