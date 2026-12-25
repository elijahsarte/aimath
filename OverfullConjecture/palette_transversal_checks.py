"""R73: exact transversal dual of capped palette repair, no Lean promotion."""
from collections import Counter
from itertools import combinations, product
from random import Random
import json
from batch_seven_checks import pareto
from palette_deficit_checks import (ROOT, check, palette_partitions, deficit_data,
    checked_coloring, degrees, outside_star, make_core)


def antichain(masks):
    """Inclusion-minimal members of a finite bitmask family."""
    out=[]
    for m in sorted(set(masks), key=lambda x:(x.bit_count(),x)):
        if not any(t&m==t for t in out):out.append(m)
    return tuple(out)


def transversals(edges, stats):
    """Minimal hitting sets; empty edge correctly makes hitting impossible."""
    T=(0,)
    for e in antichain(edges):
        candidates=[]
        for t in T:
            if t&e:candidates.append(t)
            else:
                candidates.extend(t|(1<<j) for j in range(e.bit_length()) if e>>j&1)
        stats['transversal_candidates']+=len(candidates)
        T=antichain(candidates)
        stats['transversal_states']+=len(T)
    return T


def verify_case(k,demand,gains,stats,critical=False):
    stats['cases']+=1
    if not demand:
        stats['direct']+=1;return
    r=len(demand);full=(1<<r)-1
    # Derive masks from Pareto vectors; independent oracle uses raw partitions.
    f=pareto(k,demand,gains,Counter())
    fail=lambda v:sum(1<<j for j,d in enumerate(demand) if v[j]<d)
    E=antichain(fail(v) for v in f)
    T=transversals(E,stats)
    parts=palette_partitions(k)
    raw=[sum(1<<j for j,d in enumerate(demand) if sum(gains[B][j] for B in p)<d) for p in parts]
    stats['partition_checks']+=len(parts);stats['rows']+=r
    check(set(E)==set(antichain(raw)), 'R73 Pareto failure antichain mismatch')
    # Independent exhaustive subsets, without using antichain or transversal routine.
    bad={s for s in range(1<<r) if all(s&e for e in raw)}
    expected={s for s in bad if not any((s^(1<<j)) in bad for j in range(r) if s>>j&1)}
    stats['subset_checks']+=1<<r
    check(set(T)==expected,'R73 minimal transversal mismatch')
    check(all((s in bad)==any(t&s==t for t in T) for s in range(1<<r)),'R73 core upward closure mismatch')
    # Dualization recovers the minimal failure sets, including degenerate cases.
    check(set(transversals(T,stats))==set(E),'R73 transversal involution mismatch')
    stats['failure_edges']+=len(E)
    if 0 in raw:
        check(not T and not bad and not critical,'R73 false obstruction')
        stats['feasible']+=1;return
    check(T and full in bad,'R73 missing full obstruction')
    stats['obstructed']+=1;stats['all_cores']+=len(T)
    m=min(t.bit_count() for t in T);M=max(t.bit_count() for t in T)
    minimum=[t for t in T if t.bit_count()==m]
    stats['minimum_cores']+=len(minimum);stats['min_size_'+str(m)]+=1
    stats['multiple_cores']+=len(T)>1;stats['mixed_sizes']+=M>m
    # Reproduce R71 greedy deletion, and detect strictly smaller alternatives.
    greedy=full
    for j in range(r):
        if greedy^(1<<j) in bad:greedy^=1<<j
    check(greedy in expected,'R73 R71 deletion core mismatch')
    stats['greedy_suboptimal']+=greedy.bit_count()>m
    essential=full;union=0
    for t in minimum:essential&=t;union|=t
    stats['essential_min_rows']+=essential.bit_count();stats['alternative_min_rows']+=(union^essential).bit_count()
    # Minimal core certificates: each row deletion has an explicit satisfying partition.
    for t in T:
        for j in range(r):
            if t>>j&1:
                witness=next((i for i,e in enumerate(raw) if not ((t^(1<<j))&e)),None)
                check(witness is not None and raw[witness]&(1<<j),'R73 missing deletion witness')
                stats['deletion_witnesses']+=1
    if critical:
        check(all(d==1 for d in demand),'R73 critical nonunit demand')
        stats['critical_preserved']+=1


def graph_controls():
    s=Counter();rng=Random(70001)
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
                verify_case(k,tuple(d for _,_,d in rows),gains,s)
    return dict(s)


def critical_controls():
    s=Counter()
    def graph(n,G):
        k=max(degrees(n,G),default=0)
        if not k or checked_coloring(n,G,k) is not None:return
        Hs=[G[:j]+G[j+1:] for j in range(len(G))];cs=[checked_coloring(n,H,k) for H in Hs]
        if any(c is None for c in cs):return
        s['graphs']+=1
        for e,H,c in zip(G,Hs,cs):
            T=tuple(sum(1<<t for t,a in enumerate(c) if a==i) for i in range(k))
            for x in e:
                _,N,_,F,out,_=outside_star(n,H,k,e,T,x)
                rows,gains=deficit_data(n,F,k,N,out)
                verify_case(k,tuple(d for _,_,d in rows),gains,s,True)
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(3,7):
        P=tuple(combinations(range(n),2))
        for bits in data[str(n)]:graph(n,tuple(e for i,e in enumerate(P) if bits>>i&1))
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:graph(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))))
    return dict(s)


def abstract_controls():
    s=Counter();rng=Random(70002)
    for k in range(2,7):
        for _ in range(300):
            d=tuple(rng.randrange(1,4) for j in range(rng.randrange(1,6)))
            gains={B:tuple(rng.randrange(0,min(v,B.bit_count()-1)+1) for v in d) for B in range(1,1<<k)}
            verify_case(k,d,gains,s)
    return dict(s)


def hypergraph_controls():
    s=Counter()
    # Exhaust every hypergraph on <=3 rows, plus deterministic 4/5-row controls.
    rng=Random(73001)
    for r in range(6):
        universe=range(1<<r)
        families=range(1<<(1<<r)) if r<=3 else [rng.getrandbits(1<<r) for _ in range(600)]
        for family in families:
            edges=[e for e in universe if family>>e&1]
            T=transversals(edges,s)
            brute={t for t in universe if all(t&e for e in edges)}
            expected={t for t in brute if not any(t^(1<<j) in brute for j in range(r) if t>>j&1)}
            check(set(T)==expected,'R73 hypergraph oracle mismatch')
            check(set(transversals(T,s))==set(antichain(edges)),'R73 hypergraph dual mismatch')
            s['families']+=1;s['subset_checks']+=len(universe)
    return dict(s)


def run():
    result=dict(oracle=graph_controls(),critical=critical_controls(),abstract=abstract_controls(),hypergraph=hypergraph_controls())
    prev=json.loads((ROOT/'results/R71.json').read_text())
    for name in ('oracle','critical','abstract'):
        a=result[name];b=prev[name]
        for field in ('cases','direct','feasible','rows','partition_checks'):
            check(a.get(field,0)==b.get(field,0),'R73 baseline mismatch '+name+' '+field)
        check(a['obstructed']==b['cores'],'R73 baseline core mismatch')
        check(a['all_cores']>=a['minimum_cores']>=a['obstructed'],'R73 core count invalid')
    check(result['critical']['critical_preserved']==192,'R73 critical regression')
    return result

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
