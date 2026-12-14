"""R75: close the final two incidence orbits of quintic profile (2,3,3,3)."""
from quintic_r74_checks import (order_thirteen, burnside, SEEDS as R74_SEEDS,
    R69_SEEDS, R70_SEEDS, TARGET, ROOT, check, profiles, low_catalog, degrees,
    bounds, incidence, ordered_count, degree_count)
from itertools import permutations
from collections import Counter
from math import factorial, prod
import json

SEEDS=((0,1,1,2,2,4,10,12,12),(1,1,2,2,4,4,8,10,12))

def run():
    r=len(TARGET);c=13-r
    autos=[p for p in permutations(range(r)) if all(TARGET[i]==TARGET[p[i]] for i in range(r))]
    def orbit(seed):
        return {tuple(sorted(sum(1<<p[i] for i in range(r) if m>>i&1) for m in seed)) for p in autos}
    def counts(masks):
        ng=no=nl=0
        for m in masks:
            count=degree_count(tuple(sorted(5-x.bit_count() for x in m)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(m).values())
            ng+=count;no+=mult;nl+=mult*count
        return ng,no,nl
    old=set();new=set()
    for seed in R69_SEEDS+R70_SEEDS+R74_SEEDS:
        o=orbit(seed);check(not old&o,'R75 previous orbit overlap');old|=o
    for seed in SEEDS:
        o=orbit(seed);check(not (old|new)&o,'R75 new orbit overlap');new|=o
    allowed=set();full_ordered=0
    for low,_ in low_catalog(TARGET,13):
        h=degrees(r,low)
        if not bounds(5,TARGET,c,h):continue
        target=tuple(d-x for d,x in zip(TARGET,h));a=set(incidence(TARGET,c,target))
        check(not low or not a,'R75 unaccounted nonempty low graph')
        allowed|=a;full_ordered+=ordered_count(TARGET,c,target)
    check(old|new==allowed,'R75 incomplete incidence cover')
    base=json.loads((ROOT/'results/R74.json').read_text(encoding='utf-8'))['cover']
    check(counts(old)[0]==base['partial_graphs'] and len(old)==base['partial_incidence_masks'],'R75 prior ledger mismatch')
    check(counts(allowed)[0]==base['partial_total_graphs'] and len(allowed)==base['partial_total_incidence_masks'] and counts(allowed)[1]==full_ordered==base['partial_full_ordered'],'R75 total ledger mismatch')
    rows=[];bs=[]
    for seed in SEEDS:
        a=orbit(seed);rr=order_thirteen((seed,),label='R75');check(len(rr)==1,'R75 row count');row=rr[0]
        check((row['graphs'],row['ordered'],row['labeled'])==counts(a) and row['incidences']==len(a) and row['incidence_orbits']==1,'R75 independent incidence count mismatch')
        b=burnside(seed);check(b['orbits']==row['graph_orbits'],'R75 Burnside disagreement')
        check(row['graphs']==row['covered_colorable'] and row['colorings']==row['graph_orbits'],'R75 expected all representatives colorable')
        rows.append(row);bs.append(b);print('[R75 BURNSIDE]',json.dumps(b),flush=True)
    cover=dict(base)
    for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull'):cover[key]+=sum(row[key] for row in rows)
    check(sum(row['graphs'] for row in rows)==counts(new)[0],'R75 new graph count mismatch')
    cover.update(covered=base['covered']+1,partial_graphs=counts(allowed)[0],partial_incidence_masks=len(allowed),partial_incidence_orbits=len(R69_SEEDS+R70_SEEDS+R74_SEEDS+SEEDS),partial_complete=True)
    return dict(partial=rows,cover=cover,burnside=bs)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
