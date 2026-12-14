"""R76: cover low-component strata of quintic order 13 profile (2,4,4,4,4)."""
from quintic_r74_checks import (order_thirteen, burnside, ROOT, check, profiles,
    low_catalog, degrees, bounds, incidence, ordered_count, degree_count, perms, image, nested_budget)
from quintic_profile_checks import oracle_catalog, valid_low
from collections import Counter
from math import factorial, prod
import json

PROFILE=(2,4,4,4,4)
COMPONENTS=((), ((3,4),), ((2,3),(3,4)))

def run():
    prior=json.loads((ROOT/'results/R75.json').read_text(encoding='utf-8'))['cover']
    required={ds for ds,c,h in profiles(5,13)}
    completed={tuple(r['low']) for i in range(65,69) for r in json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8'))['thirteen']}|{tuple(prior['partial_profile'])}
    check(len(required)==prior['required'] and len(completed)==prior['covered'] and prior['partial_complete'] and PROFILE in required-completed,'R76 profile overlap')
    r=len(PROFILE);c=13-r;catalog=[];rows=[]
    components=list(low_catalog(PROFILE,13))
    oracle,low_count=oracle_catalog(PROFILE,13)
    check(len(components)==len(oracle) and {sig for _,sig in components}==oracle,'R76 independent low graph catalog')
    for low,sig in components:
        check(valid_low(PROFILE,13,low),'R76 invalid low graph')
        h=degrees(r,low);dem=tuple(d-x for d,x in zip(PROFILE,h))
        masks=set(incidence(PROFILE,c,dem)) if bounds(5,PROFILE,c,h) else set()
        ordered=ordered_count(PROFILE,c,dem)
        ng=no=nl=0
        for m in masks:
            count=degree_count(tuple(sorted(5-x.bit_count() for x in m)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(m).values())
            ng+=count;no+=mult;nl+=mult*count
        check(no==ordered,'R76 independent ordered incidence discrepancy')
        check(nested_budget(5,PROFILE,c,dem) or not masks,'R76 nested exclusion')
        info=dict(low=[list(e) for e in low],masks=len(masks),graphs=ng,ordered=no,labeled=nl)
        catalog.append(info)
        if low not in COMPONENTS:continue
        autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
        todo=set(masks);bs=[]
        while todo:
            seed=min(todo);orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
            check(orb<=todo,'R76 incidence partition');todo-=orb
            b=burnside(seed,profile=PROFILE,low=low);bs.append(b)
        row=order_thirteen(label='R76',profile=PROFILE,components=(low,))[0]
        check((row['incidences'],row['graphs'],row['ordered'],row['labeled'])==(len(masks),ng,no,nl),'R76 independent coverage discrepancy')
        check(row['graph_orbits']==sum(b['orbits'] for b in bs) and row['incidence_orbits']==len(bs),'R76 Burnside discrepancy')
        check(row['colorings']==row['graph_orbits'] and row['covered_colorable']==ng,'R76 unexpected negative representative')
        rows.append(dict(low=info['low'],row=row,burnside=bs));print('[R76 STRATUM]',json.dumps(dict(low=info['low'],graphs=ng,orbits=row['graph_orbits'],incidence_orbits=len(bs))),flush=True)
    check(len(rows)==len(COMPONENTS) and len({tuple(map(tuple,x['low'])) for x in catalog})==len(catalog),'R76 component coverage')
    cover=dict(prior)
    for k in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull'):cover[k]+=sum(x['row'][k] for x in rows)
    new=sum(x['row']['graphs'] for x in rows);total=sum(x['graphs'] for x in catalog)
    cover.update(r76_profile=list(PROFILE),r76_graphs=new,r76_total_graphs=total,r76_components=len(rows),r76_total_components=sum(x['graphs']>0 for x in catalog))
    check(0<new<total,'R76 partial coverage mismatch')
    return dict(catalog=catalog,rows=rows,cover=cover,oracle_low_graphs=low_count)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
