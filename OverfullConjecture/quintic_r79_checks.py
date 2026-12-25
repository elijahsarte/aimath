"""R79: independent low-stratum enumeration for profile (3,4,4,4,4,4)."""
from quintic_r76_checks import (ROOT, check, profiles, low_catalog, degrees, bounds,
    incidence, ordered_count, degree_count, perms, image, nested_budget,
    order_thirteen, burnside, oracle_catalog, valid_low)
from collections import Counter
from math import factorial, prod
import json

PROFILE=(3,4,4,4,4,4)
COMPONENTS=(((0,1),(4,5)), ((3,4),(3,5),(4,5)), ((2,3),(3,4),(4,5)), ((1,2),(3,4),(4,5)), ((2,3),(2,5),(3,4),(4,5)), ((0,1),(3,4),(4,5)))
KEYS=('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')

def catalog():
    prior=json.loads((ROOT/'results/R78.json').read_text(encoding='utf-8'))['cover']
    required={ds for ds,c,h in profiles(5,13)}
    completed={tuple(row['low']) for i in range(65,69) for row in json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8'))['thirteen']}
    check(prior['partial_complete'] and prior['r77_complete'] and prior['r78_complete'],'R79 preceding profile incomplete')
    completed|={tuple(prior['partial_profile']),tuple(prior['r76_profile']),tuple(prior['r78_profile'])}
    check(len(completed)==prior['covered'] and len(required)==prior['required'] and completed<=required and PROFILE in required-completed,'R79 profile ledger')
    r=len(PROFILE);c=13-r;rows=[];all_masks={}
    types=list(low_catalog(PROFILE,13));oracle,nlow=oracle_catalog(PROFILE,13)
    check(len(types)==len(oracle) and {sig for _,sig in types}==oracle,'R79 low catalog discrepancy')
    for low,_ in types:
        check(valid_low(PROFILE,13,low),'R79 invalid low graph')
        h=degrees(r,low);dem=tuple(d-x for d,x in zip(PROFILE,h))
        masks=set(incidence(PROFILE,c,dem)) if bounds(5,PROFILE,c,h) else set()
        check(nested_budget(5,PROFILE,c,dem) or not masks,'R79 nested exclusion')
        ng=no=nl=0
        for m in masks:
            count=degree_count(tuple(sorted(5-x.bit_count() for x in m)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(m).values())
            ng+=count;no+=mult;nl+=count*mult
        check(no==ordered_count(PROFILE,c,dem),'R79 ordered incidence discrepancy')
        rows.append(dict(low=[list(e) for e in low],masks=len(masks),graphs=ng,ordered=no,labeled=nl))
        all_masks[low]=masks
    check(len(all_masks)==len(rows) and set(COMPONENTS)<=set(all_masks),'R79 selected stratum missing')
    return prior,rows,all_masks,nlow

def stratum(low,info,masks):
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
    todo=set(masks);bs=[]
    while todo:
        seed=min(todo);orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R79 incidence partition');todo-=orb
        bs.append(burnside(seed,profile=PROFILE,low=low))
    row=order_thirteen(label='R79',profile=PROFILE,components=(low,))[0]
    check((row['incidences'],row['graphs'],row['ordered'],row['labeled'])==(info['masks'],info['graphs'],info['ordered'],info['labeled']),'R79 independent coverage discrepancy')
    check(row['graph_orbits']==sum(b['orbits'] for b in bs) and row['incidence_orbits']==len(bs),'R79 Burnside mismatch')
    check(row['colorings']==row['graph_orbits'] and row['covered_colorable']==info['graphs'],'R79 unexpected negative representative')
    print('[R79 STRATUM]',json.dumps(dict(low=info['low'],graphs=row['graphs'],orbits=row['graph_orbits'],incidence_orbits=len(bs))),flush=True)
    return dict(low=info['low'],row=row,burnside=bs)

def run(workers=1):
    prior,cat,masks,nlow=catalog()
    info={tuple(map(tuple,x['low'])):x for x in cat}
    if workers==1:
        rows=[stratum(low,info[low],masks[low]) for low in COMPONENTS]
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=workers) as pool:
            futures=[pool.submit(stratum,low,info[low],masks[low]) for low in COMPONENTS]
            rows=[f.result() for f in futures]
    covered={tuple(map(tuple,x['low'])) for x in rows}
    check(len(covered)==len(rows) and covered==set(COMPONENTS),'R79 stratum overlap')
    cover=dict(prior)
    for k in KEYS:cover[k]+=sum(x['row'][k] for x in rows)
    new=sum(x['row']['graphs'] for x in rows);total=sum(x['graphs'] for x in cat)
    check(new==sum(info[x]['graphs'] for x in covered) and 0<new<=total,'R79 coverage')
    complete=covered=={low for low in masks if info[low]['graphs']>0}
    check(complete==(new==total),'R79 completeness discrepancy')
    cover.update(r79_profile=list(PROFILE),r79_graphs=new,r79_total_graphs=total,r79_components=len(rows),r79_total_components=sum(x['graphs']>0 for x in cat),r79_complete=complete,covered=prior['covered']+int(complete))
    return dict(catalog=cat,rows=rows,cover=cover,oracle_low_graphs=nlow)

if __name__=='__main__':
    import sys
    print(json.dumps(run(workers=int(sys.argv[1]) if len(sys.argv)>1 else 1),sort_keys=True),flush=True)
