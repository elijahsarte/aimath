"""R80: independent low-stratum enumeration for profile (3,4,4,4,4,4)."""
from quintic_r76_checks import (ROOT, check, profiles, low_catalog, degrees, bounds,
    incidence, ordered_count, degree_count, perms, image, nested_budget,
    order_thirteen, burnside, oracle_catalog, valid_low)
from collections import Counter
from math import factorial, prod
import json

PROFILE=(3,4,4,4,4,4)
COMPONENTS=(((1,2),(3,4),(3,5),(4,5)), ((1,2),(2,3),(3,4),(4,5)), ((0,1),(2,3),(4,5)))
KEYS=('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')

def catalog():
    from quintic_r79_checks import catalog as previous_catalog
    base,cat,masks,nlow=previous_catalog()
    prior=json.loads((ROOT/'results/R79.json').read_text(encoding='utf-8'))
    check(cat==prior['catalog'] and nlow==prior['oracle_low_graphs'],'R80 catalog discrepancy')
    info={tuple(map(tuple,x['low'])):x for x in cat}
    old={tuple(map(tuple,x['low'])) for x in prior['rows']}
    feasible={k for k,v in info.items() if v['graphs']>0}
    check(len(old)==len(prior['rows'])==prior['cover']['r79_components'] and old<=feasible,'R80 prior strata mismatch')
    check(not old&set(COMPONENTS) and set(COMPONENTS)<=feasible-old,'R80 overlapping or infeasible strata')
    check(sum(info[k]['graphs'] for k in old)==prior['cover']['r79_graphs'] and sum(v['graphs'] for v in info.values())==prior['cover']['r79_total_graphs'],'R80 prior count mismatch')
    for k in KEYS:
        check(prior['cover'][k]==base[k]+sum(x['row'][k] for x in prior['rows']),'R80 prior cumulative arithmetic')
    return prior,cat,masks,nlow

def stratum(low,info,masks):
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
    todo=set(masks);bs=[]
    while todo:
        seed=min(todo);orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R80 incidence partition');todo-=orb
        bs.append(burnside(seed,profile=PROFILE,low=low))
    row=order_thirteen(label='R80',profile=PROFILE,components=(low,))[0]
    check((row['incidences'],row['graphs'],row['ordered'],row['labeled'])==(info['masks'],info['graphs'],info['ordered'],info['labeled']),'R80 independent coverage discrepancy')
    check(row['graph_orbits']==sum(b['orbits'] for b in bs) and row['incidence_orbits']==len(bs),'R80 Burnside mismatch')
    check(row['colorings']==row['graph_orbits'] and row['covered_colorable']==info['graphs'],'R80 unexpected negative representative')
    print('[R80 STRATUM]',json.dumps(dict(low=info['low'],graphs=row['graphs'],orbits=row['graph_orbits'],incidence_orbits=len(bs))),flush=True)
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
    check(len(covered)==len(rows) and covered==set(COMPONENTS),'R80 stratum overlap')
    old={tuple(map(tuple,x['low'])) for x in prior['rows']}
    check(not old&covered,'R80 overlap with R79')
    cover=dict(prior['cover'])
    for k in KEYS:cover[k]+=sum(x['row'][k] for x in rows)
    new=sum(x['row']['graphs'] for x in rows);total=sum(x['graphs'] for x in cat)
    count=prior['cover']['r79_graphs']+new
    check(new==sum(info[x]['graphs'] for x in covered) and count==sum(info[x]['graphs'] for x in old|covered),'R80 cumulative coverage')
    complete=(old|covered)=={low for low in masks if info[low]['graphs']>0}
    check(complete==(count==total) and total==cover['r79_total_graphs'],'R80 completeness discrepancy')
    cover.update(r80_graphs=new,r80_profile_graphs=count,r80_components=len(old|covered),r80_complete=complete,covered=cover['covered']+int(complete))
    return dict(rows=rows,cover=cover,oracle_low_graphs=nlow)

if __name__=='__main__':
    import sys
    print(json.dumps(run(workers=int(sys.argv[1]) if len(sys.argv)>1 else 1),sort_keys=True),flush=True)
