"""R77: additional quintic (2,4,4,4,4) low-graph strata, exact replay."""
from quintic_r76_checks import (PROFILE, COMPONENTS as OLD_COMPONENTS, ROOT,
    check, low_catalog, degrees, bounds, incidence, ordered_count, degree_count,
    perms, image, nested_budget, order_thirteen, burnside, oracle_catalog, valid_low)
from collections import Counter
from math import factorial, prod
import json

REMAINING=(((2,3),(2,4),(3,4)), ((1,2),(3,4)),
           ((1,2),(2,3),(3,4)), ((1,2),(1,4),(2,3),(3,4)))
COMPONENTS=REMAINING


def catalog():
    previous=json.loads((ROOT/'results/R76.json').read_text(encoding='utf-8'))
    r=len(PROFILE); c=13-r; result=[]; all_masks={}
    low_types=list(low_catalog(PROFILE,13)); oracle,count=oracle_catalog(PROFILE,13)
    check({sig for _,sig in low_types}==oracle and len(low_types)==len(oracle), 'R77 independent low graph catalog')
    check(count==previous['oracle_low_graphs'], 'R77 low graph count')
    for low,_ in low_types:
        check(valid_low(PROFILE,13,low), 'R77 invalid low graph')
        h=degrees(r,low); dem=tuple(d-x for d,x in zip(PROFILE,h))
        masks=set(incidence(PROFILE,c,dem)) if bounds(5,PROFILE,c,h) else set()
        check(nested_budget(5,PROFILE,c,dem) or not masks, 'R77 nested exclusion')
        ng=no=nl=0
        for m in masks:
            ways=degree_count(tuple(sorted(5-x.bit_count() for x in m)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(m).values())
            ng+=ways; no+=mult; nl+=ways*mult
        check(no==ordered_count(PROFILE,c,dem), 'R77 ordered incidence count')
        result.append(dict(low=[list(e) for e in low], masks=len(masks), graphs=ng, ordered=no, labeled=nl))
        all_masks[low]=masks
    check(result==previous['catalog'], 'R77 R76 catalog mismatch')
    check(set(all_masks)==set(OLD_COMPONENTS)|set(REMAINING) and not set(OLD_COMPONENTS)&set(REMAINING), 'R77 catalog partition')
    check({tuple(map(tuple,x['low'])) for x in previous['rows']}==set(OLD_COMPONENTS), 'R77 prior stratum mismatch')
    return previous,result,all_masks


def stratum(low, info, masks):
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
    todo=set(masks); bs=[]
    while todo:
        seed=min(todo); orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R77 incidence partition'); todo-=orb
        bs.append(burnside(seed,profile=PROFILE,low=low))
    row=order_thirteen(label='R77',profile=PROFILE,components=(low,))[0]
    check((row['incidences'],row['graphs'],row['ordered'],row['labeled'])==(info['masks'],info['graphs'],info['ordered'],info['labeled']), 'R77 independent coverage discrepancy')
    check(row['graph_orbits']==sum(b['orbits'] for b in bs) and row['incidence_orbits']==len(bs), 'R77 Burnside discrepancy')
    check(row['colorings']==row['graph_orbits'] and row['covered_colorable']==info['graphs'], 'R77 unexpected negative representative')
    print('[R77 STRATUM]',json.dumps(dict(low=info['low'],graphs=row['graphs'],orbits=row['graph_orbits'],incidence_orbits=len(bs))),flush=True)
    return dict(low=info['low'],row=row,burnside=bs)


def assemble(previous, catalog_rows, rows):
    old=previous['cover']; cover=dict(old)
    done={tuple(map(tuple,x['low'])) for x in rows}
    check(done==set(COMPONENTS) and len(done)==len(rows) and not done&set(OLD_COMPONENTS),'R77 selected coverage mismatch')
    all_done=done|set(OLD_COMPONENTS)
    for k in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull'):
        cover[k]+=sum(x['row'][k] for x in rows)
    new=sum(x['row']['graphs'] for x in rows); total=sum(x['graphs'] for x in catalog_rows)
    included=[x for x in catalog_rows if tuple(map(tuple,x['low'])) in all_done]
    count=old['r76_graphs']+new
    check(count==sum(x['graphs'] for x in included) and 0<new<=total-old['r76_graphs'], 'R77 cumulative coverage discrepancy')
    complete=all_done==set(OLD_COMPONENTS)|set(REMAINING)
    check(complete==(count==total) and total==old['r76_total_graphs'],'R77 closure mismatch')
    cover.update(r77_graphs=new,r77_profile_graphs=count,r77_components=len(all_done),r77_complete=complete,covered=old['covered']+int(complete))
    return dict(rows=rows,cover=cover)


def run(workers=1):
    prev,cat,masks=catalog()
    info={tuple(map(tuple,x['low'])):x for x in cat}
    if workers==1:
        rows=[stratum(low,info[low],masks[low]) for low in COMPONENTS]
    else:
        # Optional parallel replay; default remains sequential on the dashboard.
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=workers) as pool:
            pending=[pool.submit(stratum,low,info[low],masks[low]) for low in COMPONENTS]
            rows=[f.result() for f in pending]
    return assemble(prev,cat,rows)

if __name__=='__main__':
    import sys
    if len(sys.argv)==2:
        _,cat,masks=catalog(); low=REMAINING[int(sys.argv[1])]
        info=next(x for x in cat if tuple(map(tuple,x['low']))==low)
        print(json.dumps(stratum(low,info,masks[low]),sort_keys=True),flush=True)
    else:print(json.dumps(run(),sort_keys=True),flush=True)
