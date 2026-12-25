"""R82: independent low-stratum enumeration for profile (3,3,4,4,4)."""
from quintic_r76_checks import (ROOT, check, profiles, low_catalog, degrees, bounds,
    incidence, ordered_count, degree_count, perms, image, nested_budget,
    order_thirteen, burnside, oracle_catalog, valid_low)
from collections import Counter
from math import factorial, prod
import json

PROFILE=(3,3,4,4,4)
COMPONENTS=((),)
KEYS=('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull')

def catalog():
    prior=json.loads((ROOT/'results/R81.json').read_text(encoding='utf-8'))['cover']
    required={ds for ds,c,h in profiles(5,13)}
    completed={tuple(row['low']) for i in range(65,69) for row in json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8'))['thirteen']}
    check(prior['partial_complete'] and prior['r77_complete'] and prior['r78_complete'] and prior['r81_complete'],'R82 preceding profile incomplete')
    completed|={tuple(prior['partial_profile']),tuple(prior['r76_profile']),tuple(prior['r78_profile']),tuple(prior['r79_profile'])}
    check(len(completed)==prior['covered'] and len(required)==prior['required'] and completed<=required and PROFILE in required-completed,'R82 profile ledger')
    r=len(PROFILE);c=13-r;rows=[];all_masks={}
    types=list(low_catalog(PROFILE,13));oracle,nlow=oracle_catalog(PROFILE,13)
    check(len(types)==len(oracle) and {sig for _,sig in types}==oracle,'R82 low catalog discrepancy')
    for low,_ in types:
        check(valid_low(PROFILE,13,low),'R82 invalid low graph')
        h=degrees(r,low);dem=tuple(d-x for d,x in zip(PROFILE,h))
        masks=set(incidence(PROFILE,c,dem)) if bounds(5,PROFILE,c,h) else set()
        check(nested_budget(5,PROFILE,c,dem) or not masks,'R82 nested exclusion')
        ng=no=nl=0
        for m in masks:
            count=degree_count(tuple(sorted(5-x.bit_count() for x in m)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(m).values())
            ng+=count;no+=mult;nl+=count*mult
        check(no==ordered_count(PROFILE,c,dem),'R82 ordered incidence discrepancy')
        rows.append(dict(low=[list(e) for e in low],masks=len(masks),graphs=ng,ordered=no,labeled=nl))
        all_masks[low]=masks
    check(len(all_masks)==len(rows) and set(COMPONENTS)<=set(all_masks),'R82 selected stratum missing')
    return prior,rows,all_masks,nlow

def census(low,info,masks):
    """Full independent incidence-orbit and major fixed-point census.

    The count is not a coloring certificate. The identity fixed-point count
    is the number of major completions for each seed; multiplying by the
    low-mask orbit size independently reconstructs the stratum's graph count.
    """
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
    todo=set(masks);bs=[];weighted=0;weighted_labeled=0;ordered=0
    while todo:
        seed=min(todo);orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R82 incidence partition');todo-=orb
        b=burnside(seed,profile=PROFILE,low=low)
        identity=degree_count(tuple(sorted(5-x.bit_count() for x in seed)))
        hist={int(k):v for k,v in b['histogram'].items()}
        check(sum(hist.values())==b['group'] and sum(k*v for k,v in hist.items())==b['fixed_sum'] and b['fixed_sum']==b['orbits']*b['group'],'R82 Burnside histogram arithmetic')
        check(max(hist)==identity and 0<=b['orbits']<=identity,'R82 identity fixed-point bound')
        mult=factorial(len(seed))//prod(factorial(t) for t in Counter(seed).values())
        check(all(factorial(len(m))//prod(factorial(t) for t in Counter(m).values())==mult for m in orb),'R82 ordered multiplicity transport')
        weighted+=len(orb)*identity;weighted_labeled+=len(orb)*identity*mult;ordered+=len(orb)*mult
        bs.append(b)
    check((weighted,weighted_labeled,ordered)==(info['graphs'],info['labeled'],info['ordered']),'R82 census weighted coverage mismatch')
    print('[R82 CENSUS]',json.dumps(dict(low=info['low'],graphs=weighted,orbits=sum(b['orbits'] for b in bs),incidence_orbits=len(bs))),flush=True)
    return dict(low=info['low'],graphs=weighted,graph_orbits=sum(b['orbits'] for b in bs),incidence_orbits=len(bs),burnside=bs)

def stratum(low,info,masks,cert=None):
    if cert is None:cert=census(low,info,masks)
    bs=cert['burnside']
    row=order_thirteen(label='R82',profile=PROFILE,components=(low,))[0]
    check((row['incidences'],row['graphs'],row['ordered'],row['labeled'])==(info['masks'],info['graphs'],info['ordered'],info['labeled']),'R82 independent coverage discrepancy')
    check(row['graph_orbits']==sum(b['orbits'] for b in bs) and row['incidence_orbits']==len(bs),'R82 Burnside mismatch')
    check(row['colorings']==row['graph_orbits'] and row['covered_colorable']==info['graphs'],'R82 unexpected negative representative')
    print('[R82 STRATUM]',json.dumps(dict(low=info['low'],graphs=row['graphs'],orbits=row['graph_orbits'],incidence_orbits=len(bs))),flush=True)
    return dict(low=info['low'],row=row,burnside=bs)

def run(workers=1):
    prior,cat,masks,nlow=catalog()
    info={tuple(map(tuple,x['low'])):x for x in cat}
    if workers==1:
        counts=[census(low,info[low],masks[low]) for low in info]
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=workers) as pool:
            futures=[pool.submit(census,low,info[low],masks[low]) for low in info]
            counts=[f.result() for f in futures]
    by_low={tuple(map(tuple,x['low'])):x for x in counts}
    rows=[stratum(low,info[low],masks[low],by_low[low]) for low in COMPONENTS]
    return assemble(prior,cat,masks,nlow,counts,rows)

def assemble(prior,cat,masks,nlow,counts,rows):
    info={tuple(map(tuple,x['low'])):x for x in cat}
    by_low={tuple(map(tuple,x['low'])):x for x in counts}
    check(len(counts)==len(by_low)==len(info) and set(by_low)==set(info),'R82 incomplete census')
    for low,entry in by_low.items():
        check(entry['graphs']==info[low]['graphs'] and entry['incidence_orbits']==len(entry['burnside']) and entry['graph_orbits']==sum(b['orbits'] for b in entry['burnside']),'R82 census row mismatch')
    for x in rows:
        low=tuple(map(tuple,x['low']));entry=by_low[low]
        check(x['burnside']==entry['burnside'] and x['row']['graphs']==entry['graphs'] and x['row']['graph_orbits']==entry['graph_orbits'] and x['row']['colorings']==entry['graph_orbits'] and x['row']['covered_colorable']==entry['graphs'],'R82 colorability/census mismatch')
    covered={tuple(map(tuple,x['low'])) for x in rows}
    check(len(covered)==len(rows) and covered==set(COMPONENTS),'R82 stratum overlap')
    cover=dict(prior)
    for k in KEYS:cover[k]+=sum(x['row'][k] for x in rows)
    new=sum(x['row']['graphs'] for x in rows);total=sum(x['graphs'] for x in cat)
    check(new==sum(info[x]['graphs'] for x in covered) and 0<new<=total,'R82 coverage')
    complete=covered=={low for low in masks if info[low]['graphs']>0}
    check(complete==(new==total),'R82 completeness discrepancy')
    cover.update(r82_profile=list(PROFILE),r82_graphs=new,r82_total_graphs=total,r82_components=len(rows),r82_total_components=sum(x['graphs']>0 for x in cat),r82_complete=complete,covered=prior['covered']+int(complete))
    return dict(catalog=cat,census=counts,rows=rows,cover=cover,oracle_low_graphs=nlow)

if __name__=='__main__':
    import sys
    print(json.dumps(run(workers=int(sys.argv[1]) if len(sys.argv)>1 else 1),sort_keys=True),flush=True)
