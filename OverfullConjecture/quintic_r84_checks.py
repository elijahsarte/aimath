"""R84: disjoint continuation of the R83 triangle incidence orbit partition."""
import json
from concurrent.futures import ProcessPoolExecutor
from quintic_r83_checks import ROOT, check, PROFILE, LOW, catalog, perms, image, block

START=40
STOP=92

def partition(masks, ledger):
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in LOW}==set(LOW))
    todo=set(masks); rows=[]
    while todo:
        seed=min(todo); orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R84 incidence partition');todo-=orb;rows.append((seed,orb))
    check(len(rows)==len(ledger['burnside'])==ledger['incidence_orbits'],'R84 census size')
    ranked=sorted(zip(rows,ledger['burnside']),key=lambda x:(x[1]['orbits'],x[0][0]))
    check(sum(b['orbits'] for _,b in ranked)==ledger['graph_orbits'],'R84 census total')
    return ranked

def job(item):
    (seed,orb),b=item
    return block(seed,orb,b)

def assemble(previous, ranked, rows, ledger):
    old=previous['rows'];expected=[list(seed) for (seed,orb),b in ranked[:START]]
    check([x['seed'] for x in old]==expected,'R84 R83 prefix mismatch')
    check([x['seed'] for x in rows]==[list(seed) for (seed,orb),b in ranked[START:STOP]],'R84 new prefix mismatch')
    check(len({tuple(x['seed']) for x in old+rows})==STOP,'R84 duplicate seed')
    for row,((seed,orb),b) in zip(old+rows,ranked):
        check(row['burnside']==b and row['colorings']==b['orbits'] and row['masks']==len(orb),'R84 count mismatch')
        check(row['matching']+row['legacy']+row['exact']==row['colorings'],'R84 missing witness')
    cover=dict(previous['cover']); new=sum(x['graphs'] for x in rows)
    for key in ('graphs','labeled','colorings','ordered'):cover[key]+=sum(x[key] for x in rows)
    cover['covered_colorable']+=new
    combined=sum(x['graphs'] for x in old+rows)
    check(sum(x['graphs'] for x in old)==cover['r83_graphs'] and combined<=ledger['graphs'],'R84 old/combined graph count')
    complete=STOP==len(ranked)
    check(not complete or (combined==ledger['graphs'] and sum(x['colorings'] for x in old+rows)==ledger['graph_orbits']),'R84 closure mismatch')
    cover.update(r84_graphs=new,r84_profile_graphs=cover['r83_profile_graphs']+new,r84_triangle_graphs=combined,r84_blocks=STOP,r84_triangle_complete=complete)
    return dict(rows=rows,cover=cover)

def run(workers=1):
    previous=json.loads((ROOT/'results/R83.json').read_text(encoding='utf-8'))
    baseline=json.loads((ROOT/'results/R82.json').read_text(encoding='utf-8'))
    _,cat,masks,nlow=catalog()
    check(cat==baseline['catalog'] and nlow==baseline['oracle_low_graphs'],'R84 catalog mismatch')
    ledger=next(x for x in baseline['census'] if tuple(map(tuple,x['low']))==LOW)
    ranked=partition(masks[LOW],ledger)
    check(previous['cover']['r83_blocks']==START and STOP<=len(ranked),'R84 selection')
    for k in ('graphs','labeled','colorings','ordered'):
        check(previous['cover'][k]==baseline['cover'][k]+sum(x[k] for x in previous['rows']),'R84 prior total')
    selected=ranked[START:STOP]
    if workers==1:rows=list(map(job,selected))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:rows=list(pool.map(job,selected))
    return assemble(previous,ranked,rows,ledger)

if __name__=='__main__':
    import sys
    print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 1),sort_keys=True),flush=True)
