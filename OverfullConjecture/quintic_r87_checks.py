"""R87: two-edge-path stratum; exact independent block coverage."""
import json
from concurrent.futures import ProcessPoolExecutor
from quintic_r83_checks import (ROOT, check, PROFILE, catalog, perms, image, burnside,
    degrees, degree_count, degree_graphs, val, fast_color, checked_coloring,
    matching_color, verify_coloring, combinations, defaultdict, Counter, factorial, prod)
LOW=((2,3),(3,4))
BLOCKS=197

def block(seed,orb,b):
    n=13;r=len(PROFILE);c=n-r
    check(burnside(seed,profile=PROFILE,low=LOW)==b,'R87 Burnside discrepancy')
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in LOW}==set(LOW))
    pairs=tuple(combinations(range(c),2));index={e:i for i,e in enumerate(pairs)}
    buckets=defaultdict(list)
    for j,x in enumerate(seed):buckets[x].append(j)
    lifts=set()
    for p in autos:
        transformed=tuple(image(x,p) for x in seed)
        if tuple(sorted(transformed))!=seed:continue
        seen=defaultdict(int);lift=[]
        for x in transformed:lift.append(buckets[x][seen[x]]);seen[x]+=1
        lifts.add(tuple(lift))
    transforms=tuple(sorted({tuple(1<<index[tuple(sorted((q[p[u]],q[p[v]])))] for u,v in pairs) for p in lifts for q in perms(seed)}))
    check(len(transforms)==b['group'],'R87 group count')
    deg=tuple(5-x.bit_count() for x in seed)
    graphs={sum(1<<index[e] for e in E) for E in degree_graphs(deg)}
    total=len(graphs);check(total==degree_count(tuple(sorted(deg))),'R87 degree count')
    cross=tuple((i,r+j) for j,x in enumerate(seed) for i in range(r) if x>>i&1)
    counts=Counter();covered=0;comparison=Counter()
    for bits in sorted(graphs):
        if bits not in graphs:continue
        ids=tuple(i for i in range(len(pairs)) if bits>>i&1)
        orbit={sum(t[i] for i in ids) for t in transforms}
        check(orbit<=graphs,'R87 major orbit partition');graphs-=orbit
        e=tuple(sorted(LOW+cross+tuple((pairs[i][0]+r,pairs[i][1]+r) for i in ids)))
        d=degrees(n,e);check(d==list(PROFILE)+[5]*c and val(n,e,d,5),'R87 invalid graph')
        col=matching_color(n,e,5)
        if sum(counts.values())<16:
            old=fast_color(n,e,5)
            comparison['cases']+=1
            comparison['old_success']+=int(old is not None)
            comparison['new_success']+=int(col is not None)
            comparison['new_only']+=int(old is None and col is not None)
            comparison['old_only']+=int(old is not None and col is None)
        if col is not None:counts['matching']+=1
        else:
            col=fast_color(n,e,5)
            if col is not None:counts['legacy']+=1
            else:col=checked_coloring(n,e,5);counts['exact']+=1
        check(col is not None and verify_coloring(n,e,5,col),'R87 no verified coloring')
        covered+=len(orb)*len(orbit)
    check(not graphs and sum(counts.values())==b['orbits'] and covered==len(orb)*total,'R87 coverage mismatch')
    mult=factorial(c)//prod(factorial(t) for t in Counter(seed).values())
    row=dict(seed=list(seed),masks=len(orb),graphs=covered,labeled=covered*mult,ordered=len(orb)*mult,colorings=sum(counts.values()),matching=counts['matching'],legacy=counts['legacy'],exact=counts['exact'],burnside=b,comparison=dict(comparison))
    print('[R87 BLOCK]',json.dumps({k:v for k,v in row.items() if k!='burnside'}),flush=True)
    return row


def prepare():
    previous=json.loads((ROOT/'results/R86.json').read_text(encoding='utf-8'))
    base=json.loads((ROOT/'results/R82.json').read_text(encoding='utf-8'))
    _,cat,masks,nlow=catalog()
    check(cat==base['catalog'] and nlow==base['oracle_low_graphs'],'R87 catalog mismatch')
    check(previous['cover']['r86_complete'] and LOW!=tuple(map(tuple,previous['cover']['r86_low'])) and LOW!=tuple(map(tuple,previous['cover']['r85_low'])) and LOW!=tuple(map(tuple,previous['cover']['r83_low'])) and LOW not in {tuple(map(tuple,x['low'])) for x in base['rows']},'R87 prior overlap')
    ledger=next(x for x in base['census'] if tuple(map(tuple,x['low']))==LOW)
    info=next(x for x in cat if tuple(map(tuple,x['low']))==LOW)
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in LOW}==set(LOW))
    todo=set(masks[LOW]);groups=[]
    while todo:
        seed=min(todo);orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R87 incidence partition');todo-=orb;groups.append((seed,orb))
    check(len(groups)==len(ledger['burnside'])==ledger['incidence_orbits'],'R87 census count')
    ranked=sorted(zip(groups,ledger['burnside']),key=lambda x:(x[1]['orbits'],x[0][0]))
    check(sum(b['orbits'] for _,b in ranked)==ledger['graph_orbits'],'R87 census orbits')
    check(0<BLOCKS<=len(ranked),'R87 block count')
    return previous,info,ledger,ranked

def job(item):
    (seed,orb),b=item
    return block(seed,orb,b)

def assemble(previous,info,ledger,ranked,rows):
    check(len(rows)==BLOCKS and len({tuple(x['seed']) for x in rows})==BLOCKS,'R87 missing or duplicate blocks')
    for row,((seed,orb),b) in zip(rows,ranked[:BLOCKS]):
        check(row['seed']==list(seed) and row['masks']==len(orb) and row['burnside']==b and row['colorings']==b['orbits'],'R87 block identity/count')
        ident=degree_count(tuple(sorted(5-x.bit_count() for x in seed)))
        mult=factorial(len(seed))//prod(factorial(t) for t in Counter(seed).values())
        check((row['graphs'],row['ordered'],row['labeled'])==(len(orb)*ident,len(orb)*mult,len(orb)*ident*mult),'R87 weight discrepancy')
        check(row['matching']+row['legacy']+row['exact']==row['colorings'],'R87 missing witness')
    totals={k:sum(x[k] for x in rows) for k in ('graphs','labeled','colorings','ordered','masks')}
    complete=BLOCKS==len(ranked)
    check(totals['graphs']<=info['graphs'],'R87 excess coverage')
    if complete:
        check(all(totals[k]==info[k] for k in ('graphs','labeled','ordered','masks')) and totals['colorings']==ledger['graph_orbits'],'R87 incomplete closure')
    cover=dict(previous['cover'])
    for k in ('graphs','labeled','colorings','ordered'):cover[k]+=totals[k]
    cover['covered_colorable']+=totals['graphs']
    cover.update(r87_graphs=totals['graphs'],r87_profile_graphs=cover['r86_profile_graphs']+totals['graphs'],r87_low=[list(x) for x in LOW],r87_blocks=BLOCKS,r87_total_blocks=len(ranked),r87_complete=complete)
    return dict(rows=rows,cover=cover)

def run(workers=1):
    previous,info,ledger,ranked=prepare()
    if workers==1:rows=list(map(job,ranked[:BLOCKS]))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:rows=list(pool.map(job,ranked[:BLOCKS]))
    return assemble(previous,info,ledger,ranked,rows)

if __name__=='__main__':
    import sys
    print(json.dumps(run(int(sys.argv[1]) if len(sys.argv)>1 else 1),sort_keys=True),flush=True)
