"""R83: balanced matching extraction and independently counted incidence blocks.
No failed heuristic is interpreted as noncolorability. All witnesses are verified.
"""
import json
from itertools import combinations
from collections import defaultdict, Counter
from math import factorial, prod
from quintic_r82_checks import ROOT, check, PROFILE, KEYS, catalog, burnside, degrees, perms, image, degree_count
from quintic_r74_checks import degree_graphs, val, fast_color, checked_coloring
from overfull_checks import verify_coloring

LOW=((2,3),(2,4),(3,4))
# Fixed deterministic prefix of smallest orbit workloads, independently derived.
BLOCKS=40

def matching_color(n, edges, k, limit=3000):
    """Try balanced color classes by recursively extracting matchings.
    Budget exhaustion or any failure means unknown, never a negative certificate.
    """
    colors=[-1]*len(edges);calls=0
    def solve(ids, q):
        nonlocal calls
        calls+=1
        if calls>limit:return False
        if not ids:return True
        if q==0:return False
        adj=[0]*n; idx={}
        for i in ids:
            u,v=edges[i];adj[u]|=1<<v;adj[v]|=1<<u;idx[u,v]=idx[v,u]=i
        if any(x.bit_count()>q for x in adj):return False
        if q==1:
            for i in ids:colors[i]=0
            return True
        if q==2:
            # Each component is a path or cycle. Alternate by walking from an
            # endpoint when possible. An odd cycle cannot be two-colored.
            todo=set(ids)
            while todo:
                ends=[v for v,a in enumerate(adj) if a.bit_count()==1]
                u=ends[0] if ends else edges[min(todo)][0]
                a=0
                while adj[u]:
                    b=adj[u]&-adj[u];v=b.bit_length()-1;i=idx[u,v]
                    colors[i]=a;todo.remove(i);adj[u]^=b;adj[v]^=1<<u;u=v;a^=1
            return verify_coloring(n,tuple(edges[i] for i in ids),2,tuple(colors[i] for i in ids))
        target=(len(ids)+q-1)//q
        required=sum(1<<v for v,a in enumerate(adj) if a.bit_count()==q)
        active=sum(1<<v for v,a in enumerate(adj) if a)
        def match(available, need, chosen):
            nonlocal calls
            calls+=1
            if calls>limit:return False
            left=target-len(chosen)
            if need.bit_count()>2*left or available.bit_count()<2*left:return False
            if not left:
                if need:return False
                taken=set(chosen)
                if solve(tuple(i for i in ids if i not in taken),q-1):
                    for i in chosen:colors[i]=q-1
                    return True
                return False
            vertices=need or available
            opts=[]
            while vertices:
                bit=vertices&-vertices;vertices^=bit;v=bit.bit_length()-1
                a=adj[v]&available
                if need and not a:return False
                if a:opts.append((a.bit_count(),v,a))
            if not opts:return False
            _,u,a=min(opts);b=1<<u
            # Try partners of maximum remaining degree first.
            partners=sorted((v for v in range(n) if a>>v&1),key=lambda v:(not bool(need>>v&1),-adj[v].bit_count(),v))
            for v in partners:
                removed=b|(1<<v)
                if match(available&~removed,need&~removed,chosen+(idx[u,v],)):return True
                if calls>limit:return False
            if not need and match(available&~b,need,chosen):return True
            return False
        return match(active,required,())
    if solve(tuple(range(len(edges))),k):
        check(verify_coloring(n,edges,k,colors),'R83 invalid matching coloring')
        return tuple(colors)
    return None


def selected_blocks(masks, ledger):
    autos=tuple(p for p in perms(PROFILE) if {tuple(sorted((p[u],p[v]))) for u,v in LOW}==set(LOW))
    todo=set(masks);rows=[]
    while todo:
        seed=min(todo);orb={tuple(sorted(image(x,p) for x in seed)) for p in autos}
        check(orb<=todo,'R83 low orbit partition');todo-=orb
        rows.append((seed,orb))
    check(len(rows)==len(ledger['burnside']),'R83 census partition mismatch')
    # Each certificate in R82 is in lexicographic seed order.
    ranked=sorted(zip(rows,ledger['burnside']),key=lambda x:(x[1]['orbits'],x[0][0]))
    return ranked[:BLOCKS]


def block(seed,orb,b):
    n=13;r=len(PROFILE);c=n-r
    check(burnside(seed,profile=PROFILE,low=LOW)==b,'R83 Burnside discrepancy')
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
    check(len(transforms)==b['group'],'R83 group count')
    deg=tuple(5-x.bit_count() for x in seed)
    graphs={sum(1<<index[e] for e in E) for E in degree_graphs(deg)}
    total=len(graphs);check(total==degree_count(tuple(sorted(deg))),'R83 degree count')
    cross=tuple((i,r+j) for j,x in enumerate(seed) for i in range(r) if x>>i&1)
    counts=Counter();covered=0;comparison=Counter()
    for bits in sorted(graphs):
        if bits not in graphs:continue
        ids=tuple(i for i in range(len(pairs)) if bits>>i&1)
        orbit={sum(t[i] for i in ids) for t in transforms}
        check(orbit<=graphs,'R83 major orbit partition');graphs-=orbit
        e=tuple(sorted(LOW+cross+tuple((pairs[i][0]+r,pairs[i][1]+r) for i in ids)))
        d=degrees(n,e);check(d==list(PROFILE)+[5]*c and val(n,e,d,5),'R83 invalid graph')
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
        check(col is not None and verify_coloring(n,e,5,col),'R83 no verified coloring')
        covered+=len(orb)*len(orbit)
    check(not graphs and sum(counts.values())==b['orbits'] and covered==len(orb)*total,'R83 coverage mismatch')
    mult=factorial(c)//prod(factorial(t) for t in Counter(seed).values())
    row=dict(seed=list(seed),masks=len(orb),graphs=covered,labeled=covered*mult,ordered=len(orb)*mult,colorings=sum(counts.values()),matching=counts['matching'],legacy=counts['legacy'],exact=counts['exact'],burnside=b,comparison=dict(comparison))
    print('[R83 BLOCK]',json.dumps({k:v for k,v in row.items() if k!='burnside'}),flush=True)
    return row


def controls():
    # Exhaustive simple graphs through order five: heuristic successes must
    # pass independent validation; failure never means uncolorable.
    count=success=0
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            e=tuple(x for i,x in enumerate(pairs) if bits>>i&1)
            for k in range(1,5):
                col=matching_color(n,e,k);count+=1
                if col is not None:
                    check(verify_coloring(n,e,k,col),'R83 control coloring');success+=1
    check(matching_color(3,((0,1),(0,2),(1,2)),2) is None,'R83 odd cycle control')
    check(matching_color(4,((0,1),(0,2),(0,3)),3,limit=0) is None,'R83 budget control')
    return dict(cases=count,success=success)


def run():
    previous=json.loads((ROOT/'results/R82.json').read_text(encoding='utf-8'))
    _,cat,masks,nlow=catalog()
    check(cat==previous['catalog'] and nlow==previous['oracle_low_graphs'],'R83 catalog mismatch')
    ledger=next(x for x in previous['census'] if tuple(map(tuple,x['low']))==LOW)
    check(LOW not in {tuple(map(tuple,x['low'])) for x in previous['rows']},'R83 already covered stratum')
    selected=selected_blocks(masks[LOW],ledger)
    rows=[block(seed,orb,b) for (seed,orb),b in selected]
    check(len({tuple(x['seed']) for x in rows})==len(rows)==BLOCKS,'R83 duplicate blocks')
    cover=dict(previous['cover']);new=sum(x['graphs'] for x in rows)
    for key in ('graphs','labeled','colorings','ordered'):cover[key]+=sum(x[key] for x in rows)
    cover['covered_colorable']+=new
    check(0<new<ledger['graphs'],'R83 partial stratum expected')
    cover.update(r83_graphs=new,r83_profile_graphs=cover['r82_graphs']+new,r83_low=[list(x) for x in LOW],r83_blocks=BLOCKS,r83_total_blocks=ledger['incidence_orbits'])
    return dict(rows=rows,controls=controls(),cover=cover)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
