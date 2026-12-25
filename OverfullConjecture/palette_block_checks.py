"""R69: partial quintic incidence cover and palette-block component permutations."""
from kempe_radius_checks import *
TARGET=(2,3,3,3)
SEEDS=((0,0,1,1,2,6,10,12,12),(0,1,1,2,4,6,8,10,12))

def order_thirteen():
    n=13;out=[]
    for ds,c,caps in profiles(5,n):
        if ds != TARGET:continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            all_masks=set(incidence(ds,c,target))
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
            selected={tuple(sorted(image(x,p) for x in seed)) for seed in SEEDS for p in autos} if not low else set()
            check(selected<=all_masks,'selected incidence outside admissible catalog')
            masks_all=selected;row['incidences']+=len(masks_all)
            row['independent_ordered']+=sum(multiplicity(m) for m in selected)
            row['ordered']+=sum(multiplicity(m) for m in masks_all)
            row['independent_labeled']+=sum(multiplicity(m)*degree_count(tuple(sorted(5-x.bit_count() for x in m))) for m in masks_all)
            if not nested_budget(5,ds,c,target):
                check(not masks_all,'nested budget excluded incidence');row['nested_excluded']+=1;continue
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low));maps=tuple(tuple(image(m,p) for m in range(1<<r)) for p in autos)
            todo=set(masks_all)
            for m in sorted(masks_all):
                if m not in todo:continue
                orb={tuple(sorted(p[x] for x in m)) for p in maps}
                check(orb<=todo,'low orbit partition');todo-=orb;row['incidence_orbits']+=1
                mult=multiplicity(m);check(all(multiplicity(x)==mult for x in orb),'mask multiplicity')
                pairs=tuple(combinations(range(c),2));index={e:i for i,e in enumerate(pairs)}
                # Map each low automorphism stabilizing the sorted mask multiset to a major permutation.
                # Compose with every permutation inside equal-mask blocks.
                from collections import defaultdict
                buckets=defaultdict(list)
                for j,v in enumerate(m):buckets[v].append(j)
                lifts=set()
                for a in maps:
                    if tuple(sorted(a[x] for x in m))!=m:continue
                    seen=defaultdict(int);lift=[]
                    for x in m:
                        z=a[x];lift.append(buckets[z][seen[z]]);seen[z]+=1
                    lifts.add(tuple(lift))
                transforms=tuple(sorted({tuple(1<<index[tuple(sorted((q[p[u]],q[p[v]])))] for u,v in pairs) for p in lifts for q in perms(m)}))
                deg=tuple(5-x.bit_count() for x in m);graphs={sum(1<<index[e] for e in E) for E in degree_graphs(deg)}
                check(len(graphs)==degree_count(tuple(sorted(deg))),'major graph count')
                cross=tuple((i,r+j) for j,x in enumerate(m) for i in range(r) if x>>i&1)
                for bits in sorted(graphs):
                    if bits not in graphs:continue
                    ids=tuple(i for i in range(len(pairs)) if bits>>i&1)
                    orbit={sum(t[i] for i in ids) for t in transforms}
                    check(orbit<=graphs,'major orbit partition');graphs-=orbit
                    count=len(orb)*len(orbit);row['graphs']+=count;row['labeled']+=count*mult;row['graph_orbits']+=1
                    e=tuple(sorted(low+cross+tuple((pairs[i][0]+r,pairs[i][1]+r) for i in ids)))
                    d=degrees(n,e);check(d==list(ds)+[5]*c and val(n,e,d,5),'orbit graph invalid')
                    col=fast_color(n,e,5)
                    if col is not None:row['colorings']+=1;row['covered_colorable']+=count;continue
                    row['negative_checks']+=1
                    if not connected_support(n,e,d):row['covered_disconnected']+=count;continue
                    S=overfull_witness(n,e,5)
                    if S is None:
                        check(balanced_factor(n,e,5) is not None and checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 13: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[R69 PARTIAL QUINTIC THIRTEEN]',json.dumps(row),flush=True)
    return out







from itertools import permutations
from strip_checks import make_core

@lru_cache(None)
def palette_partitions(k):
    def go(i,blocks):
        if i==k:
            yield blocks;return
        for j in range(len(blocks)):
            yield from go(i+1,blocks[:j]+(blocks[j]|(1<<i),)+blocks[j+1:])
        yield from go(i+1,blocks+(1<<i,))
    return tuple(go(0,()))

def component_labels(n,F,state,B):
    adj=[[] for _ in range(n)]
    for j,M in enumerate(state):
        if not B>>j&1:continue
        for t,(u,v) in enumerate(F):
            if M>>t&1:adj[u].append(v);adj[v].append(u)
    labels=[-1]*n
    for v in range(n):
        if labels[v]>=0:continue
        labels[v]=v;stack=[v]
        while stack:
            for w in adj[stack.pop()]:
                if labels[w]<0:labels[w]=v;stack.append(w)
    return labels

def block_options(n,F,k,N,state,L,B):
    labels=component_labels(n,F,state,B);out={}
    for S in range(1<<len(N)):
        if S.bit_count()>B.bit_count():continue
        groups={}
        for i,v in enumerate(N):
            if S>>i&1:groups.setdefault(labels[v],[]).append(i)
        chosen={}
        for root,ids in groups.items():
            a=inject(tuple(L[i]&B for i in ids),k)
            if a is None:break
            chosen[root]=tuple(zip(ids,a))
        else:out[S]=chosen
    return labels,out

def block_extend(n,F,k,x,N,state,blocks,stats):
    L=lists_for(n,F,k,state,N);rows=[block_options(n,F,k,N,state,L,B) for B in blocks]
    stats['block_options']+=sum(len(o) for _,o in rows)
    full=(1<<len(N))-1
    @lru_cache(None)
    def go(j,remaining):
        if j==len(blocks):return () if not remaining else None
        for S in rows[j][1]:
            if S&remaining!=S:continue
            tail=go(j+1,remaining^S)
            if tail is not None:return (S,)+tail
        return None
    result=go(0,full);stats['dp_states']+=go.cache_info().currsize
    if result is None:return False
    T=[0]*k;star=[-1]*len(N)
    for B,S,(labels,opts) in zip(blocks,result,rows):
        colors=[c for c in range(k) if B>>c&1];ids=[i for i in range(len(N)) if S>>i&1]
        for i,c in zip(ids,colors):star[i]=c
        mappings={}
        for root,items in opts[S].items():
            p={a:star[i] for i,a in items}
            p.update(zip([c for c in colors if c not in p],[c for c in colors if c not in p.values()]))
            check(set(p)==set(colors) and set(p.values())==set(colors),'invalid component permutation');mappings[root]=p
        for c in colors:
            for t,(u,v) in enumerate(F):
                if state[c]>>t&1:
                    check(labels[u]==labels[v],'block component mismatch')
                    T[mappings.get(labels[u],{}).get(c,c)]|=1<<t
    check(valid_partition(n,F,k,T),'block recoloring not proper')
    G=tuple(sorted(F+tuple(tuple(sorted((x,v))) for v in N)))
    lift_star(n,k,G,x,N,F,T,star);stats['lifts']+=1
    return True

def block_oracle(n,F,k,N,state,blocks):
    # Independent union-find and direct global injection; enumerate local bijections.
    C=tuple(next(c for c,M in enumerate(state) if M>>i&1) for i in range(len(F)))
    missing=[set(range(k))-{c for e,c in zip(F,C) if v in e} for v in N]
    data=[]
    for B in blocks:
        colors=tuple(c for c in range(k) if B>>c&1);parent=list(range(n))
        def root(v):
            while parent[v]!=v:v=parent[v]
            return v
        for (u,v),c in zip(F,C):
            if c in colors:parent[root(u)]=root(v)
        data.append((colors,tuple(root(v) for v in N),tuple(permutations(colors))))
    for assignment in permutations(range(k),len(N)):
        for colors,labels,ps in data:
            groups={}
            for i,c in enumerate(assignment):
                if c in colors:groups.setdefault(labels[i],[]).append(i)
            if any(not any(all(p[colors.index(assignment[i])] in missing[i] for i in ids) for p in ps) for ids in groups.values()):break
        else:return True
    return False

def block_cut_test(n,F,k,N,state,blocks,stats):
    """Capacitated Hall via local component/color slots and block quotas.

    Network: source -> each star vertex (1); vertex -> available local
    component/color slots (infinite); local slot -> palette block (1);
    block -> sink (block size).  Fixing the source-side star subset S,
    each block contributes min(block size, number of adjacent local slots).
    Integral max flow gives exactly the full-star assignment criterion.
    """
    L=lists_for(n,F,k,state,N)
    labels=[component_labels(n,F,state,B) for B in blocks]
    ok=True
    for S in range(1,1<<len(N)):
        capacity=0
        for B,lab in zip(blocks,labels):
            masks={}
            for i,v in enumerate(N):
                if S>>i&1:masks[lab[v]]=masks.get(lab[v],0)|(L[i]&B)
            capacity+=min(B.bit_count(),sum(a.bit_count() for a in masks.values()))
        stats['hall_cut_rows']+=1
        if capacity<S.bit_count():ok=False;stats['deficient_cut_rows']+=1
    return ok

def check_blocks(n,F,k,x,N,T,stats,critical=False):
    L=lists_for(n,F,k,T,N);base=inject(L,k) is not None;stats['cases']+=1;stats['direct']+=base
    if critical:stats['critical']+=1;check(not base,'critical direct lift')
    successful=False
    for blocks in palette_partitions(k):
        ok=block_extend(n,F,k,x,N,T,blocks,stats)
        check(ok==block_oracle(n,F,k,N,T,blocks),'block permutation oracle mismatch');stats['oracle_queries']+=1
        check(ok==block_cut_test(n,F,k,N,T,blocks,stats),'capacitated Hall cut mismatch')
        if base:check(ok,'identity permutation lost')
        if critical:check(not ok,'critical block lift')
        successful|=ok
        if ok and not base:stats['nontrivial_block_lifts']+=1
    stats['recoverable']+=successful and not base;stats['blocked']+=not successful
    if not base and successful:
        s=Counter();closed=radius_closed(n,F,k,x,N,T,s)
        stats['radius_recovered']+=not closed;stats['radius_only_block_recovered']+=closed
        if not closed:stats['radius_distance_'+str(next(i for i in range(RADIUS+1) if s['lift_depth_'+str(i)]))]+=1
    if critical:stats['critical_preserved']+=1

def controls():
    stats=Counter();rng=Random(69001)
    for n in range(3,8):
        P=tuple(combinations(range(n),2));masks=range(1<<len(P)) if n<=4 else sorted(rng.sample(range(1<<len(P)),96))
        for bits in masks:
            G=tuple(e for i,e in enumerate(P) if bits>>i&1);d=degrees(n,G);k=max(d,default=0)
            if not 2<=k<=5:continue
            for x in range(n):
                N=tuple(v for v in range(n) if tuple(sorted((x,v))) in G)
                if len(N)<2:continue
                F=tuple(e for e in G if x not in e);c=checked_coloring(n,F,k)
                if c is None:continue
                T=tuple(sum(1<<t for t,a in enumerate(c) if a==i) for i in range(k))
                check_blocks(n,F,k,x,N,T,stats)
    print('[R69 BLOCK ORACLE]',json.dumps(dict(stats),sort_keys=True),flush=True)
    return dict(stats)

def critical_controls():
    stats=Counter()
    def graph(n,G):
        k=max(degrees(n,G),default=0)
        if not k or checked_coloring(n,G,k) is not None:return
        Hs=[G[:j]+G[j+1:] for j in range(len(G))]
        cs=[checked_coloring(n,H,k) for H in Hs]
        if any(c is None for c in cs):return
        stats['graphs']+=1
        for f,H,c in zip(G,Hs,cs):
            T=tuple(sum(1<<t for t,a in enumerate(c) if a==i) for i in range(k))
            for x in f:
                _,N,_,F,out,_=outside_star(n,H,k,f,T,x)
                check_blocks(n,F,k,x,N,out,stats,True)
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    for n in range(3,7):
        P=tuple(combinations(range(n),2))
        for bits in data[str(n)]:graph(n,tuple(e for i,e in enumerate(P) if bits>>i&1))
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        for pat in row['patterns']:graph(row['n'],tuple(sorted(make_core(row['n'],tuple(tuple(x) for x in pat['direct'])))))
    check(stats['critical']==stats['critical_preserved'],'critical control coverage')
    print('[R69 CRITICAL BLOCKS]',json.dumps(dict(stats),sort_keys=True),flush=True);return dict(stats)

def run():return dict(partial=order_thirteen(),oracle=controls(),critical=critical_controls())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
