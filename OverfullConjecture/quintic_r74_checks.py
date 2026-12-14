"""R74: fourth incidence orbit of quintic order 13 profile (2,3,3,3)."""
from palette_deficit_checks import *
from palette_block_checks import SEEDS as R69_SEEDS
from palette_deficit_checks import SEEDS as R70_SEEDS
SEEDS=((1,1,2,2,2,4,8,12,12),)

def order_thirteen(seeds=SEEDS, label="R74", profile=TARGET, components=None):
    n=13;out=[]
    for ds,c,caps in profiles(5,n):
        if ds != profile:continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            all_masks=set(incidence(ds,c,target))
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low))
            selected=(all_masks if low in components else set()) if components is not None else ({tuple(sorted(image(x,p) for x in seed)) for seed in seeds for p in autos} if not low else set())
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
                for step,bits in enumerate(sorted(graphs)):
                    if step and step%100000==0: print(f"[{label} PROGRESS] {step} major masks traversed; {row['graph_orbits']} representatives",flush=True)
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
        out.append(row);print(f'[{label} PARTIAL QUINTIC THIRTEEN]',json.dumps(row),flush=True)
    return out


def burnside(seed, profile=TARGET, low=()):
    """Independent fixed-point count: invariant graphs are unions of edge cycles."""
    from collections import Counter, defaultdict
    from functools import lru_cache
    from itertools import permutations, combinations, product
    n=len(seed); caps=tuple(5-m.bit_count() for m in seed)
    # Enumerate stabilizer directly from low permutations and all equal-mask bijections.
    group=set()
    for a in permutations(range(len(profile))):
        if any(profile[i]!=profile[a[i]] for i in range(len(a))):continue
        if {tuple(sorted((a[u],a[v]))) for u,v in low}!=set(low):continue
        transformed=tuple(sum(1<<a[i] for i in range(len(a)) if m>>i&1) for m in seed)
        if sorted(transformed)!=list(seed):continue
        keys=sorted(set(seed));src=[[i for i,m in enumerate(transformed) if m==v] for v in keys]
        dst=[[i for i,m in enumerate(seed) if m==v] for v in keys]
        for choices in product(*(permutations(b) for b in dst)):
            q=[0]*n
            for s,t in zip(src,choices):
                for i,j in zip(s,t):q[i]=j
            group.add(tuple(q))
    check(group and all(tuple(p[q[i]] for i in range(n)) in group for p in group for q in group),'R74 stabilizer closure')
    pairs=set(combinations(range(n),2)); hist=Counter()
    for q in sorted(group):
        if q==tuple(range(n)):
            hist[degree_count(tuple(sorted(caps)))]+=1;continue
        unseen=set(pairs);contrib=[]
        while unseen:
            e=min(unseen);f=e;v=[0]*n
            while f in unseen:
                unseen.remove(f);u,w=f;v[u]+=1;v[w]+=1;f=tuple(sorted((q[u],q[w])))
            check(f==e,'R74 edge cycle did not close')
            contrib.append(tuple(v))
        # Process edge cycles by largest contribution first, prune impossible degree residuals.
        contrib.sort(key=lambda v:(-sum(v),v));suffix=[(0,)*n]*(len(contrib)+1)
        for i in range(len(contrib)-1,-1,-1):suffix[i]=tuple(a+b for a,b in zip(contrib[i],suffix[i+1]))
        @lru_cache(None)
        def count(i,d):
            if any(x<0 or x>y for x,y in zip(d,suffix[i])):return 0
            if i==len(contrib):return int(not any(d))
            return count(i+1,d)+count(i+1,tuple(x-y for x,y in zip(d,contrib[i])))
        hist[count(0,caps)]+=1
        count.cache_clear()
    total=sum(k*v for k,v in hist.items());check(total%len(group)==0,'R74 nonintegral Burnside count')
    return dict(group=len(group),fixed_sum=total,orbits=total//len(group),histogram={str(k):v for k,v in sorted(hist.items())})

def run():
    prior=json.loads((ROOT/'results/R70.json').read_text(encoding='utf-8'))
    earlier=[json.loads((ROOT/f'results/R{i}.json').read_text(encoding='utf-8')) for i in range(65,69)]
    required={ds for ds,c,h in profiles(5,13)}
    completed={tuple(r['low']) for p in earlier for r in p['thirteen']}
    check(len(required)==29 and len(completed)==15 and TARGET in required-completed,'R74 prior profile ledger')
    from math import factorial,prod
    from collections import Counter
    r=len(TARGET); c=13-r
    autos=tuple(p for p in permutations(range(r)) if all(TARGET[i]==TARGET[p[i]] for i in range(r)))
    def orbit(seed):return {tuple(sorted(sum(1<<p[i] for i in range(r) if m>>i&1) for m in seed)) for p in autos}
    old=set();new=set()
    for seed in R69_SEEDS+R70_SEEDS:
        o=orbit(seed);check(not old&o,'R74 old overlapping orbit');old|=o
    for seed in SEEDS:
        o=orbit(seed);check(not (old|new)&o,'R74 new overlapping orbit');new|=o
    allowed=set();total=0;full_ordered=0;total_masks=0
    for low,_ in low_catalog(TARGET,13):
        h=degrees(r,low)
        if not bounds(5,TARGET,c,h):continue
        target=tuple(d-x for d,x in zip(TARGET,h));a=set(incidence(TARGET,c,target))
        total+=sum(degree_count(tuple(sorted(5-m.bit_count() for m in z))) for z in a)
        full_ordered+=ordered_count(TARGET,c,target);total_masks+=len(a)
        if not low:allowed|=a
    check((old|new)<=allowed,'R74 inadmissible incidence')
    def counts(a):
        ng=no=nl=0
        for z in a:
            count=degree_count(tuple(sorted(5-m.bit_count() for m in z)))
            mult=factorial(c)//prod(factorial(t) for t in Counter(z).values())
            ng+=count;no+=mult;nl+=count*mult
        return ng,no,nl
    baseline=prior['cover'];check(counts(old)[0]==baseline['partial_graphs'] and len(old)==baseline['partial_incidence_masks'] and total==baseline['partial_total_graphs'] and total_masks==baseline['partial_total_incidence_masks'] and full_ordered==baseline['partial_full_ordered'],'R74 baseline coverage mismatch')
    rows=order_thirteen();check(len(rows)==1,'R74 target row count');row=rows[0]
    check(tuple(row['low'])==TARGET and (row['graphs'],row['ordered'],row['labeled'])==counts(new) and row['incidences']==len(new) and row['incidence_orbits']==len(SEEDS),'R74 independent orbit count mismatch')
    check(row['graphs']==row['covered_colorable']+row['covered_disconnected']+row['covered_overfull'],'R74 missing classification')
    cover=dict(baseline)
    for key in ('graphs','labeled','colorings','ordered','covered_colorable','covered_disconnected','covered_overfull'):cover[key]+=row[key]
    cover.update(partial_graphs=counts(old|new)[0],partial_incidence_masks=len(old|new),partial_incidence_orbits=len(R69_SEEDS)+len(R70_SEEDS)+len(SEEDS))
    check(cover['partial_graphs']<total,'R74 partial count unexpectedly complete')
    b=burnside(SEEDS[0]);check(b["orbits"]==row["graph_orbits"],"R74 Burnside orbit disagreement")
    return dict(partial=rows,cover=cover,burnside=b)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
