"""R45 exact order-eleven orbit cover and nested major-column budgets."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from critical_checks import ROOT,check,degrees,checked_coloring,connected_support
from overfull_checks import overfull_witness,verify_coloring
from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count,packing
from quartic_profile_checks import multiplicity,val
from strip_checks import degree_count,degree_graphs

def perms(seq):
    g=defaultdict(list)
    for i,x in enumerate(seq):g[x].append(i)
    groups=tuple(g.values())
    for choices in product(*(permutations(g) for g in groups)):
        p=list(range(len(seq)))
        for g,a in zip(groups,choices):
            for u,v in zip(g,a):p[u]=v
        yield tuple(p)

def image(m,p):return sum(1<<p[i] for i in range(len(p)) if m>>i&1)

def nested_budget(k,ds,c,demands):
    if not ds:return True
    if max(0,k-c+1)>min(ds)-1:return False
    lower=[]
    for d in range(2,k-1):
        a=tuple(x for x,v in zip(demands,ds) if v<=d)
        b=tuple(v for v in ds if v<=d)
        lower.append(max(max(a,default=0),packing(b,a)))
    return all(x<=c for x in lower) and sum(demands)<=(k-2)*c-sum(lower)

def general():
    rows=[]
    for k in range(3,9):
        row=dict(k=k,old=0,excluded=0,remaining=0)
        for n in range(k+1,3*k):
            for ds,c,caps in profiles(k,n):
                if not bounds(k,ds,c,caps):continue
                row['old']+=1;dem=tuple(d-h for d,h in zip(ds,caps))
                row['remaining']+=nested_budget(k,ds,c,dem)
        row['excluded']=row['old']-row['remaining'];rows.append(row)
    return rows

def fast_color(n,e,k):
    # Bounded deterministic attempt, then exact density/complete fallback in caller.
    used=[0]*n;colors=[-1]*len(e);calls=0;full=(1<<k)-1
    def go(todo,palette):
        nonlocal calls
        calls+=1
        if calls>2000:return False
        if not todo:return True
        best=None;available=(1<<min(k,palette+1))-1
        for i in todo:
            u,v=e[i];opts=available&~(used[u]|used[v]);a=opts.bit_count()
            if not a:return False
            if best is None or a<best[0]:
                best=(a,i,opts)
                if a==1:break
        _,i,opts=best;u,v=e[i];tail=tuple(j for j in todo if j!=i)
        while opts:
            b=opts&-opts;opts^=b;used[u]|=b;used[v]|=b;colors[i]=b.bit_length()-1
            if go(tail,max(palette,b.bit_length())):return True
            used[u]^=b;used[v]^=b
            if calls>2000:return False
        return False
    if go(tuple(range(len(e))),0):
        check(verify_coloring(n,e,k,colors),'fast witness invalid');return tuple(colors)
    return None

def orbit_cover():
    n=11;out=[]
    for ds,c,caps in profiles(5,n):
        if ds in ((3,4,4,4),(4,4,4,4,4)):continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            independent=ordered_count(ds,c,target);row['independent_ordered']+=independent
            masks_all=set(incidence(ds,c,target));row['incidences']+=len(masks_all)
            row['ordered']+=sum(multiplicity(m) for m in masks_all)
            row['independent_labeled']+=sum(multiplicity(m)*degree_count(tuple(sorted(5-x.bit_count() for x in m))) for m in masks_all)
            if not nested_budget(5,ds,c,target):
                check(not masks_all,'nested budget excluded incidence');row['nested_excluded']+=1;continue
            autos=tuple(p for p in perms(ds) if {tuple(sorted((p[u],p[v]))) for u,v in low}==set(low));maps=tuple(tuple(image(m,p) for m in range(1<<r)) for p in autos)
            todo=set(masks_all)
            while todo:
                m=min(todo);orb={tuple(sorted(p[x] for x in m)) for p in maps}
                check(orb<=todo,'low orbit partition');todo-=orb;row['incidence_orbits']+=1
                mult=multiplicity(m);check(all(multiplicity(x)==mult for x in orb),'mask multiplicity')
                pairs=tuple(combinations(range(c),2));index={e:i for i,e in enumerate(pairs)}
                transforms=tuple(tuple(1<<index[tuple(sorted((p[u],p[v])))] for u,v in pairs) for p in perms(m))
                deg=tuple(5-x.bit_count() for x in m);graphs={sum(1<<index[e] for e in E) for E in degree_graphs(deg)}
                check(len(graphs)==degree_count(tuple(sorted(deg))),'major graph count')
                cross=tuple((i,r+j) for j,x in enumerate(m) for i in range(r) if x>>i&1)
                while graphs:
                    bits=min(graphs);ids=tuple(i for i in range(len(pairs)) if bits>>i&1)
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
                        check(checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 11: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[QUINTIC ELEVEN]',json.dumps(row),flush=True)
    return out

def oracle():
    counts=dict(matrices=0,selected_demand_vectors=0)
    # Independent concrete column enumeration, including smaller selected row demands.
    for k in range(3,8):
        for r in range(1,4):
            for ds in combinations_with_replacement(range(2,k),r):
                for c in range(2,5):
                    masks=[S for i in range(r+1) for S in combinations(range(r),i) if max(0,k-c+1)<=i and all(i<=ds[v]-1 for v in S)]
                    for cols in combinations_with_replacement(masks,c):
                        dem=tuple(sum(i in S for S in cols) for i in range(r))
                        if any(x<2 or x>d for x,d in zip(dem,ds)):continue
                        counts['matrices']+=1
                        for selected in product(*(range(2,x+1) for x in dem)):
                            check(nested_budget(k,ds,c,selected),str((k,ds,c,cols,dem,selected)))
                            counts['selected_demand_vectors']+=1
    return counts

def run():return dict(eleven=orbit_cover(),general=general(),oracle=oracle())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
