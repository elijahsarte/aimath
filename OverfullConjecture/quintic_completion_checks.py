"""R46 remaining quintic orbit cover and general incidence capacity."""
from quintic_orbit_checks import *
from functools import lru_cache

def tight_color(n,e,k):
    """Exact tight odd graph factorization by prescribed exposure."""
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(e):
        adj[u].append((v,1<<j));adj[v].append((u,1<<j))
    full=(1<<n)-1
    @lru_cache(None)
    def solve(bits,p):
        if not p:return () if not bits else None
        d=[sum(bool(bits&b) for _,b in a) for a in adj]
        if max(d)>p or bits.bit_count()!=p*(n//2):return None
        # In every tight coloring any deficient vertex misses a color.
        v=min((i for i in range(n) if d[i]<p),key=lambda i:(d[i],i))
        def matches(free,M):
            if not free:
                yield M;return
            best=None
            for u in range(n):
                if not free>>u&1:continue
                choices=[(w,b) for w,b in adj[u] if free>>w&1 and bits&b]
                if not choices:return
                if best is None or len(choices)<len(best[1]):best=(u,choices)
            u,choices=best
            for w,b in choices:yield from matches(free^(1<<u)^(1<<w),M|b)
        for M in matches(full^(1<<v),0):
            tail=solve(bits^M,p-1)
            if tail is not None:return (M,)+tail
        return None
    masks=solve((1<<len(e))-1,k)
    if masks is None:return None
    col=tuple(next(i for i,m in enumerate(masks) if m>>j&1) for j in range(len(e)))
    check(verify_coloring(n,e,k,col),"tight factorization witness")
    return col


def remaining_cover():
    n=11;out=[]
    for ds,c,caps in profiles(5,n):
        if ds not in ((3,4,4,4),(4,4,4,4,4)):continue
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
                    col=tight_color(n,e,5)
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
        out.append(row);print('[QUINTIC ELEVEN REMAINING]',json.dumps(row),flush=True)
    return out


# Selected incidence relaxation: each selected row has exactly its required demand;
# a nonempty column of size s admits only rows of original degree >= s+1.
def histograms(c,total,cap):
    if cap==0:
        if total==0:yield (c,)
        return
    for count in range(min(c,total//cap),-1,-1):
        remain=total-cap*count
        if remain>(c-count)*(cap-1):continue
        for h in histograms(c-count,remain,cap-1):yield h+(count,)


def hall_deficit(ds,dem,hist):
    """Max over row subsets of demand minus available column capacity."""
    dp={0:0}
    for s in range(len(hist)-1,0,-1):
        # Rows of degree above the maximum column size also enter at top.
        group=sorted((m for d,m in zip(ds,dem) if d==s+1 or (s==len(hist)-1 and d>s+1)),reverse=True)
        pref=[0]
        for m in group:pref.append(pref[-1]+m)
        nxt={}
        for old,score in dp.items():
            for q,x in enumerate(pref):
                size=old+q;v=score+x-hist[s]*min(s,size)
                nxt[size]=max(nxt.get(size,-10**9),v)
        dp=nxt
    return max(dp.values(),default=0)


def selected_feasible(k,ds,c,dem):
    cap=min(k-2,len(ds)); tested=0
    for h in histograms(c,sum(dem),cap):
        tested+=1
        if hall_deficit(ds,dem,h)==0:return True,tested
    return False,tested


def general_hall():
    rows=[]
    for k in range(3,8):
        row=dict(k=k,old=0,remaining=0,excluded=0,histograms=0)
        for n in range(k+1,3*k):
            for ds,c,caps in profiles(k,n):
                dem=tuple(d-h for d,h in zip(ds,caps))
                if not bounds(k,ds,c,caps) or not nested_budget(k,ds,c,dem):continue
                row['old']+=1
                ok,ct=selected_feasible(k,ds,c,dem);row['remaining']+=ok;row['histograms']+=ct
        row['excluded']=row['old']-row['remaining'];rows.append(row);print('[SELECTED HALL]',json.dumps(row),flush=True)
    return rows


def independent_hall_oracle():
    # Enumerate all row-subset inequalities independently and compare to direct
    # selected column mask enumeration, including infeasible demand vectors.
    counts=dict(profiles=0,histograms=0,subset_rows=0,feasible=0,infeasible=0)
    for k in range(3,8):
        for r in range(1,5):
            for ds in combinations_with_replacement(range(2,k),r):
                masks=tuple(m for m in range(1<<r) if all(m.bit_count()<=ds[i]-1 for i in range(r) if m>>i&1))
                cap=min(k-2,r)
                for c in range(1,4):
                    possible=set()
                    for cols in combinations_with_replacement(masks,c):
                        dem=tuple(sum(m>>i&1 for m in cols) for i in range(r))
                        possible.add(dem)
                    for dem in product(*(range(min(d,c)+1) for d in ds)):
                        counts['profiles']+=1;actual=dem in possible
                        ok,ct=selected_feasible(k,ds,c,dem)
                        check(ok==actual,('selected feasibility',k,ds,c,dem))
                        counts['feasible' if ok else 'infeasible']+=1
                        # Independent explicit subset enumeration for every histogram.
                        for h in histograms(c,sum(dem),cap):
                            counts['histograms']+=1;best=0
                            for A in range(1<<r):
                                demand=sum(dem[i] for i in range(r) if A>>i&1)
                                avail=sum(h[s]*min(s,sum(1 for i,d in enumerate(ds) if A>>i&1 and d>=s+1)) for s in range(1,cap+1))
                                best=max(best,demand-avail);counts['subset_rows']+=1
                            check(best==hall_deficit(ds,dem,h),'Hall DP mismatch')
    return counts


def factor_oracle():
    # Independently compare exact tight factorization with the existing
    # complete edge-coloring oracle on all tight simple labeled graphs n<=5.
    out=dict(graphs=0,colorable=0,noncolorable=0)
    for n in (3,5):
        es=tuple(combinations(range(n),2))
        for mask in range(1<<len(es)):
            e=tuple(x for j,x in enumerate(es) if mask>>j&1)
            for k in range(1,n):
                if len(e)!=k*(n//2) or max(degrees(n,e))>k:continue
                got=tight_color(n,e,k);expected=checked_coloring(n,e,k)
                check((got is None)==(expected is None),'tight oracle mismatch')
                out['graphs']+=1;out['colorable' if got is not None else 'noncolorable']+=1
    # Non-overfull noncolorable Petersen-minus-vertex boundary.
    from strip_checks import make_core
    ledger=json.loads((ROOT/"results/R29.json").read_text(encoding="utf-8"))
    for row in ledger["catalog"]:
        n=row["n"]
        for entry in row["patterns"]:
            e=make_core(n,tuple(map(tuple,entry["direct"])))
            check(tight_color(n,e,3) is None,'critical core incorrectly factorized')
            out['graphs']+=1;out['noncolorable']+=1
    return out


def run():return dict(eleven=remaining_cover(),general=general_hall(),hall_oracle=independent_hall_oracle(),factor_oracle=factor_oracle())

if __name__=="__main__":print(json.dumps(run(),sort_keys=True),flush=True)
