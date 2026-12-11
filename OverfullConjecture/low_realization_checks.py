"""R51: exact low-graph realizability and additional quintic orbit cover."""
from full_incidence_checks import *
from quartic_profile_checks import low_capacity
from quintic_profile_checks import realize_incidence
NEW_TARGETS={(2,3,3,4)}

def order_twelve_new():
    n=12;out=[]
    for ds,c,caps in profiles(5,n):
        if ds not in NEW_TARGETS:continue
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
                        check(checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 12: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[R51 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out




def allowed(k,ds,h,even):
    D=sum(k-d for d in ds);r=len(ds)
    return tuple(sum(1<<j for j,e in enumerate(ds) if i!=j and max(h[i],h[j])<=d+e-k-1 and (not even or D>=2*(2*k-d-e+1))) for i,d in enumerate(ds))


def low_witness(k,ds,h,even):
    """Exact prescribed degrees in the graph of permitted low-low edges."""
    adj=allowed(k,ds,h,even);r=len(ds)
    @lru_cache(None)
    def solve(left):
        active=sum(1<<i for i,a in enumerate(left) if a)
        if not active:return ()
        if any(a>(adj[i]&active).bit_count() for i,a in enumerate(left)):return None
        v=min((i for i,a in enumerate(left) if a),key=lambda i:((adj[i]&active).bit_count()-left[i],-left[i],i))
        cand=[i for i in range(r) if (adj[v]&active)>>i&1]
        for S in combinations(cand,left[v]):
            nxt=list(left);nxt[v]=0
            for i in S:nxt[i]-=1
            tail=solve(tuple(nxt))
            if tail is not None:return tuple((min(v,i),max(v,i)) for i in S)+tail
        return None
    if sum(h)%2:return None
    return solve(tuple(h))


def low_sequences(ds,c,caps):
    # Canonical within equal original degree classes; permutations preserve all tests.
    def go(h):
        i=len(h)
        if i==len(ds):
            if sum(h)%2==0:yield tuple(h)
            return
        lo=max(0,ds[i]-c,h[-1] if i and ds[i]==ds[i-1] else 0)
        for x in range(lo,caps[i]+1):yield from go(h+[x])
    yield from go([])


def joint_feasible(k,n,ds,c,caps):
    stats=dict(sequences=0,low_rejected=0,hall_rejected=0,histograms=0)
    # First use the maximally relaxed full-incidence test, for comparable R47 counts.
    dem=tuple(d-h for d,h in zip(ds,caps))
    old,_=full_feasible(k,ds,c,dem)
    if not old:return False,False,stats
    for h in low_sequences(ds,c,caps):
        stats['sequences']+=1
        m=tuple(d-x for d,x in zip(ds,h))
        if not bounds(k,ds,c,h) or not nested_budget(k,ds,c,m):
            stats['hall_rejected']+=1;continue
        if not graphical(h) or low_witness(k,ds,h,n%2==0) is None:
            stats['low_rejected']+=1;continue
        cap=min(k-2,len(ds));minimum=max(0,k-c+1)
        for H in histograms(c,sum(m),cap):
            if any(H[:minimum]):continue
            stats['histograms']+=1
            if hall_deficit(ds,m,H)==0 and graphical(tuple(k-s for s,num in enumerate(H) for _ in range(num))):
                return True,True,stats
        stats['hall_rejected']+=1
    return True,False,stats


def general_joint():
    out=[]
    for k in range(3,7):
        row=dict(k=k,old=0,remaining=0,excluded=0,sequences=0,low_rejected=0,hall_rejected=0,histograms=0)
        for n in range(k+1,3*k):
            for ds,c,caps in profiles(k,n):
                dem=tuple(d-h for d,h in zip(ds,caps))
                if not bounds(k,ds,c,caps) or not nested_budget(k,ds,c,dem) or not selected_feasible(k,ds,c,dem)[0]:continue
                old,ok,stats=joint_feasible(k,n,ds,c,caps)
                row['old']+=old;row['remaining']+=ok
                for a,b in stats.items():row[a]+=b
        row['excluded']=row['old']-row['remaining'];out.append(row);print('[R51 JOINT]',json.dumps(row),flush=True)
    return out


def independent_low():
    # Direct enumeration of labeled graphs vs degree-prescribed recursion, not using allowed().
    out=dict(profiles=0,sequences=0,graphs=0,feasible=0,infeasible=0,witnesses=0)
    for k in range(4,8):
        for r in range(3,6):
            pairs=tuple(combinations(range(r),2))
            for ds in combinations_with_replacement(range(2,k),r):
                D=sum(k-d for d in ds)
                for even in (False,True):
                    seen=set();out['profiles']+=1
                    caps,_=low_capacity(k,ds,even,True)
                    for bits in range(1<<len(pairs)):
                        e=tuple(f for i,f in enumerate(pairs) if bits>>i&1)
                        h=tuple(degrees(r,e))
                        if any(a>b for a,b in zip(h,caps)):continue
                        if any(max(h[u],h[v])>ds[u]+ds[v]-k-1 or (even and D<2*(2*k-ds[u]-ds[v]+1)) for u,v in e):continue
                        seen.add(h);out['graphs']+=1
                    for h in product(*(range(x+1) for x in caps)):
                        got=low_witness(k,ds,h,even);ok=got is not None
                        check(ok==(h in seen),('low realization',k,ds,h,even))
                        if ok:
                            check(tuple(degrees(r,got))==h and len(set(got))==len(got),'invalid low witness')
                            out['witnesses']+=1
                        out['sequences']+=1;out['feasible' if ok else 'infeasible']+=1
    return out


def quintic_oracle():
    # Compare joint criterion to R44's independent component catalog and incidence recursion.
    out=dict(profiles=0,feasible=0,infeasible=0,components=0)
    for n in range(9,15):
        for ds,c,caps in profiles(5,n):
            expect=False
            for low,sig in low_catalog(ds,n):
                out['components']+=1
                h=degrees(len(ds),low);m=tuple(d-x for d,x in zip(ds,h))
                if not bounds(5,ds,c,h):continue
                if realize_incidence(ds,c,m)[0] is not None:expect=True
            old,ok,_=joint_feasible(5,n,ds,c,caps)
            check(ok==expect,('joint quintic',n,ds,ok,expect))
            out['profiles']+=1;out['feasible' if ok else 'infeasible']+=1
    return out


def run():return dict(twelve=order_twelve_new(),general=general_joint(),low_oracle=independent_low(),quintic_oracle=quintic_oracle())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
