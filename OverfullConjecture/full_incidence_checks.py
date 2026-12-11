"""R47: exact full-incidence histogram relaxation and partial order-twelve cover."""
from quintic_completion_checks import *
from quintic_profile_checks import graphical

TARGETS={(2,2,2,2),(2,2,2,4),(2,2,3,3),(2,2,4,4),(2,2,3,4,4),(2,3,3,3,4),(2,3,4,4,4),(3,3,3,4,4),(2,3,3,4,4,4),(2,4,4,4,4,4),(3,3,3,3,4,4),(3,3,4,4,4,4),(3,4,4,4,4,4,4)}

def order_twelve():
    n=12;out=[]
    for ds,c,caps in profiles(5,n):
        if ds not in TARGETS:continue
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
        out.append(row);print('[QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out



def full_feasible(k,ds,c,dem):
    """Relax low-low edges, but preserve major degrees and exact cross degrees."""
    cap=min(k-2,len(ds)); minimum=max(0,k-c+1); tested=0
    if minimum>cap:return False,0
    for total in range(sum(ds),sum(dem)-1,-2):
        if total<c*minimum or total>c*cap:continue
        for h in histograms(c,total,cap):
            if any(h[:minimum]):continue
            tested+=1
            if hall_deficit(ds,dem,h)>0:continue
            if hall_deficit(ds,ds,h)>sum(ds)-total:continue
            if not graphical(tuple(k-s for s,num in enumerate(h) for _ in range(num))):continue
            return True,tested
    return False,tested


def general_full():
    out=[]
    for k in range(3,8):
        row=dict(k=k,old=0,hall_pass=0,remaining=0,excluded=0,histograms=0)
        for n in range(k+1,3*k):
            for ds,c,caps in profiles(k,n):
                dem=tuple(d-h for d,h in zip(ds,caps))
                if not bounds(k,ds,c,caps) or not nested_budget(k,ds,c,dem):continue
                row['old']+=1
                if not selected_feasible(k,ds,c,dem)[0]:continue
                row['hall_pass']+=1
                ok,ct=full_feasible(k,ds,c,dem);row['remaining']+=ok;row['histograms']+=ct
        row['excluded']=row['hall_pass']-row['remaining'];out.append(row);print('[FULL INCIDENCE]',json.dumps(row),flush=True)
    return out


def full_oracle():
    # All small actual column matrices; independent check of both Hall conditions
    # including row lower/upper, parity, and graphical major residual degrees.
    out=dict(profiles=0,feasible=0,infeasible=0,matrices=0)
    for k in range(3,7):
        for r in range(1,5):
            for ds in combinations_with_replacement(range(2,k),r):
                for c in range(2,7):
                    cap=min(k-2,r);minimum=max(0,k-c+1)
                    masks=tuple(m for m in range(1<<r) if minimum<=m.bit_count()<=cap and all(m.bit_count()<ds[i] for i in range(r) if m>>i&1))
                    possible=set()
                    for cols in combinations_with_replacement(masks,c):
                        actual=tuple(sum(m>>i&1 for m in cols) for i in range(r))
                        if any(x>d for x,d in zip(actual,ds)) or (sum(ds)-sum(actual))%2:continue
                        if not graphical(tuple(k-m.bit_count() for m in cols)):continue
                        out['matrices']+=1
                        possible.update(product(*(range(x+1) for x in actual)))
                    for dem in product(*(range(min(d,c)+1) for d in ds)):
                        ok,ct=full_feasible(k,ds,c,dem)
                        check(ok==(dem in possible),('full histogram',k,ds,c,dem))
                        out['profiles']+=1;out['feasible' if ok else 'infeasible']+=1
    return out


def run():return dict(twelve=order_twelve(),general=general_full(),oracle=full_oracle())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
