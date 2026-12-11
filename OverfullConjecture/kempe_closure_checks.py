"""R55: quintic orbit cover and simultaneous critical matching constraints."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from critical_checks import ROOT,check,degrees,checked_coloring,connected_support
from overfull_checks import overfull_witness,verify_coloring
from quintic_profile_checks import profiles,low_catalog,bounds,incidence,ordered_count
from quartic_profile_checks import multiplicity,val
from strip_checks import degree_count,degree_graphs
from quintic_orbit_checks import perms,image,nested_budget,fast_color
from balanced_factor_checks import balanced_factor
NEW_TARGETS={(3,3,4,4)}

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
            for m in sorted(masks_all):
                if m not in todo:continue
                orb={tuple(sorted(p[x] for x in m)) for p in maps}
                check(orb<=todo,'low orbit partition');todo-=orb;row['incidence_orbits']+=1
                mult=multiplicity(m);check(all(multiplicity(x)==mult for x in orb),'mask multiplicity')
                pairs=tuple(combinations(range(c),2));index={e:i for i,e in enumerate(pairs)}
                transforms=tuple(tuple(1<<index[tuple(sorted((p[u],p[v])))] for u,v in pairs) for p in perms(m))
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
                        check(balanced_factor(n,e,5) is not None and checked_coloring(n,e,5) is not None,f'non-overfull noncolorable quintic order 12: {e}')
                        row['colorings']+=1;row['covered_colorable']+=count;continue
                    check(sum((S>>u&1) and (S>>v&1) for u,v in e)>5*(S.bit_count()//2),'overfull witness')
                    row['covered_overfull']+=count
        check(row['ordered']==row['independent_ordered'] and row['labeled']==row['independent_labeled'],'weighted orbit coverage')
        check(row['graphs']==row['covered_colorable']+row['covered_overfull']+row['covered_disconnected'],'classification incomplete')
        out.append(row);print('[R55 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out





from collections import deque
from simultaneous_exposure_checks import cover_multisets,simultaneous,validate_assignment
from linked_exposure_checks import matching_groups,pair_relation
from strip_checks import make_core

LIMIT=128

def start_partition(n,e,k,f):
    a,sizes,groups=matching_groups(n,e,k,f);_,rel=pair_relation(n,e,groups,f)
    for ms in cover_multisets(a,sizes,groups,rel):
        chosen=simultaneous(n,e,ms,groups,*f)
        if chosen is not None:
            validate_assignment(n,e,k,chosen,*f)
            return tuple(sorted(M for S,M in chosen))
    return None


def incidence_masks(n,e):
    inc=[0]*n
    for j,(u,v) in enumerate(e):inc[u]|=1<<j;inc[v]|=1<<j
    return tuple(inc)


def swaps(e,inc,state):
    """Enumerate canonical color partitions obtained by one component swap."""
    for i,j in combinations(range(len(state)),2):
        left=state[i]|state[j]
        while left:
            frontier=left&-left;component=0
            while frontier:
                b=frontier&-frontier;frontier^=b
                if component&b:continue
                component|=b;u,v=e[b.bit_length()-1]
                frontier|=(inc[u]|inc[v])&left&~component
            left^=component
            nxt=list(state);nxt[i]^=component;nxt[j]^=component
            yield tuple(sorted(nxt))


def oracle_swaps(n,e,state):
    """Independent vertex-component computation via disjoint-set union."""
    out=set()
    for i,j in combinations(range(len(state)),2):
        parent=list(range(n))
        def root(x):
            while parent[x]!=x:x=parent[x]
            return x
        ids=[t for t in range(len(e)) if (state[i]|state[j])>>t&1]
        for t in ids:
            u,v=e[t];parent[root(u)]=root(v)
        components={}
        for t in ids:
            w=root(e[t][0]);components[w]=components.get(w,0)|(1<<t)
        for M in components.values():
            nxt=list(state);nxt[i]^=M;nxt[j]^=M;out.add(tuple(sorted(nxt)))
    return out


def extension(n,e,k,f,state,inc):
    # Add the deleted edge to any matching missing both endpoints.
    u,v=f;idx=next((i for i,M in enumerate(state) if not M&(inc[u]|inc[v])),None)
    if idx is None:return False
    col=tuple(next(i for i,M in enumerate(state) if M>>j&1) for j in range(len(e)))
    check(verify_coloring(n,e+(f,),k,col+(idx,)),'invalid Kempe extension witness')
    return True


def valid_partition(n,e,k,state):
    if len(state)!=k or sum(M.bit_count() for M in state)!=len(e):return False
    allbits=0
    for M in state:
        if allbits&M:return False
        allbits|=M
    if allbits!=(1<<len(e))-1:return False
    return verify_coloring(n,e,k,tuple(next(i for i,M in enumerate(state) if M>>j&1) for j in range(len(e))))


def closure(n,e,k,f,start,limit=LIMIT):
    """Bounded BFS. A positive result is certified by a full coloring;
    a truncated negative result is deliberately not treated as an exclusion."""
    inc=incidence_masks(n,e);seen={start};queue=deque([(start,0)])
    stats=dict(states=0,transitions=0,oracle_rows=0,balanced_states=0)
    while queue and stats['states']<limit:
        state,depth=queue.popleft();stats['states']+=1
        check(valid_partition(n,e,k,state),'invalid reachable state')
        sizes=[M.bit_count() for M in state];stats['balanced_states']+=max(sizes)-min(sizes)<=1
        if extension(n,e,k,f,state,inc):return depth,'extended',stats
        nxt=set(swaps(e,inc,state));check(nxt==oracle_swaps(n,e,state),'independent swap neighborhood mismatch');stats['oracle_rows']+=1
        for t in sorted(nxt):
            stats['transitions']+=1
            if t not in seen:seen.add(t);queue.append((t,depth+1))
    return None,'truncated' if queue else 'closed',stats


def closure_controls(extended=False):
    stats=dict(ordinary=0,critical=0,boundary=0,ordinary_linked=0,critical_linked=0,ordinary_extended=0,ordinary_closed=0,ordinary_truncated=0,critical_closed=0,critical_truncated=0,states=0,transitions=0,oracle_rows=0,balanced_states=0,max_depth=0,depth_hist={})
    def inspect(n,e,k,f,critical):
        stats['critical' if critical else 'ordinary']+=1
        start=start_partition(n,e,k,f)
        if start is None:
            check(not critical,'critical linked witness absent');return
        stats['critical_linked' if critical else 'ordinary_linked']+=1
        d,kind,metrics=closure(n,e,k,f,start)
        for key,val in metrics.items():stats[key]+=val
        check(not critical or kind!='extended','critical deletion extended')
        stats[('critical_' if critical else 'ordinary_')+kind]+=1
        if kind=='extended':
            check(d>0,'linked initial coloring already extendable');stats['max_depth']=max(stats['max_depth'],d)
            key=str(d);stats['depth_hist'][key]=stats['depth_hist'].get(key,0)+1
    def graph(n,e):
        k=max(degrees(n,e));
        if not k:return
        col=checked_coloring(n,e,k);deletions=[(f,e[:j]+e[j+1:]) for j,f in enumerate(e)]
        if col is not None:
            for f,H in deletions:inspect(n,H,k,f,False)
        elif all(checked_coloring(n,H,k) is not None for f,H in deletions):
            for f,H in deletions:inspect(n,H,k,f,True)
    if extended:
        data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
        for n in (6,7):
            edges=tuple(combinations(range(n),2))
            for bits in data[str(n)][::(1 if n==6 else 16)]:graph(n,tuple(f for j,f in enumerate(edges) if bits>>j&1))
    else:
        for n in range(2,6):
            edges=tuple(combinations(range(n),2))
            for bits in range(1<<len(edges)):graph(n,tuple(f for j,f in enumerate(edges) if bits>>j&1))
        for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
            n=row['n']
            for pat in row['patterns']:
                e=make_core(n,tuple(tuple(x) for x in pat['direct']));check(checked_coloring(n,e,3) is None,'boundary class two');stats['boundary']+=1
                for j,f in enumerate(e):
                    H=e[:j]+e[j+1:];check(checked_coloring(n,H,3) is not None,'boundary critical');inspect(n,H,3,f,True)
    print('[R55 CLOSURE]',json.dumps(stats),flush=True)
    return stats


def run():return dict(twelve=order_twelve_new(),closure=closure_controls(),extended=closure_controls(True))
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
