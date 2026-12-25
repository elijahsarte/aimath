"""R53: further quintic orbit cover and linked missing-color constraints."""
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
NEW_TARGETS={(3,3,3,3)}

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
        out.append(row);print('[R53 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out





from balanced_factor_checks import exposure_options,exposure_cover,balanced_sizes,direct_cover
from strip_checks import make_core


def matching_groups(n,e,k,forbidden=None):
    """Enumerate each balanced matching saturating all degree-k vertices."""
    a=tuple(k-d for d in degrees(n,e));sizes=balanced_sizes(n,len(e),k)
    if min(a,default=0)<0 or not sizes:return a,sizes,{}
    adj=[[] for _ in range(n)]
    for j,(u,v) in enumerate(e):adj[u].append((v,1<<j));adj[v].append((u,1<<j))
    full=(1<<n)-1;low=[i for i,x in enumerate(a) if x];out={}
    def pm(free,bits):
        if not free:yield bits;return
        u=min((i for i in range(n) if free>>i&1),key=lambda i:(sum(bool(free>>v&1) for v,b in adj[i]),i))
        for v,b in adj[u]:
            if free>>v&1:yield from pm(free^(1<<u)^(1<<v),bits|b)
    for s,q in sizes:
        for S in combinations(low,s):
            if forbidden is not None and all(v in S for v in forbidden):continue
            mask=sum(1<<v for v in S);ms=tuple(sorted(pm(full^mask,0)))
            if ms:out[mask]=ms
    return a,sizes,out


def linked(n,e,bits,u,v):
    seen=1<<u
    while True:
        new=seen
        for j,(x,y) in enumerate(e):
            if bits>>j&1 and seen&((1<<x)|(1<<y)):new|=(1<<x)|(1<<y)
        if new==seen:return bool(seen>>v&1)
        seen=new


def pair_relation(n,e,groups,forbidden=None):
    """Separate pair witnesses may differ between pairs: a relaxation, not a factorization."""
    masks=tuple(sorted(groups));out=set();disjoint=set()
    for S,T in combinations_with_replacement(masks,2):
        need=False
        if forbidden is not None:
            u,v=forbidden
            need=bool((S>>u&1 and T>>v&1) or (S>>v&1 and T>>u&1))
        for A in groups[S]:
            for B in groups[T]:
                if A&B:continue
                disjoint.add((S,T))
                if not need or linked(n,e,A|B,u,v):out.add((S,T));break
            if (S,T) in out:break
    return disjoint,out


def pair_cover(a,sizes,groups,relation):
    """Exact multiset cover satisfying all pair constraints, including repeated masks."""
    masks=tuple(sorted(groups));ss=tuple(s for s,q in sizes);quota=tuple(q for s,q in sizes)
    @lru_cache(None)
    def go(left,Q,chosen):
        if sum(left)!=sum(s*q for s,q in zip(ss,Q)) or max(left,default=0)>sum(Q):return None
        if not sum(Q):return () if not any(left) else None
        active=sum(1<<i for i,x in enumerate(left) if x)
        choices=[m for m in masks if m&active==m and Q[ss.index(m.bit_count())] and all(tuple(sorted((m,t))) in relation for t in chosen)]
        if active:
            v=min((i for i,x in enumerate(left) if x),key=lambda i:(sum(bool(m>>i&1) for m in choices),-left[i],i))
            choices=[m for m in choices if m>>v&1]
        for m in choices:
            nq=list(Q);nq[ss.index(m.bit_count())]-=1
            tail=go(tuple(x-(m>>i&1) for i,x in enumerate(left)),tuple(nq),tuple(sorted(chosen+(m,))))
            if tail is not None:return (m,)+tail
        return None
    if not sizes or min(a,default=0)<0:return None
    return go(a,quota,())


def independent_groups(n,e,k,forbidden):
    a=tuple(k-d for d in degrees(n,e));sizes=balanced_sizes(n,len(e),k);ss={s for s,q in sizes};out={};full=(1<<n)-1
    def walk(i,used,bits):
        if i==len(e):
            S=full^used
            if S.bit_count() in ss and all(a[v]>0 for v in range(n) if S>>v&1) and (forbidden is None or not all(S>>v&1 for v in forbidden)):
                out.setdefault(S,[]).append(bits)
            return
        walk(i+1,used,bits);u,v=e[i];z=(1<<u)|(1<<v)
        if not used&z:walk(i+1,used|z,bits|(1<<i))
    if sizes and min(a,default=0)>=0:walk(0,0,0)
    return {S:tuple(sorted(ms)) for S,ms in out.items()}


def independent_relation(n,e,groups,forbidden):
    # Independent alternating traversal using the two individual matchings.
    d=set();l=set()
    for S,T in combinations_with_replacement(sorted(groups),2):
        for A,B in product(groups[S],groups[T]):
            if A&B:continue
            d.add((S,T));need=False
            if forbidden is not None:
                u,v=forbidden;need=bool((S>>u&1 and T>>v&1) or (S>>v&1 and T>>u&1))
            if not need:l.add((S,T));continue
            if T>>u&1:A,B=B,A
            maps=[]
            for M in (A,B):
                m={}
                for j,(x,y) in enumerate(e):
                    if M>>j&1:m[x]=y;m[y]=x
                maps.append(m)
            w=u;turn=1;visited={u}
            while w in maps[turn]:
                w=maps[turn][w];turn^=1
                check(w not in visited,'alternating path repeated vertex');visited.add(w)
            if w==v:l.add((S,T))
    return d,l


def independent_pair_cover(a,sizes,groups,relation):
    choices=[combinations_with_replacement(sorted(m for m in groups if m.bit_count()==s),q) for s,q in sizes]
    if not sizes or min(a,default=0)<0:return False
    for parts in product(*choices):
        ms=sum(parts,())
        if tuple(sum(m>>i&1 for m in ms) for i in range(len(a)))!=a:continue
        if all(tuple(sorted((x,y))) in relation for x,y in combinations(ms,2)):return True
    return False


def linked_controls():
    stats=dict(ordinary=0,critical=0,critical_graphs=0,relaxed=0,pairwise=0,linked=0,pair_exclusions=0,link_exclusions=0,independent_groups=0,independent_pairs=0,independent_covers=0,actual_linked_paths=0,boundary=0,boundary_pair_relaxed=0,matching_options=0)
    def inspect(n,e,k,f,c=None,boundary=False):
        a,sizes,groups=matching_groups(n,e,k,f)
        aa,ss,opts=exposure_options(n,e,k,f)
        check(a==aa and sizes==ss and set(groups)==set(opts),'exposure options mismatch')
        brute=independent_groups(n,e,k,f);check(groups==brute,'matching group mismatch');stats['independent_groups']+=1
        d,l=pair_relation(n,e,groups,f);check((d,l)==independent_relation(n,e,brute,f),'pair relation mismatch');stats['independent_pairs']+=len(groups)*(len(groups)+1)//2
        relaxed=exposure_cover(a,sizes,opts) is not None;pair=pair_cover(a,sizes,groups,d);link=pair_cover(a,sizes,groups,l)
        check((pair is not None)==independent_pair_cover(a,sizes,groups,d),'pair cover oracle')
        check((link is not None)==independent_pair_cover(a,sizes,groups,l),'linked cover oracle');stats['independent_covers']+=2
        check(link is None or pair is not None,'link without pair');check(pair is None or relaxed,'pair without exposure')
        stats['relaxed']+=relaxed;stats['pairwise']+=pair is not None;stats['linked']+=link is not None;stats['pair_exclusions']+=relaxed and pair is None;stats['link_exclusions']+=pair is not None and link is None;stats['matching_options']+=sum(map(len,groups.values()))
        if c is not None:
            from balanced_completion_checks import balance,fresh
            row=fresh(n);balanced,missing,ms=balance(n,e,k,c,row)
            # Reconstruct from returned balanced coloring (not original coloring).
            masks=tuple(sum(1<<i for i in range(n) if j in missing[i]) for j in range(k))
            check(link is not None and all(tuple(sorted((S,T))) in l for S,T in combinations(masks,2)),'critical balanced coloring excluded')
            u,v=f;check(not missing[u]&missing[v],'critical endpoint overlap')
            colorbits=tuple(sum(1<<j for j,z in enumerate(balanced) if z==color) for color in range(k))
            for i in missing[u]:
                for j in missing[v]:
                    check(not colorbits[i]&colorbits[j] and linked(n,e,colorbits[i]|colorbits[j],u,v),'actual critical Kempe path absent')
                    stats['actual_linked_paths']+=1
        if boundary:stats['boundary_pair_relaxed']+=link is not None
    for n in range(2,6):
        edges=tuple(combinations(range(n),2))
        for bits in range(1<<len(edges)):
            e=tuple(f for j,f in enumerate(edges) if bits>>j&1);k=max(degrees(n,e))
            if not k:continue
            c=checked_coloring(n,e,k)
            deletions=[(f,e[:j]+e[j+1:]) for j,f in enumerate(e)]
            if c is not None:
                for f,H in deletions:inspect(n,H,k,f);stats['ordinary']+=1
            else:
                cs=[checked_coloring(n,H,k) for f,H in deletions]
                if all(x is not None for x in cs):
                    stats['critical_graphs']+=1
                    for (f,H),col in zip(deletions,cs):inspect(n,H,k,f,col);stats['critical']+=1
    for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
        n=row['n']
        for pat in row['patterns']:
            e=make_core(n,tuple(tuple(x) for x in pat['direct']));check(checked_coloring(n,e,3) is None,'boundary class two')
            stats['boundary']+=1;stats['critical_graphs']+=1
            for j,f in enumerate(e):
                H=e[:j]+e[j+1:];col=checked_coloring(n,H,3);check(col is not None,'boundary critical');inspect(n,H,3,f,col,True);stats['critical']+=1
    return stats


def run():return dict(twelve=order_twelve_new(),linked=linked_controls())
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
