"""R54: quintic orbit cover and simultaneous critical matching constraints."""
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
NEW_TARGETS={(3,4,4,4,4)}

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
        out.append(row);print('[R54 QUINTIC TWELVE]',json.dumps(row),flush=True)
    return out





from linked_exposure_checks import matching_groups,pair_relation,independent_groups,linked
from balanced_factor_checks import exposure_cover
from strip_checks import make_core
from balanced_completion_checks import balance,fresh
from itertools import combinations_with_replacement,product


def cover_multisets(a,sizes,groups,relation):
    if not sizes or min(a,default=0)<0:return
    choices=[combinations_with_replacement(sorted(m for m in groups if m.bit_count()==s),q) for s,q in sizes]
    for parts in product(*choices):
        ms=sum(parts,())
        if tuple(sum(m>>i&1 for m in ms) for i in range(len(a)))!=a:continue
        if all(tuple(sorted((x,y))) in relation for x,y in combinations(ms,2)):yield ms


def cut_masks(n,e,u,v):
    # One shore per separating cut; u inside and v outside.
    for S in range(1<<n):
        if not S>>u&1 or S>>v&1:continue
        C=sum(1<<j for j,(x,y) in enumerate(e) if (S>>x&1)!=(S>>y&1))
        yield S,C


def cut_parity_bound(S,ms,u,v):
    p=tuple((S.bit_count()-(S&m).bit_count())%2 for m in ms)
    A=sum(not b and bool(m>>u&1) for m,b in zip(ms,p))
    B=sum(not b and bool(m>>v&1) for m,b in zip(ms,p))
    return sum(p)+2*min(A,B)


def cut_feasible(C,ms,groups,u,v):
    # Actual matching crossing counts, but independent choices across colors and cuts.
    target=C.bit_count();options=[{(C&M).bit_count() for M in groups[m]} for m in ms]
    for endpoint in (u,v):
        possible={0}
        for m,values in zip(ms,options):
            if m>>endpoint&1:values=values-{0}
            possible={a+b for a in possible for b in values if a+b<=target}
            if not possible:break
        if target in possible:return True
    return False


def cut_oracle(C,ms,groups,u,v):
    # Independent enumeration of crossing counts and explicit pair constraints.
    values=[sorted({(C&M).bit_count() for M in groups[m]}) for m in ms]
    A=[i for i,m in enumerate(ms) if m>>u&1];B=[i for i,m in enumerate(ms) if m>>v&1]
    return any(sum(xs)==C.bit_count() and all(xs[i]+xs[j]>0 for i in A for j in B) for xs in product(*values))


def simultaneous(n,e,ms,groups,u,v):
    """One global witness per occurrence; MRV domain propagation.
    Empty matching may repeat, nonempty matches cannot overlap.
    """
    full=(1<<len(e))-1
    @lru_cache(None)
    def compat(S,T,A,B):
        return not A&B and (not ((S>>u&1 and T>>v&1) or (S>>v&1 and T>>u&1)) or linked(n,e,A|B,u,v))
    def go(dom,used):
        if not dom:return () if used==full else None
        if any(not D for _,D in dom):return None
        union=used
        for _,D in dom:
            for M in D:union|=M
        if union!=full:return None
        i=min(range(len(dom)),key=lambda j:(len(dom[j][1]),dom[j][0],j));S,opts=dom[i];rest=dom[:i]+dom[i+1:]
        for A in opts:
            tail=go(tuple((T,tuple(B for B in D if compat(S,T,A,B))) for T,D in rest),used|A)
            if tail is not None:return ((S,A),)+tail
        return None
    return go(tuple((m,groups[m]) for m in ms),0)


def validate_assignment(n,e,k,chosen,u,v):
    check(len(chosen)==k,'wrong class count');used=0;full=(1<<n)-1
    for S,M in chosen:
        check(not used&M,'overlapping classes');used|=M
        endpoints=[w for j,edge in enumerate(e) if M>>j&1 for w in edge]
        check(len(endpoints)==len(set(endpoints)) and S==full^sum(1<<w for w in endpoints),'exposure witness invalid')
        check(not (S>>u&1 and S>>v&1),'common missing color')
    check(used==(1<<len(e))-1,'not a partition')
    col=tuple(next(i for i,(_,M) in enumerate(chosen) if M>>j&1) for j in range(len(e)))
    check(verify_coloring(n,e,k,col),'invalid color witness')
    for (S,A),(T,B) in combinations(chosen,2):
        if (S>>u&1 and T>>v&1) or (S>>v&1 and T>>u&1):check(linked(n,e,A|B,u,v),'unlinked witness')
    return col


def independent_partition(n,e,k,sizes,groups,u,v):
    """Enumerate by first uncovered edge rather than exposure assignment."""
    opts=tuple((S,M) for S,D in groups.items() for M in D)
    slots=tuple(s for s,_ in sizes);quota=tuple(q for _,q in sizes)
    def path(S,A,T,B):
        if not ((S>>u&1 and T>>v&1) or (S>>v&1 and T>>u&1)):return True
        if T>>u&1:A,B=B,A
        maps=[]
        for M in (A,B):
            adj={}
            for j,(x,y) in enumerate(e):
                if M>>j&1:adj[x]=y;adj[y]=x
            maps.append(adj)
        w=u;t=1
        while w in maps[t]:w=maps[t][w];t^=1
        return w==v
    def go(left,Q,chosen):
        if not sum(Q):return not left
        if not left:
            # Remaining classes must be empty and allowed by quota.
            opts2=[(S,M) for S,M in opts if M==0]
            if not opts2:return False
            S,M=opts2[0];i=slots.index(S.bit_count())
            if not Q[i]:return False
            nq=list(Q);nq[i]-=1
            if any(not path(S,M,T,B) for T,B in chosen):return False
            return go(0,tuple(nq),chosen+((S,M),))
        b=left&-left
        for S,M in opts:
            i=slots.index(S.bit_count())
            if not Q[i] or not M&b or M&left!=M:continue
            if any(not path(S,M,T,B) for T,B in chosen):continue
            nq=list(Q);nq[i]-=1
            if go(left^M,tuple(nq),chosen+((S,M),)):return True
        return False
    return bool(sizes) and go((1<<len(e))-1,quota,())


def controls(extended=False):
    stats=dict(ordinary=0,critical=0,boundary=0,pair_pass=0,parity_pass=0,cut_pass=0,simultaneous_pass=0,multisets=0,parity_rows=0,cut_rows=0,independent_cut_rows=0,independent_partitions=0,verified_partitions=0,actual_critical_cut_rows=0,critical_preserved=0,ordinary_pair=0,ordinary_parity=0,ordinary_cut=0,ordinary_simultaneous=0)
    def inspect(n,e,k,f,c=None):
        u,v=f;a,sizes,groups=matching_groups(n,e,k,f);_,rel=pair_relation(n,e,groups,f)
        cuts=tuple(cut_masks(n,e,u,v));flags=[False]*4
        for ms in cover_multisets(a,sizes,groups,rel):
            stats['multisets']+=1;flags[0]=True;par=True;cut=True
            for S,C in cuts:
                p=cut_parity_bound(S,ms,u,v)<=C.bit_count();stats['parity_rows']+=1;par &=p
                if not p:cut=False;continue
                q=cut_feasible(C,ms,groups,u,v);stats['cut_rows']+=1
                check(q==cut_oracle(C,ms,groups,u,v),'cut feasibility oracle');stats['independent_cut_rows']+=1;cut &=q
            if not par:continue
            flags[1]=True
            if not cut:continue
            flags[2]=True
            chosen=simultaneous(n,e,ms,groups,u,v)
            if chosen is not None:
                validate_assignment(n,e,k,chosen,u,v);flags[3]=True;stats['verified_partitions']+=1
        brute=independent_groups(n,e,k,f)
        check(flags[3]==independent_partition(n,e,k,sizes,brute,u,v),'independent simultaneous partition mismatch');stats['independent_partitions']+=1
        for field,flag in zip(('pair_pass','parity_pass','cut_pass','simultaneous_pass'),flags):stats[field]+=flag
        if c is None:
            stats['ordinary']+=1
            for field,flag in zip(('ordinary_pair','ordinary_parity','ordinary_cut','ordinary_simultaneous'),flags):stats[field]+=flag
        else:
            stats['critical']+=1;check(all(flags),'criticality excluded');stats['critical_preserved']+=1
            bc,missing,_=balance(n,e,k,c,fresh(n));ms=tuple(sum(1<<i for i in range(n) if j in missing[i]) for j in range(k))
            cb=tuple(sum(1<<j for j,x in enumerate(bc) if x==i) for i in range(k))
            validate_assignment(n,e,k,tuple(zip(ms,cb)),u,v)
            for S,C in cuts:
                xs=[(C&M).bit_count() for M in cb]
                check(sum(xs)==C.bit_count() and all(x%2==(S.bit_count()-(S&m).bit_count())%2 for x,m in zip(xs,ms)),'actual cut parity')
                check(sum(xs)>=cut_parity_bound(S,ms,u,v),'actual cut budget')
                check(cut_feasible(C,ms,groups,u,v),'actual cut feasibility');stats['actual_critical_cut_rows']+=1
    if extended:
        data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
        for n in (6,7):
            edges=tuple(combinations(range(n),2))
            for bits in data[str(n)][::(1 if n==6 else 16)]:
                e=tuple(f for j,f in enumerate(edges) if bits>>j&1);k=max(degrees(n,e))
                if not k:continue
                c=checked_coloring(n,e,k);deletions=[(f,e[:j]+e[j+1:]) for j,f in enumerate(e)]
                if c is not None:
                    for f,H in deletions:inspect(n,H,k,f)
                else:
                    cs=[checked_coloring(n,H,k) for f,H in deletions]
                    if all(x is not None for x in cs):
                        for (f,H),col in zip(deletions,cs):inspect(n,H,k,f,col)
    else:
        for n in range(2,6):
            edges=tuple(combinations(range(n),2))
            for bits in range(1<<len(edges)):
                e=tuple(f for j,f in enumerate(edges) if bits>>j&1);k=max(degrees(n,e))
                if not k:continue
                c=checked_coloring(n,e,k);deletions=[(f,e[:j]+e[j+1:]) for j,f in enumerate(e)]
                if c is not None:
                    for f,H in deletions:inspect(n,H,k,f)
                else:
                    cs=[checked_coloring(n,H,k) for f,H in deletions]
                    if all(x is not None for x in cs):
                        for (f,H),col in zip(deletions,cs):inspect(n,H,k,f,col)
        for row in json.loads((ROOT/'results/R29.json').read_text())['catalog']:
            n=row['n']
            for pat in row['patterns']:
                e=make_core(n,tuple(tuple(x) for x in pat['direct']));check(checked_coloring(n,e,3) is None,'boundary class two');stats['boundary']+=1
                for j,f in enumerate(e):
                    H=e[:j]+e[j+1:];col=checked_coloring(n,H,3);check(col is not None,'boundary critical');inspect(n,H,3,f,col)
    return stats


def run():return dict(twelve=order_twelve_new(),simultaneous=controls(),extended=controls(True))
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
