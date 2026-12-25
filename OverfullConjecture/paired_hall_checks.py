"""R58: partial quintic incidence-orbit coverage and paired Hall exposures."""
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
TARGET=(3,3,3)
# Complete low-permutation orbits, not individual configurations.
SELECTED=((0,0,0,0,1,3,5,6,6),(0,0,0,1,1,1,6,6,6),(1,1,1,2,2,2,4,4,4))

def partial_twelve():
    n=12;out=[]
    for ds,c,caps in profiles(5,n):
        if ds != TARGET:continue
        r=len(ds);row=dict(n=n,low=list(ds),major=c,components=0,incidences=0,ordered=0,independent_ordered=0,incidence_orbits=0,graph_orbits=0,graphs=0,labeled=0,independent_labeled=0,colorings=0,covered_colorable=0,covered_overfull=0,covered_disconnected=0,negative_checks=0,nested_excluded=0)
        for low,sig in low_catalog(ds,n):
            row['components']+=1;h=degrees(r,low);target=tuple(d-x for d,x in zip(ds,h))
            if not bounds(5,ds,c,h):continue
            independent=ordered_count(ds,c,target)
            from math import factorial,prod
            from collections import Counter
            row['total_ordered']=independent
            all_masks=set(incidence(ds,c,target))
            selected={tuple(sorted(image(x,p) for x in m)) for m in SELECTED for p in perms(ds)}
            check(selected<=all_masks and not low,'partial incidence cover invalid')
            masks_all=selected;row['incidences']+=len(masks_all)
            row['total_incidences']=len(all_masks)
            row['total_graphs']=sum(degree_count(tuple(sorted(5-x.bit_count() for x in m))) for m in all_masks)
            row['selected']=[list(m) for m in SELECTED]
            row['ordered']+=sum(multiplicity(m) for m in masks_all)
            row['independent_ordered']+=sum(factorial(c)//prod(factorial(v) for v in Counter(m).values()) for m in masks_all)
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
        out.append(row);print('[R58 PARTIAL TWELVE]',json.dumps(row),flush=True)
    return out







from star_rematch_checks import outside_star,lists_for,inject,hole_closure,hall_bad,lift_star
from kempe_closure_checks import start_partition,incidence_masks,valid_partition
from strip_checks import make_core

def vertices_of(e,M):
    return {v for j,edge in enumerate(e) if M>>j&1 for v in edge}

def component(n,e,M,v):
    # Edge-mask traversal. Independent vertex-set oracle below.
    inc=incidence_masks(n,e);seen=1<<v;out=0;todo=[v]
    while todo:
        w=todo.pop();new=(M&inc[w])&~out;out|=new
        while new:
            b=new&-new;new^=b
            for z in e[b.bit_length()-1]:
                if not seen>>z&1:seen|=1<<z;todo.append(z)
    return out

def inspect_star(n,H,k,f,state,x,critical,stats):
    G,N,root,F,out,partial=outside_star(n,H,k,f,state,x)
    L=lists_for(n,F,k,out,N);R,free=hole_closure(L,partial,root)
    stats['stars']+=1
    if free:
        a=inject(L,k);check(a is not None and not critical,'direct critical extension')
        lift_star(n,k,G,x,N,F,out,a);stats['direct']+=1;return True
    bad=hall_bad(L);check(R in bad and all(R&S==R for S in bad),'least obstruction')
    idx=[i for i in range(len(N)) if R>>i&1];V={N[i] for i in idx};r=len(idx)
    U=0
    for i in idx:U|=L[i]
    check(U.bit_count()==r-1 and r>=2,'nonempty deficient star lists')
    unused=set(range(k))-set(partial);A=[a for a in range(k) if U>>a&1]
    check(unused and all(not U>>b&1 for b in unused),'free colors outside Hall palette')
    stats['obstructions']+=1
    used=[vertices_of(F,M) for M in out]
    misses={a:V-used[a] for a in A}
    check(all(len(S)>=2 for S in misses.values()),'private color in minimal Hall set')
    stats['palette_rows']+=len(A)
    escaped=False
    for a in A:
        for b in sorted(unused):
            check(V<=used[b],'free color not saturating obstruction')
            for v in sorted(misses[a]):
                union=out[a]|out[b];M=component(n,F,union,v)
                W=vertices_of(F,M);adj={w:set() for w in range(n)}
                for j,(s,t) in enumerate(F):
                    if union>>j&1:adj[s].add(t);adj[t].add(s)
                seen={v}
                while True:
                    nxt=seen|{t for s in seen for t in adj[s]}
                    if nxt==seen:break
                    seen=nxt
                check(seen==W and M==sum(1<<j for j,(s,t) in enumerate(F) if union>>j&1 and s in seen and t in seen),'component oracle disagreement')
                endpoints={w for w in W if len(adj[w])==1}
                check(len(endpoints)==2 and v in endpoints,'alternating path endpoint')
                w=next(iter(endpoints-{v}));stats['path_rows']+=1
                if w in V:
                    check(w in misses[a] and M.bit_count()%2==1,'internal exposure path must pair alpha')
                    stats['paired_paths']+=1;continue
                # Move the hole to v within R only; preserve all exterior-star assignments outside R.
                i=N.index(v);T=[j for j in idx if j!=i]
                ass=inject(tuple(L[j] for j in T),k)
                check(ass is not None and set(ass)==set(A),'hole reassignment failed')
                full=list(partial)
                for j,c in zip(T,ass):full[j]=c
                full[i]=b
                changed=list(out);changed[a]^=M;changed[b]^=M;changed=tuple(changed)
                check(valid_partition(n,F,k,changed),'exterior swap invalid')
                L2=lists_for(n,F,k,changed,N)
                check(len(set(full))==len(full) and all(L2[j]>>c&1 for j,c in enumerate(full)),'escaping path lift invalid')
                lift_star(n,k,G,x,N,F,changed,full);stats['escape_lifts']+=1;escaped=True
    check(not critical or not escaped,'critical escape contradiction')
    if escaped:stats['escape_stars']+=1;return True
    stats['closed_stars']+=1
    check(all(len(S)%2==0 for S in misses.values()),'exposure parity')
    d=degrees(n,G);mass=sum(L[i].bit_count() for i in idx)
    check(mass==r*(k+1)-sum(d[v] for v in V) and mass%2==0 and 2*(r-1)<=mass,'paired deficiency mass')
    if r==2:check(all(d[v]==k for v in V),'two-row major classification');stats['two_rows']+=1
    if r==3:check(sorted(d[v] for v in V)==[k-1,k,k],'three-row degree classification');stats['three_rows']+=1
    cut=sum((s in V)!=(t in V) for s,t in F)
    for c,M in enumerate(out):
        count=sum(1 for j,(s,t) in enumerate(F) if M>>j&1 and ((s in V)!=(t in V)))
        check(count%2==r%2,'uniform cut parity');stats['cut_colors']+=1
    if r%2:
        check(cut>=k,'odd Hall cut strengthened')
        stats['odd_sets']+=1;stats['odd_cut_gain']+=r-1
        X=V|{x};check(sum((s in X)!=(t in X) for s,t in G)>=k+d[x]-r,'augmented star cut')
    else:check(cut%2==0,'even Hall cut')
    return False

def controls(extended=False):
    stats=dict(ordinary=0,critical=0,boundary=0,ordinary_linked=0,critical_linked=0,stars=0,direct=0,obstructions=0,palette_rows=0,path_rows=0,paired_paths=0,escape_lifts=0,escape_stars=0,closed_stars=0,two_rows=0,three_rows=0,cut_colors=0,odd_sets=0,odd_cut_gain=0,ordinary_recovered=0,critical_preserved=0)
    def inspect(n,H,k,f,critical):
        stats['critical' if critical else 'ordinary']+=1
        start=start_partition(n,H,k,f)
        if start is None:check(not critical,'critical linked witness absent');return
        stats['critical_linked' if critical else 'ordinary_linked']+=1
        answers=[inspect_star(n,H,k,f,start,x,critical,stats) for x in f]
        check(not critical or not any(answers),'critical star extension')
        if critical:stats['critical_preserved']+=1
        elif any(answers):stats['ordinary_recovered']+=1
    def graph(n,e):
        k=max(degrees(n,e))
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
    print('[R58 PAIRED HALL]',json.dumps(stats),flush=True);return stats

def run():return dict(partial=partial_twelve(),paired=controls(),extended=controls(True))
if __name__=='__main__':print(json.dumps(run(),sort_keys=True),flush=True)
