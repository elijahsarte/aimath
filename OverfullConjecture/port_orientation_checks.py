"""R35: exact two-port coloring extension via missing-color pair orientations."""
import json
from itertools import combinations, product
from collections import deque
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from parity_completion_checks import mult_counts, exact_odd_cuts, complete, fresh as parity_fresh
from balanced_completion_checks import balance, orient_balanced, fresh as balance_fresh
from overfull_checks import verify_coloring
from cut_checks import petersen_minus_vertex


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible applicable odd_at_most_two balanced_swaps pair_edges pair_cut_rows split_profiles graph_valid graph_invalid fixed_extend fixed_blocked repaired_by_recolor noncolorable_splits orientation_queries path_reversals obstruction_cuts explicit_extensions universal_graph universal_fixed odd4_profiles odd4_component_checks simple_profiles simple_extensions actual_odd_rows independent_cubic_matchings'.split(),0))


def cuts(n,es):
    d=degrees(n,es); ds=[0]*(1<<n)
    for s in range(1,1<<n):
        v=(s&-s).bit_length()-1; ds[s]=ds[s^(1<<v)]+d[v]
    return [a-2*b for a,b in zip(ds,mult_counts(n,es),strict=True)]


def pair_graph(n,es,k,col):
    r=balance_fresh(n); col,missing,ms=balance(n,es,k,col,r)
    check(n%2==0 and sum(ms)<=2*k and all(m in (0,2) for m in ms),'Balanced two-port premises')
    pairs=[]; colors=[]; full=[]
    for c,m in enumerate(ms):
        vs=[v for v in range(n) if c in missing[v]]
        if m: pairs.append(tuple(vs)); colors.append(c)
        else: full.append(c)
    check(degrees(n,pairs)==[k-d for d in degrees(n,es)],'Pair degree identity')
    return col,pairs,colors,full,r['swaps']


def orient_target(n,pairs,x):
    """Find prescribed outdegrees by path reversals, or return a violated cut."""
    arc=list(pairs); d=[0]*n
    for u,v in arc: d[u]+=1
    check(sum(x)==len(pairs) and all(0<=a<=b for a,b in zip(x,degrees(n,pairs))), 'Orientation target')
    steps=0
    while d!=x:
        root=next(v for v in range(n) if d[v]>x[v]); prev={root:None}; q=deque([root]); end=None
        while q and end is None:
            u=q.popleft()
            if d[u]<x[u]: end=u; break
            for i,(a,b) in enumerate(arc):
                if a==u and b not in prev: prev[b]=(u,i); q.append(b)
        if end is None:
            S=set(prev); mask=sum(1<<v for v in S)
            check(not any(u in S and v not in S for u,v in arc),'Reachable set has outgoing arc')
            check(sum(x[v] for v in S)<sum(u in S and v in S for u,v in pairs),'Orientation cut obstruction')
            return None,mask,steps
        v=end
        while v!=root:
            u,i=prev[v]; check(arc[i]==(u,v),'Directed path'); arc[i]=(v,u); v=u
        d[root]-=1; d[end]+=1; steps+=1
    check([sum(u==v for u,w in arc) for v in range(n)]==x,'Orientation output')
    check(all(tuple(sorted(a))==e for a,e in zip(arc,pairs,strict=True)),'Pair occurrence preservation')
    return arc,None,steps


def make_completion(n,es,k,x):
    a=[k-v for v in degrees(n,es)]; y=[z-w for z,w in zip(a,x)]
    check(min(x+y,default=0)>=0 and sum(x)==sum(y)<=k,'Port split')
    out=list(es)+[(v,n) for v,w in enumerate(x) for _ in range(w)]+[(v,n+1) for v,w in enumerate(y) for _ in range(w)]+[(n,n+1)]*(k-sum(x))
    check(degrees(n+2,out)==[k]*(n+2),'Completion degree')
    return out


def coloring_from_orientation(n,es,k,col,arc,colors,full,out):
    ports={(v,n):[] for v in range(n)}; ports.update({(v,n+1):[] for v in range(n)})
    for (u,v),c in zip(arc,colors,strict=True): ports[u,n].append(c); ports[v,n+1].append(c)
    ports[n,n+1]=list(full)
    cs=list(col)+[ports[e].pop() for e in out[len(es):]]
    check(all(not p for p in ports.values()) and verify_coloring(n+2,out,k,cs),'Orientation coloring certificate')
    return cs


def components(n,es):
    adj=[set() for _ in range(n)]
    for u,v in es: adj[u].add(v); adj[v].add(u)
    unseen=set(range(n)); out=[]
    while unseen:
        v=min(unseen); unseen.remove(v); group=[v]
        for u in group:
            for w in sorted(adj[u]&unseen): unseen.remove(w); group.append(w)
        out.append(group)
    return out


def independent_cubic(n,es):
    """Independent edge-occurrence perfect matching enumeration + 2-color test."""
    check(degrees(n,es)==[3]*n,'Cubic independent test premises')
    by=[[] for _ in range(n)]
    for i,(u,v) in enumerate(es): by[u].append((v,i)); by[v].append((u,i))
    examined=0
    def rec(left,chosen):
        nonlocal examined
        if not left:
            examined+=1; side={}
            for v in range(n):
                if v in side: continue
                side[v]=0; todo=[v]
                for u in todo:
                    for w,i in by[u]:
                        if i in chosen: continue
                        if w in side:
                            if side[w]==side[u]: return False
                        else: side[w]=1-side[u]; todo.append(w)
            return True
        v=min(left)
        return any(rec(left-{v,w},chosen|{i}) for w,i in by[v] if w in left)
    ok=rec(set(range(n)),set()); return ok,examined


def inspect(n,es,k,r,examples=None,all_splits=False):
    r['graphs']+=1
    if not k or n%2: return
    d=degrees(n,es); a=[k-v for v in d]; D=sum(a)
    if min(a,default=0)<0 or any(e>k*(s.bit_count()//2) for s,e in enumerate(counts(n,es))): return
    r['nonoverfull']+=1; r['eligible']+=int(n<3*k)
    if D>2*k: return
    r['applicable']+=1
    col=checked_coloring(n,es,k)
    check(col is not None,'Atlas/fixed original coloring unavailable')
    col,pairs,colors,full,swaps=pair_graph(n,es,k,col)
    r['balanced_swaps']+=swaps; r['pair_edges']+=len(pairs)
    pc=cuts(n,pairs); gc=cuts(n,es)
    odd=[v for v,z in enumerate(a) if z%2]; om=sum(1<<v for v in odd); o=len(odd)
    check(o%2==0,'Even number odd deficiencies')
    r['odd_at_most_two']+=int(o<=2)
    comps=components(n,pairs)
    allg=True; allp=True
    for s,(p,g) in enumerate(zip(pc,gc,strict=True)):
        t=(s&om).bit_count(); cap=min(t,o-t)
        check(p%2==t%2,'Pair cut parity')
        if s.bit_count()%2: check(p>=k-g,'Odd set pair cut lower bound')
        else:
            check(p<=g and (p-g)%2==0,'Even set pair cut upper bound')
            allg &= g>=cap
        allp &= p>=cap; r['pair_cut_rows']+=1
    r['universal_graph']+=int(allg); r['universal_fixed']+=int(allp)
    check(o>2 or allp,'Two odd vertices guarantee')
    # Euler orientation gives one extendible minimally imbalanced split.
    orient=orient_balanced(n,pairs); target=[sum(u==v for u,w in orient) for v in range(n)]
    check(all(abs(2*x-z)==z%2 for x,z in zip(target,a)),'Balanced pair orientation')
    splits=[[(z//2)+int(v in plus) for v,z in enumerate(a)] for plus in map(set,combinations(odd,o//2))]
    if all_splits:
        splits=[list(x) for x in product(*(range(z+1) for z in a)) if sum(x)==D//2]
    check(target in splits,'Constructive extendible split missing')
    graph_flags=[]; pair_flags=[]
    for x in splits:
        b=[2*w-z for w,z in zip(x,a)]; bs=[0]*(1<<n)
        for s in range(1,1<<n):
            v=(s&-s).bit_length()-1; bs[s]=bs[s^(1<<v)]+b[v]
        gvalid=all(abs(z)<=gc[s] for s,z in enumerate(bs) if not s.bit_count()%2)
        pvalid=all(abs(z)<=pc[s] for s,z in enumerate(bs))
        graph_flags.append(gvalid); pair_flags.append(pvalid)
        check(not pvalid or gvalid,'Pair orientation implies graph cut feasibility')
        if o==4 and not all_splits:
            check(pvalid==all(sum(b[v] for v in comp)==0 for comp in comps),'Four odd vertices component criterion')
            r['odd4_profiles']+=1; r['odd4_component_checks']+=len(comps)
        arc,obstruction,steps=orient_target(n,pairs,x)
        r['orientation_queries']+=1; r['path_reversals']+=steps
        check((arc is not None)==pvalid,'Cut test disagrees with path reversal')
        if obstruction is not None:
            check(abs(bs[obstruction])>pc[obstruction],'Invalid orientation obstruction cut'); r['obstruction_cuts']+=1
        r['split_profiles']+=1; r['graph_valid' if gvalid else 'graph_invalid']+=1
        out=make_completion(n,es,k,x); simple=len(out)==len(set(out)); r['simple_profiles']+=int(simple)
        if all_splits or examples is not None and not pvalid and gvalid:
            actual=cuts(n+2,out)
            check(gvalid==all(c>=k for s,c in enumerate(actual) if s.bit_count()%2),'Independent actual odd-cut equivalence')
            r['actual_odd_rows']+=1<<(n+1)
        if pvalid:
            r['fixed_extend']+=1; coloring_from_orientation(n,es,k,col,arc,colors,full,out)
        else:
            r['fixed_blocked']+=1
            if not gvalid: continue
            other=checked_coloring(n+2,out,k)
            if other is None:
                r['noncolorable_splits']+=1
                if k==3:
                    ok,examined=independent_cubic(n+2,out); check(not ok,'Independent cubic obstruction'); r['independent_cubic_matchings']+=examined
                check(not simple or n+2>=3*k,'Simple noncolorable completion within strict threshold')
                if examples is not None and len(examples)<8:
                    examples.append(dict(n=n,k=k,edges=list(map(list,es)),x=x,obstruction=obstruction,completion=list(map(list,out))))
                continue
            r['repaired_by_recolor']+=1
            check(verify_coloring(n,es,k,other[:len(es)]),'Recolor restriction')
        r['explicit_extensions']+=1; r['simple_extensions']+=int(simple)
    if not all_splits:
        check(allg==all(graph_flags) and allp==all(pair_flags),'Universal split criteria')
    check(any(pair_flags),'Existential equivalent completion')


def run():
    rows=[]; examples=[]
    for n,ms in enumerate(reps()):
        r=fresh(n)
        for m in ms:
            es=edges_of(n,m); inspect(n,es,max(degrees(n,es),default=0),r,examples)
        rows.append(r); print('[PORT ORIENTATION] '+json.dumps(r),flush=True)
    fixed=fresh(4)
    for m in range(64):
        es=edges_of(4,m)
        for k in range(1,6):
            if max(degrees(4,es),default=0)<=k: inspect(4,es,k,fixed,all_splits=True)
    print('[PORT FIXED] '+json.dumps(fixed),flush=True)
    # Recover the particular R34 noncolorable completion by using a missing-pair orientation.
    es=[(0,5),(1,4),(1,7),(2,3),(2,7),(3,6),(4,6),(5,6),(5,7)]; n=8; k=3
    bad=complete(n,es,k,parity_fresh(n),brute=True); check(checked_coloring(n+2,bad,k) is None,'R34 exceptional completion changed')
    col,pairs,colors,full,_=pair_graph(n,es,k,checked_coloring(n,es,k)); arc=orient_balanced(n,pairs)
    x=[sum(u==v for u,w in arc) for v in range(n)]; good=make_completion(n,es,k,x)
    cs=coloring_from_orientation(n,es,k,col,arc,colors,full,good)
    check(len(good)==len(set(good)) and set(good)!=set(bad),'Simple completion repair')
    exact_odd_cuts(n+2,good,k,parity_fresh(n),brute=True)
    repair=dict(edges=list(map(list,es)),bad=list(map(list,bad)),good=list(map(list,good)),colors=cs,x=x)
    # Independent arbitrary orientation tests, including parallel edges and infeasible targets.
    controls=dict(profiles=0,targets=0,feasible=0,infeasible=0,enumerated_orientations=0)
    for mult in product(range(3),repeat=6):
        ps=[e for e,m in zip(combinations(range(4),2),mult) for _ in range(m)]
        if len(ps)>7: continue
        possible=set()
        for bits in product((0,1),repeat=len(ps)):
            t=[0]*4
            for e,i in zip(ps,bits): t[e[i]]+=1
            possible.add(tuple(t)); controls['enumerated_orientations']+=1
        controls['profiles']+=1; d=degrees(4,ps); pc=cuts(4,ps)
        for target in product(*(range(z+1) for z in d)):
            if sum(target)!=len(ps): continue
            arc,obs,_=orient_target(4,ps,list(target)); valid=target in possible
            check((arc is not None)==valid,'Independent orientation enumeration')
            b=[2*x-z for x,z in zip(target,d)]
            check(valid==all(abs(sum(b[v] for v in range(4) if s>>v&1))<=c for s,c in enumerate(pc)),'Independent orientation cut criterion')
            controls['targets']+=1; controls['feasible' if valid else 'infeasible']+=1
    # Noncolorable original boundary: all completions inherit the obstruction.
    p=petersen_minus_vertex(); n=10; k=3; a=[k-z for z in degrees(n,p)]; o=[v for v,z in enumerate(a) if z%2]; boundary=dict(profiles=0,valid=0,noncolorable=0,independent_cubic_matchings=0)
    check(checked_coloring(n,p,k) is None,'Original boundary')
    for plus in map(set,combinations(o,len(o)//2)):
        x=[z//2+int(v in plus) for v,z in enumerate(a)]; out=make_completion(n,p,k,x); cc=cuts(n+2,out); boundary['profiles']+=1
        if all(c>=k for s,c in enumerate(cc) if s.bit_count()%2):
            boundary['valid']+=1; check(checked_coloring(n+2,out,k) is None,'Boundary completion cannot be colored'); boundary['noncolorable']+=1
            ok,examined=independent_cubic(n+2,out); check(not ok,'Independent cubic boundary'); boundary['independent_cubic_matchings']+=examined
    check(boundary['valid']>0,'Boundary must include cut-valid completion')
    print('[PORT CONTROLS] '+json.dumps(controls),flush=True)
    print('[PORT BOUNDARY] '+json.dumps(boundary),flush=True)
    print('[PORT REPAIR] '+json.dumps(repair),flush=True)
    return dict(orders=rows,fixed=fixed,controls=controls,boundary=boundary,repair=repair,examples=examples)

if __name__=='__main__': run()
