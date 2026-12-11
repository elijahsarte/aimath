"""R21: equitable edge-coloring and small regular completions. Read-only."""
from collections import Counter
from itertools import combinations
import json
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from overfull_checks import verify_coloring


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull balanced_colorings swaps potential_drop missing_incidence_edges completions simple_completions exact_deficiency_completions direct_one_completions direct_one_simple direct_one_odd_cuts direct_two_completions direct_simple_completions direct_odd_cuts direct_even_subsets orientation_edges direct_colorable_restrictions'.split(),0))


def component_edges(edges, candidates, root):
    adj={}
    for i in candidates:
        u,v=edges[i]
        adj.setdefault(u,[]).append(i); adj.setdefault(v,[]).append(i)
    seen={root}; todo=[root]; out=set()
    while todo:
        v=todo.pop()
        for i in adj.get(v,[]):
            out.add(i); a,b=edges[i]; w=b if a==v else a
            if w not in seen: seen.add(w); todo.append(w)
    return out,seen


def balance(n,es,k,col,row):
    check(verify_coloring(n,es,k,col),'Invalid initial coloring')
    col=list(col)
    while k:
        sizes=[col.count(a) for a in range(k)]
        a=max(range(k),key=sizes.__getitem__); b=min(range(k),key=sizes.__getitem__)
        if sizes[a]-sizes[b]<=1: break
        pending={i for i,c in enumerate(col) if c in (a,b)}
        while pending:
            ids,_=component_edges(es,pending,es[min(pending)][0]); pending-=ids
            gap=sum(1 if col[i]==a else -1 for i in ids)
            check(abs(gap)<=1,'Alternating component imbalance')
            if gap==1: break
        else: raise RuntimeError('No surplus alternating path')
        before=sum(x*x for x in sizes)
        for i in ids: col[i]=b if col[i]==a else a
        after=sum(col.count(c)**2 for c in range(k))
        check(before-after==2*(sizes[a]-sizes[b]-1)>0,'Potential decrease')
        check(verify_coloring(n,es,k,col),'Invalid balanced swap')
        row['swaps']+=1; row['potential_drop']+=before-after
    missing=[set(range(k)) for _ in range(n)]
    for (u,v),c in zip(es,col): missing[u].remove(c); missing[v].remove(c)
    ms=[sum(c in s for s in missing) for c in range(k)]
    check(sum(ms)==k*n-2*len(es) and all(x%2==n%2 for x in ms),'Missing incidence parity')
    check(not ms or max(ms)-min(ms)<=2,'Balanced missing counts')
    row['balanced_colorings']+=1
    return col,missing,ms


def incidence_labels(n,missing,k,q):
    # Bipartite graph: left original vertices, right original palette colors.
    es=[(v,n+c) for v,s in enumerate(missing) for c in sorted(s)]
    used=[set() for _ in range(n+k)]; col=[]
    for u,v in es:
        a=min(set(range(q))-used[u]); b=min(set(range(q))-used[v])
        if a!=b:
            ids,vs=component_edges(es,{i for i,c in enumerate(col) if c in (a,b)},u)
            # An alternating path from u (missing a) to v (missing b) would
            # have even length, impossible between opposite bipartition sides.
            check(v not in vs,'Bipartite alternating parity')
            for i in ids:
                x,y=es[i]; used[x].remove(col[i]); used[y].remove(col[i])
            for i in ids:
                col[i]=b if col[i]==a else a
                x,y=es[i]; used[x].add(col[i]); used[y].add(col[i])
            a=b
        check(a not in used[u] and a not in used[v],'Incidence label conflict')
        col.append(a); used[u].add(a); used[v].add(a)
    check(verify_coloring(n+k,es,q,col),'Incidence edge coloring')
    return es,col


def colored_completion(n,es,k,col,missing,ms,q,row):
    check((n+q)%2==0 and sum(ms)<=k*q and max(map(len,missing),default=0)<=q and max(ms,default=0)<=q,'Completion premises')
    inc,labels=incidence_labels(n,missing,k,q)
    out=list(es); cs=list(col); free=[set(range(q)) for _ in range(k)]
    for (v,c),j in zip(inc,labels):
        c-=n; out.append((v,n+j)); cs.append(c); free[c].remove(j)
    for c,s in enumerate(free):
        z=sorted(s); check(len(z)%2==0,'New vertex matching parity')
        for a,b in zip(z[::2],z[1::2]): out.append((n+a,n+b)); cs.append(c)
    check(degrees(n+q,out)==[k]*(n+q),'Regular completion')
    check(verify_coloring(n+q,out,k,cs),'Completed coloring')
    check(out[:len(es)]==list(es) and all(v>=n for _,v in out[len(es):]),'Induced original')
    simple=len(set(out))==len(out)
    if k*q-sum(ms)<=2: check(simple,'Simple completion under edge budget')
    row['missing_incidence_edges']+=len(inc)
    row['completions']+=1; row['simple_completions']+=simple
    row['exact_deficiency_completions']+=sum(ms)==k*q


def orient_balanced(n,es):
    # Add dummy vertex at each odd-degree vertex, then orient closed Euler trails.
    d=degrees(n,es); aug=list(es)+[(v,n) for v in range(n) if d[v]%2]
    adj=[[] for _ in range(n+1)]
    for i,(u,v) in enumerate(aug): adj[u].append(i); adj[v].append(i)
    seen=set(); oriented=[None]*len(aug)
    for start in range(n+1):
        while adj[start] and adj[start][-1] in seen: adj[start].pop()
        while adj[start]:
            v=start
            while True:
                while adj[v] and adj[v][-1] in seen: adj[v].pop()
                if not adj[v]:
                    check(v==start,'Euler trail not closed'); break
                i=adj[v].pop(); seen.add(i); a,b=aug[i]; w=b if a==v else a
                oriented[i]=(v,w); v=w
            while adj[start] and adj[start][-1] in seen: adj[start].pop()
    check(len(seen)==len(aug),'Euler orientation coverage')
    return oriented[:len(es)]


def direct_two(n,es,k,row):
    d=degrees(n,es); deficit=[k-x for x in d]; D=sum(deficit)
    check(n%2==0 and k%2==0 and D<=2*k and min(deficit,default=0)>=0,'Direct completion premises')
    oriented=orient_balanced(n,es); div=[0]*n
    for u,v in oriented: div[u]+=1; div[v]-=1
    check(sum(div)==0 and all(abs(x)==a%2 for x,a in zip(div,deficit)),'Orientation imbalance')
    mx=[(a+x)//2 for a,x in zip(deficit,div)]; my=[a-b for a,b in zip(deficit,mx)]
    check(sum(mx)==sum(my)==D//2,'Balanced ports')
    out=list(es)+[(v,n) for v,a in enumerate(mx) for _ in range(a)]+[(v,n+1) for v,a in enumerate(my) for _ in range(a)]+[(n,n+1)]*(k-D//2)
    check(degrees(n+2,out)==[k]*(n+2),'Direct regularity')
    ec=counts(n,es)
    # An odd set containing one new vertex has even original intersection A.
    for A in range(1<<n):
        if A.bit_count()%2: continue
        cut=sum(d[v] for v in range(n) if A>>v&1)-2*ec[A]
        imbalance=sum(div[v] for v in range(n) if A>>v&1)
        check(abs(imbalance)<=cut,'Cut imbalance bound')
        row['direct_even_subsets']+=1
    # Independently verify every odd cut in the actual output multigraph.
    cc=counts(n+2,out)
    for A,e in enumerate(cc):
        if A.bit_count()%2:
            check(k*A.bit_count()-2*e>=k,'Direct completion odd cut')
            row['direct_odd_cuts']+=1
    simple=len(out)==len(set(out))
    if max(deficit,default=0)<=2 and k-D//2<=1: check(simple,'Direct simple completion')
    row['direct_two_completions']+=1; row['direct_simple_completions']+=simple; row['orientation_edges']+=len(oriented)
    return out


def direct_one(n,es,k,row):
    deficit=[k-x for x in degrees(n,es)]
    check(n%2==1 and sum(deficit)==k,'One-vertex completion premises')
    out=list(es)+[(v,n) for v,a in enumerate(deficit) for _ in range(a)]
    check(degrees(n+1,out)==[k]*(n+1),'One-vertex regularity')
    for A,e in enumerate(counts(n+1,out)):
        if A.bit_count()%2:
            check(k*A.bit_count()-2*e>=k,'One-vertex odd cut')
            row['direct_one_odd_cuts']+=1
    simple=len(out)==len(set(out))
    check(simple==(max(deficit,default=0)<=1),'One-vertex simplicity')
    row['direct_one_completions']+=1; row['direct_one_simple']+=simple
    return out


def inspect(n,es,k,row,known_color=True):
    row['graphs']+=1
    if not k: return
    d=degrees(n,es); D=k*n-2*len(es); ec=counts(n,es)
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)):return
    row['nonoverfull']+=1
    col=checked_coloring(n,es,k) if known_color else None
    if known_color:
        check(col is not None,'Expected coloring')
        col,missing,ms=balance(n,es,k,col,row)
        # Minimum q with correct parity and enough slots at each original vertex.
        q=max(max((k-x for x in d),default=0),(D+k-1)//k)
        q+=(n+q)%2
        colored_completion(n,es,k,col,missing,ms,q,row)
    if n%2==1 and D==k:
        direct_one(n,es,k,row)
    if n%2==0 and k%2==0 and D<=2*k:
        out=direct_two(n,es,k,row)
        if known_color:
            # This particular direct completion need not be colorable by theorem.
            c=checked_coloring(n+2,out,k)
            if c is not None:
                check(verify_coloring(n,es,k,c[:len(es)]),'Direct restriction')
                row['direct_colorable_restrictions']+=1


def run():
    rows=[]
    for n,ms in enumerate(reps()):
        r=fresh(n)
        for m in ms:
            es=edges_of(n,m); inspect(n,es,max(degrees(n,es),default=0),r)
        rows.append(r); print('[BALANCED COMPLETION] '+json.dumps(r),flush=True)
    # Nontrivial fixed-palette, parity, and exact-budget controls, independently
    # enumerate all simple graphs on four vertices at palettes 2 and 4.
    controls=fresh(4); pairs=list(combinations(range(4),2))
    for mask in range(64):
        es=[e for i,e in enumerate(pairs) if mask>>i&1]
        for k in (2,4):
            if max(degrees(4,es),default=0)<=k: inspect(4,es,k,controls)
    # Explicit unbalanced coloring, forcing two-color swaps; q=2 and D=2k.
    ex=fresh(6); es=[(0,1),(2,3),(4,5),(0,2),(1,4),(3,5)]
    c,miss,ms=balance(6,es,3,[0,0,0,1,1,1],ex)
    check(ex['swaps']>0,'Balancing control did not swap')
    colored_completion(6,es,3,c,miss,ms,2,ex)
    # D=2k, maximum deficit 2: direct simple construction.
    ex2=fresh(6); es=[(v,(v+1)%6) for v in range(6)]; es=[tuple(sorted(e)) for e in es]
    # k=4 requires D=8, so add two disjoint chords to the cycle.
    es += [(0,2),(3,5)]
    inspect(6,es,4,ex2)
    check(ex2['direct_simple_completions']==1 and ex2['exact_deficiency_completions']==1,'Exact-budget control')
    from cut_checks import petersen_minus_vertex
    boundary=fresh(9); p=petersen_minus_vertex()
    inspect(9,p,3,boundary,False)
    check(boundary['direct_one_simple']==1 and checked_coloring(10,direct_one(9,p,3,fresh(9)),3) is None,'Noncolorable regular boundary')
    print('[BALANCED BOUNDARY] '+json.dumps(boundary),flush=True)
    print('[BALANCED CONTROLS] '+json.dumps(controls),flush=True)
    print('[BALANCED EXAMPLES] '+json.dumps([ex,ex2]),flush=True)
    return rows,controls,[ex,ex2],boundary

if __name__=='__main__':run()
