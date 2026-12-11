"""R34: parity-forest two-vertex regular completion, independent multigraph cut replay."""
import json
from itertools import combinations
from critical_checks import check, degrees, checked_coloring
from extension_certificate_checks import reps, edges_of
from oddset_checks import counts
from balanced_completion_checks import orient_balanced, direct_one, direct_two, fresh as old_fresh
from tight_block_packing_checks import saturation
from cut_checks import petersen_minus_vertex
from overfull_checks import verify_coloring


def fresh(n):
    return dict(n=n, **dict.fromkeys('graphs nonoverfull eligible even_low_deficiency even_k odd_k two_odd_components forest_edges parity_vertices root_signs cut_rows mixed_rows simple simple_eligible colorable_completions noncolorable_completions legacy_one legacy_two legacy_odd_rows legacy_parallel_rows saturated_graphs saturated_low_deficiency saturated_simple saturated_simple_eligible saturated_cut_rows saturated_mixed_rows saturated_regular'.split(),0))


def mult_counts(n,es):
    """Count edge OCCURRENCES; never collapse parallel edges into a bitset."""
    adj=[[0]*n for _ in range(n)]
    for u,v in es:
        check(0<=u<v<n,'Invalid loopless ordered edge')
        adj[u][v]+=1; adj[v][u]+=1
    out=[0]*(1<<n)
    for s in range(1,1<<n):
        v=(s&-s).bit_length()-1; t=s^(1<<v); z=t; e=0
        while z:
            w=(z&-z).bit_length()-1; z^=1<<w; e+=adj[v][w]
        out[s]=out[t]+e
    return out


def parity_forest(n,es,deficit):
    """A T-join in a spanning forest, deleting one odd terminal in odd components."""
    adj=[[] for _ in range(n)]
    for u,v in es: adj[u].append(v); adj[v].append(u)
    unseen=set(range(n)); forest=[]; roots=[]; components=[]
    while unseen:
        start=min(unseen); parent={start:None}; order=[start]; unseen.remove(start)
        for v in order:
            for w in adj[v]:
                if w in unseen: unseen.remove(w); parent[w]=v; order.append(w)
        components.append(order)
        odd=[v for v in order if deficit[v]%2]
        want={v:int(deficit[v]%2) for v in order}
        if len(odd)%2:
            root=min(odd); roots.append(root); want[root]=0
        for v in reversed(order[1:]):
            if want[v]:
                p=parent[v]; forest.append(tuple(sorted((v,p)))); want[p]^=1
        check(want[start]==0,'Parity forest root demand')
    check(len(roots) in (0,2),'At most two odd-demand components')
    check(len(set(forest))==len(forest) and set(forest)<=set(es),'Forest edge coverage')
    fd=degrees(n,forest)
    check(all(fd[v]%2==(deficit[v]%2 if v not in roots else 0) for v in range(n)),'Forest parity')
    return forest,roots,components


def exact_odd_cuts(n,es,k,row,key='cut_rows',brute=False):
    check(degrees(n,es)==[k]*n,'Regular completion degree')
    ec=mult_counts(n,es); simple_ec=counts(n,es) if key=='legacy_odd_rows' else None
    for s,e in enumerate(ec):
        if not s.bit_count()%2: continue
        cut=k*s.bit_count()-2*e
        if brute:
            check(cut==sum((s>>u&1)!=(s>>v&1) for u,v in es),'Independent direct cut sum')
        check(cut>=k,'Actual multigraph odd-cut bound')
        row[key]+=1
        if simple_ec is not None: row['legacy_parallel_rows']+=int(e!=simple_ec[s])
    return ec


def complete(n,es,k,row,brute=False,check_color=True):
    d=degrees(n,es); deficit=[k-x for x in d]; D=sum(deficit)
    ec=counts(n,es)
    check(n%2==0 and k>0 and min(deficit,default=0)>=0 and D<=2*k and all(e<=k*(s.bit_count()//2) for s,e in enumerate(ec)),'Completion premises')
    forest,roots,components=parity_forest(n,es,deficit)
    odd_components=[c for c in components if len(c)%2]
    check(len(odd_components) in (0,2),'Odd components bounded by deficiency')
    check(all(sum(deficit[v] for v in c)>=k for c in odd_components),'Odd component deficit')
    check(len(roots)==(len(odd_components) if k%2 else 0),'Odd demand component identity')
    if roots:
        check(D==2*k,'Two odd components consume whole deficiency')
    b=[0]*n
    for u,v in orient_balanced(n,forest): b[u]+=1; b[v]-=1
    if roots: b[roots[0]]+=1; b[roots[1]]-=1
    check(sum(b)==0 and all(abs(x)==a%2 for x,a in zip(b,deficit)),'Balanced parity imbalance')
    x=[(a+c)//2 for a,c in zip(deficit,b)]; y=[a-c for a,c in zip(deficit,x)]
    check(min(x+y,default=0)>=0 and sum(x)==sum(y)==D//2,'Port capacity')
    p=k-D//2
    out=list(es)+[(v,n) for v,a in enumerate(x) for _ in range(a)]+[(v,n+1) for v,a in enumerate(y) for _ in range(a)]+[(n,n+1)]*p
    check(out[:len(es)]==list(es) and all(v>=n for _,v in out[len(es):]),'Original induced subgraph')
    cc=exact_odd_cuts(n+2,out,k,row,brute=brute)
    # Check the mixed cut identity against actual occurrence counts, and the
    # parity rounding argument independently of the full odd-cut inequality.
    for A,e in enumerate(ec):
        if A.bit_count()%2: continue
        cut=sum(d[v] for v in range(n) if A>>v&1)-2*e
        z=sum(b[v] for v in range(n) if A>>v&1)
        check(abs(z)<=cut+int(bool(roots)) and (z-cut)%2==0 and abs(z)<=cut,'Mixed cut parity rounding')
        for j,sign in [(n,-1),(n+1,1)]:
            s=A|(1<<j)
            check(k*s.bit_count()-2*cc[s]==k+cut+sign*z,'Mixed cut identity')
            row['mixed_rows']+=1
    simple=len(out)==len(set(out))
    check(simple==(max(deficit,default=0)<=2 and p<=1),'Exact simplicity criterion')
    row['even_low_deficiency']+=1; row['odd_k' if k%2 else 'even_k']+=1
    row['two_odd_components']+=int(bool(roots)); row['forest_edges']+=len(forest)
    row['parity_vertices']+=n; row['root_signs']+=len(roots)
    row['simple']+=int(simple); row['simple_eligible']+=int(simple and n+2<3*k)
    if check_color:
        col=checked_coloring(n+2,out,k)
        if col is None: row['noncolorable_completions']+=1
        else:
            check(verify_coloring(n,es,k,col[:len(es)]),'Coloring restriction')
            row['colorable_completions']+=1
    return out


def inspect(n,es,k,row,saturate=False,exceptions=None):
    row['graphs']+=1
    if not k: return
    d=degrees(n,es); ec=counts(n,es)
    if any(e>k*(s.bit_count()//2) for s,e in enumerate(ec)): return
    row['nonoverfull']+=1; row['eligible']+=int(n<3*k)
    D=k*n-2*len(es)
    if n%2==0 and D<=2*k:
        before=row['noncolorable_completions']
        out=complete(n,es,k,row)
        if row['noncolorable_completions']>before and exceptions is not None:
            c=checked_coloring(n,es,k)
            check(c is not None and verify_coloring(n,es,k,c),'Original coloring of completion obstruction')
            check(len(set(out))<len(out) or n+2>=3*k,'Unexpected simple counterexample within strict threshold')
            exceptions.append(dict(n=n,k=k,edges=[list(e) for e in es],colors=list(c),completion=[list(e) for e in out],simple=len(set(out))==len(out)))
        if k%2==0:
            old=direct_two(n,es,k,old_fresh(n)); exact_odd_cuts(n+2,old,k,row,'legacy_odd_rows'); row['legacy_two']+=1
    if n%2==1 and D==k:
        old=direct_one(n,es,k,old_fresh(n)); exact_odd_cuts(n+1,old,k,row,'legacy_odd_rows'); row['legacy_one']+=1
    if saturate and n%2==0:
        h,_,_=saturation(n,k,es,ec,d)
        row['saturated_graphs']+=1; row['saturated_regular']+=int(k*n==2*len(h))
        if k*n-2*len(h)<=2*k:
            tmp=fresh(n); complete(n,h,k,tmp,check_color=False)
            row['saturated_low_deficiency']+=1; row['saturated_simple']+=tmp['simple']; row['saturated_simple_eligible']+=tmp['simple_eligible']; row['saturated_cut_rows']+=tmp['cut_rows']; row['saturated_mixed_rows']+=tmp['mixed_rows']


def run():
    rows=[]; exceptions=[]
    for n,ms in enumerate(reps()):
        r=fresh(n)
        for m in ms:
            es=edges_of(n,m); inspect(n,es,max(degrees(n,es),default=0),r,True,exceptions)
        rows.append(r); print('[PARITY COMPLETION] '+json.dumps(r),flush=True)
    fixed=fresh(4)
    for m in range(64):
        es=edges_of(4,m)
        for k in (1,2,3,4,5):
            if max(degrees(4,es),default=0)<=k: inspect(4,es,k,fixed)
    print('[PARITY FIXED] '+json.dumps(fixed),flush=True)
    # Odd palette, connected, nontrivial forest; two odd components with
    # simple completion; odd components with deficiency-two vertices;
    # actual noncolorable boundary with two odd components.
    c6=sorted({tuple(sorted((i,(i+1)%6))) for i in range(6)}|{(0,3)})
    two_triangles=[(u,v) for a in (0,3) for u,v in combinations(range(a,a+3),2)]
    # Two odd components each have five vertices, six edges, deficiency three.
    odd5=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,4)] # degrees 3,3,3,2,1
    two5=odd5+[(u+5,v+5) for u,v in odd5]
    controls=[]
    for name,n,es,k,expect in [('connected_odd',6,c6,3,True),('two_odd',6,two_triangles,3,True),('two_odd_deficit_two',10,two5,3,True),('petersen_boundary',10,petersen_minus_vertex(),3,False)]:
        r=fresh(n); out=complete(n,es,k,r,brute=True)
        check(bool(r['colorable_completions'])==expect,'Control colorability')
        controls.append(dict(name=name,k=k,edges=[list(e) for e in es],completion=[list(e) for e in out],metrics=r))
    check(all(a['metrics']['simple']==1 for a in controls[:3]),'Simple odd-palette controls')
    check(all(a['metrics']['two_odd_components']==1 for a in controls[1:]),'Root sign controls')
    print('[PARITY CONTROLS] '+json.dumps(controls),flush=True)
    legacy=fresh(6)
    es=[tuple(sorted((v,(v+1)%6))) for v in range(6)]+[(0,2),(3,5)]
    exact_odd_cuts(8,direct_two(6,es,4,old_fresh(6)),4,legacy,'legacy_odd_rows',True)
    p=petersen_minus_vertex()
    exact_odd_cuts(10,direct_one(9,p,3,old_fresh(9)),3,legacy,'legacy_odd_rows',True)
    print('[PARITY EXCEPTIONS] '+json.dumps(exceptions),flush=True)
    print('[PARITY LEGACY CONTROLS] '+json.dumps(legacy),flush=True)
    return dict(orders=rows,fixed=fixed,controls=controls,exceptions=exceptions,legacy_controls=legacy)

if __name__=='__main__': run()
