"""R09 exact parity, adjacency and subcubic extension checks. Read-only."""
import json
from itertools import combinations
from fractions import Fraction
from functools import lru_cache
from critical_checks import ROOT, check, degrees, witnesses, checked_coloring
from orbit_checks import canonical_orbit
from fan_checks import missing


def analyze(n, edges, k, row):
    d = degrees(n, edges)
    U = [v for v in range(n) if d[v]]
    A = {v for v in U if d[v] == k}
    B = set(U) - A
    N = [set() for _ in range(n)]
    for x,y in edges:
        N[x].add(y); N[y].add(x)
    D = sum(k-d[v] for v in U)
    over = bool(witnesses(n,edges,k))
    check(k >= 2 and all(d[v]>=2 for v in U), 'Critical minimum degree')
    for x,y in edges:
        for u,v in ((x,y),(y,x)):
            check(len((N[u]-{v}) & A)>=k-d[v]+1,'VAL failure')
            row['val_orientations'] += 1
    check(all(len(N[v]&A)>=2 for v in U),'Two major neighbors')
    for q in range(2,k):
        L = {v for v in U if d[v]<=q}
        for x in U:
            check(len(N[x]&L)<=max(0,d[x]+q-k-1),'Local threshold capacity')
            row['local_threshold_checks']+=1
        check(sum(d[v] for v in L)<=sum(max(0,d[x]+q-k-1) for x in U),'Global threshold capacity')
        row['threshold_degree_inequalities']+=1
    charge={v:Fraction(0) for v in B}
    for x in A:
        out=sum((Fraction(1,d[y]-1) for y in N[x]&B),Fraction(0))
        check(out<=1,'Major vertex charge exceeds budget')
        for y in N[x]&B: charge[y]+=Fraction(1,d[y]-1)
        row['charge_budget_checks']+=1
    check(all(charge[y]>=Fraction(2,d[y]-1) for y in B),'Minor charge bound')
    check(sum((Fraction(2,d[y]-1) for y in B),Fraction(0))<=len(A),'Global rational charge bound')
    row['charge_inequalities']+=1
    for i,(x,y) in enumerate(edges):
        rest=edges[:i]+edges[i+1:]
        c=checked_coloring(n,rest,k)
        check(c is not None,'Missing deletion coloring')
        m=missing(n,k,rest,c)
        check(not (m[x]&m[y]),'Endpoint overlap')
        counts=[sum(a in m[v] for v in U) for a in range(k)]
        check(sum(counts)==D+2 and all(t%2==len(U)%2 for t in counts),'Missing parity identity')
        if len(U)%2==0:
            check(D>=2*(2*k-d[x]-d[y]+1),'Even support deficiency bound')
            row['even_endpoint_bounds']+=1
        elif not over:
            check(D>=k,'Odd nonoverfull deficiency bound')
            row['odd_nonoverfull_bounds']+=1
        row['parity_checks']+=1
    if k==3:
        low={v for v in U if d[v]==2}
        check(D==len(low) and len(A)>=2*len(low),'Subcubic saturation count')
        check(len(U)>=3*D,'Subcubic support bound')
        if len(U)%2==0:
            check(D>=4 and len(U)>=12,'Even subcubic critical support too small')
        if not over:
            check(len(U)>=(9 if len(U)%2 else 12),'Nonoverfull subcubic support too small')
        row['subcubic_critical']+=1
    row['critical']+=1


def fresh_row():
    return dict(critical=0,val_orientations=0,local_threshold_checks=0,
                threshold_degree_inequalities=0,charge_budget_checks=0,charge_inequalities=0,
                parity_checks=0,even_endpoint_bounds=0,odd_nonoverfull_bounds=0,subcubic_critical=0)


def boundary_edges():
    p=sorted({tuple(sorted(e)) for i in range(5) for e in
              [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]})
    return [(a-1,b-1) for a,b in p if 0 not in (a,b)]


@lru_cache(maxsize=None)
def bounded_labeled_count(caps):
    """Count simple graphs on labeled vertices with given residual capacities.

    Sorting capacity tuples is valid by relabeling; distinct subsets are still
    counted separately. Each graph has a unique neighborhood of the last vertex.
    """
    if not caps:
        return 1
    rest = caps[:-1]
    available = [i for i,c in enumerate(rest) if c>0]
    total=0
    for size in range(min(caps[-1],len(available))+1):
        for S in combinations(available,size):
            chosen=set(S)
            total+=bounded_labeled_count(tuple(sorted(c-(i in chosen) for i,c in enumerate(rest))))
    return total


def run():
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    rows=[]
    for n in range(8):
        pairs=list(combinations(range(n),2)); row=dict(n=n,**fresh_row())
        for mask in data[str(n)]:
            e=[p for i,p in enumerate(pairs) if mask>>i&1]
            k=max(degrees(n,e),default=0)
            if checked_coloring(n,e,k) is not None: continue
            if any(checked_coloring(n,e[:i]+e[i+1:],k) is None for i in range(len(e))): continue
            analyze(n,e,k,row)
        rows.append(row); print('[PROFILE] '+json.dumps(row),flush=True)
    e=boundary_edges(); boundary=dict(n=9,**fresh_row())
    check(checked_coloring(9,e,3) is None and not witnesses(9,e,3),'Boundary invalid')
    analyze(9,e,3,boundary); print('[PROFILE BOUNDARY] '+json.dumps(boundary),flush=True)
    # Exhaustive extension: removing the last vertex from any subcubic order-8
    # graph gives a subcubic order-7 graph, represented by the coverage-checked atlas.
    p7=list(combinations(range(7),2)); p8=list(combinations(range(8),2))
    seen={}; extensions=0; parents=0
    for mask in data['7']:
        e=[p for i,p in enumerate(p7) if mask>>i&1]; d=degrees(7,e)
        if max(d)>3: continue
        parents+=1
        available=[v for v in range(7) if d[v]<3]
        for size in range(min(3,len(available))+1):
            for S in combinations(available,size):
                f=e+[(v,7) for v in S]
                canon,weight,k=canonical_orbit(8,f)
                extensions+=1
                if canon in seen:
                    check(seen[canon]==(weight,k),'Inconsistent orbit weight')
                else: seen[canon]=(weight,k)
    ext=dict(n=8,parents=parents,extensions=extensions,representatives=len(seen),
             labeled_graphs=sum(w for w,k in seen.values()),eligible_representatives=0,
             eligible_labeled=0,colorable_representatives=0,colorable_labeled=0,
             overfull_representatives=0,overfull_labeled=0,counterexamples=0)
    for mask,(w,k) in sorted(seen.items()):
        if k!=3: continue
        e=[p for i,p in enumerate(p8) if mask>>i&1]
        check(max(degrees(8,e))==3,'Bad canonical degree')
        c=checked_coloring(8,e,k); over=bool(witnesses(8,e,k))
        check((c is None)==over,'Subcubic order-eight counterexample or inconsistent classification')
        ext['eligible_representatives']+=1; ext['eligible_labeled']+=w
        prefix='overfull' if over else 'colorable'
        ext[prefix+'_representatives']+=1; ext[prefix+'_labeled']+=w
    check(ext['eligible_labeled']==ext['colorable_labeled']+ext['overfull_labeled'],'Missing witnesses')
    ext['independent_labeled_count']=bounded_labeled_count((3,)*8)
    ext['independent_eligible_count']=ext['independent_labeled_count']-bounded_labeled_count((2,)*8)
    check(ext['labeled_graphs']==ext['independent_labeled_count'],'Independent subcubic count mismatch')
    check(ext['eligible_labeled']==ext['independent_eligible_count'],'Independent maximum-degree-three count mismatch')
    print('[SUBCUBIC EXTENSION] '+json.dumps(ext),flush=True)
    return rows,boundary,ext

if __name__=='__main__': run()
