"""R07: exact alternating-chain and length-two fan checks, read-only.
Uses one validated deletion coloring per edge, not all possible colorings.
"""
import json
from itertools import combinations
from pathlib import Path
from critical_checks import check, checked_coloring, degrees, witnesses
from overfull_checks import verify_coloring
ROOT = Path(__file__).resolve().parent


def missing(n, k, edges, colors):
    m = [set(range(k)) for _ in range(n)]
    for (u,v), c in zip(edges, colors, strict=True):
        m[u].remove(c)
        m[v].remove(c)
    return m


def chain(edges, colors, x, a, b):
    # Compute the full connected component of x in the two-color subgraph.
    seen = {x}
    indices = set()
    while True:
        old = len(seen)
        for i, ((u,v), c) in enumerate(zip(edges, colors, strict=True)):
            if c in (a,b) and (u in seen or v in seen):
                seen.update((u,v))
                indices.add(i)
        if len(seen) == old:
            return seen, indices


def new_counts():
    return dict(critical=0, deletion_colorings=0, endpoint_missing_disjoint=0,
                kempe_pairs=0, kempe_swaps=0, fans=0, rotated_colorings=0,
                fan_degree_inequalities=0, degree_two_orientations=0,
                elementary_support_colorings=0, nonelementary_support_colorings=0,
                deficiency_equivalence_checks=0)


def analyze(n, edges, k, deletion, row):
    d = degrees(n, edges)
    support = {v for v in range(n) if d[v]}
    overfull = bool(witnesses(n, edges, k))
    row['critical'] += 1
    for i, (x,y) in enumerate(edges):
        rest = edges[:i]+edges[i+1:]
        c = deletion[i]
        check(c is not None and verify_coloring(n,rest,k,c), 'Invalid deletion coloring')
        row['deletion_colorings'] += 1
        m = missing(n,k,rest,c)
        check(m[x] and m[y] and not m[x]&m[y], 'Endpoint missing sets not disjoint')
        row['endpoint_missing_disjoint'] += 1
        for a in sorted(m[x]):
            for b in sorted(m[y]):
                vertices, ids = chain(rest,c,x,a,b)
                check(y in vertices, 'Disconnected alternating chain at hole')
                row['kempe_pairs'] += 1
                swapped = tuple((b if t==a else a) if j in ids else t for j,t in enumerate(c))
                check(verify_coloring(n,rest,k,swapped), 'Invalid Kempe swap')
                ms = missing(n,k,rest,swapped)
                check(b in ms[x] and a in ms[y], 'Kempe swap did not exchange missing colors')
                row['kempe_swaps'] += 1
        for u,v in ((x,y),(y,x)):
            fan_neighbors = set()
            for j, ((p,q),b) in enumerate(zip(rest,c,strict=True)):
                if u not in (p,q) or b not in m[v]:
                    continue
                z = q if p==u else p
                check(z!=v and z not in fan_neighbors, 'Invalid fan vertex')
                fan_neighbors.add(z)
                row['fans'] += 1
                # Move color b from uz to the deleted edge uv; hole is now uz.
                rotated_edges = rest[:j]+rest[j+1:]+[tuple(sorted((u,v)))]
                rotated_c = c[:j]+c[j+1:]+(b,)
                check(verify_coloring(n,rotated_edges,k,rotated_c), 'Invalid fan rotation')
                mr = missing(n,k,rotated_edges,rotated_c)
                check(mr[u]==m[u] and mr[z]==m[z]|{b} and mr[v]==m[v]-{b}, 'Wrong rotated missing sets')
                row['rotated_colorings'] += 1
                check(not m[u]&m[z] and not m[v]&m[z], 'Length-two fan not elementary')
                check(d[u]+d[v]+d[z]>=2*k+2, 'Fan degree sum failed')
                row['fan_degree_inequalities'] += 1
            check(len(fan_neighbors)==k-d[v]+1, 'Missing colors not represented at fan center')
            if d[v]==2:
                check(d[u]==k and all(d[z]==k for z in fan_neighbors) and len(fan_neighbors)==k-1,
                      'Degree-two neighbor forces all other neighbors to be saturated')
                row['degree_two_orientations'] += 1
        counts = [sum(a in m[v] for v in support) for a in range(k)]
        # Each color is a matching: the number missing has support parity.
        for a,t in enumerate(counts):
            check(t==len(support)-2*sum(b==a for b in c), 'Missing-color count mismatch')
            check(t%2==len(support)%2, 'Missing-color parity mismatch')
        check(sum(counts)==sum(k-d[v] for v in support)+2,'Deficiency count mismatch')
        elementary = all(t<=1 for t in counts)
        check(elementary == overfull,'Elementary support / overfull equivalence failed')
        if elementary:
            check(all(t==1 for t in counts),'Elementary support not odd')
            row['elementary_support_colorings'] += 1
        else:
            row['nonelementary_support_colorings'] += 1
        row['deficiency_equivalence_checks'] += 1


def boundary_case():
    # Petersen graph minus one vertex: 3-critical of order 9, exactly 3 Delta.
    p = sorted({tuple(sorted(e)) for i in range(5) for e in
                [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]})
    edges = [(a-1,b-1) for a,b in p if 0 not in (a,b)]
    n,k=9,3
    check(max(degrees(n,edges))==k and n==3*k,'Boundary graph not at threshold')
    check(not witnesses(n,edges,k),'Boundary graph unexpectedly overfull')
    check(checked_coloring(n,edges,k) is None,'Boundary graph unexpectedly colorable')
    check(checked_coloring(n,edges,k+1) is not None,'Boundary Vizing coloring missing')
    deletion = [checked_coloring(n,edges[:i]+edges[i+1:],k) for i in range(len(edges))]
    check(all(c is not None for c in deletion),'Boundary graph not critical')
    row=new_counts()
    analyze(n,edges,k,deletion,row)
    check(row['nonelementary_support_colorings']==len(edges),'Boundary test did not separate local and global properties')
    return dict(n=n,delta=k,edges=len(edges),support_deficiency=sum(k-v for v in degrees(n,edges)),**row)


def run():
    data=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    rows=[]
    for n in range(8):
        pairs=list(combinations(range(n),2))
        row=dict(n=n,**new_counts())
        for mask in data[str(n)]:
            edges=[e for j,e in enumerate(pairs) if mask>>j&1]
            k=max(degrees(n,edges),default=0)
            if checked_coloring(n,edges,k) is not None:
                continue
            deletion=[checked_coloring(n,edges[:i]+edges[i+1:],k) for i in range(len(edges))]
            if all(c is not None for c in deletion):
                analyze(n,edges,k,deletion,row)
        rows.append(row)
        print('[FAN] '+json.dumps(row),flush=True)
    boundary=boundary_case()
    print('[BOUNDARY] '+json.dumps(boundary),flush=True)
    return rows,boundary

if __name__=='__main__':
    run()
