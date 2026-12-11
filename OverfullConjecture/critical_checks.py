"""R06 exact critical-graph structural checks; read-only, standard library.
All representatives are from the independently coverage-checked R05 atlas.
"""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from overfull_checks import edge_coloring, verify_coloring
from orbit_checks import canonical_orbit
ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def checked_coloring(n, edges, k):
    c = edge_coloring(n, edges, k)
    if c is not None:
        check(verify_coloring(n, edges, k, c), 'Invalid coloring certificate')
    return c


def degrees(n, edges):
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    return deg


def witnesses(n, edges, k):
    em = [(1 << a) | (1 << b) for a, b in edges]
    return [s for s in range(1 << n)
            if sum(s & e == e for e in em) > k * (s.bit_count() // 2)]


def connected_support(n, edges, deg):
    support = {v for v in range(n) if deg[v]}
    if not support:
        return False
    seen = {min(support)}
    while True:
        more = seen | {v for a,b in edges for u,v in ((a,b),(b,a)) if u in seen}
        if more == seen:
            return seen == support
        seen = more


def run():
    data = json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text(encoding='utf-8'))
    rows = []
    for n in range(8):
        pairs = list(combinations(range(n),2))
        row = dict(n=n, representatives=0, class2_representatives=0,
                   class2_labeled=0, vizing_colorings_verified=0,
                   critical_representatives=0, critical_labeled=0,
                   critical_eligible_representatives=0, critical_eligible_labeled=0,
                   critical_overfull_representatives=0, critical_without_overfull=0,
                   deletion_colorings_verified=0, spanning_witnesses_checked=0,
                   critical_edges_checked=0, support_deficiency_checks=0,
                   critical_by_delta={})
        hist = Counter()
        for mask in data[str(n)]:
            edges = [e for i,e in enumerate(pairs) if mask >> i & 1]
            deg = degrees(n,edges)
            k = max(deg,default=0)
            row['representatives'] += 1
            c = checked_coloring(n,edges,k)
            if c is not None:
                # A k-coloring also supplies a (k+1)-coloring.
                check(verify_coloring(n,edges,k+1,c), 'Palette extension failed')
                row['vizing_colorings_verified'] += 1
                continue
            _, weight, _ = canonical_orbit(n,edges)
            row['class2_representatives'] += 1
            row['class2_labeled'] += weight
            check(checked_coloring(n,edges,k+1) is not None,'Vizing check failed')
            row['vizing_colorings_verified'] += 1
            # Single edge deletions suffice for all proper edge subsets by restriction.
            deletion = [checked_coloring(n,edges[:i]+edges[i+1:],k) for i in range(len(edges))]
            row['deletion_colorings_verified'] += sum(c is not None for c in deletion)
            if any(c is None for c in deletion):
                continue
            row['critical_representatives'] += 1
            row['critical_labeled'] += weight
            hist[k] += 1
            if n < 3*k:
                row['critical_eligible_representatives'] += 1
                row['critical_eligible_labeled'] += weight
            check(connected_support(n,edges,deg),'Critical support disconnected')
            for a,b in edges:
                check(deg[a]+deg[b] >= k+2, 'Critical endpoint degree inequality failed')
                row['critical_edges_checked'] += 1
            w = witnesses(n,edges,k)
            if not w:
                row['critical_without_overfull'] += 1
                check(n >= 3*k, 'Eligible critical counterexample')
                continue
            row['critical_overfull_representatives'] += 1
            support = sum(1 << v for v in range(n) if deg[v])
            s = support.bit_count()
            check(support in w,'Support not overfull')
            for S in w:
                check(S & support == support,'Nonspanning overfull witness')
                check(len(edges) == k*(S.bit_count()//2)+1,'Witness excess is not one')
                row['spanning_witnesses_checked'] += 1
            check(s % 2 == 1,'Critical overfull support has even order')
            check(k >= 2 and sum(k-deg[v] for v in range(n) if deg[v]) == k-2,
                  'Critical overfull support deficiency identity failed')
            row['support_deficiency_checks'] += 1
        row['critical_by_delta'] = {str(k):hist[k] for k in sorted(hist)}
        check(row['vizing_colorings_verified']==row['representatives'],'Incomplete palette upper-bound checks')
        rows.append(row)
        print('[CRITICAL] '+json.dumps(row),flush=True)
    return rows

if __name__=='__main__': run()
