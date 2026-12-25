"""Exhaustive odd-set pricing for residual matching quotas."""
from itertools import combinations
from collections import Counter
from quota_checks import prices, matchings


def certificate(n, edges, rows, target, sources, sets):
    budget = sum(rows[s] for s in sources) - rows[target]
    costs = [(u, v, e, sum(e & s == e for s in sources) - int(e & target == e))
             for u, v, e in edges]
    for b in sets:
        left = budget - b.bit_count() // 2
        if left < 0:
            continue
        p = prices([(u, v, w - int(e & b == e)) for u, v, e, w in costs],
                   left, [0] * n)
        if p is not None:
            return b, p


def audit(n):
    stats = Counter()
    pairs = [(u, v, (1 << u) | (1 << v)) for u, v in combinations(range(n), 2)]
    odd = [s for s in range(1 << n) if s.bit_count() >= 3 and s.bit_count() % 2]
    for mask in range(1 << len(pairs)):
        edges = [a for i, a in enumerate(pairs) if mask >> i & 1]
        k = max(sum(e >> i & 1 for _, _, e in edges) for i in range(n))
        if 3*k <= n:
            continue
        rows = {}
        for s in range(1 << n):
            half = s.bit_count() // 2
            count = sum(e & s == e for _, _, e in edges)
            if count > k * half:
                break
            demand = count - (k-1)*half
            if demand > 0:
                rows[s] = demand
        else:
            stats['graphs'] += 1
            for t in rows:
                others = rows.keys() - {t}
                for size in (1, 2):
                    for src in combinations(sorted(others), size):
                        stats['queries'] += 1
                        if certificate(n, edges, rows, t, src, [0]):
                            stats['vertex'] += 1
                            continue
                        proof = certificate(n, edges, rows, t, src, odd)
                        if proof is None:
                            continue
                        b, p = proof
                        if not stats['gain']:
                            print(n, edges, rows, t, src, proof, flush=True)
                        stats['gain'] += 1
                        for m in matchings(edges):
                            hits = {s: sum(e | s == s for e in m) for s in (*src, t)}
                            if all(hits[s] >= rows[s] for s in src):
                                assert hits[t] >= rows[t]
                                stats['witnesses'] += 1
    return dict(stats)


if __name__ == '__main__':
    for order in (5, 6):
        print(order, audit(order))
