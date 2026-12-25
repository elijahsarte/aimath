"""Exhaustive odd-set pricing for residual matching quotas."""
from itertools import combinations, permutations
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
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks")
    stats = Counter(strict=0)
    pairs = [(u, v, (1 << u) | (1 << v)) for u, v in combinations(range(n), 2)]
    odd = [s for s in range(1 << n) if s.bit_count() >= 3 and s.bit_count() % 2]
    index = {(u, v): 1 << i for i, (u, v, _) in enumerate(pairs)}
    actions = [tuple(index[tuple(sorted((p[u], p[v])))] for u, v, _ in pairs)
               for p in permutations(range(n))]
    unseen = set(range(1 << len(pairs)))
    while unseen:
        mask = min(unseen)
        ids = [i for i in range(len(pairs)) if mask >> i & 1]
        orbit = {sum(a[i] for i in ids) for a in actions}
        assert orbit <= unseen
        unseen -= orbit
        weight = len(orbit)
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
            stats['graphs'] += weight
            hits = {s: {i for i, m in enumerate(matchings(edges))
                        if sum(e | s == s for e in m) >= rows[s]} for s in rows}
            for t in rows:
                singles = set()
                others = rows.keys() - {t}
                for size in (1, 2):
                    for src in combinations(sorted(others), size):
                        stats['queries'] += weight
                        feasible = set.intersection(*(hits[s] for s in src))
                        if not feasible or not feasible <= hits[t]:
                            continue
                        stats['valid'] += weight
                        proof = certificate(n, edges, rows, t, src, [0])
                        if proof:
                            stats['vertex'] += weight
                            if size == 1:
                                singles.add(src[0])
                        else:
                            proof = certificate(n, edges, rows, t, src, odd)
                            if proof is None:
                                continue
                            stats['gain'] += weight
                            stats['witnesses'] += weight * len(feasible)
                            if singles.isdisjoint(src):
                                stats['strict'] += weight
                        b, p = proof
                        assert len(p) == n and min(p) >= 0
                        assert sum(rows[s] for s in src) >= rows[t] + sum(p) + b.bit_count()//2
                        for u, v, e in edges:
                            assert sum(e | s == s for s in src) <= (
                                int(e | t == t) + int(e | b == b) + p[u] + p[v])
    return dict(stats)


def separation():
    """K4 minus one edge, together with a triangle."""
    target, triangle, source = 15, 112, 127
    edges = [(u, v, (1 << u) | (1 << v)) for u, v in combinations(range(7), 2)
             if (v < 4 or u >= 4) and (u, v) != (2, 3)]
    assert max(sum(e >> i & 1 for _, _, e in edges) for i in range(7)) == 3
    rows = {}
    for s in range(128):
        count = sum(e & s == e for _, _, e in edges)
        half = s.bit_count() // 2
        assert count <= 3 * half
        rows[s] = max(0, count - 2 * half)
    assert (rows[source], rows[target]) == (2, 1)
    args = (7, edges, rows, target, (source,))
    assert certificate(*args, [0]) is None
    assert certificate(*args, [triangle]) == (triangle, (0,) * 7)
    feasible = [m for m in matchings(edges) if len(m) >= rows[source]]
    assert min(sum(e & target == e for e in m) for m in feasible) == rows[target]


if __name__ == '__main__':
    expected = {
        5: (925, 11220, 4910, 3830, 420, 1620, 0),
        6: (30304, 592032, 235281, 85836, 48855, 420840, 0),
    }
    fields = "graphs queries valid vertex gain witnesses strict".split()
    for order, counts in expected.items():
        result = audit(order)
        assert result == dict(zip(fields, counts)), result
        print(order, result)
    separation()
    print("Seven-vertex separation verified")
