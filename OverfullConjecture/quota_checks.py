"""Exact vertex-price certificates for matching removal at maximum degree."""
from functools import cache
from itertools import combinations


def prices(edges, budget, p):
    """Branch on one unpaid unit. Any integral solution pays at one endpoint."""
    if budget < 0:
        return None
    for u, v, need in edges:
        if p[u] + p[v] < need:
            for i in (u, v):
                p[i] += 1
                ans = prices(edges, budget - 1, p)
                p[i] -= 1
                if ans is not None:
                    return ans
            return None
    return tuple(p)


def reduce_rows(n, edges, rows):
    kept = {}
    for target, demand in sorted(rows.items(), key=lambda item: (item[0].bit_count(), -item[1])):
        for size in (1, 2):
            for src in combinations(kept, size):
                budget = sum(kept[s] for s in src) - demand
                costs = [(u, v, sum(e & s == e for s in src) - int(e & target == e))
                         for u, v, e in edges]
                p = prices(costs, budget, [0] * n)
                if p is not None:
                    yield target, src, p
                    break
            else:
                continue
            break
        else:
            kept[target] = demand


def matchings(edges, used=0):
    yield ()
    for i, (_, _, e) in enumerate(edges):
        if not used & e:
            for rest in matchings(edges[i+1:], used | e):
                yield (e,) + rest


@cache
def residual_ok(n, degree, residual):
    return all(sum(e | s == s for e in residual) <= degree*(s.bit_count()//2)
               for s in range(1 << n))


def check(n, mask, stats):
    edges = [(u, v, (1 << u) | (1 << v))
             for i, (u, v) in enumerate(combinations(range(n), 2)) if mask >> i & 1]
    k = max(sum(e >> i & 1 for _, _, e in edges) for i in range(n))
    if 3*k <= n:
        return
    rows = {}
    for s in range(1 << n):
        half = s.bit_count() // 2
        count = sum(e & s == e for _, _, e in edges)
        if count > k * half:
            return
        if count > (k-1) * half:
            rows[s] = count - (k-1) * half
    stats['graphs'] += 1
    stats['rows'] += len(rows)
    kept = rows.copy()
    proofs = list(reduce_rows(n, edges, rows))
    for t, src, p in proofs:
        if len(src) == 2 and sum(p):
            stats['paid_pair'] += 1
        del kept[t]
        stats['single' if len(src) == 1 else 'pair'] += 1
    for t, src, p in proofs:
        assert len(p) == n and min(p) >= 0
        assert sum(kept[s] for s in src) >= rows[t] + sum(p)
        for u, v, e in edges:
            assert sum(e | s == s for s in src) <= (e | t == t) + p[u] + p[v]
    for m in matchings(edges):
        stats['matchings'] += 1
        hits = {s: sum(e | s == s for e in m) for s in rows}
        for t, src, _ in proofs:
            assert hits[t] >= rows[t] or any(hits[s] < rows[s] for s in src)
        full = residual_ok(n, k-1, tuple(e for _, _, e in edges if e not in m))
        assert full == all(hits[s] >= d for s, d in kept.items())


def run():
    if not __debug__:
        raise RuntimeError('Verification requires assertions enabled')
    stats = dict(graphs=0, rows=0, single=0, pair=0, paid_pair=0, matchings=0)
    for mask in range(1024):
        check(5, mask, stats)
    for mask in range(32768):
        check(6, mask, stats)
    return stats


if __name__ == '__main__':
    print(run())
