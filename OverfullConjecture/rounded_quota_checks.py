"""Exact matching potentials and rounded quota implications on small graphs."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from quota_checks import matchings


def potential(edges, weights, full):
    """Maximize excess credit. Stopping early has value zero."""
    @cache
    def best(s):
        return max([0] + [weights[e] + best(s ^ e) for e in edges if e & s == e])

    return best(full)


def audit(n):
    stats = Counter()
    full = (1 << n) - 1
    pairs = [1 << i | 1 << j for i, j in combinations(range(n), 2)]
    sets = range(full + 1)
    inside = {s: sum(1 << i for i, e in enumerate(pairs) if e & s == e) for s in sets}
    trials = [(x, y, d) for d in (1, 2)
              for x, y in product(range(3), repeat=2) if x+y]
    for graph in range(1 << len(pairs)):
        k = max((graph & ~inside[full ^ (1 << i)]).bit_count() for i in range(n))
        if 3*k <= n:
            continue
        rows = {}
        for s in sets:
            half = s.bit_count() // 2
            q = (graph & inside[s]).bit_count() - (k-1)*half
            if q > half:
                break
            if q > 0:
                rows[s] = q
        else:
            if len(rows) < 3:
                continue
            edges = [e for i, e in enumerate(pairs) if graph >> i & 1]
            ms = list(matchings([(None, None, e) for e in edges]))
            slack = {s: [sum(e & s == e for e in m) - q for m in ms]
                     for s, q in rows.items()}
            for t in rows:
                bad = [i for i, v in enumerate(slack[t]) if v < 0]
                for a, b in combinations(sorted(rows.keys() - {t}), 2):
                    stats['queries'] += 1
                    if any(slack[a][i] >= 0 and slack[b][i] >= 0 for i in bad):
                        continue
                    stats['true'] += 1
                    triples = list(zip(slack[a], slack[b], slack[t]))
                    for x, y, d in trials:
                        excess = max(x*u + y*v - d*w for u, v, w in triples)
                        if excess >= d:
                            continue
                        label = 'unit' if d == 1 else 'scaled'
                        stats[label] += 1
                        if d == 2:
                            weights = {e: x*(e & a == e) + y*(e & b == e) -
                                       d*(e & t == e) for e in edges}
                            # Check the simpler shared_vertex_transfer hypothesis.
                            if (x == y == rows[a] == rows[b] == rows[t] == 1
                                    and any(all(w <= int(bool(e & (1 << v)))
                                                for e, w in weights.items()) for v in range(n))):
                                stats['shared_vertex'] += 1
                            bound = potential(edges, weights, full)
                            assert bound == excess + x*rows[a] + y*rows[b] - d*rows[t]
                            assert bound + d*(rows[t]-1) < x*rows[a] + y*rows[b]
                            if stats[label] == 1:
                                print(edges, rows, (a, b, t), (x, y, d), bound)
                        break
    assert stats['true'] == stats['unit'] + stats['scaled']
    return dict(stats)


if __name__ == '__main__':
    for order in (5, 6):
        print(order, audit(order))
