"""Exhaustive witness checks for StarBranchPacking on edge masks."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from star_sunflower_checks import witnesses


@cache
def obstruction(rows, pool, k, max_weight=2):
    """Return a repeated-mask certificate and its load cap, or None."""
    bits = [1 << j for j in range(pool.bit_length()) if pool >> j & 1]
    for weights in product(range(max_weight + 1), repeat=len(rows)):
        total = sum(weights)
        if total <= k * max(weights, default=0) and all(r & pool for r in rows):
            continue
        cap = max((sum(w for w, r in zip(weights, rows) if r & b)
                   for b in bits), default=0)
        if total > k * cap:
            return tuple(r for r, w in zip(rows, weights) for _ in range(w)), cap
    return None


def prune(first, tail, pool, budget):
    assert budget > 0
    keep = first
    for j in range(pool.bit_length()):
        bit = 1 << j
        if first & pool & bit:
            remaining = tuple(r for r in tail if not r & bit)
            if obstruction(remaining, pool, budget - 1):
                keep ^= bit
    return keep


def census():
    # Triangle plus disjoint edge requires a doubled edge at budget two.
    rows = (3, 5, 6, 24)
    assert obstruction(rows, 31, 2, 1) is None
    assert obstruction(rows, 31, 2) == ((3, 5, 6, 24, 24), 2)
    clique = (3, 5, 6, 9, 10, 12)
    assert obstruction(clique, 15, 2) is None
    assert prune(clique[0], clique[1:], 15, 2) == 0
    edges = tuple(a | b for a, b in combinations((1, 2, 4, 8, 16), 2))
    counts = Counter()
    for size in range(1, len(edges) + 1):
        for graph in combinations(edges, size):
            for k in (1, 2, 3):
                expected = witnesses(graph, 31, k)
                for first in graph:
                    tail = tuple(r for r in graph if r != first)
                    keep = prune(first, tail, 31, k)
                    assert witnesses((keep, *tail), 31, k) == expected, (graph, first, k)
                    counts["cases"] += 1
                    if not keep:
                        counts["refuted"] += 1
                    elif keep != first:
                        counts["narrowed"] += 1
                        counts["narrowed_feasible"] += bool(expected)
    return counts


if __name__ == "__main__":
    print(census())
