"""Exact rooted prism extension thresholds by monotone subdivision of donor profiles."""
from collections import Counter
from functools import lru_cache
from math import comb

from finite_checks import LEMKE, adjacency, prism, solver
from nine_checks import representatives


def minimal(units):
    return tuple(max(0, 2 * u - 1) for u in units)


def exceptional(rows, root, demand, budget):
    """Cover every nonnegative vector of sum budget. Upper corners may overlap."""
    n = len(rows)
    encode = tuple if demand == 1 else minimal
    solve = solver(rows, root, demand)
    failures = set()

    @lru_cache(None)
    def visit(upper):
        if sum(upper) < budget:
            return
        if not solve(encode(upper)):
            if sum(upper) != budget:
                raise ValueError(("Unresolved nonsingleton box", upper))
            failures.add(encode(upper))
            return
        # All coordinates may only decrease. A successful lower witness
        # discharges every vector dominating it. The complement is a union
        # of strict coordinate cuts, one for each positive witness entry.
        witness = list(upper)
        for i in sorted(range(n), key=upper.__getitem__):
            lo, hi = -1, witness[i]
            while hi > lo + 1:
                witness[i] = (lo + hi) // 2
                if solve(encode(witness)):
                    hi = witness[i]
                else:
                    lo = witness[i]
            witness[i] = hi
        if not solve(encode(witness)) or any(a > b for a, b in zip(witness, upper, strict=True)):
            raise ValueError(("Invalid witness", upper, witness))
        for i, w in enumerate(witness):
            if w:
                visit(upper[:i] + (w - 1,) + upper[i+1:])

    visit((budget,) * n)
    count = visit.cache_info().misses
    visit.cache_clear()
    solve.cache_clear()
    return sorted(failures), count


def threshold(rows, root, donor):
    n = len(rows)
    solve = solver(prism(rows), root, 1)
    start = (0,) * n + donor
    if solve(start):
        raise ValueError(("Unexpected zero-cost prism solution", start))
    failures = {start}
    counts = []
    while failures:
        counts.append(len(failures))
        if len(counts) > min(3, 2*n - sum(donor)):
            raise ValueError(("Seed bound exceeded", root, sorted(failures)))
        # An unsolved extension can only have unsolved immediate predecessors.
        following = set()
        for stock in failures:
            for i in range(2*n):
                extra = stock[:i] + (stock[i]+1,) + stock[i+1:]
                if not solve(extra):
                    following.add(extra)
        failures = following
    solve.cache_clear()
    return tuple(counts)


def check(n, graphs):
    histogram = Counter()
    boxes = 0
    for index, edges in graphs.items():
        rows = adjacency(n, ((a-1, b-1) for a, b in edges))
        for root in range(n):
            base, count = exceptional(rows, root, 1, n)
            if base:
                raise ValueError((index, root, base))
            donors, visits = exceptional(rows, root, 2, n+1)
            boxes += count + visits
            for donor in donors:
                histogram[threshold(rows, root, donor)] += 1
        print(n, index, boxes, sorted(histogram.items()), flush=True)
    profiles = n * len(graphs) * comb(2*n, n-1)
    print("Order", n, "profiles", profiles, "boxes", boxes, "threshold data", histogram, flush=True)
    expected = {8: (20178, {(1,): 4}),
                9: (401863, {(1,): 60, (1, 1): 24, (1, 2): 2})}
    if (boxes, histogram) != expected[n]:
        raise ValueError(("Prism coverage mismatch", n, boxes, histogram))
    return boxes, histogram


if __name__ == "__main__":
    check(8, dict(enumerate(LEMKE)))
    check(9, {k: e for k, (e, _) in representatives().items()})
