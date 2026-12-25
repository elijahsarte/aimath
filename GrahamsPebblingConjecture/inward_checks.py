"""Discounted path products with all arcs into the distinguished vertex."""

from itertools import accumulate, product

from discounted_checks import cartesian, levels
from discounted_cut import threshold


def candidates(h, graph, *, peaks_only=False, full_only=False):
    """Yield (threshold, bottom source index, free count) without building P_h."""
    n = len(graph)
    if h < 2 or n < 2 or any(0 not in row for row in graph[1:]):
        raise ValueError("need two rows, two columns and all arcs into zero")
    for s in range(n):
        if full_only:
            if s:
                cost = sum(h-d for d in levels(graph, s, set()) if d < min(n, h))
                yield h, (h-1)*n+s, h*n-1-cost
            continue
        limit = h - (s == 0)
        # levels uses n for infinity, which may be smaller than h.
        offsets = sorted(d for d in levels(graph, s, set()) if d < n)
        prefix = list(accumulate(offsets, initial=0))
        keys = range(1, limit+1)
        if peaks_only:
            keys = sorted({1, limit, *(d for d in offsets if 1 < d < limit)})
        count = 0
        for k in keys:
            while count < len(offsets) and offsets[count] < k:
                count += 1
            yield k, (h-1)*n+s, h*n-1-k*count+prefix[count]


def uniform_quota(h, n):
    """Least positive quota guaranteeing full height for every inward graph."""
    if min(h, n) < 2:
        raise ValueError("need two rows and two columns")
    return 1 + (((n-1)*(h-1)) >> (h-1))


def endpoint_quota(h, graph):
    """Least positive quota at which full height ties or beats every rival."""
    rows = list(candidates(h, graph, peaks_only=True))
    best = max(f for k, _, f in rows if k == h)
    return max([1] + [1 + (f-best-1)//((1 << h)-(1 << k))
                      for k, _, f in rows if k < h and f > best])


def optimum(h, graph, q):
    """Return best certificate value, threshold and source."""
    if q < 1:
        raise ValueError("positive quota required")
    return max(((q << k)+f, k, c)
               for k, c, f in candidates(h, graph, peaks_only=True,
                                          full_only=q >= uniform_quota(h, len(graph))))


def witness(h, graph, k, c):
    n = len(graph)
    ds = levels(graph, c % n, set())
    return {i*n+x for i in range(h) for x, d in enumerate(ds)
            if i*n+x and (d == n or h-1-i+d >= k)}


def check(h, graph):
    n = len(graph)
    path = [[j for j in range(h) if abs(i-j) == 1] for i in range(h)]
    grid = cartesian(path, graph)
    rows = list(candidates(h, graph))
    for k, c, f in rows:
        free = witness(h, graph, k, c)
        assert len(free) == f and c not in free
        assert levels(grid, c, free)[0] == k
        assert len(threshold(grid, c, k)) == f, (graph, h, k, c)
    cutoff = endpoint_quota(h, graph)
    bound = uniform_quota(h, n)
    assert cutoff <= bound
    for q in range(1, max(5, bound+1)+1):
        expected = max(((q << k)+f, k, c) for k, c, f in rows)
        assert (expected[1] == h) == (q >= cutoff)
        result = optimum(h, graph, q)
        assert result[0] == expected[0]
        if q >= cutoff:
            assert result == expected


if __name__ == "__main__":
    for n, heights in [(3, (2, 5)), (4, (3,))]:
        arcs = [(x, y) for x in range(n) for y in range(1, n) if x != y]
        for bits in product((0, 1), repeat=len(arcs)):
            graph = [[]] + [[0] for _ in range(n-1)]
            for bit, (x, y) in zip(bits, arcs):
                if bit:
                    graph[x].append(y)
            for h in heights:
                check(h, graph)
        print(n, 2**len(arcs)*len(heights), "products passed")
    check(7, [[1], [0, 2], [0, 3], [0, 4], [0]])
    # Every leaf reaches the other leaves first at distance three.
    broom = [[1], [0, *range(2, 11)]] + [[0] for _ in range(9)]
    check(4, broom)
    assert optimum(4, broom, 1)[:2] == (45, 3)
    for n in range(2, 33):
        sharp = [[]] + [[y for y in range(n) if y != x] for x in range(1, n)]
        for h in range(2, 13):
            bound = uniform_quota(h, n)
            assert endpoint_quota(h, sharp) == bound
            for q in {bound, max(1, bound-1)}:
                brute = max(((q << k)+f, k, c) for k, c, f in candidates(h, sharp))
                assert optimum(h, sharp, q) == brute
                assert (brute[1] == h) == (q == bound)
    print("341 sharp cutoff cases passed")
