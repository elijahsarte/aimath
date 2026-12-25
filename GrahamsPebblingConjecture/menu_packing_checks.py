"""Disjoint stable menus for a list of suffix requests."""
from heapq import heapify, heappop, heappush
from itertools import combinations_with_replacement, product


def pack(points, e, t, starts):
    """Return (menus of purchase indices, None) or (None, deficient split)."""
    pending = sorted((e-y, x+t, j) for j, (x, y) in enumerate(points))
    requests = [(s, k) for k, s in enumerate(starts)]
    menus = [[] for _ in requests]
    heapify(requests)
    available = []
    pos = 0
    while requests:
        s, k = heappop(requests)
        if s > e+t:
            break
        while pos < len(pending) and pending[pos][0] <= s:
            _, right, j = pending[pos]
            heappush(available, (-right, j))
            pos += 1
        if not available or -available[0][0] < s:
            return None, s
        neg_right, j = heappop(available)
        menus[k].append(j)
        heappush(requests, (1-neg_right, k))
    return menus, None


def check(points, e, t, starts):
    menus, gap = pack(points, e, t, starts)
    # Independently try all allocations. Extra purchases never hurt.
    needs = [(k, [j for j, (x, y) in enumerate(points)
                  if i <= x+t and e <= y+i])
             for k, s in enumerate(starts) for i in range(s, e+t+1)]
    feasible = not needs or any(
        all(any(owner[j] == k for j in hits) for k, hits in needs)
        for owner in product(range(len(starts)), repeat=len(points)))
    assert (menus is not None) == feasible
    if menus is None:
        assert gap <= e+t
        assert sum(gap <= x+t and e <= y+gap for x, y in points) < sum(
            s <= gap for s in starts)
        return
    assert gap is None and len(menus) == len(starts)
    used = set()
    for s, menu in zip(starts, menus):
        for j in menu:
            assert j not in used
            used.add(j)
            x, y = points[j]
            assert e-y <= s <= x+t
            s = x+t+1
        assert s > e+t


if __name__ == "__main__":
    count = 0
    for e, t in [(2, 0), (1, -1), (-1, 2)]:
        types = [(r-t, e-l) for l in range(-1, e+t+1)
                 for r in range(l, e+t+1)] + [(-t-1, e)]
        requests = [ss for d in range(4) for ss in
                    combinations_with_replacement(range(-1, e+t+2), d)]
        for n in range(5):
            for points in combinations_with_replacement(types, n):
                for starts in requests:
                    check(points, e, t, starts[::-1])
                    count += 1
    big = 10**50
    check([(big, big)], big, 0, [big, big])
    assert pack([(big, big)]*2, big, 0, [0, 0]) == ([[0], [1]], None)
    print(count, "exhaustive cases plus two large-coordinate tests passed")
