"""Minimum-price stable menus on arbitrary adjusted points."""
from bisect import bisect_left
from heapq import heappop, heappush
from itertools import combinations, product
from random import Random


def intervals(weights, e, t):
    for point, cost in weights.items():
        if not isinstance(cost, int) or cost < 0:
            raise ValueError("expected natural prices")
        x, y = point
        left, end = max(0, e-y), min(e, x)+t+1
        if left < end:
            yield left, end, point, cost


def cheapest(weights, e, t):
    """Return (menu or None, suffix values at 0 and exclusive ends).

    None means a gap. In that case the lower bound exceeds the cost
    of selecting every point once. No Pareto pruning is assumed.
    """
    cap = sum(weights.values())+1
    events = {0: []}
    for left, end, point, cost in intervals(weights, e, t):
        events.setdefault(end, []).append((left, point, cost))
    heap, values, choices = [], {}, {}
    for s in sorted(events, reverse=True):
        while heap and heap[0][1] > s:
            heappop(heap)
        if s > e+t:
            values[s] = 0
        elif heap and heap[0][0] < cap:
            values[s], _, point, end = heap[0]
            choices[s] = point, end
        else:
            values[s] = cap
        for left, point, cost in events[s]:
            heappush(heap, (cost+values[s], left, point, s))
    if values[0] == cap:
        return None, values
    path, s = [], 0
    while s <= e+t:
        point, s = choices[s]
        path.append(point)
    return tuple(path), values


def mandatory_prices(weights, e, t):
    """Minimum total price with each point required, or None for a gap."""
    menu, forward = cheapest(weights, e, t)
    if menu is None:
        return None
    _, backward = cheapest({(y, x): w for (x, y), w in weights.items()}, e, t)
    optimum = forward[0]
    # Empty intervals can only be redundant. All other queries land
    # exactly on stored exclusive ends, including in the reflected domain.
    result = {a: cost + optimum for a, cost in weights.items()}
    for left, end, a, cost in intervals(weights, e, t):
        separate = backward[e+t+1-left] + forward[end]
        result[a] = cost + min(optimum, separate)
    return result


def split_packing(values):
    """Convert right-endpoint step values to sparse integral split loads."""
    starts = sorted(values)
    return {s: values[s] - values.get(nxt, 0)
            for s, nxt in zip(starts, starts[1:] + [None])
            if values[s] != values.get(nxt, 0)}


def verify_packing(weights, e, t, loads, target):
    """Check the dual directly, without the solver's interval clipping."""
    sites = sorted(loads)
    prefix = [0]
    for i in sites:
        assert 0 <= i <= e+t and isinstance(loads[i], int) and loads[i] > 0
        prefix.append(prefix[-1] + loads[i])
    assert prefix[-1] == target
    for (x, y), cost in weights.items():
        lo = bisect_left(sites, e-y)
        hi = bisect_left(sites, x+t+1)
        assert max(0, prefix[hi] - prefix[lo]) <= cost


def verify(weights, e, t, menu, values):
    """Verify the step potential and primal witness independently."""
    starts = sorted(values)
    assert starts[0] == 0
    assert all(isinstance(v, int) and v >= 0 for v in values.values())
    assert all(values[a] >= values[b] for a, b in zip(starts, starts[1:]))

    def value(s):
        i = bisect_left(starts, s)
        return 0 if s > e+t or i == len(starts) else values[starts[i]]

    assert value(0) == values[0]
    verify_packing(weights, e, t, split_packing(values), values[0])
    for (x, y), cost in weights.items():
        left = max(0, e-y)
        if left <= min(x, e)+t:
            assert value(left) <= cost+value(x+t+1)
    if menu is None:
        assert values[0] > sum(weights.values())
        return
    s = 0
    for x, y in menu:
        assert e-y <= s <= x+t
        s = x+t+1
    assert s > e+t
    assert sum(weights[a] for a in menu) == values[0]


def brute(weights, e, t):
    return min((sum(weights[a] for a in xs)
                for k in range(len(weights)+1)
                for xs in combinations(weights, k)
                if all(any(e-y <= i <= x+t for x, y in xs)
                       for i in range(e+t+1))), default=None)


def check_mandatory(weights, e, t):
    best = {}
    feasible = False
    for k in range(len(weights)+1):
        for xs in combinations(weights, k):
            if all(any(e-y <= i <= x+t for x, y in xs)
                   for i in range(e+t+1)):
                feasible = True
                total = sum(weights[a] for a in xs)
                for a in xs:
                    best[a] = min(best.get(a, total), total)
    assert mandatory_prices(weights, e, t) == (best if feasible else None)


if __name__ == "__main__":
    rng = Random(913)
    for _ in range(3000):
        weights = {(rng.randrange(-4, 9), rng.randrange(-4, 9)): rng.randrange(8)
                   for _ in range(rng.randrange(9))}
        e, t = rng.randrange(-3, 9), rng.randrange(6)
        menu, values = cheapest(weights, e, t)
        verify(weights, e, t, menu, values)
        check_mandatory(weights, e, t)
        assert (None if menu is None else values[0]) == brute(weights, e, t)

    # Every interval on three splits can be absent, free, cheap or costly.
    points = [(j, 2-i) for i in range(3) for j in range(i, 3)]
    for costs in product((None, 0, 1, 4), repeat=6):
        weights = {a: c for a, c in zip(points, costs) if c is not None}
        menu, values = cheapest(weights, 2, 0)
        verify(weights, 2, 0, menu, values)
        check_mandatory(weights, e, t)
        assert (None if menu is None else values[0]) == brute(weights, 2, 0)

    # Rational covers with a common denominator. Compute the maximum
    # denominator supported by the sampled numerators, split by split.
    for _ in range(2000):
        e, t = rng.randrange(1, 12), rng.randrange(4)
        cuts = sorted(rng.sample(range(1, e+t+1), rng.randrange(1, e+t+1)))
        support = {(b-1-t, e-a) for a, b in zip([0]+cuts, cuts+[e+t+1])}
        support.update((rng.randrange(-3, 14), rng.randrange(-3, 14))
                       for _ in range(10))
        weights = {a: rng.randrange(20) for a in sorted(support)}
        counts = {a: rng.randrange(2, 12) for a in weights}
        d = min(sum(c for (x, y), c in counts.items() if e-y <= i <= x+t)
                for i in range(e+t+1))
        menu, values = cheapest(weights, e, t)
        verify(weights, e, t, menu, values)
        assert d >= 2 and menu is not None
        assert values[0] <= sum(weights[a]*counts[a] for a in weights)//d

    n = 10**30
    weights = {(n, n): 10, (0, n): 2, (n, n-1): 3}
    menu, values = cheapest(weights, n, 0)
    verify(weights, n, 0, menu, values)
    assert mandatory_prices(weights, n, 0) == {(n, n): 10, (0, n): 5, (n, n-1): 5}
    assert mandatory_prices({(2, 2): 5, (1, 1): 0}, 2, 0)[1, 1] == 5
    assert values[0] == 5
    assert split_packing(values) == {0: 2, 1: 3}
    print("4096 exhaustive, 3000 random, 2000 multicovers and one large-domain case passed")
