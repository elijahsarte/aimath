"""First stable budget for each menu size at a translating reserve."""
from itertools import combinations, product
from random import Random

from menu_checks import minimum_menu
from ray_checks import compile_rays, stabilization
from two_choice_checks import two_choice_tail


def relax(xs, ys, e, costs):
    """One linear scan. Finite costs form a nondecreasing prefix."""
    new = costs.copy()
    parent = [None]*len(xs)
    cross = 0
    for j in range(1, len(xs)):
        threshold = e-ys[j]-1
        while (cross < j and costs[cross] is not None
               and costs[cross]+xs[cross] < threshold):
            cross += 1
        for i in (cross-1, cross):
            if i < 0 or i >= j or costs[i] is None:
                continue
            candidate = max(costs[i], threshold-xs[i])
            if new[j] is None or candidate < new[j]:
                new[j], parent[j] = candidate, i
    return new, parent


def onsets(groups, p, loss, slack=0):
    """Yield (size bound, earliest stable budget, intercept witness).

    Target the endpoint bound minus slack. None denotes impossibility.
    Stop at frontier size, after which no further improvement is possible.
    """
    if min(p, loss, slack) < 0:
        raise ValueError("negative demand or slack")
    start, d, _ = stabilization(groups)
    points = sorted(groups[d])
    xs = [x-p for x, _ in points]
    ys = [y-loss for _, y in points]
    e = min(max(xs), max(ys)) - slack
    # The rightmost start dominates every earlier start for continuation.
    # Stop at the first finish beyond it, or at the start if already done.
    r = len(points)
    left = max(i for i, y in enumerate(ys) if y >= e)
    stop = next(i for i in range(left, r) if xs[i] >= e) + 1
    xs, ys, points = xs[left:stop], ys[left:stop], points[left:stop]
    costs = [max(0, -e, -xs[0])] + [None]*(len(xs)-1)
    parents = []
    for size in range(1, r+1):
        best = None if costs[-1] is None else (costs[-1], len(xs)-1)
        if best is None or (not d and best[0]):
            result = None, ()
        else:
            need, i = best
            k = max(start, (need+d-1)//d) if d else start
            path = [points[i]]
            for row in reversed(parents):
                if row[i] is not None:
                    i = row[i]
                    path.append(points[i])
            result = k, tuple(reversed(path))
        yield size, *result
        new, parent = relax(xs, ys, e, costs)
        if new == costs:
            # Preserve the public row count without storing redundant parents.
            for remaining in range(size+1, r+1):
                yield remaining, *result
            return
        parents.append(parent)
        costs = new


def check_scans():
    """Compare every row with unrestricted quadratic relaxation."""
    rng = Random(724)
    for _ in range(300):
        r = rng.randrange(1, 26)
        points = list(zip(sorted(rng.sample(range(100), r)),
                          sorted(rng.sample(range(100), r), reverse=True)))
        p, loss = rng.randrange(120), rng.randrange(120)
        slack = rng.randrange(30)
        xs = [x-p for x, _ in points]
        ys = [y-loss for _, y in points]
        e = min(xs[-1], ys[0])-slack
        costs = [max(0, -e, -x) if y >= e else None for x, y in zip(xs, ys)]
        left = max(i for i, y in enumerate(ys) if y >= e)
        groups = {1: tuple(reversed(points))}
        rows = list(onsets(groups, p, loss, slack))
        assert len(rows) == r
        for h, k, path in rows:
            assert k == min((c for x, c in zip(xs, costs)
                             if x >= e and c is not None), default=None)
            if k is not None:
                assert 1 <= len(path) <= h and set(path) <= set(points)
                assert path[0][1]-loss >= e and path[0][0]-p+k >= 0
                assert path[-1][0]-p >= e
                assert all(a < b and a-p+y-loss+k+1 >= e
                           for (a, _), (b, y) in zip(path, path[1:]))
            new = costs.copy()
            for j in range(r):
                for i in range(j):
                    if costs[i] is not None:
                        c = max(costs[i], e-xs[i]-ys[j]-1)
                        if new[j] is None or c < new[j]:
                            new[j] = c
            scan, _ = relax(xs[left:], ys[left:], e, costs[left:])
            assert scan == new[left:]
            costs = new


def check():
    check_scans()
    count = 0
    donors = [((), 1), ((5,), 1), ((2, 15), 2), ((8, 30), 1)]
    for size in range(4):
        for ds in product(donors, repeat=size):
            groups = compile_rays(ds)
            start, d, _ = stabilization(groups)
            points = groups[d]
            for p, loss, slack in product((0, 13), (0, 29), (0, 4)):
                e = min(max(x for x, _ in points)-p,
                        max(y for _, y in points)-loss)-slack
                rows = list(onsets(groups, p, loss, slack))
                if not slack:
                    pair = two_choice_tail(groups, p, loss)
                    assert rows[min(1, len(rows)-1)][1] == (pair and pair[0])
                for h, k, path in rows:
                    count += 1
                    # Independent subset enumeration at a sufficiently large shift
                    # distinguishes structural impossibility from a late onset.
                    for j in ({k, k-1} if k is not None else {100}):
                        if j < start:
                            continue
                        t = d*j
                        n = e+t
                        menu = minimum_menu(groups, j, p, loss, n) if n >= 0 else None
                        ok = k is not None and j >= k
                        assert (menu is not None and len(menu[0]) <= h) == ok

                        def covers(subset):
                            return n >= 0 and all(any(p+i <= x+t and loss+n-i <= y+t
                                                      for x, y in subset)
                                                  for i in range(n+1))

                        assert any(covers(s) for s in combinations(points, h)) == ok
                        if ok:
                            assert len(path) <= h and covers(path)
    groups = compile_rays([((5,), 1)]*8)
    assert [k for _, k, _ in onsets(groups, 0, 28)][:3] == [None, 3, 2]
    assert list(onsets(groups, 4*10**100+24, 0))[1][1] == 10**100
    large = compile_rays([((5,), 1)]*64)
    assert [k for _, k, _ in onsets(large, 0, 224)][:4] == [None, 19, 3, 2]
    print(f"{count} thresholds checked, including stationary frontiers")


if __name__ == "__main__":
    check()
