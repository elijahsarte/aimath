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


def decide_menu(points, xs, ys, e, t, h):
    """Return a menu and dual splits on a nonempty domain.

    Requires aligned Pareto data, increasing xs and decreasing ys.
    An empty menu signals failure. A singleton gap or h+1 separated
    splits suffice in that case. A successful path has a matching packing.
    """
    if e+t < 0 or h < 0:
        raise ValueError("empty domain or negative cap")
    path, splits = [], []
    i = s = 0
    while len(path) < h:
        splits.append(s)
        first = i
        while i < len(points) and ys[i]+s >= e:
            i += 1
        if i == first or xs[i-1]+t < s:
            return (), (s,)
        path.append(points[i-1])
        if xs[i-1] >= e:
            return tuple(path), tuple(splits)
        s = xs[i-1]+t+1
    return (), (*splits, s)


def check_dual(points, p, loss, e, t, h):
    """Check certificates directly, without trusting the sweep order."""
    path, splits = decide_menu(points, [x-p for x, _ in points],
                               [y-loss for _, y in points], e, t, h)
    assert 0 <= splits[0] <= splits[-1] <= e+t
    assert all(a < b for a, b in zip(splits, splits[1:]))
    for x, y in points:
        hits = sum(p+i <= x+t and loss+e <= y+i for i in splits)
        assert hits <= 1
        if not path and len(splits) <= h:
            assert hits == 0
    if path:
        assert len(path) == len(splits) <= h and set(path) <= set(points)
        assert all(p+j <= x+t and loss+e <= y+i
                   for (x, y), i, j in zip(path, splits,
                                            [b-1 for b in splits[1:]]+[e+t]))
    else:
        assert len(splits) in (1, h+1)
    return bool(path)


def single_onset(groups, p, loss, h, slack=0):
    """Earliest stable budget and a shortest witness there for one size cap."""
    if h < 1 or min(p, loss, slack) < 0:
        raise ValueError("expected positive size and nonnegative demands and slack")
    start, d, _ = stabilization(groups)
    points = sorted(groups[d])
    xs = [x-p for x, _ in points]
    ys = [y-loss for _, y in points]
    r = len(points)
    e = min(xs[-1], ys[0])-slack
    base = max(0, -e)

    def greedy(t):
        if t < base:
            return ()
        return decide_menu(points, xs, ys, e, t, h)[0]

    initial = greedy(d*start)
    if initial or not d:
        return (start, initial) if initial else (None, ())

    # Half-open ranges in sorted rows. Singleton rows for the domain
    # boundary and start costs use the same selection loop as edge rows.
    columns = ys + [0]  # last column used only by singleton rows
    rows = [(base, r, r+1)]
    rows.extend((-x, r, r+1) for x, y in zip(xs, ys) if y >= e)
    rows.extend((e-x-1, i+1, r) for i, x in enumerate(xs[:-1]))
    best = None
    while rows:
        mids = []
        for offset, lo, hi in rows:
            mid = (lo+hi)//2
            value = offset-columns[mid]
            mids.append((value, hi-lo, offset, lo, hi))
        remaining = (sum(item[1] for item in mids)+1)//2
        for pivot, weight, *_ in sorted(mids):
            remaining -= weight
            if remaining <= 0:
                break
        feasible = bool(greedy(pivot))
        if feasible:
            best = pivot if best is None else min(best, pivot)
        rows = []
        for value, _, offset, lo, hi in mids:
            if feasible and value >= pivot:
                hi = (lo+hi)//2
            elif not feasible and value <= pivot:
                lo = (lo+hi)//2+1
            if lo < hi:
                rows.append((offset, lo, hi))
    if best is None:
        return None, ()
    k = max(start, (best+d-1)//d)
    return k, greedy(k*d)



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
            budget, witness = single_onset(groups, p, loss, h, slack)
            assert budget == k
            for shift in ({k, k-1} if k is not None else {250}):
                if shift >= max(0, -e):
                    assert check_dual(points, p, loss, e, shift, h) == (shift == k)
            if k is not None:
                assert len(witness) == next(i for i, b, _ in rows if b is not None and b <= k)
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
    # Gap after a valid prefix, cap exhaustion, then exact tiling.
    for t, h, ok in [(0, 3, False), (1, 1, False), (1, 2, True), (1, 0, False)]:
        assert check_dual([(0, 3), (3, 1)], 0, 0, 3, t, h) == ok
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
                    budget, witness = single_onset(groups, p, loss, h, slack)
                    assert budget == k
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

                        if n >= 0:
                            assert check_dual(sorted(points), p, loss, e, t, h) == ok

                        def covers(subset):
                            return n >= 0 and all(any(p+i <= x+t and loss+n-i <= y+t
                                                      for x, y in subset)
                                                  for i in range(n+1))

                        assert any(covers(s) for s in combinations(points, h)) == ok
                        if ok:
                            if j == k:
                                assert len(witness) == len(menu[0]) and covers(witness)
                            assert len(path) <= h and covers(path)
    groups = compile_rays([((5,), 1)]*8)
    assert [k for _, k, _ in onsets(groups, 0, 28)][:3] == [None, 3, 2]
    assert list(onsets(groups, 4*10**100+24, 0))[1][1] == 10**100
    assert single_onset(groups, 4*10**100+24, 0, 2)[0] == 10**100
    large = compile_rays([((5,), 1)]*64)
    assert [k for _, k, _ in onsets(large, 0, 224)][:4] == [None, 19, 3, 2]
    print(f"{count} thresholds checked, including stationary frontiers")


if __name__ == "__main__":
    check()
