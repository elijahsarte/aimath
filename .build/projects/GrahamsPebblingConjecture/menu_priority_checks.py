"""Maximum-value disjoint suffix menus for nonnegative integer rewards."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import combinations_with_replacement, product

from menu_packing_checks import pack


def priority_pack(points, e, t, requests):
    """Requests are (start, reward). Return index menus or None per rejection."""
    end = e + t
    changes = Counter()
    arrivals = defaultdict(list)
    for x, y in points:
        lo, hi = e-y, min(end, x+t)
        if lo <= hi:
            changes[lo] += 1
            if hi < end:
                changes[hi+1] -= 1
    for j, (s, value) in enumerate(requests):
        if not isinstance(value, int) or value < 0:
            raise ValueError("expected nonnegative integer rewards")
        if s <= end:
            arrivals[s].append((value, -j))
            changes[s] += 0

    active = []
    rejected = set()
    capacity = 0
    for i in sorted(changes):
        capacity += changes[i]
        for item in arrivals[i]:
            heappush(active, item)
        while len(active) > capacity:
            _, neg_j = heappop(active)
            rejected.add(-neg_j)

    keep = [j for j in range(len(requests)) if j not in rejected]
    menus, gap = pack(points, e, t, [requests[j][0] for j in keep])
    assert gap is None
    result = [None] * len(requests)
    for j, menu in zip(keep, menus, strict=True):
        result[j] = menu
    return result


def _scan_certificate(points, e, t, requests):
    """Return the optimum and (prefix size, peak split or None, loss count).

    Recompute the dual bound independently of the heap and menu assignment.
    """
    end = e + t
    changes = Counter()
    for x, y in points:
        lo, hi = e - y, min(end, x + t)
        if lo <= hi:
            changes[lo] -= 1
            if hi < end:
                changes[hi + 1] += 1
    ordered = sorted(requests, key=lambda pair: -pair[1])
    rows = []
    bound = 0
    for r, (start, value) in enumerate(ordered, 1):
        if not isinstance(value, int) or value < 0:
            raise ValueError("expected nonnegative integer rewards")
        if start <= end:
            changes[start] += 1
        balance = peak = 0
        witness = None
        for split in sorted(changes):
            balance += changes[split]
            if balance > peak:
                peak, witness = balance, split
        rows.append((r, witness, peak))
        following = ordered[r][1] if r < len(ordered) else 0
        bound += (value - following) * (r - peak)
    return bound, rows


def _peak_rows(points, e, t, requests):
    """Compute all prefix witnesses in O((n+d) log(n+d+2)) time."""
    end = e + t
    events = Counter()
    for x, y in points:
        left, right = e - y, x + t
        if left <= min(right, end):
            events[left] -= 1
            if right < end:
                events[right + 1] += 1
    ordered = sorted(requests, key=lambda pair: -pair[1])
    for start, _ in ordered:
        if start <= end:
            events[start] += 0

    # Each node stores (total change, maximum nonempty prefix, first and last maximizing split).
    # Each leaf represents an entire integer block. Ignore padding on ties.
    coords = sorted(events)
    size = 1
    while size < len(coords):
        size *= 2
    tree = [(0, 0, None, None)] * (2 * size)
    leaf = {x: size + j for j, x in enumerate(coords)}

    def pull(j):
        a, p, x, u = tree[2 * j]
        b, q, y, v = tree[2 * j + 1]
        first = x if p >= a + q else y
        last = u if p > a + q or v is None else v
        tree[j] = (a + b, max(p, a + q), first, last)

    for x, stop in zip(coords, coords[1:] + [end + 1]):
        tree[leaf[x]] = (events[x], events[x], x, stop - 1)
    for j in range(size - 1, 0, -1):
        pull(j)

    rows = []
    bound = 0
    for r, (start, value) in enumerate(ordered, 1):
        if not isinstance(value, int) or value < 0:
            raise ValueError("expected nonnegative integer rewards")
        if start <= end:
            j = leaf[start]
            change = tree[j][0] + 1
            tree[j] = (change, change, start, tree[j][3])
            j //= 2
            while j:
                pull(j)
                j //= 2
        _, peak, split, last = tree[1]
        loss = max(0, peak)
        following = ordered[r][1] if r < len(ordered) else 0
        rows.append((split, last, loss, value - following))
        bound += (value - following) * (r - loss)
    return bound, rows


def reward_certificate(points, e, t, requests):
    """Return optimum and earliest positive shortage witnesses."""
    bound, rows = _peak_rows(points, e, t, requests)
    return bound, [(r, x if loss else None, loss)
                   for r, (x, _, loss, _) in enumerate(rows, 1)]


def purchase_gains(points, e, t, requests, candidates):
    """Extra optimal reward for each candidate added separately."""
    _, rows = _peak_rows(points, e, t, requests)
    first, last, sums = [], [], [0]
    for x, y, loss, gap in rows:
        if loss:
            first.append(x)
            last.append(y)
            sums.append(sums[-1] + gap)
    gains = []
    for x, y in candidates:
        lo = bisect_left(first, e - y)
        hi = bisect_right(last, x + t)
        gains.append(sums[hi] - sums[lo] if lo < hi else 0)
    return gains


def verifies(points, e, t, requests, menus, rows):
    """Check a proposed optimum without running either optimization sweep.

    Inputs use integer coordinates. Omitted prefix rows contribute zero.
    """
    if len(menus) != len(requests):
        return False
    used = set()
    loss = 0
    for (start, w), menu in zip(requests, menus):
        if type(w) is not int or w < 0:
            return False
        if menu is None:
            loss += w
            continue
        intervals = []
        for j in menu:
            if type(j) is not int or not 0 <= j < len(points) or j in used:
                return False
            used.add(j)
            x, y = points[j]
            intervals.append((e-y, x+t))
        cursor = start
        for left, right in sorted(intervals):
            if left <= cursor:
                cursor = max(cursor, right+1)
        if cursor <= e+t:
            return False

    ordered = sorted(requests, key=lambda pair: -pair[1])
    seen = set()
    certified = 0
    for r, i, k in rows:
        if type(r) is not int or not 1 <= r <= len(ordered) or r in seen:
            return False
        seen.add(r)
        if type(k) is not int or k < 0:
            return False
        if not k:
            continue
        if type(i) is not int or i > e+t:
            return False
        demand = sum(s <= i for s, _ in ordered[:r])
        depth = sum(e-y <= i <= x+t for x, y in points)
        if depth + k > demand:
            return False
        following = ordered[r][1] if r < len(ordered) else 0
        certified += k * (ordered[r-1][1] - following)
    return certified == loss


def check(points, e, t, requests):
    menus = priority_pack(points, e, t, requests)
    used = set()
    for (s, _), menu in zip(requests, menus, strict=True):
        if menu is None:
            continue
        for j in menu:
            assert 0 <= j < len(points) and j not in used
            used.add(j)
        for i in range(s, e+t+1):
            assert any(e-points[j][1] <= i <= points[j][0]+t for j in menu)

    # Enumerate all purchase owners, ignoring the depth characterization.
    order = sorted(range(len(requests)), key=lambda j: -requests[j][1])
    got = best = 0
    ranks = [0] * len(order)
    for owners in product(order, repeat=len(points)):
        count = value = 0
        for p, j in enumerate(order):
            s, reward = requests[j]
            if all(any(owner == j and e-y <= i <= x+t
                       for owner, (x, y) in zip(owners, points))
                   for i in range(s, e+t+1)):
                count += 1
                value += reward
            ranks[p] = max(ranks[p], count)
        best = max(best, value)
    count = 0
    for p, j in enumerate(order):
        if menus[j] is not None:
            count += 1
            got += requests[j][1]
        assert count == ranks[p]
    bound, rows = reward_certificate(points, e, t, requests)
    assert (bound, rows) == _scan_certificate(points, e, t, requests)
    assert got == best == bound
    assert verifies(points, e, t, requests, menus, rows)
    weights = [requests[j][1] for j in order] + [0]
    sparse = [(r, i, k) for r, i, k in rows if k and weights[r-1] > weights[r]]
    assert verifies(points, e, t, requests, menus, sparse)
    if sparse:
        assert not verifies(points, e, t, requests, menus, sparse[1:])
    for r, split, loss in rows:
        assert r - loss == ranks[r - 1]
        assert (split is None) == (loss == 0)
        if split is not None:
            assert split <= e + t
            demand = sum(requests[j][0] <= split for j in order[:r])
            depth = sum(e - y <= split <= x + t for x, y in points)
            assert demand - depth == loss


if __name__ == "__main__":
    cases = 0
    for e, t in [(1, 0), (0, 1)]:
        for n in range(4):
            for points in combinations_with_replacement(
                    [(r-t, e-l) for l, r in [(-1, 0), (0, 1), (1, 1),
                                             (-1, 1), (1, 0)]], n):
                for d in range(4):
                    for requests in combinations_with_replacement(
                            list(product(range(-1, 3), [0, 1, 4])), d):
                        check(points, e, t, requests)
                        cases += 1
    # All priority permutations, including positive reward floors.
    for requests in product([(0, 2), (1, 5), (2, 3), (0, 5)], repeat=4):
        for floor in range(3):
            shifted = [(s, w - floor) for s, w in requests]
            check([(0, 2), (2, 1), (2, 0)], 2, 0, shifted)
            cases += 1
    # Tied requests may exchange the single menu.
    args = ([(1, 1)], 1, 0, [(0, 3), (0, 3)])
    witness = [(2, 0, 1)]
    for menus in ([[0], None], [None, [0]]):
        assert verifies(*args, menus, witness)
    assert not verifies(*args, [[0], [0]], [])
    assert not verifies(*args, [[], None], witness)
    assert not verifies(*args, [None, None], witness * 2)
    assert not verifies(*args, [None, None], [(2, 0, 2)])
    assert not verifies(*args, [None, None], [(2, 2, 2)])
    big = 10**50
    assert verifies([(big, big)], big, 0, [(0, big)], [[0]], [])
    assert priority_pack([(big, big)], big, 0,
                         [(big, 2), (0, big), (big+1, 0)]) == [None, [0], []]
    print(f"{cases} exhaustive instances and large-coordinate test passed")
