"""Exact two-phase thresholds on rooted trees with heterogeneous chain fibers."""

from functools import cache
from itertools import product

from fiber_checks import clique_threshold
from layer_capacity_checks import quota_certificate, rooted_number


def tree_certificate(widths, source_width, parents, quota):
    """Return threshold and sharp output caps. Vertex i+1 has parent parents[i]."""
    if quota < 1:
        raise ValueError("positive quota required")
    n = len(parents) + 1
    height = [0] * n
    heavy = [None] * n
    for i in range(n - 1, 0, -1):
        p = parents[i - 1]
        if not 0 <= p < i:
            raise ValueError("parents must precede children")
        if height[i] + 1 > height[p]:
            height[p], heavy[p] = height[i] + 1, i

    @cache
    def cost(x):
        return rooted_number(widths, x + 1, source_width) - 1

    def gain(h, k):
        return cost(((k + 1) << h) - 1) - cost((1 << h) - 1)

    failure = n * cost(0) + sum(gain(h, 1) for h in height[1:])
    failure += gain(height[0], quota - 1)

    # Each side branch can retain one unpaired unit at its subtree root.
    caps = [quota - 1] + [1] * (n - 1)
    for i, child in enumerate(heavy):
        if child is not None:
            caps[child] += 2 * caps[i]
            caps[i] = 0
    return failure + 1, tuple(caps)


def _best(lines, k):
    return max((a*k + b, r) for a, b, r in lines)


def _mixed_lines(fibers, parents):
    """Build the cost envelope at every vertex."""
    n = len(fibers)
    if n != len(parents) + 1:
        raise ValueError("need one fiber per vertex")
    children = [[] for _ in fibers]
    for i, p in enumerate(parents, 1):
        if not 0 <= p < i:
            raise ValueError("parents must precede children")
        children[p].append(i)

    # Each line (slope, intercept, recipient) bounds a strategy's cost from below.
    # The recipient is the local vertex or the child taking all surplus.
    lines = [[] for _ in fibers]

    for i in reversed(range(n)):
        widths, m = fibers[i]
        local = rooted_number(widths, 1, m) - 1
        side = {c: _best(lines[c], 1)[0] for c in children[i]}
        baseline = local + sum(side.values())
        slope = 1 << (len(widths) + 1)
        intercept = baseline - local + m - 2
        candidates = [(slope, intercept + slope, i)]
        for w in sorted(widths, reverse=True):
            slope //= 2
            intercept += w
            candidates.append((slope, intercept + slope, i))
        for c, value in side.items():
            candidates.extend((2*a, baseline - value + a + b, c)
                              for a, b, _ in lines[c])
        # Equal slopes never cross. Keep only the highest intercept.
        best = {}
        for a, b, r in candidates:
            best[a] = max(best.get(a, (b, r)), (b, r))
        lines[i] = [(a, b, r) for a, (b, r) in best.items()]

    return lines


def mixed_tail(fibers, parents):
    """Return first quota Q, slope S and offset B with threshold(q)=S*q+B for q>=Q."""
    start, slope, intercept = _tail_parameters(_mixed_lines(fibers, parents)[0])
    return start + 1, slope, intercept + 1 - slope


def _tail_parameters(root):
    slope, intercept, _ = max(root)
    # At budget k=q-1 the steepest line must dominate every competitor.
    start = max([0] + [(b - intercept + slope - a - 1) // (slope - a)
                       for a, b, _ in root if a < slope])
    return start, slope, intercept


def inverse_tail(fibers, parents):
    """Least M and period S with G(m+S)=G(m)+1 for every m >= M."""
    start, slope, offset = mixed_tail(fibers, parents)
    if start == 1:
        return max(0, offset), slope
    return mixed_certificate(fibers, parents, start - 1)[0], slope


def gain_extrema(fibers, parents, delta):
    """Return (gain, starting mass) for the minimum and maximum of G(n+delta)-G(n)."""
    if delta < 0:
        raise ValueError("nonnegative increment required")
    start, period, _ = mixed_tail(fibers, parents)
    last_zero = mixed_certificate(fibers, parents, 1)[0] - 1
    low = mixed_inverse(fibers, parents, delta)[0]
    minimum = (low, 0)
    if low > delta // period:
        minimum = (delta // period, mixed_certificate(fibers, parents, start)[0])
    high = mixed_inverse(fibers, parents, last_zero + delta)[0]
    return minimum, (high, last_zero)


def gain_span(fibers, parents, lower, delta, target):
    """First and last qualifying masses >= lower, possibly with gaps.

    Return None for no hits and (first, None) for unbounded hits.
    """
    if min(lower, delta, target) < 0:
        raise ValueError("nonnegative lower bound, increment and target required")
    lines = _mixed_lines(fibers, parents)[0]
    if target == 0:
        return lower, None
    r = target - 1

    def cost(i):
        return _best(lines, i)[0]

    k = max(0, min((lower - b + a - 1) // a for a, b, _ in lines))
    first = max(lower, cost(k+r) + 1 - delta)
    if first > cost(k):
        return None
    hi, slope, _ = _tail_parameters(lines)
    if r * slope < delta:
        return first, None
    # The first budget dominated by the steepest line already fails.
    while hi - k > 1:
        mid = (hi + k) // 2
        if cost(mid+r) < cost(mid) + delta:
            k = mid
        else:
            hi = mid
    return first, cost(k)


def first_miss(fibers, parents, lower, delta, target):
    """Least mass >= lower gaining less than target, or None if all pass."""
    if min(lower, delta, target) < 0:
        raise ValueError("nonnegative lower bound, increment and target required")
    lines = _mixed_lines(fibers, parents)[0]
    if target == 0:
        return None

    def cost(i):
        return _best(lines, i)[0]

    k = max(0, min((lower - b + a - 1) // a for a, b, _ in lines))
    if lower + delta <= cost(k + target - 1):
        return lower
    hi, slope, _ = _tail_parameters(lines)
    if target * slope <= delta:
        return None
    # Find the first failing boundary C(j)+1, including j=k.
    hi = max(k, hi)
    while k < hi:
        mid = (k + hi) // 2
        if cost(mid + target) <= cost(mid) + delta:
            k = mid + 1
        else:
            hi = mid
    return cost(k) + 1


def gain_count(fibers, parents, stop, delta, target):
    """Count 0 <= m < stop with G(m+delta)-G(m) >= target."""
    if min(stop, delta, target) < 0:
        raise ValueError("nonnegative range, increment and target required")
    lines = _mixed_lines(fibers, parents)[0]
    if not target or not stop:
        return stop
    # First integer budget of each active line, including ties on the right.
    hull = []
    for a, b, _ in sorted(lines):
        while hull:
            start, c, e = hull[-1]
            cross = (e - b + a - c - 1) // (a - c)
            if cross > start:
                break
            hull.pop()
        hull.append((cross if hull else 0, a, b))

    def prefix(end):
        """Sum C(k)+1 over k < end."""
        total = 0
        for start, a, b in reversed(hull):
            if start < end:
                total += (end-start) * (a*(start+end-1) + 2*(b+1)) // 2
                end = start
        return total

    def inverse(m):
        return max(0, min((m-b+a-1)//a for _, a, b in hull))

    last = inverse(stop-1)

    def total(r, length):
        # Positive excess forms a prefix by discrete convexity.
        lo, hi = 0, length
        while lo < hi:
            k = (lo+hi)//2
            if min(stop, _best(lines, k)[0]+1) + delta > _best(lines, k+r)[0]+1:
                lo = k+1
            else:
                hi = k
        end = lo
        cut = min(end, last)
        upper = prefix(cut) + (end-cut)*stop
        first = min(end, max(0, inverse(delta)-r))
        lower = prefix(end+r) - prefix(first+r) - (end-first)*delta
        return upper - lower

    return total(target-1, last+1) - total(target, last)


def mixed_certificate(fibers, parents, quota):
    """Optimize arbitrary (widths, source_width) fibers without iterating to quota."""
    if quota < 1:
        raise ValueError("need positive quota")
    lines = _mixed_lines(fibers, parents)
    return _certificate(lines, quota)


def _certificate(lines, quota):
    n = len(lines)
    caps = [quota - 1] + [1] * (n - 1)
    for i in range(n):
        _, recipient = _best(lines[i], caps[i])
        if recipient != i:
            caps[recipient] += 2 * caps[i]
            caps[i] = 0
    return _best(lines[0], quota - 1)[0] + 1, tuple(caps)


def mixed_inverse(fibers, parents, mass):
    """Return worst delivery, next threshold and caps for its obstruction."""
    if mass < 0:
        raise ValueError("nonnegative mass required")
    lines = _mixed_lines(fibers, parents)
    # The first line to reach mass determines the least feasible output cap.
    k = max(0, min((mass - b + a - 1) // a for a, b, _ in lines[0]))
    threshold, caps = _certificate(lines, k + 1)
    return k, threshold, caps


def _validate_tree(parents, stocks):
    if len(stocks) != len(parents) + 1 or any(x < 0 for x in stocks):
        raise ValueError("need one nonnegative stock per vertex")
    if any(not 0 <= p < i for i, p in enumerate(parents, 1)):
        raise ValueError("parents must precede children")


def deliveries(parents, stocks):
    """Compute the separate optimum for every root in two tree passes."""
    _validate_tree(parents, stocks)
    totals = list(stocks)
    for i in range(len(parents), 0, -1):
        totals[parents[i-1]] += totals[i] // 2
    for i, p in enumerate(parents, 1):
        # Remove i's message before sending back across the same edge.
        totals[i] += (totals[p] - totals[i] // 2) // 2
    return tuple(totals)


def collect_moves(parents, stocks, root):
    """Yield individual moves in postorder for one chosen target."""
    _validate_tree(parents, stocks)
    if not 0 <= root < len(stocks):
        raise ValueError("invalid root")
    edges = [[] for _ in stocks]
    for i, p in enumerate(parents, 1):
        edges[p].append(i)
        edges[i].append(p)
    order = [(root, None)]
    for i, prev in order:
        order.extend((j, i) for j in edges[i] if j != prev)
    piles = list(stocks)
    for i, p in reversed(order[1:]):
        for _ in range(piles[i] // 2):
            piles[i] -= 2
            piles[p] += 1
            yield i, p


def unrestricted(parents, root=0):
    edges = [(i, p) for i, p in enumerate(parents, 1)]
    edges += [(p, i) for i, p in edges]

    @cache
    def best(state):
        result = state[root]
        for i, j in edges:
            if state[i] >= 2:
                nxt = list(state)
                nxt[i] -= 2
                nxt[j] += 1
                result = max(result, best(tuple(nxt)))
        return result

    return best


def check_roots():
    cases = 0
    for n in range(1, 6):
        for parents in product(*(range(i) for i in range(1, n))):
            edges = {(i, p) for i, p in enumerate(parents, 1)}
            oracles = [unrestricted(parents, r) for r in range(n)]
            for stocks in product(range(4), repeat=n):
                for r, goal in enumerate(deliveries(parents, stocks)):
                    piles = list(stocks)
                    for i, j in collect_moves(parents, stocks, r):
                        assert (i, j) in edges or (j, i) in edges
                        assert piles[i] >= 2
                        piles[i] -= 2
                        piles[j] += 1
                        assert deliveries(parents, piles)[r] == goal
                    assert piles[r] == goal == oracles[r](stocks)
                    cases += 1
            for oracle in oracles:
                oracle.cache_clear()
    print(f"{cases} rooted move replays matched unrestricted search")


def check_inverse_tail():
    """Compare the last failure with the full inverse table on small trees."""
    types = [((), 1), ((), 8), ((13,), 1), ((9, 17), 2)]
    cases = 0
    for parents in [(), (0,), (0, 0), (0, 1)]:
        for fibers in product(types, repeat=len(parents) + 1):
            start, period = inverse_tail(fibers, parents)
            # Tabulate G from successive forward thresholds, independently
            # of both the line intersection and the inverse rounding rule.
            table = []
            k = 0
            while len(table) <= start + 3 * period:
                threshold = mixed_certificate(fibers, parents, k + 1)[0]
                table.extend([k] * (threshold - len(table)))
                k += 1
            failures = [m for m in range(len(table) - period)
                        if table[m + period] != table[m] + 1]
            assert max(failures, default=-1) + 1 == start
            for delta in range(2 * period + 1):
                gains = [b - a for a, b in zip(table, table[delta:])]
                for target in range(max(gains)+2):
                    hits = [i for i, g in enumerate(gains) if g >= target]
                    repeats = any(i >= start for i in hits)
                    for lower in {0, start // 2, start}:
                        miss = next((i for i in range(lower, len(gains))
                                     if gains[i] < target), None)
                        assert first_miss(fibers, parents, lower, delta, target) == miss
                        first = next((i for i in hits if i >= lower), None)
                        expected = None if first is None else (
                            first, None if repeats else hits[-1])
                        assert gain_span(fibers, parents, lower, delta, target) == expected
                for stop in (len(gains), len(gains)//2):
                    for target in range(max(gains)+2):
                        expected = sum(g >= target for g in gains[:stop])
                        assert gain_count(fibers, parents, stop, delta, target) == expected
                lower, upper = gain_extrema(fibers, parents, delta)
                assert gains[lower[1]] == lower[0] == min(gains)
                assert gains[upper[1]] == upper[0] == max(gains)
            mass = start + period * 10**100
            assert mixed_inverse(fibers, parents, mass)[0] == table[start] + 10**100
            cases += 1
    print(f"{cases} inverse periodicity boundaries passed")


def check_splits():
    """Full integer convolution oracle, including non-endpoint splits."""
    cases = 0
    for parents in [(0, 0, 1, 1, 2, 2), (0, 1, 2, 0, 4), (0, 0, 0, 0)]:
        children = [[] for _ in range(len(parents) + 1)]
        for i, p in enumerate(parents, 1):
            children[p].append(i)
        types = [((17, 24, 41), 3), ((), 1), ((60,), 4), ((2, 9), 2)]
        for shift in range(len(types)):
            fibers = [types[(i + shift) % len(types)] for i in range(len(children))]

            @cache
            def optimum(i, count, k):
                if count == 0:
                    widths, m = fibers[i]
                    return rooted_number(widths, k + 1, m) - 1
                c = children[i][count - 1]
                return max(optimum(i, count - 1, k - j)
                           + optimum(c, len(children[c]), 2*j + 1)
                           for j in range(k + 1))

            start, slope, offset = mixed_tail(fibers, parents)
            assert start <= optimum(0, len(children[0]), 0) + 1
            for q in {start, start + 1, 10**50}:
                assert mixed_certificate(fibers, parents, q)[0] == slope*q + offset
            if start > 1:
                assert optimum(0, len(children[0]), start - 2) + 1 > slope*(start - 1) + offset
            for q in range(1, 41):
                threshold, caps = mixed_certificate(fibers, parents, q)
                assert threshold == optimum(0, len(children[0]), q - 1) + 1
                assert (threshold == slope*q + offset) == (q >= start)
                outputs = list(caps)
                for i in reversed(range(1, len(outputs))):
                    outputs[parents[i - 1]] += outputs[i] // 2
                assert outputs[0] == q - 1
                assert threshold == 1 + sum(
                    rooted_number(ws, x + 1, m) - 1
                    for (ws, m), x in zip(fibers, caps))
                cases += 1
            optimum.cache_clear()
    print(f"{cases} mixed thresholds and allocations passed full split search")


def check():
    switch = [((10, 10), 1), ((), 1)]
    assert mixed_tail(switch, (0,)) == (5, 8, 3)
    assert mixed_certificate(switch, (0,), 4) == (37, (0, 7))
    assert mixed_certificate(switch, (0,), 5) == (43, (4, 1))
    for q in (4, 5, 10**100):
        threshold, caps = mixed_certificate(switch, (0,), q)
        assert mixed_inverse(switch, (0,), threshold - 1) == (q - 1, threshold, caps)
        assert mixed_inverse(switch, (0,), threshold)[0] == q
    checks = states = 0
    for n in range(1, 5):
        for parents in product(*(range(i) for i in range(1, n))):
            depth = [0]
            for p in parents:
                depth.append(depth[p] + 1)
            best = unrestricted(parents)
            for q in range(1, 4):
                # A single pile outside this box already wins by direct play.
                box = product(*(range(q << d) for d in depth))
                losing = [x for x in box if best(x) < q]
                types = [((), 2), ((5,), 1), ((1, 9), 3), ((9, 1), 2)]
                tables = {f: [rooted_number(f[0], i+1, f[1])-1
                              for i in range(q << max(depth))] for f in types}
                for fibers in product(types[:3], repeat=n):
                    threshold, caps = mixed_certificate(fibers, parents, q)
                    assert mixed_inverse(fibers, parents, threshold - 1) == (q - 1, threshold, caps)
                    assert mixed_inverse(fibers, parents, threshold)[0] == q
                    costs = [tables[f] for f in fibers]
                    assert threshold == 1 + max(
                        sum(row[i] for row, i in zip(costs, x)) for x in losing)
                    assert best(caps) == q - 1
                    assert sum(row[i] for row, i in zip(costs, caps)) == threshold - 1
                    checks += 1
                for widths, m in types:
                    threshold, caps = tree_certificate(widths, m, parents, q)
                    assert mixed_certificate([(widths, m)]*n, parents, q)[0] == threshold
                    costs = tables[widths, m]
                    assert threshold == 1 + max(sum(costs[i] for i in x) for x in losing)
                    assert best(caps) == q - 1
                    rows = [quota_certificate(widths, i+1, m)[1] for i in caps]
                    assert sum(sum(row) for fiber in rows for row in fiber) == threshold-1
                    if not any(parents):
                        assert threshold == clique_threshold(widths, m, n, q)
                    checks += 1
            states += best.cache_info().currsize
            best.cache_clear()
    print(f"{checks} tree thresholds and witnesses passed across {states} move states")


if __name__ == "__main__":
    huge = 10**100
    wide = [((2*huge+2,), 1)]
    assert gain_span(wide, (), 0, 3, 2) == (2*huge+3, 4*huge+1)
    assert gain_span(wide, (), 4*huge+2, 3, 2) is None
    # Single source of width one has G(m) = floor(m/2).
    assert gain_count([((), 1)], (), huge, huge+1, huge//2+1) == huge//2
    check_inverse_tail()
    check_roots()
    check()
    check_splits()
