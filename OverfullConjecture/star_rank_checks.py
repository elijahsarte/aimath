"""Check cyclic clique certificates and compare with deletion on six vertices."""
from collections import Counter
from itertools import combinations

from star_layers_checks import bits, layers


def clique(n, depth):
    """Aggregate equal-size child bounds. Check every load in each cyclic orbit."""
    assert n >= 2 and depth >= 0
    if depth == 0:
        assert n <= 3
        rows = list(combinations(range(n), 2))
        value = 1
    else:
        width = min(n, 1 + (1 << depth))
        value = clique(width, depth - 1)
        rows = [tuple((i + j) % n for j in range(width)) for i in range(n)]
    loads = [0] * n
    for row in rows:
        assert len(set(row)) == len(row)
        for v in row:
            loads[v] += 1
    cap = max(loads)
    total = value * len(rows)
    assert (n - 2) * cap < total <= (n - 1) * cap
    return n - 1


def shortest_uniform(n, width):
    """Minimum number of equal-width rows, allowing repeated supports."""
    assert 2 <= width <= n < 2 * width
    # Every schedule has peak load at least ceil(count * width / n).
    # Consecutive chunks of one periodic stream attain this simultaneously.
    for count in range(1, n + 1):
        cap = (count * width + n - 1) // n
        if count * (width - 1) > (n - 2) * cap:
            return count
    raise AssertionError("full cyclic orbit should suffice")


def check_schedules():
    # Exhaust all lists up to the first success on small instances.
    from itertools import combinations_with_replacement

    for n in range(2, 7):
        for width in range(n // 2 + 1, n + 1):
            rows = list(combinations(range(n), width))
            for count in range(1, n + 1):
                if any(count * (width - 1) > (n - 2) * max(
                        Counter(v for row in pack for v in row).values())
                       for pack in combinations_with_replacement(rows, count)):
                    assert count == shortest_uniform(n, width)
                    break
            else:
                raise AssertionError((n, width))

    total = reduced = 0
    for n in range(4, 514):
        width = 1 + (1 << ((n - 2).bit_length() - 1))
        count = shortest_uniform(n, width)
        loads = Counter()
        for start in range(0, count * width, width):
            row = {(start + j) % n for j in range(width)}
            assert len(row) == width
            loads.update(row)
        assert len(loads) == n
        assert max(loads.values()) - min(loads.values()) <= 1
        assert count * (width - 1) > (n - 2) * max(loads.values())
        if n == 2 * width - 1:
            assert count == n
        total += n
        reduced += count
    print(f"Top-level rows for orders 4..513: {total} -> {reduced}")


def check_spectrum(limit=513, depth=10):
    """Optimize over every child size independently of the closed formula."""
    # Disjoint triangles and a final pair attain the rank-zero density bound.
    previous = [2 * (n // 3) + int(n % 3 == 2) for n in range(limit + 1)]
    gaps = 0
    for k in range(1, depth + 1):
        current = [0, 0]
        best = 2
        for n in range(2, limit + 1):
            # Mixed children cannot beat the densest available child.
            if previous[n] * best > previous[best] * n:
                best = n
            value = (n * previous[best] + best - 1) // best
            current.append(value)
            width = min(n, 1 + (1 << k))
            assert previous[width] == width - 1
            assert value == n - n // width
            assert (value - 1) * width < n * previous[width] <= value * width
            r = 1 << k
            assert (value - 1) * (r + 1) < n * r
            assert value == n - 1 or value * (r + 1) >= n * r
            gaps += value < n * (2 * r) // (2 * r + 1)
        previous = current
    print(f"Checked {depth * (limit - 1)} positive-rank optima, "
          f"{gaps} strictly below the density bound")


def check_loads(limit=65, depth=6):
    """Compare minimum caps with unbounded packing of all child sizes."""
    previous = [2 * n // 3 for n in range(limit + 1)]
    cases = mixed = 0
    for k in range(1, depth + 1):
        current = [0, 0]
        r = 1 << k
        for n in range(2, limit + 1):
            # Weight is support size. Consecutive cyclic chunks realize
            # any list of weights <= n with perfectly balanced loads.
            best = [0]
            for budget in range(1, n * (r + 1) + 1):
                best.append(max(best[budget - t] + previous[t]
                                for t in range(1, min(budget, n) + 1)))
            current.append(max((best[n*d] + d - 1) // d for d in range(1, r + 2)))
            for q in range(current[n]):
                gap = n*r - q*(r + 1)
                d = (r + gap) // gap
                assert d == next(c for c in range(1, r + 2) if best[n*c] > q*c)
                total = q*d + 1
                full, tail = divmod(total, min(n - 1, r))
                widths = [min(n, r + 1)] * full
                if tail:
                    widths.append(tail + 1)
                loads = Counter()
                start = 0
                for width in widths:
                    row = {(start + j) % n for j in range(width)}
                    assert len(row) == width and previous[width] == width - 1
                    loads.update(row)
                    start += width
                assert max(loads.values()) == d
                assert sum(previous[t] for t in widths) == total
                mixed += len(set(widths)) > 1
                cases += 1
        previous = current
    print(f"Checked {cases} minimum caps including {mixed} mixed constructions")


def check_row_budgets():
    """Compare the three bounds with bounded knapsack and realize the optimum."""
    cases = strict = 0
    for r in (2, 4, 8, 16):
        for n in range(2, 41):
            h, t = divmod(n - 1, r + 1)
            best = [0] * (8*n + 1)
            for m in range(1, 10):
                best = [max(best[s-w] + w*r // (r+1)
                            for w in range(min(n, s) + 1))
                        for s in range(len(best))]
                for d in range(1, 9):
                    slots = n*d
                    density = slots*r // (r+1)
                    middle = (t*slots + (r-t)*h*m) // (t+1)
                    capacity = m*(r*h+t)
                    b = min(density, middle, capacity)
                    assert b == best[slots]
                    strict += middle < min(density, capacity)
                    cases += 1

                    # Distribute full blocks before partial ones, as in Lean.
                    f = min(slots-b, h*m)
                    partial = min(slots-b-f, m)
                    remaining = b
                    loads = Counter()
                    start = 0
                    for _ in range(m):
                        i, j = min(h, f), min(1, partial)
                        v = min(remaining, r*i+t*j)
                        width = v+i+j
                        row = {(start+x) % n for x in range(width)}
                        assert len(row) == width and v <= width*r // (r+1)
                        loads.update(row)
                        start += width
                        remaining -= v
                        f -= i
                        partial -= j
                    assert remaining == 0 and max(loads.values(), default=0) <= d
    print(f"Checked {cases} row budgets, middle bound strictly active in {strict}")


def spectrum_value(w, r):
    # For v > 0 the strict test is (v-1)(r+1) < wr.
    return min(max(0, w-1), (w*r+r)//(r+1))


def closed_value(n, r, m, slots):
    """Exact positive-rank optimum from the slopes of the allowance curve."""
    peak = spectrum_value(n, r)
    first = min(peak, 2*r)
    best = min(m*peak, first*slots//(first+1))
    if peak <= 2*r:
        return best
    q, tail = divmod(peak, r)
    # The last rising segment starts at allowance q-1 with value q*r.
    intercept = q*r - tail*(q-1)
    return min(best, r*(slots+m)//(r+1),
               (tail*slots + intercept*m)//(tail+1))


def check_closed_value():
    """Compare every slot budget with a DP using the raw strict row test."""
    cases = 0
    for r in (1, 2, 3, 4, 8, 16):
        for n in range(2, 43):
            rows = [(w, max(v for v in range(w)
                            if (v-1)*(r+1) < w*r)) for w in range(1, n+1)]
            best = [0]*(6*n+3)
            for m in range(7):
                for s, value in enumerate(best):
                    assert closed_value(n, r, m, s) == value, (n, r, m, s)
                    cases += 1
                if m < 6:
                    best = [max([old] + [best[s-w]+v for w, v in rows if w <= s])
                            for s, old in enumerate(best)]
    print(f"Checked {cases} closed-form clique budgets")


def balanced_value(n, r, m, slots):
    """Optimize by equalizing overhead allowances across m rows."""
    peak = spectrum_value(n, r)

    def gain(e):
        return min(peak, r*(e+1)) if e else 0

    def capacity(z):
        e, extra = divmod(z, m)
        return (m-extra)*gain(e) + extra*gain(e+1)

    # First crossing of the rising capacity and falling slot budget.
    lo, hi = 0, slots
    while lo < hi:
        mid = (lo+hi)//2
        if capacity(mid) >= slots-mid:
            hi = mid
        else:
            lo = mid+1
    return max(slots-lo, capacity(lo-1) if lo else 0)


def check_exact_budgets():
    assert spectrum_value(10, 2) == 7 < 10*4//5
    cases = gaps = 0
    for n in range(2, 41):
        for k in range(1, 5):
            r = 1 << k
            best = [0]*(8*n+1)
            values = [spectrum_value(w, r) for w in range(n+1)]
            h, t = divmod(n-1, 2*r+1)
            for m in range(1, 10):
                best = [max(best[s-w]+values[w] for w in range(min(n, s)+1))
                        for s in range(len(best))]
                for d in range(1, 9):
                    s = n*d
                    relaxed = min(s*2*r//(2*r+1), m*(2*r*h+t),
                                  (t*s+(2*r-t)*h*m)//(t+1))
                    assert balanced_value(n, r, m, s) == best[s] <= relaxed
                    gaps += best[s] < relaxed
                    cases += 1
    print(f"Checked {cases} exact clique budgets, {gaps} strict relaxation gaps")


def check_prefixes():
    from itertools import product

    for n in range(2, 8):
        for widths in product(range(n+1), repeat=5):
            loads = [0]*n
            start = 0
            for w in widths:
                row = {(start+t) % n for t in range(w)}
                assert len(row) == w
                for i in row:
                    loads[i] += 1
                start += w
                laps, cursor = divmod(start, n)
                assert loads == [laps + (i < cursor) for i in range(n)]


def run():
    check_closed_value()
    check_exact_budgets()
    check_prefixes()
    check_row_budgets()
    check_loads()
    check_spectrum()
    check_schedules()
    for n in range(2, 514):
        depth = max(0, (n - 2).bit_length() - 1)
        assert clique(n, depth) == n - 1
        if depth:
            assert n > 1 + (1 << depth)

    pairs = tuple(a | b for a, b in combinations(bits(63), 2))
    fives = [frozenset(e for e in pairs if not e & u) for u in bits(63)]
    covers = sorted(range(64), key=int.bit_count)
    stats = Counter()
    for mask in range(1 << len(pairs)):
        edges = tuple(e for i, e in enumerate(pairs) if mask >> i & 1)
        exact = next(s.bit_count() for s in covers if all(s & e for e in edges))
        base, one, *_ = layers(63, edges)
        if any(five.issubset(edges) for five in fives):
            one = max(one, clique(5, 1))
        two = clique(6, 2) if edges == pairs else one
        assert base <= one <= two == exact
        stats[(base, one, two).index(exact)] += 1
    assert stats == {0: 31069, 1: 1698, 2: 1}
    print(stats)


if __name__ == "__main__":
    run()
