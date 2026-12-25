"""Exact additive nonnegative integer model for ToggleEnvelope.md."""

from itertools import combinations, product

from toggle_envelope import cap


def rows(j, cut, w, b):
    for a in range(w + 1):
        for d in range(max(0, 4 - a), b + 1):
            r = a + d
            yield (a, d, (r - 2)*cut + r - 2*a*d,
                   min(2*r + 2*j - 2, 2*j - (a - 1)*cut + a*a))


def intervals(j, cut, w, b):
    """Yield (inside total, first outside total, last outside total)."""
    if w + b < 4:
        raise ValueError("No eligible subsets, so totals are unbounded")
    constraints = list(rows(j, cut, w, b))
    limit = constraints[-1][3]
    for inside in range((limit if w else min(limit, 0)) + 1):
        q, r = divmod(inside, w or 1)
        lo, hi = 0, limit - inside if b else 0
        for a, d, lower, upper in constraints:
            lower -= a*q + max(0, r + a - w)
            upper -= a*q + min(a, r)
            if d:
                lo = max(lo, lower - (b-d)*(-lower // d))
                hi = min(hi, upper + (b-d)*(upper // d))
            elif lower > 0 or upper < 0:
                break
            if lo > hi:
                break
        else:
            yield inside, lo, hi


def additive_cap(j, w, b):
    hi = cap(j, w, b)
    if hi is None:
        return None
    lo = -1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if next(intervals(j, mid, w, b), None) is None:
            hi = mid - 1
        else:
            lo = mid
    return lo


def compositions(n, budget):
    if not n:
        yield ()
        return
    for x in range(budget + 1):
        for tail in compositions(n - 1, budget - x):
            yield (x,) + tail


def brute(j, cut, w, b):
    """Enumerate labelled assignments and actual index subsets."""
    n = w + b
    tests = []
    for size in range(n, 3, -1):
        for indices in combinations(range(n), size):
            a = sum(i < w for i in indices)
            tests.append((indices, (size-2)*cut + size - 2*a*(size-a),
                          2*size + 2*j - 2, 2*j + a*a - (a-1)*cut))
    result = set()
    for xs in compositions(n, min(tests[0][2:])):
        for indices, lower, general, shore in tests:
            value = sum(xs[i] for i in indices)
            if value < lower or value > general or value > shore:
                break
        else:
            result.add((sum(xs[:w]), sum(xs[w:])))
    return result


if __name__ == "__main__":
    cases = 0
    for n, j, cut in product((4, 5), (1, 2), range(4)):
        for w in range(n + 1):
            args = j, cut, w, n-w
            totals = {(x, y) for x, lo, hi in intervals(*args)
                      for y in range(lo, hi+1)}
            assert totals == brute(*args), args
            cases += 1
    print(f"Matched all feasible total pairs in {cases} labelled searches.")
    for m in range(7, 51):
        assert cap(2*m, m, m) >= 3
        assert additive_cap(2*m, m, m) == 2
        assert any(x == 3*m-4 and lo <= x <= hi
                   for x, lo, hi in intervals(2*m, 2, m, m))
    print("Verified the sharp cap and construction for 7 <= m <= 50.")

    # Constant rational assignment 32/7 on both sides.
    assert all(7*l <= 32*(a+d) <= 7*u
               for a, d, l, u in rows(25, 5, 7, 7))
    assert additive_cap(25, 7, 7) == 4
    print("Verified fractional feasibility and integer failure at C = 5.")
