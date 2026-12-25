"""All feasible integer jumps for independently growing pooled demands."""
from itertools import product

from horizon_checks import horizon
from ray_checks import compile_rays, exhaustive


def windows(groups, k, sent, loss, u, v):
    """Return disjoint inclusive intervals in order, with None for infinity."""
    if min(k, sent, loss, u, v) < 0:
        raise ValueError("negative budget, threshold or rate")
    pieces = []
    for d, points in groups.items():
        for x, y in points:
            lo, hi = 0, None
            for slack, rate in ((x+d*k-sent, u), (y+d*k-loss, v)):
                if d > rate:
                    lo = max(lo, -(slack // (d-rate)))
                elif d < rate:
                    end = slack // (rate-d)
                    hi = end if hi is None else min(end, hi)
                elif slack < 0:
                    break
            else:
                if hi is None or lo <= hi:
                    pieces.append((lo, hi))

    merged = []
    for lo, hi in sorted(pieces, key=lambda pair: pair[0]):
        if merged and lo <= merged[-1][1] + 1:
            start, end = merged.pop()
            lo, hi = start, None if hi is None else max(end, hi)
        merged.append((lo, hi))
        if hi is None:
            break
    return tuple(merged)


if __name__ == "__main__":
    checked = 0
    for donors in ([], [((8,), 1)], [((3, 11), 2)], [((7,), 1), ((9,), 2)]):
        donors = tuple(donors)
        groups = compile_rays(donors)
        top = max(groups)
        for k in (0, 2):
            initial = exhaustive(donors, k)
            # Beyond every absolute initial slack, each comparison is stable.
            bound = 1 + max(16, max(initial), max(initial.values()))
            tables = [exhaustive(donors, k+r) for r in range(bound+1)]
            rates = sorted({0, 1, 2, 3, top, top+1})
            for p, l, u, v in product(range(0, 17, 2), range(17), rates, rates):
                answer = windows(groups, k, p, l, u, v)
                for r, table in enumerate(tables):
                    expected = any(x >= p+u*r and y >= l+v*r for x, y in table.items())
                    assert expected == any(a <= r and (b is None or r <= b)
                                           for a, b in answer), (donors, k, p, l, u, v, r)
                assert all(a <= bound and (b is None or b < bound) for a, b in answer)
                if u == v == top:
                    last = horizon(groups, k, p, l)
                    assert answer == (() if last == -1 else ((0, last),))
                checked += 1

    n = 10**100
    assert windows(compile_rays([((n+3,), 1)]), 0, 1, n+5, 1, 3) == (
        (0, 0), (n+1, None))
    print(f"Verified {checked} paths and a 101-digit gap")
