"""Exact rational search for a two-coordinate reflected sample center."""
from fractions import Fraction as Q

from mirrored_shift import comparisons, geometry, rows_from_reflection
from sample_center import THRESHOLD, samples


def feasible(rows, bounds, horizontal, target):
    low, high = Q(-1), Q(1)
    for i, ((_, row), (c, width, y)) in enumerate(zip(rows, bounds)):
        margin = max((c0 - target) * w * w / 8
                     for c0, w, _ in (bounds[i - 1], bounds[i]))
        value = max(v - m * (target - THRESHOLD) for v, m in row)
        x, _ = geometry(*rows[i][0])[0]
        need = target + margin - value - horizontal * x
        if y > 0:
            low = max(low, need / y)
        elif y < 0:
            high = min(high, need / y)
        elif need > 0:
            return None
    return (low + high) / 2 if low <= high else None


def valid(rows, bounds, horizontal, target, vertical):
    adjusted = []
    for (point, row), (_, _, y) in zip(rows, bounds):
        x, _ = geometry(*point)[0]
        adjusted.append(max(v - m * (target - THRESHOLD) for v, m in row)
                        + horizontal * x + vertical * y)
    for i, (c, width, _) in enumerate(bounds):
        a, b = (2 * (adjusted[j % len(rows)] - target) / (c - target)
                for j in (i, i + 1))
        if min(a, b) < 0:
            return False
        if max(a, b) >= 2:
            continue
        a, b = (x * (1 + x / 24 + 3 * x * x / 640) ** 2 for x in (a, b))
        if max(0, width * width - a - b) ** 2 > 4 * a * b:
            return False
    return True


def run():
    rows = rows_from_reflection(samples())
    bounds = comparisons(rows)
    base = Q(44860212887, 10**11)
    best = (base, Q(0), feasible(rows, bounds, Q(0), base))
    horizontal_grid = set(Q(j, 1000) for j in range(-20, 21))
    horizontal_grid.update(Q(j, 100) for j in range(-20, 21))
    for horizontal in sorted(horizontal_grid):
        lo, hi = 448602128870, 448602140000
        if feasible(rows, bounds, horizontal, Q(lo, 10**12)) is None:
            continue
        ceiling = 449000000000
        while feasible(rows, bounds, horizontal, Q(hi, 10**12)) is not None:
            lo, hi = hi, min(ceiling, hi + 10 * (hi - lo))
            if lo == hi:
                raise AssertionError("center remains feasible at the search ceiling")
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            t = Q(mid, 10**12)
            if feasible(rows, bounds, horizontal, t) is None:
                hi = mid
            else:
                lo = mid
        target = Q(lo, 10**12)
        vertical = feasible(rows, bounds, horizontal, target)
        assert vertical is not None
        assert feasible(rows, bounds, horizontal, Q(hi, 10**12)) is None
        assert valid(rows, bounds, horizontal, target, vertical)
        if target > best[0]:
            best = (target, horizontal, vertical)
    assert valid(rows, bounds, best[1], best[0], best[2])
    print(len(rows), best[0], best[1], float(best[2]))


if __name__ == "__main__":
    run()
