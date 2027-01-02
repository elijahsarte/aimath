"""Fourier--Motzkin check of all real two-coordinate affine centers."""
from fractions import Fraction as Q

from mirrored_shift import comparisons, geometry, rows_from_reflection
from sample_center import THRESHOLD, samples


def data(rows, bounds, target):
    out = []
    for i, ((point, row), (c, width, y)) in enumerate(zip(rows, bounds)):
        margin = max((c0 - target) * w * w / 8
                     for c0, w, _ in (bounds[i - 1], bounds[i]))
        value = max(v - m * (target - THRESHOLD) for v, m in row)
        x, _ = geometry(*point)[0]
        out.append((x, y, target + margin - value))
    return out


def upper_hull(lines):
    by_slope = {}
    for slope, intercept in lines:
        by_slope[slope] = max(intercept, by_slope.get(slope, intercept))
    hull = []
    for slope, intercept in sorted(by_slope.items()):
        start = None
        while hull:
            m, b, _ = hull[-1]
            start = (b - intercept) / (slope - m)
            if len(hull) == 1 or start > hull[-1][2]:
                break
            hull.pop()
        if not hull:
            start = None
        hull.append((slope, intercept, start))
    return hull


def hull_value(hull, x):
    active = hull[0]
    for line in hull[1:]:
        if line[2] > x:
            break
        active = line
    return active[0] * x + active[1]


def feasible(rows, bounds, target):
    constraints = data(rows, bounds, target)
    low, high = Q(-1), Q(1)
    positive = []
    negative = []
    for x, y, need in constraints:
        if x > 0:
            positive.append((x, y, need))
        elif x < 0:
            negative.append((x, y, need))
        elif y > 0:
            low = max(low, need / y)
        elif y < 0:
            high = min(high, need / y)
        elif need > 0:
            return None
    if low > high:
        return None
    if not positive:
        alpha = (low + high) / 2
        beta = min((need - alpha * y) / x for x, y, need in negative) - 1
        return alpha, beta
    if not negative:
        alpha = (low + high) / 2
        beta = max((need - alpha * y) / x for x, y, need in positive) + 1
        return alpha, beta

    # Fourier--Motzkin elimination, accelerated by exact upper hulls.
    lower_hull = upper_hull([(-y / x, need / x) for x, y, need in positive])
    neg_upper_hull = upper_hull([(y / x, -need / x)
                                 for x, y, need in negative])
    candidates = {low, high}
    for _, _, start in lower_hull[1:] + neg_upper_hull[1:]:
        if start is not None and low <= start <= high:
            candidates.add(start)
    alpha = min(candidates,
                key=lambda a: hull_value(lower_hull, a)
                + hull_value(neg_upper_hull, a))
    if hull_value(lower_hull, alpha) + hull_value(neg_upper_hull, alpha) > 0:
        return None
    beta_low, beta_high = None, None
    for x, y, need in constraints:
        residual = need - alpha * y
        if x > 0:
            bound = residual / x
            beta_low = bound if beta_low is None else max(beta_low, bound)
        elif x < 0:
            bound = residual / x
            beta_high = bound if beta_high is None else min(beta_high, bound)
    if beta_low is None:
        beta = beta_high if beta_high is not None else Q(0)
    elif beta_high is None:
        beta = beta_low
    elif beta_low <= beta_high:
        beta = (beta_low + beta_high) / 2
    else:
        return None
    return alpha, beta


def valid(rows, bounds, target, center):
    alpha, beta = center
    adjusted = []
    for (point, row), (_, _, y) in zip(rows, bounds):
        x, _ = geometry(*point)[0]
        adjusted.append(max(v - m * (target - THRESHOLD) for v, m in row)
                        + beta * x + alpha * y)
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
    ceiling = Q(449, 1000)
    assert all(m >= 0 for _, row in rows for _, m in row)
    assert all(width * width <= 8 and c > ceiling
               for c, width, _ in bounds)
    # For t <= ceiling, each margin candidate
    # t + (c-t) width^2/8 is nondecreasing because width^2 <= 8.
    # The sample value max(v-m*(t-THRESHOLD)) is nonincreasing since
    # every m >= 0. Thus every right-hand side in `data` is
    # nondecreasing, and feasibility is downward closed in t.
    lo, hi = 448602128870, 448602140000
    assert feasible(rows, bounds, Q(lo, 10**12)) is not None
    while feasible(rows, bounds, Q(hi, 10**12)) is not None:
        lo, hi = hi, min(449000000000, hi + 10 * (hi - lo))
        assert lo != hi, "affine center remains feasible at the .449 ceiling"
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if feasible(rows, bounds, Q(mid, 10**12)) is None:
            hi = mid
        else:
            lo = mid
    target = Q(lo, 10**12)
    center = feasible(rows, bounds, target)
    assert center is not None and valid(rows, bounds, target, center)
    assert feasible(rows, bounds, Q(hi, 10**12)) is None
    print(len(rows), target, center[0], center[1], flush=True)


if __name__ == "__main__":
    run()
