"""Exact peak-speed jump horizons for arbitrary pooled thresholds."""
from bisect import bisect_left
from itertools import product

from ray_checks import compile_rays, exhaustive, stabilization


def horizon(groups, k, sent, loss):
    """Last feasible jump, -1 if infeasible, None if unbounded.

    Use the slope groups in prune order returned by compile_rays.
    """
    if min(k, sent, loss) < 0:
        raise ValueError("negative budget or threshold")
    top = max(groups)
    last = -1
    for d, points in groups.items():
        # The smaller slack switches from increasing to decreasing here.
        i = bisect_left(points, loss - sent, key=lambda xy: xy[1] - xy[0])
        slack = d*k + max(min(p - sent, l - loss)
                          for p, l in points[max(0, i-1):i+1])
        if slack < 0:
            continue
        if d == top:
            return None
        last = max(last, slack // (top - d))
    return last


if __name__ == "__main__":
    profiles = [((), 1), ((7,), 1), ((2, 13), 2), ((11, 3), 1)]
    checked = 0
    for n in range(3):
        for donors in product(profiles, repeat=n):
            groups = compile_rays(donors)
            cutoff, top, _ = stabilization(groups)
            tables = [exhaustive(donors, j) for j in range(cutoff + 4)]
            for k in range(cutoff + 2):
                # Independent oracle: at each sent threshold take the
                # largest loss over every qualifying exact allocation.
                for p in range(max(tables[k]) + 2):
                    ceilings = [
                        max((v for q, v in table.items() if q >= p + top*r),
                            default=-1) - top*r
                        for r, table in enumerate(tables[k:])]
                    for l in range(max(tables[k].values()) + 2):
                        answer = horizon(groups, k, p, l)
                        for r, ceiling in enumerate(ceilings):
                            assert (answer is None or r <= answer) == (l <= ceiling), (
                                donors, k, p, l, r, answer, ceiling)
                        assert answer is None or answer < max(0, cutoff - k)
                        checked += 1

    huge = 10**100
    groups = compile_rays([((2*huge + 3,), 1)])
    assert horizon(groups, huge, 1, 4*huge + 5) == 0
    assert horizon(groups, huge, 1, 4*huge + 4) is None
    # A deep interior point can still have a very long finite horizon.
    groups = compile_rays([((6*huge,), 1)])
    assert horizon(groups, huge, 1, 6*huge + 2) == huge
    print(f"Verified {checked} threshold queries and 101-digit boundary cases")
