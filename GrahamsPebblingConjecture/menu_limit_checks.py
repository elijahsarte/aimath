"""First failing reserve total for each menu size, in linear time per row."""
from itertools import product

from menu_checks import minimum_menu
from ray_checks import compile_rays, evaluate, exhaustive
from reserve_checks import first_failure


def menu_limits(groups, k, p, loss):
    """Yield (choice count, first failure) until saturation, including zero."""
    if min(p, loss) < 0:
        raise ValueError("negative demand")
    points = [(x-p, y-loss) for x, y in reversed(evaluate(groups, k))
              if x >= p and y >= loss]
    starts = [0] + [x+1 for x, _ in points]
    prev = starts
    yield 0, 0
    for h in range(1, len(starts)):
        row = []
        j = 0
        for i, s in enumerate(starts):
            # Left of the crossing, the continuation is the bottleneck.
            while j < len(points) and prev[j+1] <= s + points[j][1] + 1:
                j += 1
            best = max(prev[i], prev[j])
            if j < len(points):
                best = max(best, s + points[j][1] + 1)
            row.append(best)
        if row == prev:
            break
        yield h, row[0]
        prev = row


def brute_limits(table, p, loss):
    """Quadratic transition over all attainable sent totals, no pruning."""
    points = [(x-p, y-loss) for x, y in table.items() if x >= p and y >= loss]
    prev = {s: s for s in [0] + [x+1 for x, _ in points]}
    yield 0
    for _ in points:
        prev = {s: max([s] + [min(s+y+1, prev[x+1]) for x, y in points if x >= s])
                for s in prev}
        yield prev[0]


if __name__ == "__main__":
    donors = [((), 1), ((4,), 1), ((9,), 2), ((3, 11), 1)]
    count = 0
    for size in range(4):
        for ds in product(donors, repeat=size):
            groups = compile_rays(ds)
            for k in range(3):
                table = exhaustive(ds, k)
                for p, loss in product((0, 4, 13), (0, 9, 23)):
                    args = groups, k, p, loss
                    rows = list(menu_limits(*args))
                    oracle = list(brute_limits(table, p, loss))
                    for h, limit in rows:
                        assert limit == oracle[h]
                        if limit:
                            assert len(minimum_menu(*args, limit-1)[0]) <= h
                        bad = minimum_menu(*args, limit)
                        assert bad is None or len(bad[0]) > h
                        count += 1
                    assert rows[-1][1] == first_failure(*args)[0] == oracle[-1]
    huge = 10**100
    assert list(menu_limits({1: [(0, 0)]}, huge, 0, 0)) == [(0, 0), (1, huge+1)]
    print(f"Verified {count} menu limits and a 101-digit budget")
