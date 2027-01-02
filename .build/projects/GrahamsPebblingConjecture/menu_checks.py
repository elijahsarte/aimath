"""Minimum preselected capacity menu for a split reserve."""
from itertools import combinations, product

from ray_checks import compile_rays, evaluate, exhaustive
from reserve_checks import first_failure


def minimum_menu(groups, k, p, loss, n):
    """Return (capacity points, incompatible splits), or None if infeasible."""
    if min(p, loss, n) < 0:
        raise ValueError("negative demand or reserve")
    menu, splits = [], []
    i = 0
    # Reverse Pareto order has increasing sent and decreasing loss.
    points = reversed(evaluate(groups, k))
    point = next(points, None)
    while i <= n:
        best = None
        while point and point[1] >= loss + n - i:
            best = point
            point = next(points, None)
        if best is None or best[0] < p + i:
            return None
        menu.append(best)
        splits.append(i)
        i = best[0] - p + 1
    return menu, splits


def check(table, p, loss, n, result):
    # Use all exhaustive sent totals, including dominated points.
    masks = {}
    for x, y in table.items():
        masks[x, y] = sum(1 << i for i in range(n + 1)
                          if p + i <= x and loss + n - i <= y)
    full = (1 << (n + 1)) - 1

    def union(points):
        covered = 0
        for point in points:
            covered |= masks[point]
        return covered

    if result is None:
        assert union(masks) != full
        return
    menu, splits = result
    assert union(menu) == full
    assert len(menu) == len(set(splits)) == len(splits)
    assert all(0 <= i <= n for i in splits)
    witness = sum(1 << i for i in splits)
    assert all((mask & witness).bit_count() <= 1 for mask in masks.values())
    assert all(union(sub) != full for sub in combinations(masks, len(menu) - 1))


if __name__ == "__main__":
    donors = [((), 1), ((4,), 1), ((7,), 2), ((2, 9), 1)]
    count = 0
    for size in range(3):
        for ds in product(donors, repeat=size):
            groups = compile_rays(ds)
            for k in range(3):
                table = exhaustive(ds, k)
                for p, loss in product((0, 2, 7), (0, 5, 12)):
                    limit = first_failure(groups, k, p, loss)[0]
                    for n in range(limit + 2):
                        check(table, p, loss, n, minimum_menu(groups, k, p, loss, n))
                        count += 1

    for d in range(1, 65):
        groups = compile_rays([((4,), 1)] * d)
        menu, splits = minimum_menu(groups, 0, d, 4*d, 2*d-1)
        assert len(menu) == d+1
        assert splits == [0, *range(1, 2*d, 2)]
        assert minimum_menu(groups, 0, d, 4*d, 2*d) is None
    print(f"Verified {count} reserve instances and 64 unbounded-family examples")
