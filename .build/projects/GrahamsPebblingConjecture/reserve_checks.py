"""Smallest additional total that can defeat a pooled donor frontier."""
from itertools import product

from ray_checks import compile_rays, evaluate, exhaustive


def first_failure(groups, k, p, loss):
    """Return (total, sent increment, loss increment), breaking ties by sent."""
    if min(p, loss) < 0:
        raise ValueError("negative demand")
    # Descending sent, strictly increasing loss. Before admitting this
    # point, the previous best loss applies just above its sent capacity.
    best = None
    j = 0
    for x, y in evaluate(groups, k):
        if x < p:
            break
        i = x - p + 1
        candidate = (i + j, i, j)
        best = candidate if best is None else min(best, candidate)
        j = max(0, y - loss + 1)
    return min(best, (j, 0, j)) if best else (j, 0, j)


def brute(table, p, loss):
    for n in range(max(table) + 2):
        for i in range(n + 1):
            if not any(x >= p+i and y >= loss+n-i for x, y in table.items()):
                return n, i, n-i
    raise AssertionError("sent bound exceeded")


if __name__ == "__main__":
    checked = 0
    donors = [((w,), m) for w in (1, 4, 9) for m in (1, 2)]
    donors += [((), 1), ((3, 11), 2)]
    for size in range(3):
        for ds in product(donors, repeat=size):
            groups = compile_rays(ds)
            for k in range(3):
                table = exhaustive(ds, k)
                for p, loss in product((0, 1, 4, max(table)), (0, 5, 13, max(table.values()))):
                    got = first_failure(groups, k, p, loss)
                    assert got == brute(table, p, loss), (ds, k, p, loss, got)
                    checked += 1

    for t in (1, 2, 8, 100, 512):
        h = 1 << t
        groups = compile_rays([((1,)*(t-1) + (2*h+1,), 1)])
        assert first_failure(groups, 0, 0, h+1) == (2*h, h, h)
        assert max(min(x, y-h-1) for x, y in evaluate(groups, 0)) == h-1
    print(f"Verified {checked} pooled demands and five sharp families")
