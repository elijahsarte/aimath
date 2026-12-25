"""Pareto totals for donors sharing a matching-edge delivery budget."""
from functools import cache
from itertools import product

from trade_checks import exact, frontier


def prune(points):
    best = -1
    for p, loss in sorted(points, reverse=True):
        if loss > best:
            yield p, loss
            best = loss


def combine(left, right):
    return tuple(prune((p + q, u + v) for p, u in left for q, v in right))


def pooled(donors, budget):
    """Each donor is (target-first widths, positive source size)."""
    if budget < 0:
        raise ValueError("negative budget")
    zero = full = ((0, 0),)
    for widths, m in donors:
        base = [(p, l) for p, l, _ in frontier(widths, m, 1)]
        active = [(p, l) for p, l, _ in frontier(widths, m, 2 * budget + 1)]
        full = tuple(prune((*combine(full, base), *combine(zero, active))))
        zero = combine(zero, base)
    return full


@cache
def local(widths, m, cost):
    # Exact matching cost, including both possible target parities.
    points = []
    for total in (2 * cost, 2 * cost + 1):
        for stock in range(total + 1):
            for p, loss in exact(widths, total - stock).items():
                points.append((p + stock // 2, loss + m - 1 + (stock + 1) // 2))
    return points


@cache
def exhaustive(donors, budget):
    if not donors:
        return {0: 0}
    best = {}
    for cost in range(budget + 1):
        rest = exhaustive(donors[1:], budget - cost)
        for p, loss in local(*donors[0], cost):
            for q, value in rest.items():
                best[p + q] = max(best.get(p + q, 0), value + loss)
    return best


if __name__ == "__main__":
    profiles = [((), 1), ((5,), 2), ((1, 9), 1), ((13, 2), 3)]
    count = 0
    for size in range(5):
        for donors in product(profiles, repeat=size):
            for k in range(4):
                scores = exhaustive(donors, k)
                expected = {(p, l) for p, l in scores.items()
                            if all(q <= p or v < l for q, v in scores.items())}
                assert pooled(donors, k) == tuple(sorted(expected, reverse=True)), (donors, k)
                count += 1
    print(f"{count} pooled frontiers verified")
