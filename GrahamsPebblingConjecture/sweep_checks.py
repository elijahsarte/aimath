"""Sharp matching sweep losses. Widths are listed from target to source."""
from functools import cache
from itertools import product


def witness(widths, m, k):
    """Return maximum loss, internal rows and source for output at most k."""
    if m < 1 or k < 0 or any(w < 1 for w in widths):
        raise ValueError("positive widths and nonnegative output required")
    order = sorted(range(len(widths)), key=widths.__getitem__)
    score = sum(widths) + k
    best, count = score, 0
    for j, i in enumerate(order):
        score += ((k + 1) << j) - widths[i]
        if score > best:
            best, count = score, j + 1
    empty = set(order[:count])
    rows = [[int(i not in empty)] * w for i, w in enumerate(widths)]
    source = [((k + 1) << (count + 1)) - 1] + [1] * (m - 1)
    return best + m, rows, source


@cache
def exhaustive(widths, k):
    """One source. Enumerate all feasible row statistics and incoming flows."""
    if not widths:
        return k + 1
    best = 0
    for b in range(2 * k + 2):
        upstream = exhaustive(widths[1:], b)
        for odd in range(widths[0] + 1):
            for pairs in range(k + 1):
                if pairs + min(b, (b + odd) // 2) <= k:
                    best = max(best, upstream + pairs + odd)
    return best


def check(widths, m, k):
    loss, rows, source = witness(widths, m, k)
    b = 0
    actual = 0
    for row in [source, *reversed(rows)]:
        actual += sum((x + 1) // 2 for x in row)
        # Spend arrivals individually on odd piles, then pool leftovers.
        used = min(b, sum(x % 2 for x in row))
        b = sum(x // 2 for x in row) + used + (b - used) // 2
    assert (b, actual) == (k, loss)
    optimum = max((t + 1) // 2 + exhaustive(widths, k - t)
                  for t in range(k + 1))
    assert loss == optimum + m - 1, (widths, m, k)


if __name__ == "__main__":
    cases = 0
    for depth in range(4):
        for widths in product((1, 2, 5, 13), repeat=depth):
            for m, k in product((1, 3), range(8)):
                check(widths, m, k)
                cases += 1
    print(f"{cases} sweep optima and witnesses verified")
