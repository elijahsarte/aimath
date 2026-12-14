"""Finite exact tests of common-threshold rounding for parity potentials."""

from itertools import product


def rounded(n, j, w):
    a = 1
    while (n + j) * a < n * w:
        a *= 2
    return a


def verify_dyadic():
    moments = edges = obstructions = 0
    for k in range(8):
        n = 1 << k
        rows = {w: tuple(rounded(n, j, w) for j in range(n))
                for w in range(1, n + 1)}
        for w, row in rows.items():
            if sum(row) != n * w:
                raise ValueError(("first moment", n, w))
            moments += 1
            for x in range((w + 1) // 2, w + 1):
                cost = 0
                for a, b in zip(row, rows[x], strict=True):
                    if a not in (b, 2 * b):
                        raise ValueError(("edge", n, w, x))
                    cost += a if a > b else 0
                if cost != n * 2 * (w - x):
                    raise ValueError(("odd cost", n, w, x))
                edges += 1

    # All positive weights up to eight on a rooted four-cycle, and all
    # placements with entries 0..3. Root odd cost is maximized.
    for w in product(range(1, 9), repeat=4):
        low = tuple(min(w[i], w[i - 1], w[(i + 1) % 4]) for i in range(4))
        if any(a > 2*b for a, b in zip(w, low)):
            continue
        def costs(j):
            a = tuple(rounded(8, j, v) for v in w)
            odd = (a[0],) + tuple(2*(a[i]-rounded(8, j, low[i])) for i in range(1, 4))
            return a, odd
        def gap(c, a, odd):
            return a[0] - sum(2*x*(z//2) + y*(z%2) for x, y, z in zip(a, odd, c))
        rounded_costs = [costs(j) for j in range(8)]
        odd = (w[0],) + tuple(2*(w[i]-low[i]) for i in range(1, 4))
        for c in product(range(4), repeat=4):
            if gap(c, w, odd) > 0:
                if not any(gap(c, *pair) > 0 for pair in rounded_costs):
                    raise ValueError(("lost obstruction", w, c))
                obstructions += 1
    if (moments, edges, obstructions) != (255, 5716, 5135):
        raise ValueError("Incomplete dyadic coverage")
    print("Dyadic moments, edges, strict obstructions", moments, edges, obstructions)


if __name__ == "__main__":
    verify_dyadic()
