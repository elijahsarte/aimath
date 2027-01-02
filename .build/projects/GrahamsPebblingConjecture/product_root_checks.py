"""Independent unrestricted move search for ProductRoot.lean."""

from functools import cache
from itertools import combinations, product

from fiber_checks import compositions


def factors(n):
    """All labelled simple graphs with universal vertex zero."""
    optional = list(combinations(range(1, n), 2))
    for bits in product((False, True), repeat=len(optional)):
        edges = {(0, i) for i in range(1, n)}
        edges.update(e for e, use in zip(optional, bits) if use)
        yield [tuple(j for j in range(n) if (i, j) in edges or (j, i) in edges)
               for i in range(n)]


def check(g, h, k):
    m, n = len(g), len(h)
    neighbors = [tuple(u*n+j for u in g[i]) + tuple(i*n+v for v in h[j])
                 for i in range(m) for j in range(n)]

    @cache
    def wins(a):
        if a[0] > k:
            return True
        for x, stock in enumerate(a):
            if stock < 2:
                continue
            for y in neighbors[x]:
                b = list(a)
                b[x] -= 2
                b[y] += 1
                if wins(tuple(b)):
                    return True
        return False

    bound = m*n + 4*k
    count = 0
    for a in compositions(bound, m*n):
        assert wins(a), (g, h, k, a)
        count += 1

    traps = 0
    for i, j in product(range(1, m), range(1, n)):
        if len(g[i]) == len(h[j]) == 1:
            a = [1]*(m*n)
            a[0] = a[i*n] = a[j] = 0
            a[i*n+j] = 4*k+3
            assert sum(a) == bound-1 and not wins(tuple(a)), (g, h, k, a)
            traps += 1
    wins.cache_clear()
    return count, traps


if __name__ == "__main__":
    for m, n, maximum in [(2, 2, 2), (2, 3, 2), (2, 4, 1), (3, 3, 1)]:
        cases = [check(g, h, k) for g, h, k in
                 product(factors(m), factors(n), range(maximum+1))]
        print(m, n, len(cases), *map(sum, zip(*cases)))
