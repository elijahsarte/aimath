"""Check both extremes of the directed edge interval in exactQuota."""

from functools import cache
from itertools import combinations_with_replacement, product

from fiber_checks import compositions


def search(d, m, f, exits, dense):
    # Order: root, corner, d exits, m other middle, f other far.
    n = 2 + d + m + f
    middle = range(2, 2+d+m)
    arcs = [(1, y) for y in range(2, 2+d)]
    if dense:
        arcs.extend((x, y) for x in range(n) if x != 1
                    for y in range(n) if y != x)
    else:
        arcs.extend((x, 0) for x in middle)
        arcs.extend((x, y) for x, mask in enumerate(exits, 2+d+m)
                    for y in middle if mask >> (y-2) & 1)

    @cache
    def score(a):
        best = a[0]
        for x, y in arcs:
            if a[x] < 2:
                continue
            b = list(a)
            b[x] -= 2
            b[y] += 1
            best = max(best, score(tuple(b)))
        return best

    return score


def check():
    graphs = boards = traps = 0
    for d, m, f in product(range(2, 6), range(2), range(2)):
        if d + m + f > 5:
            continue
        n = 2 + d + m + f
        dense = search(d, m, f, (), True)
        for k in range(3):
            limit = n - 1 + max(2*k, 4*k+2-d)
            a = ((0, 2*k+1) + (1,)*(n-2) if d >= 2*k+2 else
                 (0, 4*k+3) + (0,)*d + (1,)*(m+f))
            assert sum(a) == limit and dense(a) == k, (d, m, f, a)
            traps += 1
        dense.cache_clear()
        masks = [i for i in range(1 << (d+m)) if i.bit_count() >= d]
        for exits in combinations_with_replacement(masks, f):
            sparse = search(d, m, f, exits, False)
            graphs += 1
            for k in range(3):
                target = n + max(2*k, 4*k+2-d)
                for a in compositions(target, n):
                    assert sparse(a) > k, (d, m, f, exits, a)
                    boards += 1
            sparse.cache_clear()
    print(f"{graphs} sparse graphs, {boards} winning boards, {traps} dense traps")


if __name__ == "__main__":
    check()
