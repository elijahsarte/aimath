"""Exact determinant sieve for unions of cliques of order 23."""
from itertools import combinations, combinations_with_replacement, groupby, product
from math import isqrt, lcm

from row_compression import RECORD


def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(1, min(n, cap)+1):
        for tail in partitions(n-j, j):
            yield (j,) + tail


def score(parts):
    a, b = 1, 0
    for j in parts:
        factor = 5**(j-1)
        a, b = a*(5+j)*factor, (b*(5+j)+a*j)*factor
    return 4*a-b


def profiles(p):
    scale = lcm(*(5+j for j in p))
    weights = [scale//(5+j) for j in p]
    delta = 4*scale-sum(j*w for j, w in zip(p, weights))
    groups = [(j, len(list(g))) for j, g in groupby(p)]
    choices = [combinations_with_replacement(range(-j, j+1, 2), n) for j, n in groups]
    for blocks in product(*choices):
        z = sum(blocks, ())
        if sum(z)%4 != 3:
            continue
        linear = sum(w*x for w, x in zip(weights, z))
        quad = sum(w*x*x for w, x in zip(weights, z))
        if delta*(quad-3*scale) == 5*linear**2:
            yield z


def moments(p, z=None):
    """Yield column contributions, or required totals when z is absent."""
    for size in sorted(set(p)):
        indices = [i for i, j in enumerate(p) if j == size]
        n = len(indices)
        if z is None:
            yield n*size*(20+3*size)
            yield n*(n-1)*size*(20+4*size)
        else:
            yield sum(z[i]**2 for i in indices)
            yield sum((z[i]-z[j])**2 for i, j in combinations(indices, 2))


def verify():
    parts = list(partitions(23, 23))
    assert len(parts) == 1255
    candidates = [p for p in parts if score(p) > (RECORD >> 22)**2
                  and isqrt(score(p))**2 == score(p)]
    assert len(candidates) == 16
    remaining = []
    for p in candidates:
        zs = list(profiles(p))
        if not zs:
            continue
        cols = list(zip(*(moments(p, z) for z in zs)))
        if any(b < 23*min(v) or b > 23*max(v)
               for b, v in zip(moments(p), cols)):
            continue
        remaining.append(p)

    assert remaining == [(9, 5, 5, 2, 2)]
    # The two groups of rows have 10*4 cross entries, each equal to -1.
    products = [(b+c)*(d+e) for _, b, c, d, e in profiles(remaining[0])]
    assert len(products) == 8 and min(products) == 0
    assert 23*min(products) > -10*4
    print("1255 partitions, 16 square candidates, 1 after moments, 0 after cross terms")


if __name__ == "__main__":
    verify()
