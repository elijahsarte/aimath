"""Two cycles joined by a bridge before clique blow-up, plus clique tails."""
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt

from cycles import border, components, extend_path, matrix as cycle
from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD


@cache
def rooted(n):
    # Last block is the bridge endpoint. Only path reversal fixes it.
    def extend(p, left, d, b, l, r, c, x, y):
        if len(p) >= 3 and p <= p[::-1]:
            closed = border(d, b, l+r+2*c, x+y, left)
            if closed:
                h, v = closed
                scale = 5**(n-len(p)-1)
                yield (p+(left,), scale*h, scale*v, scale*left*d,
                       scale*left*(d-x-y))
        for m in range(1, left):
            step = extend_path(d, b, l, r, c, x, y, m)
            if step:
                yield from extend(p+(m,), left-m, *step)

    return [item for a in range(1, n-2)
            for item in extend((a,), n-a, 5+a, a, a, a, a, a, a)]


def scan(n=23):
    for i in range(4, n//2+1):
        for j in range(i, n-i+1):
            for p, a, b, r, x in rooted(i):
                for q, c, f, s, y in rooted(j):
                    if i == j and p > q:
                        continue
                    h = a*c-r*s
                    if h <= 0:
                        continue
                    u, rem = divmod(h*b+s*x*x, a)
                    v, err = divmod(h*f+r*y*y, c)
                    assert not (rem or err)
                    for t, d, e in tails(n-i-j):
                        yield p, q, t, (4*h-u-v+2*x*y)*d-h*e


def matrix(p, q, t):
    i, j = sum(p), sum(p)+sum(q)
    g = [row+[-1]*(j-i+sum(t)) for row in cycle(p, ())]
    g.extend([-1]*i+row for row in cycle(q, t))
    for a in range(i-p[-1], i):
        for b in range(j-q[-1], j):
            g[a][b] = g[b][a] = 3
    return g


def crosscheck(n=14):
    # Mark every possible root in each unrooted dihedral representative.
    pool = set()
    for ring, _, _, _ in components(n-4):
        for i, m in enumerate(ring):
            path = ring[i+1:]+ring[:i]
            pool.add(min(path, path[::-1])+(m,))
    expected = set()
    for p, q in combinations_with_replacement(sorted(pool, key=lambda p: (sum(p), p)), 2):
        left = n-sum(p)-sum(q)
        if left >= 0:
            for t, _, _ in tails(left):
                expected.add((p, q, t))
    for p, q, t, score in scan(n):
        expected.remove((p, q, t))
        assert determinant(matrix(p, q, t)) == score*4**(n-1)
    assert not expected


def verify():
    crosscheck()
    counts = [0]*5
    for p, q, t, score in scan():
        counts[0] += 1
        if score > (RECORD >> 22)**2:
            counts[1] += 1
            if isqrt(score)**2 == score:
                g = matrix(p, q, t)
                assert determinant(g) == score << 44
                counts[2+check(g, score << 44)] += 1
    assert counts == [8938721, 579130, 3, 0, 0]
    print("Positive shifted, above record, no columns, fixed product, modular")
    print(*counts)


if __name__ == "__main__":
    verify()
