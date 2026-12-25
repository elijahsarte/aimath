"""Clique blow-ups of cycles of length >= 4 with disjoint clique tails."""
from math import isqrt

from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD


def border(d, b, r, y, m):
    h = (5+m)*d-m*r
    if h <= 0:
        return None
    v, rem = divmod(h*b+m*(d-y)**2, d)
    assert not rem
    return h, v


def extend_path(d, b, l, r, c, x, y, m):
    path = border(d, b, r, y, m)
    if path:
        h, v = path
        left, rem = divmod(h*l+m*c*c, d)
        total, err = divmod(h*x-m*c*(d-y), d)
        assert not (rem or err)
        return h, v, left, m*d, -m*c, total, m*(d-y)


def components(order):
    def extend(p, n, d, b, l, r, c, x, y):
        # Fix a largest block first. Compare rotations only at ties.
        for m in range(1, min(p[0], n)+1):
            q = p+(m,)
            if len(q) >= 4 and p[1] <= m and all(
                    q <= w[i:]+w[:i] for w in (q, q[::-1])
                    for i, a in enumerate(w) if a == p[0]):
                closed = border(d, b, l+r+2*c, x+y, m)
                if closed:
                    a, f = closed
                    factor = 5**(order-n+m-len(q))
                    yield q, n-m, factor*a, factor*f
            if m == n:
                continue
            path = extend_path(d, b, l, r, c, x, y, m)
            if path:
                yield from extend(q, n-m, *path)

    for a in range(1, order-2):
        yield from extend((a,), order-a, 5+a, a, a, a, a, a, a)


def scan(order=23):
    for q, remaining, a, f in components(order):
        for t, u, v in tails(remaining):
            yield q, t, (4*a-f)*u-a*v


def matrix(p, t):
    labels = [i for i, m in enumerate(p+t) for _ in range(m)]
    k = len(p)
    return [[23 if i == j else 3 if u == v or (
        max(u, v) < k and abs(u-v) in (1, k-1)) else -1
        for j, v in enumerate(labels)] for i, u in enumerate(labels)]


def crosscheck(n=11):
    # Independent enumeration by cuts, using the least dihedral image.
    def key(p):
        return min(w[i:]+w[:i] for w in (p, p[::-1]) for i in range(len(p)))

    expected = set()
    for size in range(4, n+1):
        for bits in range(1 << (size-1)):
            cuts = [0]+[i for i in range(1, size) if bits >> (i-1) & 1]+[size]
            p = tuple(b-a for a, b in zip(cuts, cuts[1:]))
            if len(p) >= 4:
                for t, _, _ in tails(n-size):
                    expected.add((key(p), t))
    for p, t, score in scan(n):
        expected.remove((key(p), t))
        assert determinant(matrix(p, t)) == score * 4**(n-1)
    assert not expected


def verify():
    crosscheck()
    counts = [0]*5
    for p, t, score in scan():
        counts[0] += 1
        if score > (RECORD >> 22)**2:
            counts[1] += 1
            if isqrt(score)**2 == score:
                g = matrix(p, t)
                assert determinant(g) == score << 44
                counts[2+check(g, score << 44)] += 1
    assert counts == [766870, 107121, 15, 47, 6]
    print("Positive shifted, above record, no columns, fixed product, modular")
    print(*counts)


if __name__ == "__main__":
    verify()
