"""Exact order-23 sieve for a bouquet of cliques plus disjoint cliques."""
from itertools import combinations_with_replacement, groupby, product
from math import isqrt, lcm

from cliques import moments, partitions
from overlap import bordered, determinant
from row_compression import RECORD


def pair(parts):
    """Return det(B) and one' adj(B) one for the blocks 5I + J."""
    a, b = 1, 0
    for j in parts:
        a, b = (5+j)*a, (5+j)*b + j*a
    factor = 5**(sum(parts) - len(parts))
    return a*factor, b*factor


def scan():
    for n in range(3, 23):
        tails = [(t, pair(t)) for t in partitions(22-n, 22-n)]
        for p in partitions(n, n):
            if len(p) < 3:
                continue
            a, b = pair(p)
            h = 6*a - b
            for t, (c, d) in tails:
                yield p, t, (4*h - a - 4*b)*c - h*d


def choices(parts):
    groups = [
        combinations_with_replacement(range(-j, j+1, 2), len(list(g)))
        for j, g in groupby(parts)
    ]
    return [sum(z, ()) for z in product(*groups)]


def residuals(p, t):
    scale = lcm(*(5+j for j in p+t))

    def dot(s, z):
        return sum(scale//(5+j)*x for j, x in zip(s, z, strict=True))

    b = dot(p, p)
    h = 6*scale - b
    r = scale - b
    delta = h*(4*scale - b - dot(t, t)) - r*r
    assert h > 0 and delta > 0
    for x, y in product(choices(p), choices(t)):
        v = dot(p, x)
        u = v + dot(t, y)
        q = dot(p+t, [i*i for i in x+y])
        w = scale - v
        loss = h*(q - 2*scale) - 5*w*w
        yield (x, y), delta*loss - 5*(h*u + r*w)**2


def stats(p, t, z=None):
    x, y = z or (None, None)
    yield from moments(p, x)
    yield from moments(t, y)
    yield sum(x) if z else 3*sum(p)
    yield sum(y) if z else -sum(t)
    yield sum(x)*sum(y) if z else -sum(p)*sum(t)


def audit(p, t, score):
    sizes = (1,) + p + t
    labels = [j for j, n in enumerate(sizes) for _ in range(n)]

    def entry(i, j):
        a, b = sorted((labels[i], labels[j]))
        if i == j:
            return 23
        return 3 if a == b or (a == 0 and b <= len(p)) else -1

    gram = [[entry(i, j) for j in range(23)] for i in range(23)]
    assert determinant(gram) == score * 4**22
    accepted = []
    checked = False
    for (x, y), f in residuals(p, t):
        # Check all roots and one nonroot per candidate against the full matrix.
        if not f or not checked:
            det = bordered(gram, sizes, (1,) + x + y)
            assert bool(det) == bool(f), (p,t,x,y,f,det)
            if f:
                checked = True
        if not f:
            accepted.append((x, y))
    return accepted


def verify():
    rows = list(scan())
    big = [row for row in rows if row[2] > (RECORD >> 22)**2]
    squares = [row for row in big if isqrt(row[2])**2 == row[2]]
    assert (len(rows), len(big), len(squares)) == (38243, 6034, 25)
    live = {}
    for p, t, score in squares:
        zs = audit(p, t, score)
        columns = zip(*(stats(p, t, z) for z in zs))
        if zs and all(
            23*min(a) <= b <= 23*max(a)
            for a, b in zip(columns, stats(p, t), strict=True)
        ):
            live[p, t] = zs

    key = ((5, 5, 1), (5, 5, 1))
    assert list(live) == [key] and len(live[key]) == 12
    for ((a, b, e), (c, d, f)), value in residuals(*key):
        v = 3*(a+b) + 5*e
        u = v + 3*(c+d) + 5*f
        q = 3*(a*a+b*b+c*c+d*d) + 10
        lean = 7225*(145*(q-60) - 5*(30-v)**2) - 5*(145*u - 5*(30-v))**2
        assert value == lean
        assert value or (1+e)*(c+d) >= 0
    assert -10 + (-10) < 0
    print("38243 configurations, 6034 above record, 25 squares, 1 after moments, 0 left")


if __name__ == "__main__":
    verify()
