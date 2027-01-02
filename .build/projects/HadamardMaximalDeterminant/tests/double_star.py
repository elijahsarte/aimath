"""Clique blow-ups of double stars plus arbitrary disjoint cliques."""
from functools import cache
from math import isqrt

from forest import tails
from row_compression import RECORD


@cache
def sides(n):
    out = []
    for k in range(1, n):
        for p, a, b in tails(n-k):
            h = 5*a+k*(a-b)
            if h > 0:
                out.append(((k, p), a, b, h, 5*b+k*(a-b)))
    return out


def scan():
    for n in range(2, 12):
        for m in range(n, 24-n):
            for x, a, b, h, u in sides(n):
                for y, c, d, j, v in sides(m):
                    if n == m and x > y:
                        continue
                    k, l = x[0], y[0]
                    if len(x[1])+len(y[1]) == 2:
                        continue  # four-block path
                    det = h*j-k*l*a*c
                    if det <= 0:
                        continue
                    adj = u*j+v*h-k*l*(b*c+d*a+2*(a-b)*(c-d))
                    factor = 5**(k+l-2)
                    for t, r, s in tails(23-n-m):
                        yield x, y, t, factor*((4*det-adj)*r-det*s)


def matrix(x, y, t):
    k, p = x
    l, q = y
    sizes = t+(k, l)+p+q
    i = len(t)
    edges = {(i, i+1)}
    edges.update((i, i+2+r) for r in range(len(p)))
    edges.update((i+1, i+2+len(p)+r) for r in range(len(q)))
    labels = [a for a, m in enumerate(sizes) for _ in range(m)]
    g = [[23 if r == s else 3 if a == b or (min(a, b), max(a, b)) in edges else -1
          for s, b in enumerate(labels)] for r, a in enumerate(labels)]
    return g, sizes


def verify():
    from path_blocks import audit_blocks
    counts = [0]*5
    for x, y, t, score in scan():
        counts[0] += 1
        if score > (RECORD >> 22)**2:
            counts[1] += 1
            if isqrt(score)**2 == score:
                counts[2+audit_blocks(*matrix(x, y, t), t, score)] += 1
    assert counts == [1569201, 69298, 11, 30, 4]
    print("Positive shifted, above record, no profiles, interval, modular")
    print(*counts)


if __name__ == "__main__":
    verify()
