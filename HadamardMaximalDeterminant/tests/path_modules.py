"""Exact envelope certificates for substitution into a four-vertex path."""
from functools import cache

from cographs import certify
from forest import tails
from forest_envelope import lower
from overlap import determinant


@cache
def halves(n):
    # Outer module first. Store determinant, total response, inner response,
    # mixed response and second minor, all with determinant scaling.
    result = []
    for i in range(1, n):
        for p, a, b in tails(i):
            for q, d, e in tails(n-i):
                h = a*d-b*e
                if h > 0:
                    k, r, t, w = b*d+a*e-2*b*e, a*e, (a-b)*e, b*e
                    assert h*w == k*r-t*t
                    result.append(((p, q), h, k, r, t, w))
    return result


def direct(parts, h, k):
    labels = [(i, j) for i, part in enumerate(parts)
              for j, size in enumerate(part) for _ in range(size)]
    matrix = [[6 if x == y else int(u == v or abs(u[0]-v[0]) == 1)
               for y, v in enumerate(labels)] for x, u in enumerate(labels)]
    assert determinant(matrix) == h
    assert determinant([row+[1] for row in matrix]+[[1]*len(labels)+[0]]) == -k


def check(n):
    chain = lower((a, b) for _, a, b in tails(n))
    counts = [0]*4
    best = None
    for i in range(2, n//2+1):
        for p, a, b, r, t, w in halves(i):
            for q, d, e, u, v, z in halves(n-i):
                if 2*i == n and p > q:
                    continue
                h = a*d-r*u
                if h <= 0:
                    counts[3] += 1
                    continue
                k = b*d+a*e-w*u-z*r-2*t*v
                assert k > 0
                if n <= 10:
                    direct(p+q[::-1], h, k)
                counts[certify(chain, h, k)] += 1
                best = max(best or (), (4*h-k, p+q[::-1], h, k))
    score, parts, h, k = best
    direct(parts, h, k)
    return counts, score, parts


if __name__ == "__main__":
    print("order below equal chord failed_bridge maximum witness")
    for order in range(4, 24):
        counts, score, parts = check(order)
        print(order, *counts, score, parts)
