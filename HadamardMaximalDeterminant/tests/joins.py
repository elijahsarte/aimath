"""Disjoint complete joins of two cluster graphs, with clique tails."""
from functools import cache
from itertools import product
from math import gcd, isqrt

import numpy as np

from forest import certify, tails
from overlap import determinant
from path_blocks import adjugate
from row_compression import RECORD


@cache
def joins(n):
    out = []
    for i in range(1, n//2+1):
        for p, a, b in tails(i):
            for q, c, d in tails(n-i):
                if i == n-i and p > q:
                    continue
                if len(p) == len(q) == 1:
                    continue
                det = a*c-b*d
                if det > 0:
                    out.append(((n, p, q), det, b*c+a*d-2*b*d))
    return out


def scan(n=23, parts=(), a=1, b=0, square_cycle=False):
    if square_cycle:
        for t, c, d in tails(n):
            yield parts, t, (4*a-b)*c-a*d
    for m in range(parts[-1][0] if parts else 3, n+1):
        for part, c, d in joins(m):
            if parts and part < parts[-1]:
                continue
            _, p, q = part
            cycle = min(len(p), len(q)) >= 2
            yield from scan(n-m, parts+(part,), a*c, b*c+a*d, square_cycle or cycle)


def matrix(parts, t):
    sizes = t
    sides = [(-1, 0)]*len(t)
    for i, (_, p, q) in enumerate(parts):
        sizes += p+q
        sides.extend([(i, 0)]*len(p)+[(i, 1)]*len(q))
    labels = [j for j, m in enumerate(sizes) for _ in range(m)]

    def adjacent(u, v):
        i, x = sides[u]
        j, y = sides[v]
        return u == v or (i == j and x != y)

    return [[23 if a == b else 3 if adjacent(u, v) else -1
             for b, v in enumerate(labels)] for a, u in enumerate(labels)]


@cache
def signs(n):
    return np.array(list(product((-1, 1), repeat=n)), dtype=np.int64)


def check(g, det):
    adj = adjugate(g)
    mod = isqrt(det) << 21
    # Screen by the quadratic equation modulo 2^64. Matrix products
    # use fixed-width arithmetic, then survivors get exact checks.
    def low(x):
        return (x+2**63) % 2**64 - 2**63

    common = gcd(det, *(x for row in adj for x in row))
    a = np.array([[low(x//common) for x in row] for row in adj], dtype=np.int64)
    u = signs(11)
    v = signs(12)[2048:]
    left = ((u @ a[:11, :11])*u).sum(axis=1)
    right = ((v @ a[11:, 11:])*v).sum(axis=1) - low(det//common)
    cross = 2*(u @ a[:11, 11:])
    # Divide out common factors before testing all 23 residues at once.
    scale = gcd(mod, *(x for row in adj for x in row))
    reduced = mod//scale
    assert 23*reduced < 2**63
    residues = np.array([[x//scale % reduced for x in row] for row in adj],
                        dtype=np.int64)
    rows = []
    for start in range(0, len(u), 256):
        sl = slice(start, start+256)
        values = cross[sl] @ v.T + left[sl, None] + right
        i, j = np.nonzero(values == 0)
        candidates = np.column_stack((u[start+i], v[j]))
        keep = ((candidates @ residues) % reduced == 0).all(axis=1)
        for w in candidates[keep].tolist():
            b = [sum(x*y for x, y in zip(row, w)) for row in adj]
            if all(x % mod == 0 for x in b) and sum(x*y for x, y in zip(b, w)) == det:
                rows.append(w)
    if not rows:
        return 0
    equations = [[1]*len(rows)+[23]]
    for i in range(23):
        for j in range(i):
            vals = [w[i]*w[j] for w in rows]
            if min(vals) == max(vals):
                return 1
            equations.append(vals+[g[i][j]])
    certify(equations)
    return 2


def verify():
    counts = [0]*5
    for parts, t, score in scan():
        counts[0] += 1
        if score > (RECORD >> 22)**2:
            counts[1] += 1
            if isqrt(score)**2 == score:
                g = matrix(parts, t)
                assert determinant(g) == score << 44
                counts[2+check(g, score << 44)] += 1
    assert counts == [7380097, 401884, 32, 180, 20]
    print("Positive shifted, above record, no columns, fixed product, modular")
    print(*counts)


if __name__ == "__main__":
    verify()
