"""Three decorated roots on a cycle. Arc i is opposite root i."""
from itertools import product
from math import isqrt

from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD
from two_roots import arc, sides


def cores(n):
    for i in range((n-6)//3+1):
        for j in range(i, (n-6-i)//2+1):
            for k in range(j, n-5-i-j):
                arcs = i, j, k
                rem = n-i-j-k
                a, b, c = (arc(l) for l in arcs)
                d = a[0]*b[0]*c[0]
                terms = [(l*(d//f), h*(d//f), x*(d//f), v*(d//f))
                         for f, v, l, h, x in (a, b, c)]
                diag, cross, mix, resp = zip(*terms)
                for s in range(2, rem-3):
                    for t in range(s if i == j else 2, rem-s-1):
                        for u in range(t if j == k else 2, rem-s-t+1):
                            yield (arcs, (s, t, u), rem-s-t-u, d,
                                   diag, cross, mix, sum(resp))


def options(size, d, diag, mix):
    for key, w, p, e, scale in sides(size):
        yield key, w, p*d-diag*w, (d-mix)*w-e*d, e*d, scale


def scan(n):
    for arcs, sizes, spare, d, diag, cross, mix, v in cores(n):
        opts = [list(options(s, d, sum(diag)-diag[r], sum(mix)-mix[r]))
                for r, s in enumerate(sizes)]
        i, j, k = arcs
        for left, l, a, x, e, f in opts[0]:
            if a <= 0:
                continue
            for mid, m, b, y, g, h in opts[1]:
                if i == j and sizes[0] == sizes[1] and left > mid:
                    continue
                lm = l*m
                ab = a*b-cross[2]**2*lm
                if ab <= 0:
                    continue
                for right, r, c, z, w, scale in opts[2]:
                    if j == k and sizes[1] == sizes[2] and mid > right:
                        continue
                    # Clear all root denominators, including pendant factors.
                    den = d*lm*r
                    A, B, C = a*m*r, b*l*r, c*lm
                    P, Q, R = (-o*lm*r for o in cross)
                    X, Y, Z = x*m*r, y*l*r, z*lm
                    V = v*lm*r+e*m*r+g*l*r+w*lm
                    H = ab*lm*r*r
                    det = H*C-A*P*P-B*Q*Q+2*P*Q*R
                    if det <= 0:
                        continue
                    response = (V*det+(B*C-P*P)*X*X+(A*C-Q*Q)*Y*Y+H*Z*Z
                                +2*((P*Q-C*R)*X*Y+(P*R-B*Q)*X*Z+(Q*R-A*P)*Y*Z))
                    factor = f*h*scale
                    alpha, err = divmod(factor*det, den**2)
                    beta, err2 = divmod(factor*response, den**3)
                    assert not (err or err2)
                    for tail, dt, bt in tails(spare):
                        yield (arcs, (left, mid, right), tail), (4*alpha-beta)*dt-alpha*bt


def matrix(arcs, roots, tail):
    i, j, k = arcs
    (a, p), (b, q), (c, r) = roots
    sizes = (a,)+(1,)*k+(b,)+(1,)*i+(c,)+(1,)*j
    ring = len(sizes)
    edges = {frozenset((v, (v+1)%ring)) for v in range(ring)}
    for root, leaves in zip((0, k+1, k+i+2), (p, q, r)):
        edges.update(frozenset((root, len(sizes)+v)) for v in range(len(leaves)))
        sizes += leaves
    labels = [v for v, s in enumerate(sizes+tail) for _ in range(s)]
    return [[23 if a == b else 3 if u == v or frozenset((u, v)) in edges
             else -1 for b, v in enumerate(labels)] for a, u in enumerate(labels)]


def orbit_count(n):
    """Burnside count before the positive-definiteness filter."""
    # A pair of weight i has a decorated root of size s and i-s arc vertices.
    a = [sum(len(sides(s)) for s in range(2, i+1)) for i in range(n+1)]
    total = 0
    for i, j, k in product(range(2, n-3), repeat=3):
        if i+j+k <= n:
            identity = a[i]*a[j]*a[k]
            swap = a[i]*a[k] if i == j else 0
            cycle = a[i] if i == j == k else 0
            total += (identity+3*swap+2*cycle)*len(tails(n-i-j-k))
    assert total % 6 == 0
    return total//6


def verify(n):
    total = above = 0
    rejected = [0]*3
    for key, score in scan(n):
        total += 1
        if n <= 12 or total % 4093 == 1:
            assert determinant(matrix(*key)) == score*4**(n-1)
        if n == 23 and score > (RECORD >> 22)**2:
            above += 1
            if isqrt(score)**2 == score:
                g = matrix(*key)
                assert determinant(g) == score << 44
                rejected[check(g, score << 44)] += 1
    excluded = orbit_count(n)-total
    expected = {12: (4257, 0, 0, [0, 0, 0]),
                23: (34742494, 18936, 635547, [16, 41, 2])}
    result = total, excluded, above, rejected
    print(n, result)
    assert result == expected[n]


if __name__ == "__main__":
    verify(12)
    verify(23)
