"""Two decorated cycle vertices, with arbitrary clique sizes at both roots."""
from functools import cache
from math import isqrt

from cycles import extend_path
from forest import tails
from joins import check
from overlap import determinant
from row_compression import RECORD


@cache
def arc(n):
    # Empty interior contributes a direct edge instead of a Schur correction.
    if not n:
        return 1, 0, 0, -1, 0
    state = (6, 1, 1, 1, 1, 1, 1)
    for _ in range(n-1):
        state = extend_path(*state, 1)
    d, b, l, r, c, x, y = state
    assert l == r and x == y
    return d, b, l, c, x


@cache
def sides(size):
    return [((m, p), m*a, (5+m)*a-m*b, m*b, 5**(m-1))
            for m in range(1, size) for p, a, b in tails(size-m)]


def scan(n):
    for length in range(2, n-3):
        for i in range(length//2+1):
            j = length-i
            a, b, l, c, x = arc(i)
            f, g, r, h, y = arc(j)
            d, v = a*f, b*f+g*a
            diag, cross, mix = l*f+r*a, c*f+h*a, x*f+y*a
            for s in range(2, (n-length)//2+1):
                for t in range(s, n-length-s+1):
                    for left, u, p, e, k in sides(s):
                        for right, w, q, z, scale in sides(t):
                            if s == t and left > right:
                                continue
                            den = d*u*w
                            A = (p*d-diag*u)*w
                            B = (q*d-diag*w)*u
                            C = -cross*u*w
                            H = A*B-C*C
                            if A <= 0 or H <= 0:
                                continue
                            X = den-mix*u*w-e*d*w
                            Y = den-mix*u*w-z*d*u
                            V = v*u*w+d*(e*w+z*u)
                            R = V*H+B*X*X+A*Y*Y-2*C*X*Y
                            det, rem = divmod(k*scale*H, den)
                            resp, err = divmod(k*scale*R, den**2)
                            assert not (rem or err)
                            for tail, alpha, beta in tails(n-length-s-t):
                                yield (i, j, left, right, tail), (4*det-resp)*alpha-det*beta


def matrix(i, j, left, right, tail):
    m, p = left
    k, q = right
    sizes = (m,)+(1,)*i+(k,)+(1,)*j+p+q+tail
    ring = i+j+2
    edges = {tuple(sorted((a, (a+1)%ring))) for a in range(ring)}
    edges.update((0, ring+a) for a in range(len(p)))
    edges.update((i+1, ring+len(p)+a) for a in range(len(q)))
    labels = [a for a, size in enumerate(sizes) for _ in range(size)]
    return [[23 if a == b else 3 if u == v or (min(u,v), max(u,v)) in edges
             else -1 for b, v in enumerate(labels)] for a, u in enumerate(labels)]


def verify(n):
    total = above = 0
    rejected = [0]*3
    for key, score in scan(n):
        total += 1
        if n <= 12 or total % 997 == 1:
            assert determinant(matrix(*key)) == score*4**(n-1)
        if n == 23 and score > (RECORD >> 22)**2:
            above += 1
            if isqrt(score)**2 == score:
                g = matrix(*key)
                assert determinant(g) == score << 44
                rejected[check(g, score << 44)] += 1
    expected = {12: (2884, 0, [0, 0, 0]), 23: (3828285, 142953, [7, 12, 8])}
    print(n, total, above, rejected)
    assert (total, above, rejected) == expected[n]


if __name__ == "__main__":
    verify(12)
    verify(23)
