"""Exact positive-score envelope for substitution into P5."""
from functools import cache
from itertools import product

from cographs import certify
from cycle_modules import vertices
from forest import tails
from forest_envelope import lower
from path_modules import direct


@cache
def arms(n):
    result = []
    for i in range(1, n):
        for (a, b, p), (f, g, q) in product(vertices(i), vertices(n-i)):
            d = a*f-b*g
            if d > 0:
                result.append(((p, q), d, b*f+a*g-2*b*g, a*g, (a-b)*g, b*g))
    return result


def combine(left, right):
    _, d, e, r, t, w = left
    _, D, E, R, T, W = right
    return (d*D, e*D+d*E, r*D+d*R, t*D+d*T,
            w*D+d*W+e*R+r*E-2*t*T)


def check(n):
    chain = lower((a, b) for _, a, b in tails(n))
    counts = [0]*4
    best = ()
    for i in range(2, n//2+1):
        for j in range(i, n-i):
            centers = vertices(n-i-j)
            for left, right in product(arms(i), arms(j)):
                if i == j and left > right:
                    continue
                d, e, r, t, w = combine(left, right)
                assert d*w == e*r-t*t
                for a, b, p in centers:
                    h = d*a-r*b
                    k = e*a+(d-2*t-w)*b
                    parts = left[0]+(p,)+right[0][::-1]
                    if n <= 11:
                        direct(parts, h, k)
                    if h <= 0:
                        counts[3] += 1
                        continue
                    assert k > 0
                    counts[certify(chain, h, k)] += 1
                    best = max(best, (4*h-k, parts, h, k))
    score, parts, h, k = best
    direct(parts, h, k)
    return counts, score, parts


if __name__ == "__main__":
    print("order below equal chord failed_center maximum witness")
    for order in range(5, 24):
        counts, score, parts = check(order)
        print(order, *counts, score, parts)
