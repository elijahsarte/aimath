"""Exact feasible interval for the Goodman squared-index moment determinant."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


def moments(weights):
    return tuple(sum(w * j**(2*r) for j, w in enumerate(weights, 1))
                 for r in range(3))


def envelope(p, mass, first):
    """Return (determinant, attaining weights) for the minimum and maximum."""
    if p < 1 or mass < 0 or not mass <= first <= p*p*mass:
        raise ValueError("infeasible moments")
    if not mass or p == 1:
        point = (0, (mass,) + (0,) * (p-1))
        return point, point

    def chord(i, j):
        a, b = i*i, j*j
        w = [0] * p
        w[i-1] = Q(b*mass-first, b-a)
        w[j-1] = Q(first-a*mass, b-a)
        return (first-a*mass)*(b*mass-first), tuple(w)

    k = min(p-1, isqrt(first // mass))
    return chord(k, k+1), chord(1, p)


def verify():
    count = 0
    for p in range(1, 8):
        for raw in product(range(3), repeat=p):
            weights = tuple(Q(v*j**2, 7) for j, v in enumerate(raw, 1))
            m, s, t = moments(weights)
            (lo, left), (hi, right) = envelope(p, m, s)
            det = m*t-s*s
            n = p+1
            adjusted = [w*(n*n-j*j) for j, w in enumerate(weights, 1)]
            u, v, _ = moments(adjusted)
            assert lo <= det == s*u-m*v <= hi
            assert (det == lo) == (weights == left)
            assert (det == hi) == (weights == right)
            for d, witness in ((lo, left), (hi, right)):
                x, y, z = moments(witness)
                assert min(witness) >= 0 and (x, y, x*z-y*y) == (m, s, d)
            fraction = Q(det-lo, hi-lo) if hi > lo else Q(0)
            mix = [(1-fraction)*a + fraction*b for a, b in zip(left, right)]
            assert moments(mix) == (m, s, t)
            if m and p >= 3:
                k = min(p-1, isqrt(s // m))
                a, b = k*k, (k+1)**2
                costs = [(j*j-a)*(j*j-b) for j in range(1, p+1)]
                delta = min(cost for cost in costs if cost)
                outside = sum(w for w, cost in zip(weights, costs) if cost)
                excess = det-lo
                assert excess == m*sum(w*c for w, c in zip(weights, costs))
                assert excess >= m*delta*outside
                assert (excess == m*delta*outside) == all(
                    not w or c <= delta for w, c in zip(weights, costs))
            count += 1
    print(f"{count} exact moment triples verified")


if __name__ == "__main__":
    verify()
