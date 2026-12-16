"""OpenAI Codex. Rational checks for the nonnegative Cayley numerator theorem."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def numerator(roots):
    result = [Q(1)]
    for root in roots:
        result = mul(result, [1-root, 1+root])
    return result


def angular_numerator(roots):
    result = [Q(0)] * len(roots)
    for i, root in enumerate(roots):
        term = [-root]
        for j, other in enumerate(roots):
            if j != i:
                term = mul(term, [other**2, 1])
        result = [a+b for a, b in zip(result, term)]
    return result


def verify_sequence(poly, pole, p, stop):
    total = sum(poly)
    moment = sum(k*val for k, val in enumerate(poly))
    assert pole >= 2 and pole <= 2*p and moment <= p*total
    def series(n):
        return sum(a*comb(n-k+pole-1, pole-1)
                   for k, a in enumerate(poly) if k <= n)
    old = series(p)
    for n in range(p, stop):
        new = series(n+1)
        weight = [comb(n+pole-1-k, pole-2) if k <= n+1 else 0
                  for k in range(len(poly))]
        # Identity for the successive coefficient comparison.
        assert (n+pole-p)*old - (n+1-p)*new == sum(
            a*(p-k)*w for k, (a, w) in enumerate(zip(poly, weight)))
        rhs = sum(a*w for a, w in zip(poly, weight))
        first = sum(k*a*w for k, (a, w) in enumerate(zip(poly, weight)))
        assert total*first <= moment*rhs
        assert (n+1-p)*new <= (n-p+pole)*old
        assert new <= series(p)*comb(n-p+2*p, 2*p-1)
        old = new


def check():
    valence = covariance = 0
    roots_axis = [-Q(1), -Q(2,3), -Q(1,3), Q(1,3), Q(2,3), Q(1)]
    for p in range(1, 6):
        for roots in combinations_with_replacement(roots_axis, 2*p):
            if any(v < 0 for v in angular_numerator(roots)):
                continue
            poly = numerator(roots)
            assert all(v >= 0 for v in poly)
            assert 2*sum(k*v for k, v in enumerate(poly)) == (
                2*p+sum(roots))*sum(poly)
            assert sum(roots) <= 0
            verify_sequence(poly, 2*p, p, p+12)
            valence += 1
    for pole in range(2, 7):
        for poly in product(range(3), repeat=pole+1):
            total = sum(poly)
            moment = sum(k*v for k, v in enumerate(poly))
            for p in range((pole+1)//2, pole+1):
                if total and moment <= p*total:
                    verify_sequence(poly, pole, p, p+9)
                    covariance += 1
    print(valence, covariance)


if __name__ == '__main__':
    check()
