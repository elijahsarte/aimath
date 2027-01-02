"""Exact certificates for the order-23 third-moment obstruction."""
from fractions import Fraction
from itertools import product
from math import factorial

from row_compression import RECORD


def penalty(k):
    return k*(k-1)//2


def check_triangles():
    # The two adjacent excluded integers already have penalty ten.
    assert penalty(-4) == penalty(5) == 10
    for a, b, c in product(range(-3, 5), repeat=3):
        p, q, r = map(penalty, (a, b, c))
        if p + q + r <= 6:
            assert 6*a*b*c <= 2*(a*b + b*c + c*a + p + q + r) + 6*(p*q + q*r + r*p)


def moment_loss(s, t, v):
    m = s + 2*t
    b = 32*m + 2*v + 84*t + 6*t*(t-1)
    return Fraction(m*m, b) + Fraction(23*v - 4*s*s, 23*560)


def verify():
    check_triangles()
    # The large-mass bound 7m/(350+4m) increases for m >= 25.
    high = Fraction(7*25, 350 + 4*25)
    assert high >= Fraction(381, 1000)
    assert 8464*560 >= 135*664*52
    assert 2*560 < 36**2
    print("T  worst_t  certified_loss  cutoff  exp4_margin")
    for s, cutoff in zip(range(11, 15), (290, 290, 350, 381)):
        total = 23 + 8*s
        q, r = divmod(2*s, 23)
        minimum = (23-r)*q*q + r*(q+1)**2
        assert minimum == max(2*s, 6*s-46)
        candidates = []
        for t in range((24-s)//2 + 1):
            m = s + 2*t
            assert t <= 6 and 24 + 4*7 == 52 and 2*m <= 49
            base = moment_loss(s, t, minimum)
            # Cauchy on each zero-diagonal row gives V <= 44m.
            # Check every integer in the relaxation, including odd values.
            assert all(moment_loss(s, t, v) >= base for v in range(minimum, 44*m+1))
            candidates.append((base, t))
        worst, t = min(candidates)
        x = Fraction(cutoff, 1000)
        assert min(worst, high) >= x
        exp4 = sum(x**i / factorial(i) for i in range(5))
        margin = RECORD**2 * (total+529) * exp4 - 24**23 * total
        assert margin > 0
        print(total, t, worst, x, margin)


if __name__ == "__main__":
    verify()
