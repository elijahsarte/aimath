"""Exact signed triangle and induced path sieve at s=16."""
from fractions import Fraction
from itertools import product
from math import factorial

from moment_loss import penalty
from row_compression import RECORD
from spectral_budget import frontier


def check_charges():
    assert penalty(-3) == penalty(4) == 6
    for a, b, c in product(range(-2, 4), repeat=3):
        p, q, r = map(penalty, (a, b, c))
        if p+q+r <= 5:
            hits = p*bool(b or c) + q*bool(c or a) + r*bool(a or b)
            assert 6*a*b*c <= 2*(a*b+b*c+c*a+hits)+6*(p*q+q*r+r*p)
        excess = int(a != 0)-a
        assert excess <= 2*p and excess <= p+1


def profiles():
    check_charges()
    assert frontier(16)[0] == 6
    x = Fraction(937, 2000)
    assert RECORD**2*680*sum(x**i/factorial(i) for i in range(7)) > 24**23*151
    assert Fraction(353*23-1024, 23*656) >= x
    allowed = set()
    for t in range(6):
        m = 16+2*t
        r = 583 if t <= 1 else 656
        root = 6 if t <= 1 else Fraction(29, 4)
        assert 2*m <= root**2 and (24+4*root)*151*680 <= r*8464
        for v in range(50, 353, 2):
            hits = min(21, (v-22)//5+2*t)
            # Bound the number of signed triangles directly.
            triangles = (v-2*m+2*t*hits+3*t*(t-1))//6
            correction = Fraction(23*v-1024, 23*r)
            if Fraction(m*m, 36*m+12*triangles)+correction < x:
                assert t == 0
                wedges = (v-32)//2
                for closed in range(triangles+1):
                    if Fraction(m*m, 36*m+12*closed)+correction < x:
                        allowed.add((v, wedges-3*closed))
    return allowed


if __name__ == "__main__":
    pairs = profiles()
    assert len(pairs) == 109
    assert max(v for v, _ in pairs) == 116
    assert max(p for _, p in pairs) == 13
    print("T=151: t=0, 109 (V,P) pairs, V <= 116, P <= 13")
