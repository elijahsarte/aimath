"""Exact rational checks for the shifted sparse starlike bound."""
from fractions import Fraction as Q
from itertools import product


def real_reciprocal_term(x, y):
    """Re(q/(1-q)) for q=x+iy, returned as an exact fraction."""
    den = (1-x)**2 + y*y
    assert den > 0
    return (x*(1-x)-y*y)/den


def check():
    count = 0
    for den in range(2, 24):
        for a, b in product(range(-den, den+1), repeat=2):
            x, y = Q(a, den), Q(b, den)
            r2 = x*x+y*y
            if r2 >= 1:
                continue
            lhs = real_reciprocal_term(x, y)
            # Re(q/(1-q)) is always greater than -1/2, so 1+lhs>0.
            assert 1+lhs > 0
            # lhs <= r/(1-r) iff r >= lhs/(1+lhs) when lhs>0.
            if lhs > 0:
                assert r2 >= (lhs/(1+lhs))**2
            count += 1

    for p in range(1, 16):
        for n in range(p+1, 32):
            d = n-p
            for r in (Q(0), Q(1, 7), Q(1, 2), Q(p, n),
                      min(Q(99, 100), Q(p, n))):
                if r < 1:
                    actual = p-d*r/(1-r)
                    simplified = (p-n*r)/(1-r)
                    assert actual == simplified
                    assert (actual > 0) == (r < Q(p, n))
    print(count, "rational q checks; sparse threshold identities exact")


if __name__ == "__main__":
    check()
