"""Order 23 clique restrictions, using integer arithmetic throughout."""
from fractions import Fraction
from math import isqrt

TARGET = 662671875**2
UNIT = 10000


def audit_shifts(n):
    length = 20 + 3*n
    r = 5*(n+5)
    # k,l count neighbors, h counts common neighbors.
    def shift(k, l, h):
        return length*(5+n-k-l+h) - 3*(5+n-k)*(5+n-l)

    for k in range(n):
        assert shift(k, k, k) >= (r, 8*(n+4), 11*(n+3))[min(k, 2)]
        for l in range(k, n):
            if k and l > 1:
                continue
            floor = (r if l == 0 else r-5 if l == 1 else 30) if k == 0 else r-13
            for h in range(max(0, k+l-n), k+1):
                x = shift(k, l, h)
                assert floor <= min(x, 5*length-x)


def ratio(n, z, o):
    p = 23-n-z-o
    length = 20+3*n
    s, r = 5*length, 5*(n+5)
    d = 6*s-r
    product = d**z * (6*s-8*(n+4))**o * (6*s-11*(n+3))**p
    base = Fraction(5**(n-1)*length*product, TARGET*s**(23-n))
    if n > 14:
        return base
    energy = (z*(z-1)*r*r + 2*z*o*(r-5)**2
              + o*(o-1)*(r-13)**2 + 1800*z*p)
    t = Fraction(isqrt(UNIT**2*energy)//d, UNIT)
    c = Fraction(19, 20) if n >= 13 else Fraction(1)
    assert c*c*(23-n) >= 22-n
    y = 3*t*t/(6+4*c*t)
    return base/(1+y+y*y/2)


def survey():
    for n in range(6, 24):
        audit_shifts(n)
        rows = {(z+o, z): ratio(n, z, o)
                for z in range(24-n) for o in range(24-n-z)}
        live = [pair for pair, value in rows.items() if value >= 1]
        if n >= 14:
            assert not live
            print(n, "excluded, maximum ratio", float(max(rows.values())))
        else:
            floors = tuple(map(min, zip(*live)))
            print(n, floors)
            yield floors


def cubic_survey():
    """Uniform determinant bounds after eliminating the zero-neighbor block."""
    from itertools import product
    from math import comb

    d, r, s = 1680, 90, 295
    for z in range(8, 11):
        for a, b, c in product((-r, s-r), repeat=3):
            excess = a*a+b*b+c*c-3*r*r
            assert 2*(z-2)*(a*b*c+r**3) <= d*excess

        # Check each outside degree, allowing arbitrary edges to the block.
        for k in range(1, 13):
            diagonal = 6*s-(18-k)*(5+3*k)
            coupling = min(abs(s*edge-r+5*k) for edge in (0, 1))
            correction = Fraction(z*coupling**2, d+(z-1)*(s-r))
            assert diagonal-correction <= 1618

        x = Fraction(r, d)
        y = comb(z, 2)*x*x + 2*comb(z, 3)*x**3
        base = Fraction(5**12*59*d**z*1618**(10-z), TARGET*s**10)
        upper = base/(1+y+y*y/2)
        assert upper < 1
        print("13 excluded, z =", z, "ratio bound", float(upper))


if __name__ == "__main__":
    assert list(survey()) == [(1, 0), (3, 0), (4, 0), (5, 1),
                              (6, 3), (7, 5), (8, 6), (9, 8)]
    cubic_survey()
