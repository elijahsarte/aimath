"""Exact Schur and overlap checks for a clique with mixed outside neighborhoods."""
from fractions import Fraction as F
from itertools import product

TARGET = 662671875**2


def shift(n, a, b, c):
    length = 20 + 3*n
    return (5+c)*length - 3*(5+a)*(5+b)


def check_pairs(n, cap):
    # Independently solve (5I + 3J/4)x = y for each clique coupling.
    sets = [mask for mask in range(1, 1 << n) if mask.bit_count() <= n-2]
    rows = [[F(3, 4) - ((mask >> i) & 1) for i in range(n)] for mask in sets]
    solutions = []
    for y in rows:
        x = [(v - 3*sum(y)/(20+3*n))/5 for v in y]
        assert [5*v + 3*sum(x)/4 for v in x] == y
        solutions.append(x)
    scale = 5*(20+3*n)
    for i, j in product(range(len(sets)), repeat=2):
        a, b = sets[i], sets[j]
        r = shift(n, a.bit_count(), b.bit_count(), (a & b).bit_count())
        assert r == scale*(F(1, 4) + sum(u*v for u, v in zip(rows[i], solutions[j])))
        assert 0 <= r <= cap
        assert cap*min(r, scale-r) >= min(cap, scale-cap)*r


def bound(n):
    m, length = 23-n, 20+3*n
    scale = 5*length
    shifts = [shift(n, a, a, a) for a in range(1, n-1)]
    assert min(shifts) == 11*(n+3)
    d = 6*scale-min(shifts)
    value = 5**(n-1)*length*F(d, scale)**m
    if n <= 5:
        cap = max(shifts)
        check_pairs(n, cap)
        lower = min(scale*m*m + F(length*h*h, n) - 3*(5*m+h)**2 - m*cap
                    for h in range(m*(n-2)+1))
        floor = lower.numerator // lower.denominator
        assert floor == {3: 17346, 4: 14649, 5: 13068}[n]
        t = {3: F(1), 4: F(4, 5), 5: F(1, 2)}[n]
        absolute = F(min(cap, scale-cap), cap)*floor
        assert absolute**2 >= m*(m-1)*(d*t)**2
        value /= 1 + 3*t*t/(6+4*t)
    assert value < TARGET
    return value


if __name__ == "__main__":
    best, size = max((bound(n), n) for n in range(3, 24))
    print("21 clique sizes, maximum floor", int(best), "at", size)
