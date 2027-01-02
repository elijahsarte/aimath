"""Exact order-23 Schur complement filter. Run with Python 3.10+."""
from fractions import Fraction
from math import factorial, isqrt

RECORD = 2**22 * 662671875
LIMIT = RECORD**2 * 22 * (506 * 21)**21


def passes(total, degree, penalty):
    """Necessary condition only. Penalty sums k(k-1)/2 in one row."""
    r = 1 + 4 * degree
    energy = 22 + 8 * degree + 32 * penalty
    q = 23 * total - r*r
    b = 506**2 - 22 * energy - q
    return q > 0 and b > 0 and q * b**21 > LIMIT


def profiles(s):
    total = 23 + 8*s
    radius = isqrt(23 * total - 1)
    for d in range(-radius, radius + 1):
        if abs(1 + 4*d) > radius:
            continue
        # For each integer k, choose(k,2) >= max(-k, k-1, 0).
        for p in range(max(0, -d, d-22), (127-s)//4 + 1):
            if not passes(total, d, p):
                break
            yield d, p


def square_mass(s, t):
    return s + 2*t


def shifted_passes(s, t):
    """t is the upper-triangle sum of k(k-1)/2."""
    m = square_mass(s, t)
    total = 23 + 8*s
    # Round sqrt(2m) up to the nearest thousandth.
    u = isqrt(2*m*10**6 - 1) + 1
    x = Fraction(1000*m, 36000 + 4*u)
    exp_lower = sum(x**i / factorial(i) for i in range(7))
    return RECORD**2 * (total + 529) * exp_lower < 24**23 * total


def verify():
    # Check both normalizations directly on a mixed upper triangle.
    entries = [-2, -1, 0, 1, 2, 3] + [1]*12 + [0]*235
    s = sum(entries)
    t = sum(k*(k-1)//2 for k in entries)
    assert square_mass(s, t) == sum(k*k for k in entries)
    total = 23**2 + 2*sum(4*k-1 for k in entries)
    ordered_penalty = 2*sum(k*(k-1) for k in entries)
    assert 2*total + 16*ordered_penalty == 46 + 16*(s + 4*t)
    # Independent rational evaluation of the determinant bound at T=87.
    for r in range(5, 45, 4):
        q = Fraction(87*23-r*r, 506)
        residual = 506 - Fraction(30, 23) - q
        assert 23*q*(residual/21)**21 < RECORD**2
    assert passes(87, 0, 0)
    assert not passes(87, 1, 0)
    assert list(profiles(9)) == [(-1, 1), (0, 0), (0, 1), (1, 0), (2, 0)]
    survivors = []
    print("T min_d max_d max_row_penalty max_global_penalty")
    for s in range(8, 128):
        rows = list(profiles(s))
        lo, hi = min(rows)[0], max(rows)[0]
        assert (23*lo <= 2*s <= 23*hi) == (s > 8)
        allowed = [t for t in range((127-s)//4 + 1) if shifted_passes(s, t)]
        if allowed:
            survivors.extend((s, t) for t in allowed)
        if s <= 10:
            for m in range(s, 128):
                assert RECORD**2*(23+8*s+529)*(46+2*m) >= 24**23*(23+8*s)*(46+m)
        if s < 15:
            print(23 + 8*s, lo, hi, max(p for _, p in rows), max(allowed, default=None))
    assert [t for s, t in survivors if s == 11] == [0]
    assert [t for s, t in survivors if s == 12] == [0, 1, 2]
    print(len(survivors), "surviving (s,t) pairs")
    assert min(survivors) == (11, 0)


if __name__ == '__main__':
    verify()
