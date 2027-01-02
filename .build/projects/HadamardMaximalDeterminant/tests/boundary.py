"""Exact boundary sieve for T=143. No graph packages required."""
from fractions import Fraction
from itertools import product
from math import factorial, isqrt

from moment_loss import penalty
from row_compression import RECORD


def check_loss():
    for a, b, c in product(range(-1, 3), repeat=3):
        p, q, r = map(penalty, (a, b, c))
        if p+q+r <= 2:
            hits = p*bool(b or c) + q*bool(c or a) + r*bool(a or b)
            assert 6*a*b*c <= 2*(a*b+b*c+c*a+hits)+6*(p*q+q*r+r*p)
    x = Fraction(426, 1000)
    assert RECORD**2*672*sum(x**i/factorial(i) for i in range(5)) > 24**23*143
    assert 46*143*672 <= 523*8464 and 52*143*672 <= 591*8464
    assert Fraction(291*23-900, 23*591) >= x
    allowed = set()
    for t in range(5):
        for v in range(44, 291):
            m = 15+2*t
            charge = 56 if t <= 2 and v < 68 else 84
            b = 32*m+2*v+charge*t+6*t*(t-1)
            correction = Fraction(23*v-900, 23*(591 if t else 523))
            if Fraction(m*m, b)+correction < x:
                assert t == 0 and v <= 76
                for paths in range(9):
                    if Fraction(m*m, b-4*paths)+correction < x:
                        assert paths < 8
                        if (v-2*paths) % 6 == 0:
                            allowed.add((v, paths))
    assert max(v for v, p in allowed if p) == 68
    return allowed


def determinant(rows, border):
    # Bareiss elimination on 6I+K, optionally bordered by ones and a zero.
    n = len(rows)
    a = [[6 if i == j else (row >> j) & 1 for j in range(n)] + [1]*border
         for i, row in enumerate(rows)]
    if border:
        a.append([1]*n+[0])
    prev = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                num = pivot*a[i][j]-a[i][k]*a[k][j]
                assert num % prev == 0
                a[i][j] = num//prev
        prev = pivot
    return a[-1][-1]


def components():
    for n in range(1, 7):
        yield n, n*(n-1)//2, n*(n-1)**2, 0, 5**(n-1)*(5+n), n*5**(n-1)

    def grow(rows, paths):
        n = len(rows)
        deg = [r.bit_count() for r in rows]
        e = sum(deg)//2
        v = sum(d*d for d in deg)
        if v+max(0, 30-2*e) > 68:
            return
        yield n, e, v, paths, determinant(rows, 0), -determinant(rows, 1)
        if paths == 7 or e == 15:
            return
        for mask in range(1, 1 << n):
            d = mask.bit_count()
            if e+d > 15:
                continue
            # New paths centered at the new vertex, or ending there.
            neighbors = [i for i in range(n) if mask >> i & 1]
            inside = sum((rows[i] & mask).bit_count() for i in neighbors)
            extra = d*(d-1)//2 - inside//2 + sum(deg[i] for i in neighbors)-inside
            assert extra > 0
            if paths+extra <= 7:
                yield from grow(tuple(r | ((mask >> i & 1) << n)
                                      for i, r in enumerate(rows)) + (mask,), paths+extra)

    yield from grow((2, 5, 2), 1)


def verify():
    allowed = check_loss()
    parts = sorted(set(components()), reverse=True)
    totals = set()

    def visit(start, n, e, v, p, a, b):
        if n == 23:
            if e == 15 and (v, p) in allowed:
                totals.add((v, p, 4*a-b))
            return
        for i in range(start, len(parts)):
            size, edges, squares, paths, c, d = parts[i]
            if n+size <= 23 and e+edges <= 15 and p+paths <= 7 and v+squares <= 76:
                visit(i, n+size, e+edges, v+squares, p+paths, a*c, b*c+a*d)

    visit(0, 0, 0, 0, 0, 1, 0)
    above = [(v, p, z) for v, p, z in totals if z > (RECORD >> 22)**2]
    assert (len(parts), len(totals)) == (111, 226)
    assert above == [(44, 1, 440080790625000000)]
    assert all(isqrt(z)**2 != z for _, _, z in above)
    print("T=143: 111 component signatures, 226 totals, one above record, no square")


if __name__ == "__main__":
    verify()
