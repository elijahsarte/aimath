"""Exact margins for a nonvanishing first logarithmic coefficient."""
from fractions import Fraction as Q
from math import factorial
from cones import SCALE, BASE, CONES, bound, growth, test
from double_tail import GRID, S, loglow, estimate
from tail import ceildiv, integral

DELTA = Q(1, 100)

def endpoint(p, j, a, b, c, d):
    assert 0 < c <= 2*d
    size = bound(a, b, c, d) + ceildiv(SCALE*c*a, 200*d*b)
    assert size < SCALE
    test(p, j, a, b, c, d, growth(size, c, d))

def short():
    assert 2*Q(5, 9)**2 < 1
    end = 3
    for lo, hi, *args in BASE[:3]:
        assert lo == end < hi
        for j in (lo, hi):
            endpoint(2, j, *args)
        end = hi
    assert end == 44
    end = 1
    for start, lo, hi, *args in CONES[:3] + [(3, 60, 100, 979, 1000, 2, 5)]:
        assert start == 3 and lo == end < hi
        for p in range(3, 6):
            for j in (p*lo, p*hi):
                endpoint(p, j, *args)
        end = hi
    assert end == 100
    print('30 endpoint comparisons passed')

def radial():
    a, last = GRID//2, 999*GRID//1000
    count = 0
    while a < last:
        b = min(last, a+ceildiv(GRID-a, 50))
        assert 2*estimate(b) + 4*S*DELTA < loglow(3*GRID**5, 10*b*(GRID-a)**4)
        a = b
        count += 1
    assert count == 308
    print(count, 'radial intervals passed')

def tails():
    assert integral(1000) < Q(1425,1000)
    def explow(x):
        return sum(x**i/factorial(i) for i in range(16))
    # U(r) <= -2log(1-r) -2r + 1.425 + .02
    assert explow(2*(2*Q(999,1000)-Q(1445,1000))) * Q(1,3) > 1
    def W(n):
        return Q(27,4)*(1-Q(1,n*n))*Q(n,n+3)**(n+3)
    assert W(47) > Q(3,10)+Q(6,5)*Q(3,49)**3
    assert W(2997) > Q(1,3)+Q(6,5)*Q(1,1000)**3
    A = Q(643,1000)
    E = Q(68,25)
    assert A*explow(Q(17,9)-Q(1445,1000)) > 1
    C = 18*Q(18,61)**5+Q(3,5)*Q(61,60)
    assert A**3*C*factorial(5)*E**5 < 5**5
    C = 18*Q(18,51)**7+Q(4,7)*Q(51,50)
    assert 7*(C*E*A**4)**2 < 1
    assert 9*A*A < 7
    print('Tail comparisons passed')

if __name__ == '__main__':
    short()
    tails()
    radial()
