"""Exact arithmetic certificate and complex-grid regressions for both sextic rows."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def check():
    # The centered cubic route starts at |S| = 4/13.
    K = Q(4, 13)
    assert 1+K/2 == 15*K/4
    # Tiny S at T=2/5 and T=0. Difference uses 4-4T(2+s²/4)
    # +5Ts - s - T*(4/3+2s+s³/6).
    assert 4-K > 0
    assert Q(4, 1)-Q(2, 5)*(8+K*K+Q(4,3)+K**3/6) > 0
    assert (5-2)*Q(2,5) >= 1

    # Fourth row, first in the zero fiber, then in the opposite fiber.
    assert (K**3+4)/3 < 16
    start = Q(16,5)
    assert 4*start-start**2/2-2 == Q(142,25) > Q(16,3)
    assert Q(2)/Q(16,3) == Q(3,8)
    corners = [16*T*s+10*(1-T*(2+s*s/4))-(2+s*s/4)-T
               for T in (Q(0),Q(3,8)) for s in (Q(0),Q(4))]
    assert corners == [8,4,Q(1,8),Q(41,8)]
    print("Fourth row slack at corners", corners)

    # Integer arithmetic on a scaled Gaussian grid. Products and sums here
    # are pairs, so neither floating-point complex arithmetic nor tolerances enter.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c-b*d, a*d+b*c
    def sub(x,y):
        return x[0]-y[0],x[1]-y[1]
    def add(xs):
        return tuple(map(sum,zip(*xs)))
    def sq(x):
        return x[0]**2+x[1]**2
    def scale(x,n):
        return n*x[0],n*x[1]
    m=3
    grid=[(a,b) for a in range(-m,m+1) for b in range(-m,m+1) if a*a+b*b<=m*m]
    tiny=large=0
    for a,b,c,d in combinations_with_replacement(grid,4):
        A=(a,b,c,d)
        s=add(A)
        e=add(mul(x,y) for i,x in enumerate(A) for y in A[:i])
        f=add(mul(mul(x,y),z) for i,x in enumerate(A)
              for j,y in enumerate(A[:i]) for z in A[:j])
        h=sub(mul(s,e),f)
        assert scale(h,3)==sub(mul(mul(s,s),s),add(mul(mul(x,x),x) for x in A))
        assert 16*sq(e)<=(8*m*m+sq(s))**2
        if sq(s)>=K*K*m*m:
            assert sq(h)<=25*m**4*sq(s)
            large+=1
        else:
            assert 36*sq(f)<=(K**3+12*K+8)**2*m**6
            tiny+=1
    print("Small and large reciprocal sums",tiny,large)


if __name__ == "__main__":
    check()
