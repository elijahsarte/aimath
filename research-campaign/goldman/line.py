"""Exact rational certificates for the line-reciprocal sextic proof."""
from fractions import Fraction as F
from math import factorial
from itertools import combinations_with_replacement as multisets


def D(k, n):
    return F(2*k*factorial(n+2),
             factorial(2+k)*factorial(2-k)*factorial(n-3)*(n*n-k*k))


def check():
    assert [D(k,n) for n in (3,4) for k in (1,2)] == [5,4,16,10]
    # Thresholds S > L, r < U, where S is the reciprocal sum and r=|u|.
    L, U = F(27,10), F(2,5)
    assert L**2+L < 10
    assert (5+F(5,2)*L)*U > (L+1)/2+F(5,2)
    assert F(5,2)*U > F(1,2)
    assert F(3,8)*L**3 < 10
    for s in [L,F(4)]:
        assert F(3,8)*s**2 < 10*((s+1)*U-1)
    # The smaller S region can only occur for row three with a negative factor.
    K, V = F(12,5), F(41,100)
    assert K**2 < 6 and 6*V**2 > 1
    assert K/3 == F(4,5)
    R = F(13,20)
    def ratio(t):
        return (1-t)/(1-R*t)
    assert ratio(L/4)**4 < R*(R-U)/(1+U)
    assert 1+R/(1-3*R/5) < (1-R)/((1-K/3)*(1-R*K/3))
    assert ratio(K/3)**3 < R*(R-V)/(1+V)
    # Independent signed-grid regression. Test sufficient exclusion for every
    # input with potential violation, as detected by a phase-free upper bound.
    count = 0
    for nums in multisets(range(-8,9), 4):
        if sum(nums) < 0:
            continue
        xs = [F(a,8) for a in nums]
        s = sum(xs)
        e2 = (s*s-sum(a*a for a in xs))/2
        q = 1
        for a in xs:
            q *= (1-a)/(1-R*abs(a))
        for i in range(1,20):
            r = F(i,20)
            t = abs(1-s*r)
            bad3 = (s-e2/s + (e2/s)*t > 5*r+4*t if e2 > 0
                    else s+abs(e2)*r > 5*r+4*t)
            bad4 = abs(e2)+4*r > 16*r+10*t
            if bad3 or bad4:
                assert (1+r)*q < R*(R-r)
                count += 1
    assert count > 0
    print(count, 'possible row violations ruled out on the signed grid')


if __name__ == '__main__':
    check()
