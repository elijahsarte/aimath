"""Check every rational inequality for the complex-strip sextic argument."""
from fractions import Fraction as Q
from math import isqrt

R, eps, slope = Q(67,100), Q(2,25), Q(103,100)
L, U, K, V = Q(27,10), Q(3,8), Q(61,25), Q(41,100)


def line(x):
    return Q(123,200) - slope * (x - L/4)


def check():
    # S^2+|E| <= 5 for S <= 3/2. The two phase comparisons at larger S.
    assert (Q(3,2)**2)*Q(5,4) + 2 <= 5
    assert 8*Q(3,2)-8-Q(3,2)*Q(3,2)**2 > 0
    assert 8*4-8-Q(3,2)*4**2 == 0
    assert 6 > K*K and 6*V*V > 1
    assert L*L+L < 10
    assert (5+Q(5,2)*L)*U > (L+1)/2+Q(5,2)
    assert Q(5,2)*U > Q(1,2)
    # Fourth violation impossible at small S and large r.
    assert 2+L**2/4 < min(10,12/L)
    for x in (L,Q(4)):
        assert 2+x*x/4 < (12+10*x)*U-10
    # Upper bounds on the numerator and the absolute reciprocal modulus
    # on [i/N,(i+1)/N]. Round both square roots strictly upward.
    N = 20000
    scale = 10**8
    assert N % eps.denominator == 0
    def hyp(k):
        a = k*k + int(eps*N)**2
        s = isqrt(a*scale**2) + 1
        assert s*s > a*scale**2
        return Q(s, N*scale)
    for i in range(N):
        upper = hyp(N-i)
        bottom = 1 - R*hyp(i+1)
        assert bottom > 0 and upper < bottom * line(Q(i+1,N))
    assert line(L/4)**4 < R*(R-U)/(1+U)
    A = Q(251,250)
    assert A*A >= 1+eps**2
    assert 1+R/(1-R*(3-K+eps)) < slope/line(K/3)
    assert A*line(K/3)**3/(1-R*eps) < R*(R-V)/(1+V)
    print(N, "intervals cover [0,1]. Both signed cases passed.")


if __name__ == "__main__":
    check()
