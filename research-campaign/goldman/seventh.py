"""Exact scalar checks for bivalent degree-seven rows from the fifth onwards."""
from fractions import Fraction as Q
from math import comb, factorial


def weight(n,k):
    return Q(2*k*factorial(n+2),factorial(2+k)*factorial(2-k)*factorial(n-3)*(n*n-k*k))


def check():
    a,b = weight(5,1), weight(5,2)
    assert (a,b) == (35,20)
    cutoff = Q(3,10)
    assert 3/cutoff**2 < a
    small = []
    for s in [Q(0),Q(1)]:
        for T in [Q(0),cutoff]:
            small.append(a*T*s+b*(1-T*(Q(5,2)+3*s*s/10))-Q(26,6)-T)
    assert min(small) == Q(11,30)
    for s in [Q(1),Q(5)]:
        assert a*s >= 11*(Q(5,2)+3*s*s/10)
    assert b >= 11 > 10+cutoff
    for n in [5,6,7]:
        assert weight(n,1) >= comb(6,n-1)
        assert weight(n,2) >= comb(5,n-2)
        if n >= 6:
            assert min(weight(n,1)/5,weight(n,2)) >= comb(5,n-2)+comb(5,n-1)
    print("Small-sum fifth margin",min(small))


if __name__ == "__main__":
    check()
