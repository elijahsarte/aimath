"""OpenAI Codex. Rational checks for polynomials outside the lift closure."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, isqrt


def weight_first(p, j):
    return Q(j, p+1)*comb(2*p+2, p+1-j)


def parameters(n, m, odd):
    if odd:
        delta = Q(1, 128*n*(m+1)*(2*m+1)**(n-3))
    else:
        delta = Q(1, 8*n)
    eps = delta**2/(2*n)
    return delta, eps, (1+eps)/n


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n)+1))


def check():
    scalar = differences = 0
    for n in range(3, 24):
        delta, eps, _ = parameters(n, 1, False)
        assert delta**2 == 2*n*eps and 2*delta/(1-delta) <= Q(1,3*n)
        assert (1+Q(1,3*n))**n < Q(3,2)
        for x,y,z in combinations_with_replacement([Q(-2),Q(-1,2),Q(0),Q(1,3),Q(2)],3):
            if not x < y < z:
                continue
            expanded = sum(x**i*y**j*z**(n-2-i-j)
                           for i in range(n-1) for j in range(n-1-i))
            exact = ((z**n-y**n)/(z-y)-(y**n-x**n)/(y-x))/(z-x)
            assert expanded == exact
            differences += 1

    for m in range(1, 19):
        n = 3*m+1
        d, eps, a = parameters(n, m, False)
        assert n-1>2*m-1 and (n-1)%m==0 and m*a<1
        assert weight_first(2*m,m)>=2*m
        scalar += 1
        for q in range(2*m+3, 100):
            if not prime(q):
                continue
            n = q+1
            d, eps, a = parameters(n,m,True)
            assert n-1>2*m and d<=Q(1,8*n) and d*d==2*n*eps
            assert a<Q(1,3) and eps/n<d and 1+a*n<3
            assert 11*d*(m+1) < (1-Q(1,n))*Q(1,(2*m+1)**(q-2))
            assert weight_first(2*m+1,1)>Q(4,3)*3**m
            scalar += 1
    print(scalar, differences)


if __name__=='__main__':
    check()
