"""OpenAI Codex. Exact reflected and interlacing factorization controls."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def control(xs,ys,left,h,scale):
    l=len(left)
    r=l+h-1
    m=len(xs)
    assert len(ys)+l+h==m
    L=lambda s:prod(s-v for v in left)
    B=lambda s:scale*L(s)*prod(s-y for y in ys)/prod(s-x for x in xs)
    A=lambda t:t**r*prod(t-y*y for y in ys)
    D=lambda t:prod(t-x*x for x in xs)
    for s in [F(1),F(9,7),F(11,3)]:
        f=B(s)*D(s*s)/A(s*s)/(2*s*(s+1))
        assert f==(-1)**(h+l)*scale**2*L(s)*L(-s)/(2*s**(2*r+1)*(s+1)*B(-s))
        assert A(s*s)/D(s*s)==(-1)**(h+l)*s**(2*r)*B(s)*B(-s)/(scale**2*L(s)*L(-s))
    return 1


def spectral(xs,ys):
    m=len(xs)
    lambdas=[F(1)*prod(x*x-y*y for y in ys)/prod(x*x-z*z for z in xs if z!=x) for x in xs]
    mus=[F(1)*prod(x-y for y in ys)/prod(x-z for z in xs if z!=x) for x in xs]
    assert min(lambdas+mus)>0 and sum(lambdas)==sum(mus)==1
    M=lambda v:sum(c/(v-x*x) for c,x in zip(lambdas,xs))
    U=lambda s:sum(c*s/(s-x) for c,x in zip(mus,xs))
    for s in [F(1),F(9,7),F(11,3)]:
        assert U(s)*U(-s)==s*s*M(s*s)
    assert sum(x*c for x,c in zip(xs,mus))==sum(xs)-sum(ys)<=max(xs)
    return 1


if __name__=='__main__':
    assert __debug__
    total=checks=0
    for m in range(1,6):
        for xs in combinations([F(i,10) for i in range(1,9)],m):
            mid=[(x+y)/2 for x,y in zip(xs,xs[1:])]
            checks+=spectral(xs,mid)
            for q in range(m+1):
                for l in range(m+1-q):
                    total+=control(xs,(mid+[F(7,3)])[:q],[F(-i,11) for i in range(l)],
                                   m-q-l,F(-3,7))
    print('exact reflections and spectral factors',total,checks)
