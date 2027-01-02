"""OpenAI Codex. Rational checks of the finite-cluster factorizations."""
from fractions import Fraction as F
from math import prod
from itertools import combinations


def check(xs,ys,r):
    m=len(xs)
    assert len(ys)+r==m-1
    A=lambda v:v**r*prod(v-y*y for y in ys)
    D=lambda v:prod(v-x*x for x in xs)
    cs=[A(x*x)/prod(x*x-t*t for t in xs if t!=x) for x in xs]
    assert sum(cs)==1
    if all(c>0 for c in cs):
        assert not r and all(x<y<t for x,t,y in zip(xs,xs[1:],ys))
        assert sum(xs)-sum(ys)<=xs[-1]<1
    for v in (F(1),F(2),F(7,3)):
        assert A(v)/D(v)==sum(c/(v-x*x) for x,c in zip(xs,cs))
    # N has m roots, with all extra roots at -2.
    N=lambda s:(s+2)**(r+1)*prod(s-y for y in ys)
    P=lambda s:prod(s-x for x in xs)
    f=lambda s:(s+2)**(r+1)*prod(s+x for x in xs)/(2*s**(2*r+1)*(s+1)*prod(s+y for y in ys))
    for x,c in zip(xs,cs):
        w=N(x)/prod(x-t for t in xs if t!=x)/(x+1)
        if x:
            assert f(x)*c==w
        elif c:
            assert not r
            f0=prod(t for t in xs if t)/prod(ys)
            assert f0*c==w/2
    for s in (F(1),F(5,4),F(3)):
        assert N(s)/P(s)==2*s*(s+1)*f(s)*A(s*s)/D(s*s)
        assert f(s)*N(-s)/P(-s)==(-1)**(m+len(ys))*(4-s*s)**(r+1)/(2*s**(2*r+1)*(s+1))
    return 1


if __name__=='__main__':
    assert __debug__
    nodes=[F(j,8) for j in range(8)]
    roots=[F(j,8) for j in range(1,9,2)]+[F(5,3)]
    n=sum(check(xs,ys,m-1-q) for m in range(1,6) for xs in combinations(nodes,m)
          for q in range(m) for ys in combinations([v for v in roots if v not in xs],q))
    print('cluster checks',n)
