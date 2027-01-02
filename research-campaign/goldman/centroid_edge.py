"""OpenAI Codex. Exact identities for extension to the lower band edge."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def check(xs,ys,l,h):
    C=F(3,5)
    # N has all remaining roots negative.
    left=[F(-j,7) for j in range(1,l+1)]
    N=lambda s:C*prod(s-y for y in ys+left)
    D=lambda s:prod(s-x for x in xs)
    B=lambda s:N(s)/D(s)
    J=lambda v:prod(1-y*y/v for y in left)
    M=lambda v:v**(l+h-1)*prod(v-y*y for y in ys)/prod(v-x*x for x in xs)
    f=lambda s:(-1)**h*C*C*s**(1-2*h)*J(s*s)/(2*(s+1)*B(-s))
    mu=[N(x)/(x+1)/prod(x-t for t in xs if t!=x) for x in xs]
    for s in (F(1),F(9,7),F(17,5)):
        assert M(s*s)==B(s)/(2*s*(s+1)*f(s))
        assert M(s*s)==(-1)**h*B(s)*B(-s)*s**(2*h-2)/(C*C*J(s*s))
        if l+h>=1:
            assert B(s)==(C if h==0 else 0)+sum(a*(x+1)/(s-x) for x,a in zip(xs,mu))
            c=F(1)-sum(a/f(x) for x,a in zip(xs,mu) if x)
            assert M(s*s)==c/(s*s)+sum(a/f(x)/(s*s-x*x) for x,a in zip(xs,mu) if x)
            if not xs[0] and l+h==1:
                # f(0) from the leading terms of B(-s),J(s²).
                f0=(-1)**(h+l+1)*C*C*prod(y*y for y in left)/(2*mu[0])
                assert c*f0==mu[0]/2
            else:
                assert c==0
    return 1


if __name__=='__main__':
    assert __debug__
    checks=0
    for m in range(1,6):
        for xs in combinations([F(i,8) for i in range(8)],m):
            mid=[(x+y)/2 for x,y in zip(xs,xs[1:])]+[F(5,4)]
            for q in range(m+1):
                for l in range(m+1-q):
                    checks+=check(xs,mid[:q],l,m-q-l)
    print('exact edge and residue checks',checks)
