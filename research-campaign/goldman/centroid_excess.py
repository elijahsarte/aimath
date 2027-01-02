"""OpenAI Codex. Meromorphic reflection and free polynomial transfer checks."""
from fractions import Fraction as F
from itertools import combinations
from math import comb,prod


def reflected(xs,e,h,q):
    m=len(xs)
    y=[F(-i,17) for i in range(1,m+e-h-q+1)]
    z=[F(i,23) for i in range(1,q+1)]
    C=F(-5,7)
    B=lambda s:C*prod(s-r for r in y+z)/(s+1)**e/prod(s-x for x in xs)
    J=lambda v:prod(1-j*j/v for j in y)
    M=lambda v:v**(m-1-q)*prod(v-r*r for r in z)/prod(v-x*x for x in xs)
    for s in (F(9,8),F(7,5),F(3,2)):
        v=s*s
        assert M(v)==(-1)**h*s**(2*h-2)*B(s)*B(-s)*(1-1/v)**e/(C*C*J(v))
        f=(-1)**h*C*C*s**(1-2*h)*J(v)/(2*(s+1)*B(-s)*(1-1/v)**e)
        assert B(s)==2*s*(s+1)*f*M(v)
        if len(y)<=e:
            V=lambda u:u**(e-len(y))*prod(u-r for r in y)/(u+1)**e
            assert V(s)*V(-s)==J(v)/(1-1/v)**e
    return 1


def transfer(p,d):
    W=[F((-1)**k*(k+1),p+1) for k in range(p)]
    U=[F(2*j-3,7) for j in range(d+1)]
    P=[F(0)]*p+U
    for k,w in enumerate(W,1):
        m=p-k
        D=comb(2*p,m)
        for i in range(m+1):
            P[k-1+i]+=w*(-1)**(m+i)*comb(2*p+1,i)/D
        P[p]-=w
    for n in range(p+1,p+d+5):
        h=comb(n+p-1,2*p)
        T=sum(a*comb(n+2*p-1-j,2*p)/h for j,a in enumerate(P) if j<n)
        free=sum(a*comb(n+p-1-j,2*p)/h for j,a in enumerate(U) if j<n-p)
        assert T==free+sum(w*(p+k)/(n-k) for k,w in enumerate(W,1))
    return d+4


if __name__=='__main__':
    assert __debug__
    tests=sum(reflected(xs,e,h,q) for m in range(1,4)
              for xs in combinations([F(j,4) for j in range(5)],m)
              for e in range(5) for h in range(1+m+e) for q in range(1+m+e-h))
    print('exact excess checks',tests,sum(transfer(p,d) for p in range(1,21) for d in range(10)))
