"""OpenAI Codex. Scalar controls for the degree-limited imaginary tangent."""
from fractions import Fraction as F
from math import comb
from itertools import product

def check(p,k):
    m=p-k
    ratios=[F(comb(2*p,m-j),comb(2*p,m)) if j<=m else F(0) for j in range(p+2)]
    G=[F(2)]+[F(0)]*p
    for j in range(1,p+1):
        G[j-1]+=(-1)**(j-1)*ratios[j]
        G[j]-=(-1)**(j-1)*ratios[j]
    for j in range(1,p+1):
        assert G[j]==(-1)**j*(ratios[j]+ratios[j+1])
    assert -G[1]==F(m,p+k+1)+F(m*(m-1),(p+k+1)*(p+k+2))
    return p

def poly(d,J):
    P=[a+b for a,b in zip((0,)+J,J+(0,))]
    degree=max(j for j,x in enumerate(P) if x)
    Z=[F(0)]*(2*d+1)
    for i,x in enumerate(J):
        for j,y in enumerate(J):
            for k in (1,2):
                Z[i+j+k]+=F(x*y,2)
    assert Z[2*degree]==F(P[degree]**2,2)
    if degree>(d+1)//2:
        assert any(Z[d+2:])
    elif degree*2==d+1:
        assert Z[d+1]>0 and d%2==1
        if d==1:
            assert Z[1]==Z[2]==F(P[1]**2,2)
    else:
        assert not any(Z[d+1:])
    return 1

if __name__=='__main__':
    assert __debug__
    print(sum(check(p,k) for p in range(1,32) for k in range(1,p+1)),
          sum(poly(d,J) for d in range(1,7) for J in product((-1,0,1),repeat=d) if any(J)))
