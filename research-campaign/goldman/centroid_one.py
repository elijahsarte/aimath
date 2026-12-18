"""OpenAI Codex. Exact reciprocal completion and tangent phase controls."""
from fractions import Fraction as F
from math import comb

def col(p,k):
    m=p-k
    a=[F(comb(2*p,m-j),comb(2*p,m)) for j in range(m+1)]
    G=[F(2)]+[F(0)]*m
    C=[F(0)]*(2*p)
    for j,x in enumerate(a):
        C[p-1-j]+=(-1)**j*x
        C[p-j]-=(-1)**j*x
        if j:
            G[j-1]+=(-1)**(j-1)*x
            G[j]-=(-1)**(j-1)*x
    for j,x in enumerate(G):
        C[p+j]+=x
    assert C==C[::-1]
    for n in range(p+1,2*p+8):
        h=comb(n+p-1,2*p)
        r=lambda j:F(comb(n+p-1-j,2*p),h) if n>p+j else F(0)
        assert sum(x*r(j) for j,x in enumerate(G))==1+F(n+p,n+k)
        assert sum(x*comb(n+2*p-1-i,2*p) for i,x in enumerate(C) if i<n)==h*F(2*n*(n+p),n*n-k*k)
        if m>=2:
            v=sum((-1)**(j-2)*a[j]*(r(j-1)-r(j)) for j in range(2,m+1))
            assert v==2+a[1]*(1-r(1))-sum(x*r(j) for j,x in enumerate(G))
            assert 0<=v<=a[2]*(r(1)-r(2))
    return p+7

def general(p,k,d):
    m=p-k
    assert d<m
    a=[F(comb(2*p,m-j),comb(2*p,m)) for j in range(m+1)]
    G=[F(2)]+[F(0)]*m
    tail=[F(0)]*(m+1)
    for j in range(1,m+1):
        for index,s in ((j-1,1),(j,-1)):
            G[index]+=s*(-1)**(j-1)*a[j]
            if j>d:
                tail[index]-=s*(-1)**(j-1)*a[j]
    assert all(G[i]+tail[i]==0 for i in range(d+1,m+1))
    assert tail[d+1]*(-1)**d>=a[d+1]
    for n in (p+1,p+2,p+d+2,2*p,100*p):
        h=comb(n+p-1,2*p)
        r=lambda j:F(comb(n+p-1-j,2*p),h) if n>p+j else F(0)
        assert 0<=sum(t*r(i) for i,t in enumerate(tail))*(-1)**(d+1)<=a[d+1]*(r(d)-r(d+1))
    return 1


def tangent(t,i,c,h):
    B=2*t/(t-1)
    cost=B*i*i/2
    assert cost+i*c+(1-1/t)*c*c/4==(i+(t-1)*c/(2*t))**2*t/(t-1)
    assert F(t+1,t)<F(2*(t+1),t)
    z=(t-1)/(t+1)
    assert (1-1/t)*(1+z)**2/4==z*(1+z)/2
    assert -z*(1-z)/(1+h*z)==-z*(1-z)+h*z*z*(1-z)/(1+h*z)

if __name__=='__main__':
    assert __debug__
    n=sum(col(p,k) for p in range(1,33) for k in range(1,p+1))
    m=0
    for u in range(1,26):
        for i in range(-5,6):
            for c in range(-4,5):
                tangent(1+F(u,5),F(i,7),F(c,3),F(u,25))
                m+=1
    q=sum(general(p,k,d) for p in range(3,22) for k in range(1,p-1) for d in range(1,p-k))
    print('reciprocal rows',n,'phase checks',m,'higher tails',q)
