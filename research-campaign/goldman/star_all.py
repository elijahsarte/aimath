"""OpenAI Codex. Exact checks of the centered-arc kernels and scaling."""
from fractions import Fraction as Q
from math import comb

def series(x,N=32):
    # sin(n phi)/sin(phi) = U_(n-1)(x) with x=cos(phi).
    u=[Q(0),Q(1)]
    for _ in range(2,N+1):
        u.append(2*x*u[-1]-u[-2])
    a=[k*y for k,y in enumerate(u)]
    poly=[1,-2*x,1]
    for k in range(N+1):
        assert sum(poly[i]*u[k-i] for i in range(min(k,2)+1))==(k==1)
        assert sum(poly[i]*poly[j]*a[k-i-j] for i in range(3) for j in range(3)
                   if i+j<=k)==(k==1)-(k==3)
    return len(u)

def proof():
    identities=sum(series(Q(t,64)) for t in range(-64,65))
    norms=0
    for p in range(1,31):
        for m in [2*p,2*p+1,4*p,7*p,100*p,1000*p]:
            v=Q(m,m+2*p)
            q=1-v
            assert Q(1,2)<=v<1 and 2*p*v==m*q
            assert comb(2*p+m-1,m)==q*comb(2*p+m,m)
            assert Q(m+2*p,2*p*m)==1/(2*p*v)
            assert 4*v*Q(7,22)**2>Q(1,5)
            # exp(q/8) <= 1/(1-q/8)
            assert v/(1-q/8)<=1-q/2
            norms+=1
    H=64
    assert 2*H-1>=32 and 14-H<-1
    assert Q(1,2)-Q(7,32)>0
    # (coefficient power of p, moment degree, target power after J^{-1})
    for power,d,net in [(1,1,Q(1,2)),(1,2,0),(2,2,1),(2,4,0)]:
        assert power-Q(d+1,2)+Q(1,2)==net
    print('kernel orders',identities,'scalings',norms)

if __name__=='__main__':
    assert __debug__
    proof()
