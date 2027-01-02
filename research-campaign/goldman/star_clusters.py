"""OpenAI Codex. Exact signed Laurent interpolation and Fourier estimates."""
from fractions import Fraction as Q
from math import comb

def weights(p,m):
    # D(p,p-i,p+m) / D(p,p,p+m)
    for i in range(p):
        yield Q((p-i)*comb(2*p,i)*m*(m+2*p),p*(m+i)*(m+2*p-i))

def audit(p,m):
    N=comb(2*p+m-1,m)
    row=list(weights(p,m))
    assert row[0]==1 and min(row)>0
    for i,w in enumerate(row):
        assert Q((p-i)*comb(2*p,i)*m,p*(m+i))<=w<=comb(2*p,i)
    def h(k):
        return comb(2*p+k-1,k) if k>=0 else 0
    for j in range(p):
        modes=(0,) if not j else (j,-j)
        def b(k):
            return sum(h(k-l) for l in modes)
        assert sum((-1)**i*w*b(-i) for i,w in enumerate(row))*N==b(m)
    return p

def modes(n):
    w=[Q(0)]*(n+1)
    for j in reversed(range(1,n+1)):
        w[j-1]=(Q(j==n,2)+(j-1)*w[j])/j
    assert max(map(abs,w))<=1
    assert all(2*(j*w[j-1]-(j-1)*w[j])==(j==n) for j in range(1,n+1))
    return n

if __name__=='__main__':
    assert __debug__
    rows=sum(audit(p,m) for p in range(2,31)
             for m in [1,p,2*p,2*p+1,7*p,91*p,10**7])
    print('Laurent equalities',rows,'mode equations',sum(modes(n) for n in range(1,65)))
