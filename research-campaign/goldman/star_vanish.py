"""OpenAI Codex. Rational integral checks for the comparison kernel."""
from fractions import Fraction as Q
from math import comb

def mass(n,m):
    return Q(comb(n+m-1,m)*n**n*m**m,(n+m)**(n+m))

def check():
    cases=0
    for n in (10,20,50,100,200,500,1000,2000):
        for m in (1,2,5,n//4,n//2,n):
            v=Q(m,n+m)
            assert n*v==m*(1-v)
            # Exact normalized angular mass, tested after squaring.
            value=m*mass(n,m)**2
            assert Q(1,16)<value<Q(1,4)
            for k in range(1,10):
                # Integral of T exp(ik φ) / I vanishes for k>m.
                ratio=Q(comb(n+m-k-1,m-k),comb(n+m-1,m))/v**k if k<=m else Q(0)
                prev=Q(1)
                for j in range(k):
                    prev*=Q(max(m-j,0),n+m-j-1)/v
                assert ratio==prev
                cases+=1
    print('kernel modes',cases)

if __name__=='__main__':
    assert __debug__
    check()
