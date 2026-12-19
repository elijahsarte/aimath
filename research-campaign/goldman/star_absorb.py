"""OpenAI Codex. Exact complex truncated transport via pairs of rationals."""
from fractions import Fraction as Q
from math import factorial
from itertools import product

def check():
    columns=0
    for d in (1,2,3,5,8,13):
        for s,t in product((-1,1),repeat=2):
            U=[Q(0)]+[Q(s**j,(8*d)**j) for j in range(1,d+1)]
            V=[Q(0),Q(0)]+[Q(t**j,(5*d)**j) for j in range(2,d+1)]
            u,v=[sum(abs(c)*d**j for j,c in enumerate(a)) for a in (U,V)]
            assert u+v<=Q(1,4)
            a,b=[Q(1)],[Q(0)]
            for k in range(1,d+1):
                r=sum(j*(U[j]*a[k-j]-V[j]*b[k-j]) for j in range(1,k+1))
                i=sum(j*(U[j]*b[k-j]+V[j]*a[k-j]) for j in range(1,k+1))
                a.append(r/k)
                b.append(i/k)
            for k in range(d+1):
                re,im=[sum(factorial(k)//factorial(k-j)*abs(z[j])
                           for j in range(1,k+1)) for z in (a,b)]
                assert re<=2*(u+v*v) and im<=2*v
                columns+=1
    cases=0
    for h,delta,c in product(range(20),range(20),[Q(1,50),Q(1,2),Q(2)]):
        err=min(c,1)*(h+delta)/4
        assert -delta-c*h+2*err<=-min(c,1)*(h+delta)/2
        cases+=1
    print(columns,cases)

if __name__=='__main__':
    assert __debug__
    check()
