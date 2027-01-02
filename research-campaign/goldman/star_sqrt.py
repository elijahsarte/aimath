"""OpenAI Codex. Improved m-dependent derivative and localization inequalities."""
from fractions import Fraction as Q
from math import factorial,comb
from star_power import exp_series


def derivative():
    checks=0
    for m,d in ((1,18),(2,13),(7,11),(15,5),(18,1)):
        J=m+d
        n=8*J**2
        C=Q(n**m,comb(n+m-1,m))
        A=[Q(0),Q(n+d,n)]+[Q((-1)**j,n**(j-1)) for j in range(2,J+1)]
        a=exp_series(A)
        b=exp_series([-x for x in A])
        for j in range(J+1):
            assert max(abs(a[j]),abs(b[j]))*factorial(j)<=2
        for i in range(d+1):
            for l in range(1,m+i+1):
                # Differentiate the full convolution and compare to the
                # shortened expression. Indices below zero contribute zero.
                full=sum(b[j]*a[m+i-j-l] for j in range(i+1) if j+l<=m+i)
                full-=sum(b[j-l]*a[m+i-j] for j in range(l,i+1))
                rs=range(max(0,l-m),min(i,l-1)+1)
                short=sum(b[i-r]*a[m-l+r] for r in rs)
                assert full==short
                for r in rs:
                    prod=(factorial(i)//factorial(i-r))*(factorial(m)//factorial(m-l+r))
                    assert prod<=m*(m+i)**(l-1)
                assert abs(C*short)*factorial(i)<=4*l*m*(m+i)**(l-1)
                checks+=1
    return checks


def scales():
    checks=0
    for p in (101,1009,10007,100003):
        n=2*p
        for d in range(1,11):
            for m in (1,2,d,d+1,2*d,10*d,p,n,p**2):
                J=m+d
                eps=Q(J**2,p)
                alpha=Q(m,J)
                assert Q(m*d,n*n)<=alpha*eps
                assert Q(m*J,p)==alpha*eps
                if d*d<=p:
                    ratio=Q(1)
                    for i in range(d+1):
                        mu=Q(p-i,p)*Q(n+m,n+m-i)*ratio
                        assert Q(1,2)<=mu<=1
                        assert 1-mu<=Q((i+1)**2,p)
                        assert Q(m,m+i)*(1-mu)<=Q(m*J,p)
                        ratio*=Q(n-i,n)
                        checks+=1
    # K=2^16 and nv/d at least K ensure all removed factors
    # cost below 1/40 in the localized outer product, using exp(1)<3.
    K=2**16
    assert Q(8*3**4,K)<Q(1,40)
    assert Q(2*3**2,K)<Q(1,40)
    return checks


if __name__=='__main__':
    assert __debug__
    print('derivatives',derivative(),'weight tests',scales())
