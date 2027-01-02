"""OpenAI Codex. Exact truncated inverse derivatives and Blaschke flux prices."""
from fractions import Fraction as Q
from math import comb, factorial

def exp_series(a):
    b=[Q(1)]
    for k in range(1,len(a)):
        b.append(sum(j*a[j]*b[k-j] for j in range(1,k+1))/k)
    return b

def check():
    checks=flux=0
    for n in (24,48,100,298):
        a=[Q(0)]+[Q(2*j+1,n**j) for j in range(1,25)]
        for seed in [a,[Q(0)]+[Q(n,j*n**j) for j in range(1,25)]]:
            A=exp_series(seed)
            B=exp_series([-x for x in seed])
            for m in range(1,13):
                C=Q(n**m,comb(n+m-1,m))
                for i in range(13):
                    if seed!=a:
                        tail=sum(B[j]*A[m+i-j] for j in range(i+1))
                        corr=sum(B[i-j]*A[m-j]/n**(2*j) for j in range(1,min(m,i)+1))
                        weight=Q(m*(n-2*i)*(n+m),(m+i)*n*(n+m-i)*factorial(i))
                        for j in range(i):weight*=Q(n-j,n)
                        assert C*(tail+corr)==(-1)**i*weight
                    for ell in range(1,m+i+1):
                        # Differentiate both factors against their explicit shifts.
                        full=sum(B[j]*A[m+i-ell-j] for j in range(min(i,m+i-ell)+1))
                        full-=sum(B[j-ell]*A[m+i-j] for j in range(ell,i+1))
                        short=sum(B[j]*A[m+i-ell-j] for j in range(max(0,i-ell+1),min(i,m+i-ell)+1))
                        assert full==short
                        checks+=1
    for a in [Q(j,32) for j in range(33)]:
        for t in [Q(j,32) for j in range(-32,33)]:
            if a<1:
                assert (1-a*a)/(1+a*a-2*a*t)>=(1-a)/(1+a)
            assert 1-(1-a)/(1+a)<=2*a
            flux+=1
    print('truncated derivatives',checks,'flux',flux)

if __name__=='__main__':
    assert __debug__
    check()
