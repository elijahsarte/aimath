"""OpenAI Codex. Exact weighted triangular and exponential bounds."""
from fractions import Fraction as Q
from math import comb,factorial as f

def check():
    n=tiles=0
    for d in range(1,81):
        for i in range(d+1):
            assert sum(comb(i,k) for k in range(i+1))==2**i
            assert sum((-1)**k*comb(i,k) for k in range(i+1))==int(i==0)
            assert Q(d**i,f(i))<=3**d
            n+=1
        for m in [1,3,11,17,101,1023]:
            for k in range(d+1):
                assert Q(1,comb(m+k,k))<=1
                assert (1+m+k)*Q(m,(m+k)*(m+k+1))<=1
                tiles+=1
    scaled=0
    # Dominating powers, including the first-order nearly real slack.
    for p in [10**30,10**40,10**50]:
        m=10**(len(str(p))//10)
        d=len(str(p))
        n2=2*p
        h=m+d
        assert h**2<p
        for k in range(1,d+1):
            assert Q(f(k),m**k)<=Q(1,m)
            assert Q(f(k)*32**k,n2**k)<=Q(32,n2)
            assert Q(1,comb(m+k,k))<=Q(1,m+1)
            scaled+=1
    print('triangular tests',n,'row ratios',tiles,'mode caps',scaled)

if __name__=='__main__':
    assert __debug__
    check()
