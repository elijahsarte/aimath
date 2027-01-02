"""Exact coverage for the optimized logarithmic bound at valence two."""
from math import isqrt
from fractions import Fraction as Q
from tail import ceildiv
S=10**18
GRID=10**8

def loglow(a,b):
    """Return a fixed-point lower bound for log(a/b) when a >= b."""
    assert a>=b>0
    def atanh_lower(y):
        total=0
        t=y
        for j in range(20):
            total+=t//(2*j+1)
            t=t*y*y//S//S
        return 2*total
    n=0
    while 2*b<=a:
        n+=1
        b*=2
    return n*atanh_lower(S//3)+atanh_lower((a-b)*S//(a+b))

def logupper(a,b):
    # log(a/b) = log(2^n) - log(2^n b/a), with log 2 < .693147180559946.
    n=0
    while b<a:
        n+=1
        b*=2
    return n*693147180559946000-loglow(b,a)

def estimate(r):
    a,b=r,GRID
    t=loglow(b,a)
    T=logupper(b,a)
    N=ceildiv(10*b,b-a)
    q=Q0=S
    x=y=z=0
    for n in range(1,N+1):
        q=q*a//b
        Q0=ceildiv(Q0*a,b)
        if n==1: continue
        x+=ceildiv(T*Q0*Q0,S*S-Q0*Q0)
        y+=ceildiv(2*S*Q0,n*(S+Q0))
        z+=ceildiv(S*S*(S-q),t*n*n*(S+q))
    x+=ceildiv(T*Q0*Q0*b*b,(S*S-Q0*Q0)*(b*b-a*a))
    y+=ceildiv(2*Q0*b,N*(b-a))
    z+=ceildiv(S*S,t*N)
    return y+2*(isqrt(x*z)+1)

def check():
    a=GRID//2
    last=999*GRID//1000
    cases=0
    while a<last:
        b=min(last,a+ceildiv(GRID-a,50))
        upper=estimate(b)
        lower=loglow(3*GRID**5,10*b*(GRID-a)**4)
        assert 2*upper<lower,(a,b,upper,lower)
        a=b
        cases+=1
    print(cases,"optimized radial intervals")

if __name__=='__main__':
    check()
    from math import factorial
    def explow(x):
        return sum(x**j/factorial(j) for j in range(19))
    assert explow(Q(693147180559946000,10**18))>2
    assert explow(Q(1136,1000))>Q(1000,323)
    def threshold(n):
        r=Q(n,n+3)
        return Q(27,4)*(1-Q(1,n*n))*r**(n+3)
    assert threshold(59)>Q(3,10)+Q(6,5)*Q(3,62)**3
    assert threshold(2997)>Q(323,1000)+Q(6,5)*Q(1,1000)**3
