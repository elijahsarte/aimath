"""OpenAI Codex. Exact coefficient and winding sign checks."""
from fractions import Fraction as Q
from math import comb


def verify(p):
    a=Q(1,p**4)
    m=-3*p*a*a
    h=a*a/2
    H={-2:h,-1:m-4*h,0:1-2*m+6*h,1:m-4*h-3*a*a/p,2:h-a*a/2}
    assert H[2]==0
    def coeff(j):
        return sum(u*comb(p+j-i-1,2*p-1) for i,u in H.items() if j-i>=p)
    W={k:(-1)**(p-k)*comb(2*p,p-k)*k*coeff(k)/p for k in range(p-2,p+1)}
    assert min(W.values())>0 and sum(W.values())==1
    assert W[p-2]/comb(2*p,2)==h*(p-2)/p
    r=Q(p,3*p-1)
    v=r*(p-1)/(3*p-2)
    n=2*p
    B=sum(w*Q(2*n*(n+p),n*n-k*k) for k,w in W.items())
    R=B/4
    real=coeff(n)/comb(n+p-1,2*p-1)
    assert real==R-a*a*v/2-3*a*a*r/p
    square=real**2+(a*r)**2
    assert (R-2*a*a/p)**2<square<(R-a*a/(2*p))**2


def trig(x,y):
    # x=tan(c), y=tan(d) with c the midpoint, d the half-gap.
    def cs(t):
        return ((1-t*t)/(1+t*t),2*t/(1+t*t))
    a,b=cs(x)
    c,d=cs(y)
    assert abs(x*y)<1
    m,n=cs((x-y)/(1+x*y))
    u,v=cs((x+y)/(1-x*y))
    assert m-u==2*b*d and v-n==2*a*d and d>0


if __name__=='__main__':
    assert __debug__
    for p in range(4,401):
        verify(p)
    for j in range(-15,16):
        for k in range(1,101):
            trig(Q(j,2000),Q(k,3))
    print(397,'deficits and',3100,'phase identities passed')
