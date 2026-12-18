"""OpenAI Codex. Exact checks of the zero set and sharpness computations."""
from fractions import Fraction as Q
from math import comb


def column(p,k):
    m=p-k
    D=comb(2*p,m)
    a=[(-1)**j*comb(2*p,m-j) for j in range(m+1)]
    A=[0]*(2*p)
    for j,h in enumerate(a):
        A[p-j-1]+=h
        A[p-j]-=h
    A[p]+=2*D
    for j in range(1,m+1):
        A[p+j-1]-=a[j]
        A[p+j]+=a[j]
    assert A==A[::-1]
    assert A[p+m] and not any(A[p+m+1:])
    for n in list(range(1,p+1))+[p+1,2*p,3*p+7]:
        value=sum(h*comb(2*p+n-1-i,2*p) for i,h in enumerate(A) if h and i<n)
        if n<=p:
            assert value==((-1)**m if n==k else 0)
        else:
            assert Q(value,D*comb(n+p-1,2*p))==Q(2*n*(n+p),n*n-k*k)


def sharp(p):
    r=Q(p,3*p-1)
    v=Q(p*(p-1),(3*p-1)*(3*p-2))
    a=Q(1,p*p)
    assert v-r*r==-r*(1-r)/(3*p-2)
    direct=Q(comb(3*p-2,2*p-1),comb(3*p-1,2*p-1))
    assert direct==r
    assert Q(comb(3*p-3,2*p-1),comb(3*p-1,2*p-1))==v
    square=(1-a*a*(v/2+3*r/p))**2+(a*r)**2
    # The deficit is 4(1-sqrt(square)).
    assert (1-2*a*a/p)**2<square<(1-a*a/(2*p))**2
    z=2*r-1
    s=(1+z)/(1-z)
    assert s*(z-1)+z==-1
    assert s*(z-1)**2+2*z*(z-1)==(z-1)**2


if __name__=='__main__':
    assert __debug__
    for p in range(2,31):
        for k in range(1,p+1):
            column(p,k)
    for p in range(3,401):
        sharp(p)
    print(464,'extremal columns and',398,'sharpness checks passed')
