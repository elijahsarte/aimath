"""Exact arithmetic for the signed-area gap and stability formulas."""
from fractions import Fraction as Q
from math import comb


def D(p,j):
    return comb(2*p+j-1,j)


def power(c, alpha):
    """Coefficients of (1 + sum c_i z^i)^alpha by logarithmic differentiation."""
    assert c[0]==1
    b=[Q(1)]
    for n in range(1,len(c)):
        b.append(sum(((1+alpha)*i-n)*c[i]*b[n-i] for i in range(1,n+1))/n)
    return b


def check(p,d):
    # Factorial majorant at the pth coefficient.
    from math import factorial
    for j in range(d,3*d):
        n=p+j
        assert D(p,j)==Q(2*p*factorial(n+p),factorial(2*p)*factorial(n-p-1)*(n*n-p*p))
        assert D(p,j)>=Q(2*p,j)
    if d>=2:
        assert D(p,2*d)>p*(2*p+1)>=Q(p*(2*p+3*d),d*d)

    # Equality family, phase +1.
    alpha=Q(d,2*p)
    a=power([Q(1)]+[Q(0)]*(d-1)+[Q(-1)]+[Q(0)]*(3*d),-1/alpha)
    assert a[d]==1/alpha and a[2*d]==Q(p*(2*p+d),d*d)
    b=power(a,-alpha)
    assert b[0]==1 and b[d]==-1 and sum(map(abs,b))==2

    # Algebraic regression data, not assertions of valence.
    a=[Q(1)]+[Q(0)]*(d-1)+[Q((-1)**i*(p+i),p+d+i) for i in range(d+1)]
    mass=sum(x*x for x in a[d:2*d])
    moment=sum(j*a[j]**2 for j in range(d,2*d))
    lam=moment/mass
    assert d<=lam<2*d
    assert sum(lam*(2*j-lam)*a[j]**2 for j in range(d,2*d))==moment**2/mass
    b=power(a,-lam/(2*p))
    assert all(b[j]==-lam*a[j]/(2*p) for j in range(d,2*d))
    assert b[2*d]==-lam/(2*p)*(a[2*d]-(1+lam/(2*p))*a[d]**2/2)


if __name__=="__main__":
    for p in range(1,13):
        for d in range(1,13):
            check(p,d)
    print("144 exact gap identities, extremal coefficient tests and block checks")
