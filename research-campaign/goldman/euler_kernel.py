"""Exact comparisons for the divided-difference Euler kernel."""
from fractions import Fraction as Q
from math import factorial, comb

beta=Q(13,10)
gamma=Q(3,50)
C=Q(1357,1000)

def upper(x):
    assert 0<x<1
    return sum(x**k/factorial(k) for k in range(10))+x**10/factorial(10)/(1-x)

def ratio(p):
    return Q(2*(2*p+1),(p+1)*(p+2))

def verify():
    x=1/beta
    G=sum(x**n/n for n in range(2,101))+x**101/(101*(1-x))
    assert beta*upper(gamma*G)<C<2
    for p in range(2,40):
        assert (C*p)**p*factorial(p)<ratio(p)*factorial(2*p)
    e=upper(Q(1,2))**2
    r=C*e/4
    assert 40*r**40<2 and 41*r<40 and 40**2>2*40+2
    assert beta-1<(beta-gamma)/(beta+1)
    # Direct independent check of the majorant through m=4p.
    for p in range(2,41):
        row=[Q(1)]
        for m in range(1,4*p+1):
            v=(beta*p*row[-1]+gamma*p*sum(row[:-1]))/m
            if m>1:
                assert m*v==(m-1+beta*p)*row[-1]-(beta-gamma)*p*row[-2]
            row.append(v)
            k=min(p-1,m-1)
            j=m-k
            R=Q((2*p-2*k)*(2*p+j),(2*p-k)*(2*p+j-k))
            assert v<comb(2*p+j-1,m)*R

if __name__=='__main__':
    verify()
    print('Euler constants, 38 base comparisons, induction and 3276 independent rows passed')
