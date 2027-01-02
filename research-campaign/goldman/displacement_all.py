"""Uniform exact comparisons for displaced functions of valence p >= 3."""
from fractions import Fraction as Q
from math import comb, factorial
from cones import SCALE, CONES, bound, ceildiv, growth
from two_thirds import radial, derivative, integral

def low():
    # s=1/(20000 p^2), t=1/(20p), T=(t+s)/(1-st)
    eps=Q(1,20000)
    d=Q(11,10000)
    assert eps*(20+Q(1,20))/(1-eps/20)<d
    assert (1+d)/20<Q(51,1000)
    assert 2*Q(51,1000)/(1-Q(102,3000))<Q(11,100)
    assert d/(1-d)/(1-Q(11,100))*(1+Q(11,100))<Q(1,500)
    assert 2*eps/(1-2*eps)<Q(1,1000)
    assert (1+2*eps/(1-2*eps))/(1-Q(1,1000))<2

def middle():
    bound0=Q(99,100)
    assert 2/(2*Q(66,100))**3<bound0 and 2/(2*Q(77,100))**2<bound0
    for start,lo,hi,a,b,c,d in CONES[:2]+[(3,15,30,9,10,3,5)]:
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,20*d*b)
        assert start==3 and size<SCALE and 3*a>=b
        E=Q(growth(size,c,d),SCALE)
        for p in range(3,6):
            for j in (lo*p,hi*p):
                assert E**p<bound0*comb(2*p+j-1,j)*Q(a,b)**j
    assert bound0/(1-Q(31,20000))<Q(499,500)

def tail():
    E=Q(68,25)
    margin=Q(997,1000)
    for r,B in [(Q(15,16),Q(631,1000)),(Q(999,1000),Q(662,1000))]:
        C=27*(1-r)**5+Q(3,5)/r
        assert B**3*C*factorial(5)*E**5<margin*5**5
        C=81*(1-r)**7+Q(4,7)/r
        assert 7*(C*E*B**4)**2<margin**2 and 9*B**2<7
    assert margin/(1-Q(10,20000))<Q(499,500)

if __name__=='__main__':
    low()
    middle()
    tail()
    derivative()
    assert integral()<Q(1388,1000)
    print('Low, 18 endpoints and both uniform tail comparisons passed')
    print(radial(),'prior radial cells')
