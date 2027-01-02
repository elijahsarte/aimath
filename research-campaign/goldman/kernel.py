"""Rational kernel comparisons with p-independent cluster radius."""
from fractions import Fraction as Q
from math import comb, factorial
from cones import CONES, SCALE, growth, bound, ceildiv
from two_thirds import derivative, integral, radial

s=Q(1,100)
K=1+4*s
alpha=Q(77,100)
large=Q(137,100)

def exp_upper(x):
    assert 0<x<1
    return sum(x**i/factorial(i) for i in range(10))+x**10/factorial(10)/(1-x)

def estimates():
    assert (1+s)/(1-s)<K and 2/(1-2*s)<3
    assert K*(Q(1,10)+2*s)/(1-s)<1 and 6*(1+6*s)<7
    assert Q(1,15)<Q(26,100)**2
    z=Q(36,100)
    assert K*z/(1-z/4)+s/(1-s/4)<Q(43,100)
    assert K*z+s<Q(385,1000)
    assert exp_upper(Q(43,100))<2*alpha
    assert exp_upper(Q(385,1000))<Q(147,100)
    z=Q(34,100)
    assert Q(1,12)<(z-Q(1,20))**2
    assert (1-z)**(-26)<(Q(156,100)*(1-s/2))**25
    assert (1+z)**26<(large/(1+s/2))**25
    assert exp_upper(Q(2,5))/(1-s)<Q(153,100)

def positive():
    for p in range(20,40):
        for j in [p//4,p]:
            assert Q(156,100)**p*2**j<alpha*comb(2*p+j-1,j)
    for _,lo,hi,a,b,c,d in CONES[:2]+[(3,15,30,9,10,3,5)]:
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,20*d*b)
        E=Q(growth(size,c,d),SCALE)
        assert E<2**10
        for p in range(20,40):
            for j in (lo*p,hi*p):
                assert (Q(153,100)*E)**p<alpha*comb(2*p+j-1,j)*Q(a,b)**j

def negative():
    assert Q(1,399)<Q(51,1000)**2
    assert exp_upper(K*Q(151,1000)+s)<Q(6,5)
    assert alpha*Q(3,5)*2*Q(20,19)<1
    assert Q(147,100)/Q(7,4)==Q(84,100)
    assert alpha*Q(84,100)**2*Q(3,2)*Q(10,9)<1
    assert alpha*Q(84,100)**3*Q(4,3)<1
    def V(p,k):
        return large**p*2**k*(k+1)*p/((p-k)*comb(2*p,k))
    for p in range(20,24):
        assert alpha*V(p,p//4)<1 and alpha*V(p,p-1)<1
    assert 2*large**4*Q(6,5)*Q(5,4)<8*Q(17,10)
    assert 2*large*Q(21,20)**2<Q(7,2)

def long_rows():
    assert 1/(1-Q(1,2)/Q(15,16))<3
    assert 1/(Q(15,16)-s)<2
    C=81*Q(1,16)**7+Q(4,7)*Q(16,15)
    assert C<Q(62,100)
    A=Q(662,1000)*exp_upper(22*s)
    assert 40*(3*C*Q(68,25)*A**20)**2<alpha**2
    assert A**2*Q(21,20)<1

if __name__=='__main__':
    estimates()
    positive()
    negative()
    long_rows()
    derivative()
    assert integral()<Q(1388,1000)
    print('Kernel bounds, 160 positive endpoints, inverse comparisons and tails passed')
    print(radial(),'prior radial cells')
