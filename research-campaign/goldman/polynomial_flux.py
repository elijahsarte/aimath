"""A direct energy estimate for the zero polynomial and reciprocal kernel."""
from fractions import Fraction as Q
from math import comb
from cones import bound, ceildiv, SCALE
from kernel import exp_upper
from two_thirds import derivative, integral, radial

alpha=Q(67,100)
s=Q(1,10)
K=Q(11,9)
large=Q(158,100)

def tiny():
    assert (1+s)/(1-s)==K
    assert Q(1,99)<Q(101,1000)**2
    z=Q(301,1000)
    assert K*z/(1-z/10)+s/(1-s/10)<Q(49,100)
    assert exp_upper(Q(98,100))<4*alpha
    assert exp_upper(Q(98,100))<Q(39,10)*Q(69,100)
    assert alpha*Q(69,100)*2*Q(20,19)<1
    z=Q(46,100)
    assert Q(1,15)<Q(26,100)**2
    assert K*z/(1-z/4)+s/(1-s/4)<Q(75,100)
    assert exp_upper(Q(75,100))<Q(212,100)
    assert 2*Q(53,100)**6<alpha
    assert Q(212,100)/Q(7,4)<Q(122,100)
    assert alpha*2*Q(61,100)**6*7*Q(4,3)<1

def positive():
    cases=[(1,2,7,20,2,1,Q(14,10)),(2,4,1,2,2,1,Q(2)),
           (4,16,3,5,3,2,Q(26,10)),(16,60,4,5,1,1,Q(9)),
           (60,120,9,10,3,5,Q(42))]
    for lo,hi,a,b,c,d,E in cases:
        x=Q(a,b)
        size=Q(bound(a,b,c,d)+ceildiv(SCALE*c*a,10*d*b),SCALE)
        assert size<1
        assert (1-size)**(-22*d)<(E*(1-s*x))**(9*c)
        if 2*a==b:
            assert (1+size)**11<(large/(1+s*x))**9
        for p in range(100,200):
            for j in (lo*p//4,hi*p//4):
                assert E**p<alpha*comb(2*p+j-1,j)*x**j

def negative():
    def V(p,k):
        return large**p*2**k*(k+1)*p/((p-k)*comb(2*p,k))
    for p in range(100,104):
        assert alpha*V(p,p//4)<1 and alpha*V(p,p-1)<1
    assert 2*large**4*Q(27,26)*Q(26,25)<8*Q(17,10)
    assert 2*large*Q(101,100)**2<Q(7,2)

def tails():
    x=Q(15,16)
    assert 25**2<x*26**2
    assert 26**4*(1-x)**7+Q(4,7)/x<Q(62,100) and 26*(1-x)**2<1
    assert 1/(1-Q(1,2)/x)<3
    a2=Q(662,1000)**2*Q(9,7)*(Q(9,8)/(1-s/x))**2
    assert 200*(3*Q(62,100)*Q(68,25))**2*a2**100<alpha**2
    assert a2*Q(101,100)<1

if __name__=='__main__':
    tiny()
    positive()
    negative()
    tails()
    derivative()
    assert integral()<Q(1388,1000)
    print('Small, 1000 kernel endpoints, inverse and tail bounds passed')
    print(radial(),'prior radial cells')
