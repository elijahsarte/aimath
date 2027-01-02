"""Scalar checks for all Goodman rows with a cluster of p arbitrary roots."""
from fractions import Fraction as Q
from math import comb
from cones import BASE, CONES, SCALE, bound, ceildiv, growth
from two_thirds import derivative, integral, radial
from displacement_all import middle, tail

def check():
    e=Q(1,10**6)
    K=1+4*e
    assert (1+e)<K*(1-e)
    assert 2/(1-e)<3 and 6*(1+6*e)<7
    assert K*(Q(1,10)+2*e)/(1-e)<1
    assert K*Q(68,100)/(1-Q(34,100))<2
    assert Q(68,25)**2<8
    assert 8*3*e/(1-3*e)<Q(1,1000)
    assert Q(4,1)/(10*Q(66,100)**2)<Q(99,100)
    assert Q(99,100)/(1-43*e)<Q(999,1000)
    assert Q(997,1000)/(1-20*e)<Q(999,1000)
    for lo,hi,a,b,c,d in BASE[:2]+[(22,30,88,100,3,4)]:
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,200*d*b)
        assert size<SCALE
        E=Q(growth(size,c,d),SCALE)
        assert E<2**10
        for j in range(lo,hi+1):
            assert E**2<Q(99,100)*comb(j+3,3)*Q(a,b)**j
    for start,lo,hi,a,b,c,d in CONES[:2]+[(3,15,30,9,10,3,5)]:
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,20*d*b)
        assert size<SCALE and growth(size,c,d)<2**10*SCALE
    for n,C in [(33,Q(28,100)),(2997,Q(334,1000))]:
        r=Q(n,n+3)
        W=Q(27,4)*(1-Q(1,n*n))*r**(n+3)
        assert C*(1+4*(1-r)**3)<Q(997,1000)*W

if __name__=='__main__':
    check()
    middle()
    tail()
    derivative()
    assert integral()<Q(1388,1000)
    print('Cluster perturbations, short comparisons and tail margins passed')
    print(radial(),'prior radial cells')
