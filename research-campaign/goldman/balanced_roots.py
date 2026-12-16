"""Finite weighted polynomial tests for power-sum cancellation."""
from fractions import Fraction as Q
from cluster import check
from displacement_all import middle, tail

eps=Q(1,10**6)

def passes(coeffs):
    """Upper bounds for |e_1|,...,|e_p| in the root polynomial."""
    p=len(coeffs)
    assert p>=2 and all(v>=0 for v in coeffs)
    eta=eps*Q(3,5)**p
    return sum(k*2**k*v for k,v in enumerate(coeffs,1))*(1+eta)<=eta

def verify():
    K=1+4*eps
    assert K*Q(34,66)<1
    assert 1+4*eps/Q(66,100)<Q(8,5)*Q(66,100)
    assert 2*eps/(1-2*eps)<Q(1,1000)
    assert Q(8,5)*Q(3,5)<1
    assert 2*(1+2*eps)<3
    assert Q(99,100)/(1-40*eps)+Q(1,1000)<Q(999,1000)
    assert Q(99,100)/(1-42*eps)<Q(999,1000)
    assert Q(997,1000)/(1-20*eps)<Q(999,1000)
    assert passes([0]*109+[Q(1,4)**110])
    assert Q(111,110)*Q(5,6)<1

if __name__=='__main__':
    verify()
    check()
    middle()
    tail()
    print('Power sums, uniform radius 1/4 from p=110 and prior comparison margins passed')
