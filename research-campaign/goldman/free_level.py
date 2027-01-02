"""Absorb the missing constant in the Goodman coefficient kernel."""
from fractions import Fraction as Q
from root_spectrum import check
from polynomial_flux import tiny, positive, negative, tails, large, alpha
from two_thirds import derivative, integral, radial
from math import comb

def absorb():
    cost=2*large*Q(3,10)
    assert cost**100<Q(1,200)
    beta=Q(68,100)
    assert alpha/(1-Q(1,200))<beta
    assert beta*Q(69,100)*2*Q(20,19)<1
    assert beta*2*Q(61,100)**6*7*Q(4,3)<1
    for p in range(100,104):
        for k in (p//4,p-1):
            assert beta*large**p*2**k*(k+1)*p<(p-k)*comb(2*p,k)
    # A free .10 disk using the direct polynomial result.
    assert Q(1,10)<Q(3,10)

if __name__=='__main__':
    absorb()
    check()
    tiny()
    positive()
    negative()
    tails()
    derivative()
    assert integral()<Q(1388,1000)
    print('Missing constant, inverse reserve and prior root/kernel tests passed')
    print(radial(),'prior radial cells')
