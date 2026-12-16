"""Rational checks for power sums with a late integration start."""
from fractions import Fraction as Q
from kernel import exp_upper
from polynomial_flux import tiny, positive, negative, tails
from two_thirds import derivative, integral, radial

R=Q(14,15)

def log1(x):
    """Upper bound on -log(1-x), 0 <= x < 1."""
    assert 0<=x<1
    return sum(x**i/i for i in range(1,101))+x**101/(101*(1-x))

def check():
    x=Q(15,16)
    assert R<x and (1-R)**(-4)<233**2*x
    assert 233**100*(1-x)**199+Q(4,7)/x<Q(62,100)
    assert 233*(1-x)**2<1
    assert 1+Q(1,6)<Q(11,9)
    assert exp_upper(Q(1,12))<Q(11,10)
    assert exp_upper(Q(11,100))**2<Q(9,7)
    assert exp_upper(Q(8,100))<Q(9,8)
    assert exp_upper(Q(8,100))*(1-Q(1,10)/x)<1
    for a,n in [(Q(1,2),12),(Q(4,5),48),(Q(93,100),160)]:
        assert a/(1-a)/n<=Q(1,12)
        assert log1(a/R)/n<Q(8,100)
        assert log1((a/R)**2)/(2*n*n)<Q(3,100)
    a=Q(93,100)
    assert a**99/(1-a**99)<Q(1,12)
    assert log1((a/R)**99)/100<Q(8,100)
    assert log1((a/R)**198)/200<Q(3,100)

if __name__=='__main__':
    check()
    tiny()
    positive()
    negative()
    tails()
    derivative()
    assert integral()<Q(1388,1000)
    print('Late integration, root tests and 1000 prior kernel endpoints passed')
    print(radial(),'prior radial cells')
