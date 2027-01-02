"""Exact scalar checks for the saturated Goodman theorem with delta=1/10."""
from fractions import Fraction as Q
from math import factorial
from cones import CONES, SCALE, bound, ceildiv, growth, test
import two_thirds as prior

def short():
    assert Q(1,15)<Q(26,100)**2 and 1-Q(36,400)>Q(9,10)
    end=1
    for start,lo,hi,a,b,c,d in CONES[:2]+[(3,15,30,9,10,3,5)]:
        assert start==3 and end==lo and c<=2*d
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,20*d*b)
        assert size<SCALE
        E=growth(size,c,d)
        for p in range(3,6):
            for j in (lo*p,hi*p):
                test(p,j,a,b,c,d,E)
        end=hi
    assert end==30

def lower(x):
    assert x>0
    return sum(x**i/factorial(i) for i in range(12))

def compare():
    R=Q(999,1000)
    small=Q(61,100)
    large=Q(661,1000)
    x=2*R-Q(1388,1000)-Q(1,5)+R**2/200
    assert large*lower(x)>1
    assert small**2*lower(1-Q(28,100))>Q(7,25)*Q(68,25)
    assert small<large
    E=Q(68,25)
    for r,A,B in [(Q(15,16),small,Q(631,1000)),(R,large,Q(662,1000))]:
        assert A**2<r*B**2
        C=27*(1-r)**5+Q(3,5)/r
        assert B**3*C*factorial(5)*E**5<5**5
        C=81*(1-r)**7+Q(4,7)/r
        assert 8<9*r and 9*(1-r)**2<1 and 7*(C*E*B**4)**2<1 and 9*B**2<7

if __name__=='__main__':
    prior.derivative()
    assert prior.integral()<Q(1388,1000)
    print(prior.radial(),'prior radial cells')
    short()
    compare()
    print('18 endpoints and both tail ranges passed')
