"""Exact comparisons for the bivalent dyadic deficit argument."""
from fractions import Fraction as Q
from math import factorial
from cones import BASE, SCALE, bound, ceildiv, growth, test
from two_thirds import radial

def lower(x):
    assert x>0
    return sum(x**i/factorial(i) for i in range(22))

def W(n):
    return Q(27,4)*(1-Q(1,n*n))*Q(n,n+3)**(n+3)

def check():
    end=3
    for lo,hi,a,b,c,d in BASE[:2]+[(22,30,88,100,3,4)]:
        assert lo==end and c<=2*d
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,60*d*b)
        assert size<SCALE
        for j in (lo,hi):
            test(2,j,a,b,c,d,growth(size,c,d))
        end=hi
    assert end==30 and Q(1,30)<Q(3,100)+Q(1,100)
    R=Q(999,1000)
    C=Q(284,1000)
    D=Q(3354,10000)
    assert C<D
    assert Q(7,25)<C*(1-4*(Q(1,30)-Q(3,100)))
    x=(2-Q(1,30))**2*(1-Q(2,3)*(1-R)/R)
    assert D*lower(x)>16
    for n,c in [(33,C),(2997,D)]:
        assert W(n)>c*(1+4*Q(3,n+3)**3)

if __name__=='__main__':
    check()
    print('6 endpoints, two growth constants and two tail comparisons passed')
    print(radial(),'prior radial cells')
