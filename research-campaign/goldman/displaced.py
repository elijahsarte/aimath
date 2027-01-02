"""Exact arithmetic for the bivalent theorem after a small disk automorphism."""
from fractions import Fraction as Q
from math import comb
from cones import BASE, SCALE, bound, ceildiv, growth
from two_thirds import radial

s=Q(1,125)
target=Q(99,100)

def image(r):
    return (r+s)/(1+s*r)

def check():
    u=1-s
    first=2*s/u**4+4*s*s/u**5
    assert first<4*s
    second=1/u**4+8*s/u**5+10*s*s/u**6
    loss=second-1-12*s+3*s/50
    assert (1-s*s)**2*(1-loss)-s*first>target
    for lo,hi,a,b,c,d in [(1,2,45,100,2,1)]+BASE[:2]+[(22,30,88,100,3,4)]:
        size=bound(a,b,c,d)+ceildiv(SCALE*c*a,200*d*b)
        assert size<SCALE
        E=Q(growth(size,c,d),SCALE)
        R=Q(a,b)
        r=(R-s)/(1-R*s)
        assert image(r)==R
        for j in range(lo,hi+1):
            assert E**2*R**2<target*comb(j+3,3)*r**(j+2)
    assert image(Q(2900,2903))<Q(999,1000)
    for n,C in [(33,Q(28,100)),(2900,Q(334,1000))]:
        r=Q(n,n+3)
        W=Q(27,4)*(1-Q(1,n*n))*r**(n+3)
        cost=(r+s)/(r-s)*((1+s)/(1-s))**3*(1+4*(1-r)**3)
        assert C*cost<target*W*Q(108,100)

if __name__=='__main__':
    check()
    print('Second coefficient, offsets 1 to 30 and both tails passed')
    print(radial(),'prior radial cells')
