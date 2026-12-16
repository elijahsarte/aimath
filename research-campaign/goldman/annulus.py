"""Rational comparisons for eventual Goodman with zeros in an annulus."""
from math import comb
from fractions import Fraction as Q

ends=(Q(3,10),Q(17,20))
def factor(r):
    return (1+r)**2/r

def check():
    for d in range(1,50):
        p=3*d//2+3
        W=Q(p-d,p)*comb(2*p,d)
        for r in ends:
            assert W**(2*p)*(1-r*r)**(d*d)>factor(r)**(2*p*d), (p,d,r)
    C=Q(25,4)
    for r in ends:
        assert factor(r)**3<C**3*(1-r*r)
    assert comb(150,50)>3*C**50
    # binom(3d+3,d+1)/binom(3d,d)=3(3d+1)(3d+2)/((2d+1)(2d+2)).
    assert 3*Q(151,101)*Q(152,102)>C

if __name__=='__main__':
    check()
    print('98 finite comparisons and uniform induction from d=50 passed')
