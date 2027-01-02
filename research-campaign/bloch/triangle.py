"""Conditional Green remainder via concave midpoint quadrature on the whole central face."""
from fractions import Fraction as Q
from math import acosh,cos,ceil,factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.build/projects/BlochsConstant'))
from three_shear15 import geometry,AG,S


def atan_sum(x,n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))


def angular(n):
    assert __debug__ and n>0
    pi0=Q('3.14159265')
    assert pi0<16*atan_sum(Q(1,5),8)-4*atan_sum(Q(1,239),3)
    c=Q('2.257892')
    assert S(4)<S(Q(5,2),Q(3,2))<S(c*c)
    total=Q(0)
    for i in range(n):
        x=pi0*(2*i+1)/(6*n)
        co=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(7))
        y=Q(ceil(acosh(float(c)*cos(float(x)))*10**7)+1,10**7)
        assert y>0 and 0<x<2
        assert sum(y**(2*j)/factorial(2*j) for j in range(8))>=c*co
        total+=y
    return total/n


if __name__=='__main__':
    B=angular(64)
    print(float(B))
    K=Q('3.000001')
    shape=Q('1.125001')
    t=Q(214,10**6)
    q=Q('0.002022')
    print(geometry(t,K,shape))
    gain=q*t-(K*B+shape)*t*t
    print(float(gain),float(AG/(1+gain)))
    assert B<Q("1.200806") and gain>Q(".0000002162")
    assert AG/(1+gain)<Q(".47186155144")<Q(".471861565876")
