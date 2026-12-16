"""Exact proof checks for the coupled sextic transfer."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from lifting import D

def bound(x,v,y,s,t):
    z=(-1-y*y+2*x*y+v)
    zminus=-z- Q(40,3)+Q(200,9)*v
    w=-y**3+2*x*y*y+2*v*y-2*x
    return -Q(19,10)+y-2*x-Q(1,2)+Q(9,14)*[0,z,zminus][s]+Q(4,21)*t*w+Q(3,4)

def bernstein():
    count=0
    maximum=-10
    for x,v,s,t in product((Q(37,20),2),(0,Q(3,10)),range(3),(-1,1)):
        def F(y): return bound(x,v,y,s,t)
        for i in range(-4,4):
            a,b=Q(i,2),Q(i+1,2)
            # Evaluate derivative by exact centered differences of this cubic.
            def derivative(y):
                return (8*(F(y+1)-F(y-1))-F(y+2)+F(y-2))/12
            co=[F(a),F(a)+(b-a)*derivative(a)/3,
                F(b)-(b-a)*derivative(b)/3,F(b)]
            assert max(co)<0
            maximum=max(maximum,max(co))
            count+=4
    return count,maximum

def controls():
    A,B,C,E,F=[D(5,5-i,1) for i in range(1,6)]
    assert Q(C*C,2)+Q(E*E,3)+Q(F*F,4)+Q(1,5)<=Q(B*B,4)
    assert Q(A,B)>=Q(4,5)
    assert Q(5,4)<=(1+Q(3,20)*A/B)**2
    assert Q(1,4)*(Q(20,3)-1)<Q(6,5)**2
    for a in range(1,101):
        A,B,C,E=[D(4,4-i,a) for i in range(1,5)]
        assert B>=A and C*14<=9*A and E*21<=4*A
        assert 4*(a+4+4*(a+3)+comb(a+4,3))<=3*A
        assert sum(comb(a-s+3,3)*(5*D(4,3,s)+4*D(4,2,s)+D(4,1,s))
                   for s in range(1,a+1))==D(6,5,a)

if __name__=='__main__':
    controls()
    print('100 coupled rows and cubic Bernstein checks',bernstein())
