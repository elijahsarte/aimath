"""Scalar checks on matching rigidity and the sharp seven-row witness."""
from fractions import Fraction as F
from math import isqrt
from dual_cut import gram

a=F(11,3)
variation=16*F(2,3)*F(1,3)
assert variation==F(32,9)
assert 1-variation/(12*a)>=F(10,11)
X=(a+5)**2/(36*a)
assert X==F(169,297)
cx=F(11,10)*F(7,6)
cy=F(5,12)+F(11,10)*7*variation/144
upper=cx*X+cy*(1-X)
assert cy<cx and upper<1
assert isqrt(448)**2<448
for t in range(-200,201):
    cost=2*t*t-t
    assert cost>=-3*t and 3*t<=cost+2*(t%2)
X=[[1]+[-1]*6]+[[-1]+[1 if (i-j)%6 in {0,1,3} else -1 for i in range(6)]
                 for j in range(6)]
G=gram(X)
for i,row in enumerate(G):
    for j,g in enumerate(row):
        assert g==(7 if i==j else 3 if i*j and abs(i-j)==3 else -1)
print('block inverse upper bound',upper,'order-seven witness passed')
