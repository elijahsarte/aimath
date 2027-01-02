"""OpenAI Codex. One-sided signed-moment bounds in the saturated linear window."""
from fractions import Fraction as Q
from math import comb

C=Q(17,8)
r=Q(99,100)
m=Q(98,100)
u=Q(1,19)
v=u/m

def moment(a):
    if a<=3:
        return [0,0,Q(17,2),1][a]
    if a%2==0:
        cost=a*C**(2*a-2)*(1+2*(Q(83,100)+(a-1)*Q(34,100)/C)**2)
    else:
        cost=a*a*(Q(6,1000)+(1-Q(4,a))*C**(2*a-2)*Q(35,100))
    return Q(2*a-1,2*a)*(cost+Q(35,200)*a*(a-1)*C**(a-2)*2**a)

def tail():
    s=v/(1-v)**2
    # For either parity bound an individual term after degree 19
    # by the envelope below, with ratio <1/2.
    assert 2*C**2*s*Q(21,20)**5<1
    a=20
    envelope=10*a**3*C**(2*a-2)
    value=(1+v)*(sum(moment(a)*s**a for a in range(2,20))+2*envelope*s**a)
    for j in range(2,5):
        for i in range(2,j+1):
            value-=moment(i)*v**j*(comb(j+i-1,j-i)+(comb(j+i-2,j-i-1) if j>i else 0))
    return Q(5,9)*value/v

def check():
    x=r*r
    err=(1-r)/(1+r)
    assert Q(2,3)+err<Q(83,100)**2
    assert Q(1,9)+err/2<Q(34,100)**2
    assert Q(1,3)+err<Q(35,100)
    assert err<Q(6,1000) and 1/(1+r)<Q(51,100)
    assert (Q(54,5)-1-x)/(4*x)<Q(9,4)
    assert 1/(2*x)<Q(52,100)
    assert 3*(Q(51,100)+Q(9,4))<Q(17,2)
    assert 1/r**3+3*Q(9,4)/r<8
    assert 5-5/r**3-5*(1-r)/r*Q(52,100)>-1
    assert (52+54+26+92+4+90*Q(9,4))/(8*x**2)<57
    assert (38-24*x)/(8*r)<2
    assert 2*Q(4,3)*v<1
    d=Q(58,100)
    assert d*d>Q(1,3)
    assert err>(d*((1-u)**-2-1))**2
    b=d*((1-v)**-2-1)
    assert b*b*(1-x)<(r-m)**2
    assert Q(101,100)**2*(1-b*b*(1-x)/m**2)>1
    phase=d*Q(101,100)*b/m*2*v/(1-v)**3
    budget=2*v*Q(9,4)+3*v**2*8+4*v**3*43+tail()+phase
    print('tail, phase, loss, strictness:',*(float(y) for y in (tail(),phase,budget,1-2*budget-b*b)))
    assert budget<Q(489,1000) and Q(978,1000)+b*b<1
    assert 2*budget+b*b<1

if __name__=='__main__':
    assert __debug__
    check()
