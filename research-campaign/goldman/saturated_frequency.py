"""OpenAI Codex. Exact second-tail multiplier and saturated recurrence."""
from fractions import Fraction as Q
from math import comb
from saturated_pair import bounds,old,C

r=Q(984,1000)
m=Q(967,1000)
u=Q(1,15)
v=u/m
rho=Q(179,1000)
s=v/(1-v)**2

def multiplier():
    # For k>=41, d_{k+1}<=35/(k+1).
    assert Q(103,3)<35
    assert Q(46,100)*41 >= Q(19,2)+Q(140,42)
    d=Q(35,41)
    nxt=Q(103,4100)
    for k in range(40,1,-1):
        alpha=(Q(19,2)*(2*k-1)-4*d-(4 if k==2 else 0))/(18*k*k-(16 if k==2 else 0))
        a=Q(k-1,k*k)
        assert alpha>=nxt and alpha>a
        nxt=alpha
        d=alpha*a/(alpha-a)
    print('alpha2',float(nxt))

def estimate():
    x=r*r
    err=(1-r)/(1+r)
    assert 1-x<rho**2 and err<Q(9,1000)
    assert Q(2,3)+err<Q(83,100)**2
    assert Q(1,9)+err/2<Q(34,100)**2
    assert Q(1,3)+err<Q(35,100)
    assert 1/(1+r)<Q(51,100)
    y=Q(195,100)
    assert (Q(19,2)-1-x)/(4*x)<y and 1/(2*x)<Q(52,100)
    assert 3*(Q(51,100)+y)<Q(15,2)
    assert 1/r**3+3*y/r<7
    assert 5-5/r**3-5*(1-r)/r*Q(52,100)>-1
    assert (52+54+26+92+4+90*y)/(8*x**2)<54
    assert (38-24*x)/(8*r)<2
    assert 35*Q(51,100)+63*y-245+7*42<190
    d=Q(58,100)
    assert d*d>Q(1,3)
    assert err>(d*((1-u)**-2-1))**2
    b=d*((1-v)**-2-1)
    assert b*b*(1-x)<(r-m)**2
    assert Q(101,100)**2*(1-b*b*(1-x)/m**2)>1
    e=[0,0,Q(15,2),1,190,*bounds(6,r,rho,91),*bounds(8,r,rho,91)]
    e.extend(old(i)+Q(3*i*i,1000) for i in range(9,20))
    assert 2*C**2*s*Q(21,20)**5<1 and 7*s<1
    tail=(1+v)*(sum(e[i]*s**i for i in range(2,20))+2*10*20**3*C**38*s**20)
    for j in range(2,5):
        for i in range(2,j+1):
            tail-=e[i]*v**j*(comb(j+i-1,j-i)+(comb(j+i-2,j-i-1) if j>i else 0))
    tail*=Q(5,9)/v
    coeff=Q(8,3)*v+Q(5,27)*49*((1+v)*s**4-v**4)/v**3
    phase=d*Q(101,100)*b/m*2*v/(1-v)**3
    loss=(2-u)*v*y+(3-2*u)*v**2*7+(4-3*u)*v**3*42+tail+phase
    print('coefficient, tail, loss, margin',*(float(z) for z in (coeff,tail,loss,1-2*loss-b*b)))
    assert coeff<1 and 2*loss+b*b<1

if __name__=='__main__':
    assert __debug__
    multiplier()
    estimate()
