"""OpenAI Codex. Cauchy split and the saturated tenth-step window."""
from fractions import Fraction as Q
from math import comb
from saturated_pair import bounds,terms,old,C
from saturated_lower import D

r=Q(9999,10000)
m=Q(998,1000)
u=Q(1,11)
v=u/m
rho=Q(15,1000)
s=v/(1-v)**2
M=Q(406,100)
cap=Q(865,100)
beta=Q(455,100)

def radius():
    a=Q(9,10)
    A=Q(52,100)
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<A
    assert A*(1-r*r)<Q(102,10000)**2
    assert (1+a+Q(102,10000))**2<a*M
    assert 2*M<cap
    assert (2*cap-4*M*Q(103,100))*41 >= cap+Q(140,42)
    d=Q(35,41)
    nxt=Q(103,4100)
    for k in range(40,1,-1):
        alpha=(cap*(2*k-1)-4*d-(4 if k==2 else 0))/(4*M*k*k-(16 if k==2 else 0))
        base=Q(k-1,k*k)
        assert alpha>=nxt and alpha>base
        nxt=alpha
        d=alpha*base/(alpha-base)
    assert (cap-1-r*r)/(4*r*r)<Q(167,100)

def size(w,start=2,phase=False):
    assert 2*(Q(9,7)*w)**2<1
    return sum(((l-(l-1)*u)*w**(l-1)*(l-1 if phase else 1))**2/(2*l-1)
               for l in range(start,8))+Q(128,15)*w**14*(49 if phase else 1)

def recurrence(R,m0,b):
    w=u/m0
    assert size(w)<b*b and b*b*(1-R*R)<(R-m0)**2
    assert Q(101,100)**2*(1-b*b*(1-R*R)/m0**2)>1
    assert size(w,phase=True)<Q(108,1000)**2
    return Q(108,1000)*Q(101,100)*b/m0

def lower(a):
    x=a*a
    corr=(beta*Q(4,3)-3)/3+(beta*Q(9,4)-9)*(Q(4,3)+Q(1,5))+beta*50*(1-x)/30
    assert beta<Q(25,32)*6*Q(98,100)
    return corr

def direct():
    R=Q(979,1000)
    m0=Q(957,1000)
    b=Q(106,1000)
    w=u/m0
    phase=recurrence(R,m0,b)
    assert size(u)<(1-R)/(1+R)
    assert (Q(19,2)-1-R*R)/(4*R*R)<Q(198,100)
    assert lower(R)<Q(37,10) and 1+R*R-Q(16,100)>Q(179,100)
    assert 4*R*R>Q(383,100)
    # 6+18t+3.7-(beta/8)(3.83t+1.79)^2
    a=-beta/8*Q(383,100)**2
    c=Q(97,10)-beta/8*Q(179,100)**2
    d=18-beta/4*Q(383,100)*Q(179,100)
    assert c-d*d/(4*a)<12*R**3
    t=Q(18,10)
    assert a*t*t+d*t+c<0 and 2*a*t+d<0
    gap=Q(87,1000)
    assert size(w,4)<gap**2*(1-r*r)
    loss=max((2-u)*w*t+2*(3-2*u)*w*w,(2-u)*w*Q(198,100))+gap+phase
    assert 2*loss+b*b<1
    print('direct loss, margin',float(loss),float(1-2*loss-b*b))

def principal(y,h):
    high=0
    for a,c in [(2,3*(y+Q(501,1000))),(4,31),(3,max(0,-h))]:
        high+=c*((1+v)*s**a-sum(v**j*D(j,a) for j in range(2,11)))
    return Q(11,21)*high/v+sum((j-(j-1)*u)*v**(j-1)/(2*j-1)*max(0,
       -Q(1,2)*D(j,1)+3*(y+Q(501,1000))*D(j,2)-h*D(j,3)+31*D(j,4)) for j in range(2,11))

def check():
    x=r*r
    assert 1-x<rho**2 and (1-r)/(1+r)<Q(1,100)
    assert 1/(1+r)<Q(501,1000)
    b=Q(102,1000)
    phase=recurrence(r,m,b)
    e=[0]*5+[c for i in range(6,17,2) for c in bounds(i,r,rho,11)]
    e.extend(2*old(i)+Q(4*i*i,1000) for i in range(17,40))
    assert C**2*s*Q(41,40)**5<Q(3,5) and 7*s<1
    tail=(1+v)*(sum(e[i]*s**i for i in range(5,40))+25*40**3*C**78*s**40)
    tail*=Q(5,9)/v
    err=Q(7,8)*(terms(4,r,rho,11)[0]+Q(66,10)*sum(terms(3,r,rho,11)[:2])+8*Q(3,5)*Q(35,100)*16)
    assert err<31 and 1/(2*x)<Q(52,100)
    assert lower(r)<Q(35,10)
    assert 1+x-Q(16,100)>Q(183,100) and 4*x>Q(399,100)
    assert 5-5/r**3-5*(1-r)/r*Q(52,100)>-Q(1,100)
    lam=Q(14,10)*M*Q(11,10)
    assert lam*s<1
    vals=[principal(Q(12,10),-Q(1,100))]
    for n in range(120,167):
        B=beta/8*(Q(399,100)*Q(n,100)+Q(183,100))**2-Q(35,10)
        lo=Q(5,6)*B-Q(1,100)
        assert lo>0
        vals.append(principal(Q(n+1,100),lo*(1-lam*s)))
    loss=max(vals)+tail+phase
    print('principal, index, tail, phase, loss, margin',*(float(t) for t in (max(vals),vals.index(max(vals)),tail,phase,loss,1-2*loss-b*b)))
    assert 2*loss+b*b<1

if __name__=='__main__':
    assert __debug__
    direct()
    radius()
    check()
