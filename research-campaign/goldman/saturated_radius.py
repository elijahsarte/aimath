"""OpenAI Codex. Exact angular radius improvement for a negative quadratic term."""
from fractions import Fraction as Q
from math import comb
from saturated_pair import bounds,terms,old,C

r=Q(985,1000)
m=Q(969,1000)
u=Q(1,13)
v=u/m
rho=Q(173,1000)
s=v/(1-v)**2
y=Q(177,100)
z=Q(13,2)
M=Q(413,100)
cap=Q(44,5)

def radius():
    a=Q(4,5)
    A=Q(103,1000)
    assert sum(a**(2*k)/(2*k-1) for k in range(3,20))+a**40/39/(1-a*a)<A
    Y=Q(6,100)
    assert Q(195,100)*(1-r*r)<Y
    low=1+r*a-a*a*Y
    B=2*r*a-2*a*a*(4+a)*Y
    assert low>0 and B>0 and a**4*(1+2*(2+a)**2/B)<4*low
    assert 9*A>16*(1-r*r)
    assert (1+a+A/(4*(a/2+a*a*y)))**2<a*M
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
    print('alpha2',float(nxt))
    assert (cap-1-r*r)/(4*r*r)<y

def size(w):
    assert 2*(Q(9,8)*w)**2<1
    return sum((l-(l-1)*u)**2*w**(2*l-2)/(2*l-1) for l in range(2,8))+Q(128,15)*w**14

def check():
    x=r*r
    assert 1-x<rho**2 and (1-r)/(1+r)<Q(8,1000)
    assert 1/r**3+3*y/r<z
    assert 3*(Q(51,100)+y)<7
    err=Q(7,8)*(terms(4,r,rho,87)[0]+9*sum(terms(3,r,rho,87)[:2])+3*Q(35,100)*16)
    lam=Q(189,20)
    assert err<35 and 35+lam*(10*Q(51,100)+15*y-5*z)<27
    assert (35+(10*lam-35)*Q(51,100)+(15*lam-63)*y-(5*lam-35)*z)/7<18
    assert size(u)<(1-r)/(1+r)
    b=Q(89,1000)
    assert size(v)<b*b and b*b*(1-x)<(r-m)**2
    assert Q(101,100)**2*(1-b*b*(1-x)/m**2)>1
    e=[0,0,7,1,27,*(c for i in range(6,17,2) for c in bounds(i,r,rho,87))]
    e.extend(old(i)+Q(2*i*i,1000) for i in range(17,20))
    assert C**2*s*Q(21,20)**5<Q(3,5) and 7*s<1
    tail=(1+v)*(sum(e[i]*s**i for i in range(2,20))+25*20**3*C**38*s**20)
    for j in range(2,5):
        for i in range(2,j+1):
            tail-=e[i]*v**j*(comb(j+i-1,j-i)+(comb(j+i-2,j-i-1) if j>i else 0))
    tail*=Q(5,9)/v
    coeff=Q(7,3)*v+Q(5,27)*Q(189,4)*((1+v)*s**4-v**4)/v**3
    phase=Q(58,100)*Q(101,100)*b/m*2*v/(1-v)**3
    loss=(2-u)*v*y+(3-2*u)*v**2*z+(4-3*u)*v**3*18+tail+phase
    print('error, coefficient, tail, loss, margin',*(float(t) for t in (err,coeff,tail,loss,1-2*loss-b*b)))
    assert coeff<1 and 2*loss+b*b<1

if __name__=='__main__':
    assert __debug__
    radius()
    check()
