"""OpenAI Codex. Lower third radial moment and paired-column comparison."""
from fractions import Fraction as Q
from math import comb
from saturated_pair import bounds,terms,old,C

r=Q(982,1000)
m=Q(963,1000)
u=Q(1,12)
v=u/m
rho=Q(19,100)
s=v/(1-v)**2
M=Q(414,100)
cap=Q(882,100)

def radius():
    a=Q(4,5)
    A=Q(103,1000)
    Y=Q(71,1000)
    assert (Q(19,2)-1-r*r)/(4*r*r)*(1-r*r)<Y
    low=1+r*a-a*a*Y
    B=2*r*a-2*a*a*(4+a)*Y
    assert low>0 and B>0 and a**4*(1+2*(2+a)**2/B)<4*low
    assert 9*A>16*(1-r*r)
    assert (1+a+A/(4*(a/2+a*a*Q(7,5))))**2<a*M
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
    assert (cap-1-r*r)/(4*r*r)<Q(178,100)

def size(w):
    assert 2*(Q(9,8)*w)**2<1
    return sum((l-(l-1)*u)**2*w**(2*l-2)/(2*l-1) for l in range(2,8))+Q(128,15)*w**14

def D(j,a):
    if j<a:
        return 0
    return comb(j+a-1,j-a)+(comb(j+a-2,j-a-1) if j>a else 0)

def principal(y,h,E):
    # Divide the positive second and fourth terms at degree ten.
    high=0
    for a,c in [(2,3*(y+Q(51,100))),(4,E)]:
        high+=c*((1+v)*s**a-sum(v**j*D(j,a) for j in range(2,11)))
    return Q(11,21)*high/v+sum((j-(j-1)*u)*v**(j-1)/(2*j-1)*max(0,
       -Q(1,2)*D(j,1)+3*(y+Q(51,100))*D(j,2)-h*D(j,3)+E*D(j,4)) for j in range(2,11))

def check():
    x=r*r
    assert 1-x<rho**2 and (1-r)/(1+r)<Q(1,100)
    assert 1/(1+r)<Q(51,100)
    assert size(u)<(1-r)/(1+r)
    b=Q(97,1000)
    assert size(v)<b*b and b*b*(1-x)<(r-m)**2
    assert Q(101,100)**2*(1-b*b*(1-x)/m**2)>1
    e=[0]*5+[c for i in range(6,17,2) for c in bounds(i,r,rho,98)]
    assert Q(2,3)+Q(1,100)<Q(83,100)**2
    assert Q(1,9)+Q(1,200)<Q(35,100)**2
    assert Q(1,3)+Q(1,100)<Q(35,100)
    e.extend(2*old(i)+Q(4*i*i,1000) for i in range(17,40))
    assert C**2*s*Q(41,40)**5<Q(3,5) and 7*s<1
    tail=(1+v)*(sum(e[i]*s**i for i in range(5,40))+25*40**3*C**78*s**40)
    tail*=Q(5,9)/v
    phase=Q(58,100)*Q(101,100)*b/m*2*v/(1-v)**3
    err=Q(7,8)*(terms(4,r,rho,98)[0]+Q(66,10)*sum(terms(3,r,rho,98)[:2])+8*Q(3,5)*Q(35,100)*16)
    assert err<42
    for k in range(3,19):
        a=Q(k-2,k*k)
        w=Q(11,10)*Q(2*k-3,2*k*k)
        assert a*w<=Q(3,5)*(w-a)
    assert Q(3,5)*Q(1,10)*19>Q(11,10)
    assert 1/(2*x)<Q(52,100)
    # Third moment lower bound.
    beta=Q(455,100)
    corr=(beta*Q(4,3)-3)/3+(beta*Q(9,4)-9)*(Q(4,3)+Q(1,5))+beta*50*(1-x)/30
    assert corr<Q(37,10) and beta<Q(25,32)*6*Q(98,100)
    assert 1+x-Q(16,100)>Q(18,10) and 4*x>Q(385,100)
    assert 5-5/r**3-5*(1-r)/r*Q(52,100)>-Q(4,10)
    lam=Q(14,10)*M*Q(11,10)
    assert Q(14,10)*Q(9,2)*Q(11,10)*s<1
    vals=[principal(Q(14,10),-Q(4,10),42)+Q(4,10)*Q(5,9)/v*((1+v)*s**3-sum(v**j*D(j,3) for j in range(3,11)))]
    for n in range(140,178):
        B=beta/8*(Q(385,100)*Q(n,100)+Q(18,10))**2-Q(37,10)
        lower=Q(5,6)*B-Q(4,10)
        assert lower>0
        vals.append(principal(Q(n+1,100),lower*(1-lam*s),42))
    loss=max(vals)+tail+phase
    print('error, principal, index, tail, phase, loss, margin',*(float(t) for t in (err,max(vals),vals.index(max(vals)),tail,phase,loss,1-2*loss-b*b)))
    assert 2*loss+b*b<1

if __name__=='__main__':
    assert __debug__
    radius()
    check()
