"""OpenAI Codex. Rational bounds for comparing signed consecutive moments."""
from fractions import Fraction as Q
from math import comb
from saturated_signed import moment as old

C=Q(17,8)
r=Q(987,1000)
m=Q(973,1000)
u=Q(1,16)
v=u/m
rho=Q(161,1000)
s=v/(1-v)**2

def mul(p,q):
    return [sum(p[j]*q[i-j] for j in range(i+1) if j<len(p) and i-j<len(q)) for i in range(17)]

def power(p,i):
    return mul(p,power(p,i-1)) if i else [1]

def terms(a,r=r,rho=rho,first_bound=81):
    R=[Q(i,1000) for i in [0,first_bound,578,448,378,334,302,278,259,243,230,219,209,200,193,186,180]]
    assert R[1]**2>(1-r)/(1+r)
    assert all(R[j]**2*(2*j-1)>=1 for j in range(2,17))
    rest=[Q(0)]*17
    for i in range(2,a+1):
        f=mul(power([1,1],a-i),power(R,i))
        rest=[t+comb(a,i)*rho**(i-2)*z for t,z in zip(rest,f)]
    first=mul(power([1,1],a-1),R)
    w=[a*z+rho*t for z,t in zip(first,rest)]
    pair=2*sum(rest[k]*abs(1-Q(2*k,a))*comb(a,k) for k in range(1,a+1))
    excess=sum(w[k]**2*Q((a-k)**2,a*a) for k in range(1,a))
    odd=sum(w[k]**2*max(0,1-Q(2*k,a)) for k in range(1,a))
    return pair,excess,odd

def bounds(a,r=r,rho=rho,first_bound=81):
    pair,excess,odd=terms(a-1,r,rho,first_bound)
    factor=Q(45,8)*a/(a-1)
    lam=factor*Q(2*a-1,2*a)*Q(2*a-2,2*a-3)
    assert lam<7 and 7*s<1
    cost=Q(2*a-1,2*a)*(terms(a,r,rho,first_bound)[0]+factor*(pair+excess)+5*Q(35,100)*4**(a-2))
    prev=Q(2*a-3,2*a-2)*(pair+odd)
    return prev,cost

def estimate():
    e=[0,0,Q(17,2),1,183,*bounds(6),*bounds(8)]
    for i in (5,6,7,8): print(i,float(e[i]))
    e.extend(old(i)+Q(i*i,1000) for i in range(9,20))
    assert 2*C**2*s*Q(21,20)**5<1
    tail=(1+v)*(sum(e[i]*s**i for i in range(2,20))+2*10*20**3*C**38*s**20)
    for j in range(2,5):
        for i in range(2,j+1):
            tail-=e[i]*v**j*(comb(j+i-1,j-i)+(comb(j+i-2,j-i-1) if j>i else 0))
    tail*=Q(5,9)/v
    coeff=Q(8,3)*v+Q(5,27)*49*((1+v)*s**4-v**4)/v**3
    d=Q(58,100)
    b=d*((1-v)**-2-1)
    phase=d*Q(101,100)*b/m*2*v/(1-v)**3
    loss=2*v*Q(227,100)+3*v**2*8+4*v**3*43+tail+phase
    print('coefficient, tail, loss, margin',*(float(z) for z in (coeff,tail,loss,1-2*loss-b*b)))
    assert coeff<1 and 2*loss+b*b<1

def check():
    x=r*r
    err=(1-r)/(1+r)
    assert 1-x<rho**2 and err<Q(7,1000)
    assert Q(2,3)+err<Q(83,100)**2
    assert Q(1,9)+err/2<Q(34,100)**2
    assert Q(1,3)+err<Q(35,100)
    assert 1/(1+r)<Q(51,100)
    y=Q(227,100)
    assert (Q(54,5)-1-x)/(4*x)<y and 1/(2*x)<Q(52,100)
    assert 3*(Q(51,100)+y)<Q(17,2)
    assert 1/r**3+3*y/r<8
    assert 5-5/r**3-5*(1-r)/r*Q(52,100)>-1
    assert (52+54+26+92+4+90*y)/(8*x**2)<57
    assert (38-24*x)/(8*r)<2
    assert 35*Q(51,100)+63*y-280+7*43<183
    d=Q(58,100)
    assert d*d>Q(1,3)
    assert err>(d*((1-u)**-2-1))**2
    b=d*((1-v)**-2-1)
    assert b*b*(1-x)<(r-m)**2
    assert Q(101,100)**2*(1-b*b*(1-x)/m**2)>1

if __name__=='__main__':
    assert __debug__
    check()
    estimate()
