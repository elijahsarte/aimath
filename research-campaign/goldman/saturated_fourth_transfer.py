"""OpenAI Codex. Pair fourth and third signed moments, Cauchy recurrence."""
from fractions import Fraction as Q
from math import comb
from saturated_pair import bounds,terms,old,C,r,rho

u=Q(1,14)
m=Q(973,1000)
v=u/m
s=v/(1-v)**2

def size(w):
    # d_{jl} / m^(l-1) <= (l-(l-1)u) v^(l-1).
    # For l>=8 majorize by l*v^(l-1), giving ratio <= (9v/8)^2.
    assert 2*(Q(9,8)*w)**2<1
    return sum((l-(l-1)*u)**2*w**(2*l-2)/(2*l-1) for l in range(2,8))+Q(128,15)*w**14

def check():
    y=Q(195,100)
    x=r*r
    assert (Q(19,2)-1-x)/(4*x)<y
    assert 1/r**3+3*y/r<7
    assert 3*(Q(51,100)+y)<Q(15,2)
    err=Q(7,8)*(terms(4)[0]+9*sum(terms(3)[:2])+3*Q(35,100)*16)
    lam=Q(7,8)*9*Q(6,5)
    assert err<33 and lam==Q(189,20)
    assert 33+lam*(10*Q(51,100)+15*y-35)<27
    assert (33+(10*lam-35)*Q(51,100)+(15*lam-63)*y-(5*lam-35)*7)/7<19
    assert size(u)<(1-r)/(1+r)
    b=Q(83,1000)
    assert size(v)<b*b and b*b*(1-x)<(r-m)**2
    assert Q(101,100)**2*(1-b*b*(1-x)/m**2)>1
    e=[0,0,Q(15,2),1,27,*bounds(6),*bounds(8)]
    e.extend(old(i)+Q(i*i,1000) for i in range(9,20))
    assert 2*C**2*s*Q(21,20)**5<1 and 7*s<1
    tail=(1+v)*(sum(e[i]*s**i for i in range(2,20))+2*10*20**3*C**38*s**20)
    for j in range(2,5):
        for i in range(2,j+1):
            tail-=e[i]*v**j*(comb(j+i-1,j-i)+(comb(j+i-2,j-i-1) if j>i else 0))
    tail*=Q(5,9)/v
    coeff=Q(7,3)*v+Q(5,27)*Q(189,4)*((1+v)*s**4-v**4)/v**3
    phase=Q(58,100)*Q(101,100)*b/m*2*v/(1-v)**3
    loss=(2-u)*v*y+(3-2*u)*v**2*7+(4-3*u)*v**3*19+tail+phase
    print('error, coefficient, tail, loss, margin',*(float(z) for z in (err,coeff,tail,loss,1-2*loss-b*b)))
    assert coeff<1 and 2*loss+b*b<1

if __name__=='__main__':
    assert __debug__
    check()
