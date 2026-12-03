"""Coefficient-constrained Parseval bounds and exact rotated angular curvature."""
from fractions import Fraction as Q
from radial17 import R,upper_sqrt
from rotated28 import I,J
from curvature23 import P0
from angular20 import interval_lower
from adaptive_cover19 import corners
from functools import lru_cache

def derivative_cap(d,rho):
    assert d in (1,2) and R<rho<1
    x=R**2/rho**2; N=80
    C=1/(1-rho**2)**2-1; q=rho**4; a=Q(2**d)*R**3/3
    S=R**2*sum(Q(k**(2*d),(k+1)**2)*x**k for k in range(3,N))
    # Upper bound the infinite suffix with k^(2d-2)*x^k.
    if d==1:tail=R**2*x**N/(1-x)
    else:tail=R**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
    S+=tail
    # x0=|a2|<=1. a*x0 + sqrt(S*(C-q*x0^2)) is increasing up to 1.
    # This follows from a^2*(C-q)>=q^2*S and C>q>0.
    assert C>q>0 and a*a*(C-q)>=q*q*S
    return a+upper_sqrt(S*(C-q))
P1=Q(823,1000);P2=Q(3351,1000)
def constants45():
    p1=derivative_cap(1,Q(4,5));p2=derivative_cap(2,Q(21,25))
    assert p1<=P1 and p2<=P2
    return p1,p2

@lru_cache(maxsize=30000)
def curvature(c,axis):
    a,b,d,e=c;assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1
    t=J(I(a,b),int(axis==0));v=J(I(d,e),int(axis==1));tt=t*t
    w1=J(Q(1,2))-(1-v)*(1-tt)/(4*(1+tt*v));w2=(1+tt)*(1-v)/(4*(1-tt*v));w3=J(Q(1,2))-tt*(1-v*v)/(2*(1-tt*tt*v*v))
    if axis==0:g2=-4/(1+tt);g3=2*(v-1)*(1-tt*v)/((1+tt*v*v)*(1+tt))
    else:g2=J(0);g3=2*t/(1+tt*v*v)
    return sum(P0*w.dd.mag()+2*P1*w.d.mag()*g.x.mag()+max(Q(0),w.x.b)*(P2*g.x.mag()**2+P1*g.d.mag()) for w,g in [(w1,J(0)),(w2,g2),(w3,g3)])

def cell_lower(c,p):
    a,b,d,e=c;x,y,z,w=[p[k] for k in corners(c)]
    lo=interval_lower(x,z,curvature((a,b,d,d),0),b-a);hi=interval_lower(y,w,curvature((a,b,e,e),0),b-a)
    vt=interval_lower(lo,hi,curvature(c,1),e-d)
    lo=interval_lower(x,y,curvature((a,a,d,e),1),e-d);hi=interval_lower(z,w,curvature((b,b,d,e),1),e-d)
    tv=interval_lower(lo,hi,curvature(c,0),b-a)
    return max(vt,tv)
if __name__=='__main__':print(tuple(map(float,constants45())))
