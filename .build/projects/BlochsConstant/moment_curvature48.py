"""Outward exact complex interval moment curvature in the rotated frame."""
from radius_cover47 import R,Q,I,J,curvature,cell_lower as old_lower,corners
from radial17 import upper_sqrt
from angular20 import interval_lower
from functools import lru_cache
from math import floor,ceil
from bernstein46 import lower as bernstein_lower
P=10**12

def rounded(a):return I(Q(floor(a.a*P),P),Q(ceil(a.b*P),P))
def cmul(a,b):return (rounded(a[0]*b[0]-a[1]*b[1]),rounded(a[0]*b[1]+a[1]*b[0]))
def unit(t):
    # Squares of nonnegative intervals; t>=0 throughout.
    tt=t*t
    return (rounded((1-tt)/(1+tt)),rounded(2*t/(1+tt)))

@lru_cache(maxsize=10000)
def moment_curvature(c,axis):
    a,b,d,e=c;assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1
    t=J(I(a,b),int(axis==0));v=J(I(d,e),int(axis==1));tt=t*t
    w1=J(Q(1,2))-(1-v)*(1-tt)/(4*(1+tt*v));w2=(1+tt)*(1-v)/(4*(1-tt*v));w3=J(Q(1,2))-tt*(1-v*v)/(2*(1-tt*tt*v*v))
    if axis==0:g2=-4/(1+tt);g3=2*(v-1)*(1-tt*v)/((1+tt*v*v)*(1+tt))
    else:g2=J(0);g3=2*t/(1+tt*v*v)
    ar,ai=unit(t.x);ac=(ar,-ai);b0=unit(t.x*v.x)
    u2=cmul(ac,ac);u3=cmul((-b0[0],-b0[1]),ac)
    ws=(w1,w2,w3);gs=(J(0),g2,g3);us=((I(1),I(0)),u2,u3)
    B0=sum(w.dd.mag() for w in ws)
    B1=sum(2*w.d.mag()*g.x.mag()+max(Q(0),w.x.b)*g.d.mag() for w,g in zip(ws,gs))
    B2=sum(max(Q(0),w.x.b)*g.x.mag()**2 for w,g in zip(ws,gs))
    N=20;ps=[(I(1),I(0))]*3;bs={}
    for k in range(1,N):
        ps=[cmul(p,u) for p,u in zip(ps,us)]
        if k<2:continue
        re=I(0);im=I(0)
        for w,g,p in zip(ws,gs,ps):
            h=w.dd-k*k*w.x*g.x*g.x;j=k*(2*w.d*g.x+w.x*g.d)
            re=re+h*p[0]-j*p[1];im=im+h*p[1]+j*p[0]
        bs[k]=min(B0+B1*k+B2*k*k,upper_sqrt(re.mag()**2+im.mag()**2))
    A=R**3/3*bs[2];B=B0/N**2+B1/N+B2
    best=curvature(c,axis)
    for rho in map(Q,['.78','.80','.82','.84','.86','.88']):
        x=(R/rho)**2;C=(1-rho**2)**-2-1;q=rho**4
        S=R**2*sum(x**k*bs[k]**2/Q(k+1)**2 for k in range(3,N))
        S+=R**2*B**2*x**N*(N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3)
        # Constrained Parseval split: maximize over |a2|<=1. If
        # increasing to 1, evaluate at 1; otherwise full Cauchy bound.
        z=A+upper_sqrt(S*(C-q)) if A*A*(C-q)>=q*q*S else upper_sqrt(C*(A*A/q+S))
        best=min(best,z)
    return best

def coefficients(c,p,reverse=False):
    a,b,d,e=c;x,y,z,w=[p[k] for k in corners(c)]
    if reverse:
        x,y,z,w=x,z,y,w
        l=moment_curvature((a,a,d,e),1)*(e-d)**2/4;h=moment_curvature((b,b,d,e),1)*(e-d)**2/4;m=moment_curvature(c,0)*(b-a)**2/4
    else:
        l=moment_curvature((a,b,d,d),0)*(b-a)**2/4;h=moment_curvature((a,b,e,e),0)*(b-a)**2/4;m=moment_curvature(c,1)*(e-d)**2/4
    return tuple(tuple((1-u)*(1-v)*x+(1-u)*v*y+u*(1-v)*z+u*v*w-(l*(1-v)+h*v if i==1 else 0)-(m if j==1 else 0) for j,v in enumerate((Q(0),Q(1,2),Q(1)))) for i,u in enumerate((Q(0),Q(1,2),Q(1))))

def cell_lower48(c,p):
    a,b,d,e=c;x,y,z,w=[p[k] for k in corners(c)]
    lo=interval_lower(x,z,moment_curvature((a,b,d,d),0),b-a);hi=interval_lower(y,w,moment_curvature((a,b,e,e),0),b-a);vt=interval_lower(lo,hi,moment_curvature(c,1),e-d)
    lo=interval_lower(x,y,moment_curvature((a,a,d,e),1),e-d);hi=interval_lower(z,w,moment_curvature((b,b,d,e),1),e-d);tv=interval_lower(lo,hi,moment_curvature(c,0),b-a)
    return max(vt,tv,bernstein_lower(coefficients(c,p),6),bernstein_lower(coefficients(c,p,True),6))
