"""Exact angular enclosure at a second fixed radius, separate from the old global proof."""
from cover46 import prepare,read,key,corners,Q,records36,merge_cells,closed_sweep,partition
from radius_dual47 import point_lower
from radial17 import upper_sqrt
from joint_parseval46 import moments
from rotated28 import I,J
from angular20 import interval_lower
from functools import lru_cache
from math import ceil
from concurrent.futures import ProcessPoolExecutor
R=Q(59,100);OLD=Q(147,250);T=Q('.448548');P0=Q('.135');P1=Q('.84');P2=Q('3.45')
@lru_cache(maxsize=1)
def anti():
    d=read('radius_frontier47.json');z=next(x for x in d if Q(x['radius'])==R);assert key(z['record'])==(Q(0),Q(0));return point_lower(z['record'],R)
@lru_cache(maxsize=8)
def caps(rho):
    x=R**2/rho**2;cap=(1-rho**2)**-2-1;N=61
    even=R**2*(sum(x**k/Q(k+1)**2 for k in range(2,N,2))+x**(N+1)/(Q(N+2)**2*(1-x*x)))
    odd={k:R**2*x**k/Q(k+1)**2 for k in range(3,N,2)};tail=R**2*x**N/(Q(N+1)**2*(1-x*x))
    return cap,even,odd,tail
@lru_cache(maxsize=10000)
def analytic(k):
    A=anti();t,v=k
    if t==0 or v==1:return A
    ms=moments(t,v);best=None
    for rho in map(Q,['.80','.82','.84','.86','.88']):
        cap,ev,odd,tail=caps(rho);S=sum(odd[j]*m for j,m in ms.items())+tail
        d=upper_sqrt(S*cap)
        if A+d<R:d=min(d,upper_sqrt(S*max(Q(0),cap-(R-A-d)**2/ev)))
        best=d if best is None else min(best,d)
    return A-best

def constants():
    from moment21 import affine
    planes=read('affine_envelope22.json');p=planes[7];e,a,b=(Q(p[k]) for k in ('e','p','c'));affine(p['rows'],e,a,b)
    l=e-a-b*Q('3.2888')-(R-OLD)/(1-R*R)
    u=sum((R/100)/(1-(R*i/100)**2) for i in range(1,101));assert l>=Q('.55')-P0 and u<=Q('.55')+P0,(float(l),float(u))
    out=[]
    for d,rho,limit in [(1,Q('.8'),P1),(2,Q('.84'),P2)]:
        x=R**2/rho**2;N=80;C=1/(1-rho**2)**2-1;q=rho**4;a=Q(2**d)*R**3/3
        S=R**2*sum(Q(k**(2*d),(k+1)**2)*x**k for k in range(3,N))
        S+=R**2*x**N*((1/(1-x)) if d==1 else (N*N/(1-x)+2*N*x/(1-x)**2+x*(1+x)/(1-x)**3))
        assert C>q>0 and a*a*(C-q)>=q*q*S
        p=a+upper_sqrt(S*(C-q));assert p<=limit,float(p);out.append(float(p))
    return out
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
    lo=interval_lower(x,z,curvature((a,b,d,d),0),b-a);hi=interval_lower(y,w,curvature((a,b,e,e),0),b-a);vt=interval_lower(lo,hi,curvature(c,1),e-d)
    lo=interval_lower(x,y,curvature((a,a,d,e),1),e-d);hi=interval_lower(z,w,curvature((b,b,d,e),1),e-d);tv=interval_lower(lo,hi,curvature(c,0),b-a)
    return max(vt,tv)

def old_records():
    r=records36()
    for n in range(38,47):
        d=read(f'joint_refinement{n}.json');r.update({key(z):z for z in d['records']+d.get('replacements',[])})
    return r

def check_record(r):return point_lower(r,R)
