"""Sharper angular interpolation bounds; exact rational arithmetic."""
from fractions import Fraction as Q
from radial17 import R
from adaptive_cover19 import corners
from angular20 import interval_lower
P0=Q(13,100);P1=Q(88,100);P2=Q(349,100)

def constants(planes):
    s=Q(4,5); C=1/(1-s*s); g=lambda x:C*s/(s*s-x*x)
    u=sum((R/100)/(1-(R*i/100)**2) for i in range(1,101))
    l=max(e-p-c*Q('3.2888') for e,p,c in planes)
    d=sum((R/100)*(R*i/100)*g(R*i/100) for i in range(1,101))
    dd=R*R*g(R)+d
    assert l>=Q(55,100)-P0 and u<=Q(55,100)+P0 and d<=P1 and dd<=P2
    return {'projection_lower':float(l),'projection_upper':float(u),'angular_first':float(d),'angular_second':float(dd)}

def curvature(T):
    assert 0<=T<=Q(3,5)
    d=1-T*T;wt=T/(2*d*d);wtt=(1+3*T*T)/(2*d**3);wv=1/(4*d*d);wvv=T*T/(2*d**3)
    return 4*wtt*P0+16*wt*P1+4*P2+4*T*P1,4*wvv*P0+16*wv*P1*T+4*T*T*P2+4*T**3*P1

def cell_lower(c,points):
    a,b,d,e=c; H,K=curvature(b);x,y,z,w=[points[k] for k in corners(c)]
    vt=interval_lower(interval_lower(x,y,K,e-d),interval_lower(z,w,K,e-d),H,b-a)
    tv=interval_lower(interval_lower(x,z,H,b-a),interval_lower(y,w,H,b-a),K,e-d)
    return max(vt,tv)
