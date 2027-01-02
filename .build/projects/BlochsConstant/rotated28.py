"""Exact interval differentiation of the rotated balanced triple.
At v=1 the second atom vanishes and the first/third are fixed antipodes.
All corner certificates remain valid because they are uniform in rotation.
"""
from fractions import Fraction as Q
from curvature23 import P0,P1,P2,cell_lower as old_lower
from angular20 import interval_lower
from adaptive_cover19 import corners

class I:
    def __init__(self,a,b=None):self.a=Q(a);self.b=Q(a if b is None else b);assert self.a<=self.b
    def __add__(self,o):
        o=ival(o);return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,o):return self+-ival(o)
    def __rsub__(self,o):return ival(o)+-self
    def __mul__(self,o):
        o=ival(o);s=[a*b for a in (self.a,self.b) for b in (o.a,o.b)];return I(min(s),max(s))
    __rmul__=__mul__
    def inv(self):assert self.a*self.b>0;return I(1/self.b,1/self.a)
    def __truediv__(self,o):return self*ival(o).inv()
    def __rtruediv__(self,o):return ival(o)*self.inv()
    def mag(self):return max(abs(self.a),abs(self.b))
def ival(x):return x if isinstance(x,I) else I(x)
class J:
    def __init__(self,x,d=0,dd=0):self.x=ival(x);self.d=ival(d);self.dd=ival(dd)
    def __add__(self,o):
        o=jet(o);return J(self.x+o.x,self.d+o.d,self.dd+o.dd)
    __radd__=__add__
    def __neg__(self):return J(-self.x,-self.d,-self.dd)
    def __sub__(self,o):return self+-jet(o)
    def __rsub__(self,o):return jet(o)+-self
    def __mul__(self,o):
        o=jet(o);return J(self.x*o.x,self.d*o.x+self.x*o.d,self.dd*o.x+2*self.d*o.d+self.x*o.dd)
    __rmul__=__mul__
    def inv(self):
        r=self.x.inv();return J(r,-self.d*r*r,2*self.d*self.d*r*r*r-self.dd*r*r)
    def __truediv__(self,o):return self*jet(o).inv()
    def __rtruediv__(self,o):return jet(o)*self.inv()
def jet(x):return x if isinstance(x,J) else J(x)

def curvature(c,axis):
    a,b,d,e=c;assert 0<=a<=b<=Q(3,5) and 0<=d<=e<=1
    t=J(I(a,b),int(axis==0));v=J(I(d,e),int(axis==1));tt=t*t
    # p1,p2,W with the vanishing factor 1-v kept explicit.
    w1=J(Q(1,2))-(1-v)*(1-tt)/(4*(1+tt*v));w2=(1+tt)*(1-v)/(4*(1-tt*v));w3=J(Q(1,2))-tt*(1-v*v)/(2*(1-tt*tt*v*v))
    if axis==0:
        # derivative of phase, its derivative = phase second derivative.
        g2=-4/(1+tt);g3=2*(v-1)*(1-tt*v)/((1+tt*v*v)*(1+tt))
    else:
        g2=J(0);g3=2*t/(1+tt*v*v)
    return sum(P0*w.dd.mag()+2*P1*w.d.mag()*g.x.mag()+max(Q(0),w.x.b)*(P2*g.x.mag()**2+P1*g.d.mag()) for w,g in [(w1,J(0)),(w2,g2),(w3,g3)])

def cell_lower(c,points):
    a,b,d,e=c;H,K=curvature(c,0),curvature(c,1);x,y,z,w=[points[k] for k in corners(c)]
    vt=interval_lower(interval_lower(x,y,K,e-d),interval_lower(z,w,K,e-d),H,b-a)
    tv=interval_lower(interval_lower(x,z,H,b-a),interval_lower(y,w,H,b-a),K,e-d)
    return max(vt,tv,old_lower(c,points))
