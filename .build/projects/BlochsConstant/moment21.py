"""Exact affine minorants on the entire coefficient box, and two moment bands."""
from fractions import Fraction as Q
import json
from pathlib import Path
import radial17 as r
import joint18 as j
from angular20 import interval_lower
ROOT=Path(__file__).resolve().parent
ETA=Q(339,200); A=Q(9,10); TARGET=Q(448503,10**6); NEAR=Q(448507,10**6)
E=Q('0.5067715'); P=r.P; C=r.C; CAP=j.C
E2=Q('0.4988609'); P2=Q('0.0582661'); C2=Q('0.0136752')
SLO=Q(1,10); SHI=Q(12499,12500)

def affine(rows,e,p,c):
    res=[r.R**(k+1)/(k+1) for k in range(2,r.N+1)];cost=Q(0)
    for i,k,a,b,d,ws in rows:
        assert all(type(x) is int for x in (i,k,a,b,d)) and d>0 and a*a+b*b==d*d
        z=(Q(i,r.GRID),Q(k,r.GRID));eta=(Q(a,d),Q(b,d));w=Q(ws);rsq=z[0]**2+z[1]**2
        assert w>=0 and 0<rsq<=Q(81,100)
        rho=r.upper_sqrt(rsq);assert rho*rho>=rsq and rho<1
        cost+=w*(1/(1-rsq)+r.tail(rho)-eta[0]);zk=r.mul(z,z)
        for ix in range(r.N-1):res[ix]+=w*r.mul(eta,zk)[0];zk=r.mul(zk,z)
    tail=Q(34,25)*r.R**(r.N+2)*(1+Q(1,r.N+2))/(1-r.R)
    intercept=r.R-cost-tail-sum(abs(res[k-2])*r.bound(k) for k in range(4,r.N+1))-abs(res[0]-p)-CAP*abs(res[1]-c)
    assert intercept>=e,(float(intercept),float(e))
    return intercept

def qmin(e,p,c,cap,a,b):
    assert 0<=a<=b<=1 and p>=0 and c>0 and cap>0
    k=c*cap;x=max(a,min(b,p/(2*k)))
    return e-p*x-k*(1-x*x)

def certify():
    assert __debug__
    x=affine(json.loads((ROOT/'radial_dual17.json').read_text())['rows'],E,P,C)
    y=affine(json.loads((ROOT/'moment_dual21.json').read_text())['rows'],E2,P2,C2)
    near=qmin(E,P,C,ETA,Q(0),Q(1));lo=qmin(E2,P2,C2,CAP,Q(0),SLO);hi=qmin(E,P,C,CAP,SHI,Q(1))
    assert near>NEAR and P>=2*C*ETA and lo>=TARGET and hi>=TARGET,(float(near),float(lo),float(hi))
    p=Q('0.050938')*A;k=Q('0.0092164')*CAP
    small=Q('0.496164')-k-p*p/(4*k);assert small>Q('0.448518')
    # D=1-|nu2|^2 <= 8t^2 and <= 8*(3/5)^2*(1-v^2).
    assert 8*Q(1,250)**2<=1-SHI**2
    assert 8*Q(3,5)**2*(1-Q(99999,100000)**2)<=1-SHI**2
    source=(ROOT/'BlochFresh/CoefficientMoment21.lean').read_text()
    for s in ['5067715/10000000','582639/10000000','171794/10000000','339/200','9/10','12499/12500','1/100','448503/1000000','448518/1000000']:
        assert s in source,s
    return {'near_cap':str(ETA),'near_limit':float(near),'small_a2_cap':str(A),'small_a2_limit':float(small),'low_moment_limit':float(lo),'high_moment_limit':float(hi),'safe_intercepts':[float(x),float(y)],'low_moment_cap':str(SLO),'high_moment_floor':str(SHI)}
if __name__=='__main__':print(json.dumps(certify(),indent=2))
