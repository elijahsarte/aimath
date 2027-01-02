"""Rational affine lower bound for a radial projection at R=147/250.
All optimizer output is untrusted. Only exact rational arithmetic decides validity.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
N=100; GRID=80; R=Q(147,250); ETA=Q(8,5)
E=Q(5067716,10**7); P=Q(582639,10**7); C=Q(171794,10**7)
TARGET=Q(448507,10**6)

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]

def upper_sqrt(x):
    scale=10**12
    return Q(isqrt((x.numerator*scale**2+x.denominator-1)//x.denominator)+1,scale)

def bound(k):
    return Q(34,25)*(k+2)

def tail(r):
    return Q(34,25)*r**(N+1)*((N+3)-(N+2)*r)/(1-r)**2

def verify(data=None):
    assert __debug__, 'assertions required'
    if data is None: data=json.loads((ROOT/'radial_dual17.json').read_text())
    assert (data['degree'],data['grid'],Q(data['radius']))==(N,GRID,R)
    residual=[R**(k+1)/(k+1) for k in range(2,N+1)]
    cost=Q(0)
    for i,j,p,q,d,w in data['rows']:
        assert all(type(x) is int for x in (i,j,p,q,d)) and d>0 and p*p+q*q==d*d
        z=(Q(i,GRID),Q(j,GRID)); eta=(Q(p,d),Q(q,d)); w=Q(w)
        rsq=z[0]**2+z[1]**2
        assert w>=0 and 0<rsq<=Q(81,100)
        rho=upper_sqrt(rsq); assert rho<1 and rho*rho>=rsq
        cost+=w*(1/(1-rsq)+tail(rho)-eta[0])
        zk=mul(z,z)
        for index in range(N-1):
            residual[index]+=w*mul(eta,zk)[0]
            zk=mul(zk,z)
    err=sum(abs(residual[k-2])*bound(k) for k in range(4,N+1))
    integ_tail=Q(34,25)*R**(N+2)*(1+Q(1,N+2))/(1-R)
    intercept=R-cost-err-integ_tail
    safe_intercept=intercept-abs(residual[0]-P)-ETA*abs(residual[1]-C)
    assert safe_intercept>=E,(float(safe_intercept),float(E))
    assert P>=2*ETA*abs(C) and E-P>TARGET
    # Outward compare .448507 to sqrt(3)/4+.01549 without a sqrt approximation.
    gain=Q(1549,100000)
    assert TARGET>gain and (4*(TARGET-gain))**2>3
    return {'rows':len(data['rows']),'radius':str(R),'a3_cap':str(ETA),'exact_affine':[str(E),str(P),str(C)],'safe_intercept':float(safe_intercept),'near_radius':str(TARGET),'moment_lower':float(E-P),'away_gain_target':str(gain)}

def certify():
    text=(ROOT/'BlochFresh/RadialWinding17.lean').read_text()
    for fragment in ['147/250','5067716/10000000','582639/10000000','171794/10000000','8/5','448507/1000000']:
        assert fragment in text,fragment
    return verify()
if __name__=='__main__': print(json.dumps(verify(),indent=2))
