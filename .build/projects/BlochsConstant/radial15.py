"""Exact rational dual certificate for a Taylor-coefficient region.
Only discover() uses numpy/scipy. verify() uses the standard library.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
N=40
R=Q(577,1000)
ALPHA=Q(1,10)
TARGET=Q(458,1000)

def times(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sqrt_up(x):
    den=10**8
    n=(x.numerator*den**2+x.denominator-1)//x.denominator
    return Q(isqrt(n)+1,den)
def tail(r,n=N):
    return Q(34,25)*r**(n+1)*((n+3)-(n+2)*r)/(1-r)**2

def row(i,j,p,q):
    z=(Q(i,25),Q(j,25)); e=(Q(p,5),Q(q,5)); rsq=z[0]**2+z[1]**2
    assert 0<rsq<=Q(16,25) and e[0]**2+e[1]**2==1
    a=times(z,z); out=[]
    for k in range(2,N+1):
        out.append(times(a,e)[0]); a=times(a,z)
    return out,1/(1-rsq)+tail(sqrt_up(rsq))-e[0]

def coef_bound(k,alpha=ALPHA):
    return alpha if k==2 else Q(34,25)*(k+2)
def verify(data=None,alpha=ALPHA,target=TARGET):
    if data is None: data=json.loads((ROOT/'radial_dual15.json').read_text())
    assert data['degree']==N and Q(data['radius'])==R
    v=[R**(k+1)/(k+1) for k in range(2,N+1)]; cost=Q(0)
    for i,j,p,q,weight in data['rows']:
        w=Q(weight); assert w>=0
        a,b=row(i,j,p,q); cost+=w*b
        v=[x+w*y for x,y in zip(v,a)]
    # For -w*A <= -w*b, objective = -w*A + residual.
    # Integrating the analytic tail contributes at most this geometric majorant.
    err=sum(abs(x)*coef_bound(k,alpha) for k,x in enumerate(v,2))
    integral_tail=Q(34,25)*R**(N+2)*(1+Q(1,N+2))/(1-R)
    bound=R-cost-err-integral_tail
    assert bound>target, (float(bound),float(target))
    return {'alpha':str(alpha),'radius':str(R),'witness':str(target),'lower':float(bound),'dual_rows':len(data['rows']),'residual_penalty':float(err),'tail':float(integral_tail)}

def discover():
    import numpy as np
    from scipy.optimize import linprog
    points=[(i,j) for i in range(-20,21) for j in range(21) if 0<i*i+j*j<=400]
    phases=[(5,0),(-5,0),(0,5),(0,-5),(3,4),(3,-4),(-3,4),(-3,-4),(4,3),(4,-3),(-4,3),(-4,-3)]
    z=np.array([complex(i,j)/25 for i,j in points]); rr=abs(z)
    caps=1/(1-rr**2)+1.36*rr**(N+1)*((N+3)-(N+2)*rr)/(1-rr)**2
    Z=z[:,None]**np.arange(2,N+1)
    A=[];b=[]
    for p,q in phases:
        e=complex(p,q)/5; A.append((Z*e).real);b.append(caps-e.real)
    obj=np.array([float(R**(k+1)/(k+1)) for k in range(2,N+1)])
    bounds=[(-float(coef_bound(k)),float(coef_bound(k))) for k in range(2,N+1)]
    sol=linprog(obj,A_ub=np.concatenate(A),b_ub=np.concatenate(b),bounds=bounds,method='highs')
    assert sol.success,sol.message
    out=[]
    for ix,w in enumerate(-sol.ineqlin.marginals):
        if w>0:
            phase,pt=divmod(ix,len(points)); out.append([*points[pt],*phases[phase],str(Q(round(w*10**12),10**12))])
    data={'degree':N,'radius':str(R),'rows':out}
    print(verify(data)); (ROOT/'radial_dual15.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':
    import sys
    if '--discover' in sys.argv: discover()
    else: print(json.dumps(verify(),indent=2))

# Entry point used by the strict build gate.
def certify():
    source=(ROOT/'BlochFresh/CriticalCoefficient15.lean').read_text()
    assert '‖a2Coeff15 f‖ ≤ 1/10' in source
    assert '(458/1000 : ℝ) ≤ (f ((577/1000 : ℂ)*u)*star u).re' in source
    return verify()
