"""Exact complex aggregation of support-plane rows at identical sample points.
Each grouped row uses the full disk support function rather than a sum of
independent directional supports. No numerical optimizer is trusted.
"""
from fractions import Fraction as Q
from collections import defaultdict
from math import isqrt
from ellipsoid50 import penalty
from radius_dual47 import D, triple_int, powers, add_product, selected_row, primitive_tail, ceil
from radial17 import upper_sqrt
import joint18 as j

def grouped_rows(record):
    u,p=j.triple(Q(record['t']),Q(record['v']))
    groups=defaultdict(lambda:(Q(0),Q(0))); coeff=(Q(0),Q(0)); seen=set()
    for i,ws in record['dual']:
        assert i not in seen;seen.add(i);w=Q(ws);assert w>=0
        kind,z,eta,_=selected_row(i,u,record.get('extra',[]))
        if kind=='a2':coeff=j.add(coeff,j.scale(z,w))
        else:groups[z]=j.add(groups[z],j.scale(eta,w))
    return dict(groups),coeff

def norm_upper(z):
    # Outward modulus on a finer scale than the existing fixed point budget.
    s=z[0]**2+z[1]**2;n=isqrt(s.numerator*D*D//s.denominator)
    if Q(n*n,D*D)<s:n+=1
    return Q(n,D)

def point_lower52(record,R=j.R):
    assert __debug__ and 0<R<1
    t,v=Q(record['t']),Q(record['v']);u,p=j.triple(t,v)
    res=[[0,0] for _ in range(j.N-1)]
    for atom,w in zip(u,p):
        a,b,d=triple_int((R*w,0))
        for k,(x,y) in enumerate(powers(j.scale(atom,R)),2):add_product(res,k-2,x,y,a,b,d*(k+1))
    rows,coeff=grouped_rows(record);cost=ceil(norm_upper(coeff)*D);total=Q(1)+norm_upper(coeff)
    a,b,d=triple_int(coeff);add_product(res,0,D,0,a,b,d)
    for z,eta in rows.items():
        m=norm_upper(eta)
        if not m:continue
        rsq=z[0]**2+z[1]**2;assert 0<rsq<=Q(81,100)
        rho=upper_sqrt(rsq);assert rho*rho>=rsq and rho<1
        cost+=ceil((m*(1/(1-rsq)+j.tail(rho))-eta[0])*D)
        total+=m
        a,b,d=triple_int(eta)
        for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d)
    W=ceil(total);count=len(rows)+4
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count) for k,(x,y) in enumerate(res,2)])
    return R-Q(cost,D)-err-primitive_tail(R)
