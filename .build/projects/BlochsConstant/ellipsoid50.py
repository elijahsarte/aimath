"""Exact Lagrange majorant for coefficient boxes intersected with Parseval ellipsoids.
Floating multipliers are search hints only; the returned penalty is rational.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isfinite
import joint18 as j
import radius_dual47 as rd

@lru_cache(maxsize=1)
def parameters():
    return [(rho,(1-rho*rho)**-2-1,tuple(rho**(2*k) for k in range(2,j.N+1))) for rho in map(Q,['.76','.80','.82','.84','.86','.88','.90','.92','.95'])]

@lru_cache(maxsize=1)
def boxes():return tuple(j.coef_bound(k) for k in range(2,j.N+1))

def majorant(e,cap,ws,bs,lam):
    assert lam>0 and cap>=0 and len(e)==len(ws)==len(bs)
    z=lam*cap
    for x,w,b in zip(e,ws,bs):
        assert x>=0 and w>0 and b>=0
        if x>=2*lam*w*b:z+=x*b-lam*w*b*b
        else:z+=x*x/(4*lam*w)
    return z

def penalty(e):
    best=rd.residual_penalty(e);bs=boxes();es=[Q(x,rd.D) for x in e];ef=list(map(float,es));bf=list(map(float,bs))
    for rho,cap,ws in parameters():
        wf=list(map(float,ws));cf=float(cap)
        if sum(w*b*b for w,b in zip(wf,bf))<=cf:continue
        hi=max((x/(2*w*b) for x,w,b in zip(ef,wf,bf) if b and x),default=0.)
        if not hi or not isfinite(hi):continue
        lo=0.
        for _ in range(40):
            m=(lo+hi)/2
            E=sum(w*min(b,x/(2*m*w))**2 for x,w,b in zip(ef,wf,bf))
            if E>cf:lo=m
            else:hi=m
        # Any positive rational is valid, including a nonoptimal multiplier.
        lam=Q(hi)
        if lam>0:best=min(best,majorant(es,cap,ws,bs,lam))
    return best

# Retain the exact verifier's row reconstruction and error enclosures verbatim;
# pass the stronger penalty as an explicit callable, not global monkeypatching.

from radius_dual47 import D, triple_int, powers, add_product, selected_row, primitive_tail, ceil, isqrt
def point_lower50(record,R=j.R):
    assert 0<R<1
    assert __debug__
    t,v=Q(record['t']),Q(record['v']);u,p=j.triple(t,v)
    res=[[0,0] for _ in range(j.N-1)]
    for atom,w in zip(u,p):
        a,b,d=triple_int((R*w,0))
        for k,(x,y) in enumerate(powers(j.scale(atom,R)),2):add_product(res,k-2,x,y,a,b,d*(k+1))
    cost=0;seen=set();total=Q(1);extra=record.get('extra',[])
    for i,ws in record['dual']:
        assert i not in seen
        seen.add(i);w=Q(ws);assert w>=0
        kind,z,eta,rhs=selected_row(i,u,extra);cost+=ceil(w*rhs*D);total+=w
        if kind=='a2':
            a,b,d=triple_int(j.scale(z,w));add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=triple_int(j.scale(eta,w))
            for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d)
    W=ceil(total);count=len(seen)+3
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count) for k,(x,y) in enumerate(res,2)])
    return R-Q(cost,D)-err-primitive_tail(R)
