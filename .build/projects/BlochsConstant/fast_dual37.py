"""Lazy row reconstruction and outward-rounded cost sum for joint duals.
All arithmetic used by the proof is rational/integer; no optimizer is trusted.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import ceil, isqrt
import json
import joint18 as j
from fast_dual19 import D, triple_int, powers, add_product

@lru_cache(maxsize=20000)
def sample(i,k,a,b,d):
    assert all(type(x) is int for x in (i,k,a,b,d)) and d>0 and a*a+b*b==d*d
    z=(Q(i,j.GRID),Q(k,j.GRID)); eta=(Q(a,d),Q(b,d)); rsq=z[0]**2+z[1]**2
    assert 0<rsq<=Q(81,100)
    rho=j.upper_sqrt(rsq); assert 0<rho<1 and rho*rho>=rsq
    return z,eta,1/(1-rsq)+j.tail(rho)-eta[0]

@lru_cache(maxsize=1)
def base():
    return tuple(tuple(r[:5]) for r in json.loads((j.ROOT/'radial_dual17.json').read_text())['rows'])

def selected_row(i,u,extra):
    n=2*len(base())
    assert type(i) is int and 0<=i<3*n+12+len(extra)
    if i<3*n:
        atom,k=divmod(i,n); ix,flip=divmod(k,2)
        z,e,b=sample(*base()[ix])
        if flip:z,e=j.conj(z),j.conj(e)
        return 'sample',j.mul(z,u[atom]),e,b
    i-=3*n
    if i<12:
        atom,phase=divmod(i,4)
        return 'a2',j.mul(((1,0),(-1,0),(0,1),(0,-1))[phase],j.mul(u[atom],u[atom])),None,Q(1)
    z,e,b=sample(*extra[i-12]);return 'sample',z,e,b

@lru_cache(maxsize=1)
def primitive_tail():return Q(34,25)*j.R**(j.N+2)*(1+Q(1,j.N+2))/(1-j.R)

def point_lower(record):
    assert __debug__
    t,v=Q(record['t']),Q(record['v']);u,p=j.triple(t,v)
    res=[[0,0] for _ in range(j.N-1)]
    for atom,w in zip(u,p):
        a,b,d=triple_int((j.R*w,0))
        for k,(x,y) in enumerate(powers(j.scale(atom,j.R)),2):add_product(res,k-2,x,y,a,b,d*(k+1))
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
    err=sum(Q(isqrt(x*x+y*y)+1+2*(2*k*W+count),D)*j.coef_bound(k) for k,(x,y) in enumerate(res,2))
    return j.R-Q(cost,D)-err-primitive_tail()
