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
def sample(i,k,a,b,d,grid=j.GRID):
    assert all(type(x) is int for x in (i,k,a,b,d,grid)) and d>0 and grid>0 and a*a+b*b==d*d
    z=(Q(i,grid),Q(k,grid)); eta=(Q(a,d),Q(b,d)); rsq=z[0]**2+z[1]**2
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
def primitive_tail(R):return Q(34,25)*R**(j.N+2)*(1+Q(1,j.N+2))/(1-R)

# For each residual coefficient the fixed-point modulus enclosure is e_k / D.
# Parseval supplies a second, independent bound on a whole suffix.
SCALE=10**12
@lru_cache(maxsize=1)
def parseval_weights():
    out=[]
    for rho in (Q(4,5),Q(17,20),Q(9,10),Q(19,20)):
        cap=1/(1-rho*rho)**2-1
        out.append((cap,[ceil(SCALE/rho**(2*k)) for k in range(2,j.N+1)]))
    return out

def residual_penalty(e):
    indiv=[Q(v)*j.coef_bound(k) for k,v in enumerate(e,2)]
    prefix=[Q(0)]
    for a in indiv:prefix.append(prefix[-1]+a)
    best=prefix[-1]
    for cap,weights in parseval_weights():
        ss=0
        for i in range(len(e)-1,-1,-1):
            ss+=e[i]**2*weights[i]
            if i in (0,1,2,4,8,12,18,24,32,48,64,80):
                x=Q(ss,SCALE)*cap
                upper=isqrt((x.numerator+x.denominator-1)//x.denominator)+1
                best=min(best,prefix[i]+upper)
    return best/D

def point_lower(record,R=j.R):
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
    err=residual_penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count) for k,(x,y) in enumerate(res,2)])
    return R-Q(cost,D)-err-primitive_tail(R)
