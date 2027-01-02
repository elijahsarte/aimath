"""Exact angular lower dual conditional on no small antipodal direction."""
from replay_radius51 import *
from conditional52 import THRESHOLD
from ellipsoid50 import penalty
from radius_dual47 import D,triple_int,powers,add_product,selected_row,primitive_tail,ceil
from math import isqrt
from radial17 import upper_sqrt
from functools import lru_cache
import joint18 as j

def lower(r):
    assert __debug__
    t,v=key(r);u,p=j.triple(t,v);res=[[0,0] for _ in range(j.N-1)];cost=0;total=Q(1)
    # For the full even directional projection E_l >= THRESHOLD, the
    # truncated inequality -sum_even <= R-THRESHOLD+tail is valid.
    lam=list(map(Q,r['lambda']));assert len(lam)==3 and all(x>=0 for x in lam)
    for atom,w,l in zip(u,p,lam):
        a,b,d=triple_int((R*w,0));aa,bb,dd=triple_int((R*(w-l),0))
        for k,(x,y) in enumerate(powers(j.scale(atom,R)),2):
            if k%2==0:add_product(res,k-2,x,y,aa,bb,dd*(k+1))
            else:add_product(res,k-2,x,y,a,b,d*(k+1))
        total+=l;cost+=ceil(l*(R-THRESHOLD+primitive_tail(R))*D)
    seen=set()
    for i,w in r['dual']:
        assert i not in seen;seen.add(i);w=Q(w);assert w>=0
        kind,z,eta,rhs=selected_row(i,u,r['extra']);cost+=ceil(w*rhs*D);total+=w
        if kind=='a2':
            a,b,d=triple_int(j.scale(z,w));add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=triple_int(j.scale(eta,w))
            for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d)
    W=ceil(total);count=len(seen)+6
    err=penalty([isqrt(x*x+y*y)+1+2*(2*k*W+count) for k,(x,y) in enumerate(res,2)])
    return R-Q(cost,D)-err-primitive_tail(R)

@lru_cache(maxsize=4000)
def analytic52(k):
    A=THRESHOLD;t,v=k
    if t==0 or v==1:return A
    ms=moments(t,v);best=None
    for rho in map(Q,['.76','.78','.80','.82','.84','.86','.88','.90']):
        cap,ev,odd,tail=parity_caps(rho);S=sum(odd[j]*m for j,m in ms.items())+tail
        d=upper_sqrt(S*cap)
        if A+d<R:d=min(d,upper_sqrt(S*max(Q(0),cap-(R-A-d)**2/ev)))
        best=d if best is None else min(best,d)
    return A-best
