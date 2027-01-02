"""Rational replay of conditional coefficient inequalities.
P(R) = Re((f(R)-f(-R))/2) <= threshold. Discovery uses LP only to
choose nonnegative multipliers, then the outward exact verifier checks them.
"""
from fractions import Fraction as Q
from math import isqrt
from circular52 import norm_upper
from radius_dual47 import D,triple_int,powers,add_product,selected_row,primitive_tail,ceil
from radial17 import upper_sqrt
from ellipsoid50 import penalty
from radius_cover47 import R
from replay_radius47 import read
import joint18 as j
THRESHOLD=Q('.44856')

def objective(k,imag,sign):
    assert 2<=k<=j.N and type(imag) is bool and sign in (-1,1)
    return (Q(0),Q(-sign)) if imag else (Q(sign),Q(0))

def upper(record,rows,threshold=THRESHOLD):
    assert __debug__
    k=record['k'];o=objective(k,record['imag'],record['sign']);lam=Q(record['lambda']);assert lam>=0
    # P_N <= T-R+tail. For objective minus the weighted constraints,
    # residual bounded by coefficient boxes / Parseval. All weights exact.
    res=[[0,0] for _ in range(j.N-1)]
    a,b,d=triple_int(o);add_product(res,k-2,D,0,a,b,d)
    cost=ceil(lam*(threshold-R+primitive_tail(R))*D)
    for n in range(2,j.N+1,2):
        a,b,d=triple_int((-lam*R**(n+1)/Q(n+1),0));add_product(res,n-2,D,0,a,b,d)
    u,_=j.triple(Q(0),Q(0));seen=set();total=Q(1)+lam
    for i,w in record['dual']:
        assert i not in seen;seen.add(i);w=Q(w);assert w>=0
        kind,z,eta,rhs=selected_row(i,u,rows);cost+=ceil(w*rhs*D);total+=w
        if kind=='a2':
            a,b,d=triple_int(j.scale(z,-w));add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=triple_int(j.scale(eta,-w))
            for n,(x,y) in enumerate(powers(z),2):add_product(res,n-2,x,y,a,b,d)
    # Objective and extra projection row use exact rational factors;
    # the same generous fixed-point allowance as radius_dual47 covers them.
    W=ceil(total);count=len(seen)+4
    err=penalty([isqrt(x*x+y*y)+1+2*(2*n*W+count) for n,(x,y) in enumerate(res,2)])
    return Q(cost,D)+err

def replay():
    data=read('conditional_coefficients52.json');assert Q(data['threshold'])==THRESHOLD
    rows=data['extra'];out={}
    for r in data['records']:
        k=(r['k'],r['imag'],r['sign']);assert k not in out
        v=upper(r,rows);assert v==Q(r['upper']);out[k]=v
    assert set(out)=={(k,i,s) for k in range(2,13) for i in (False,True) for s in (-1,1)}
    return {'threshold':str(THRESHOLD),'coefficient_bounds':{f'a{k}':{'re':[float(-out[k,False,-1]),float(out[k,False,1])],'im':[float(-out[k,True,-1]),float(out[k,True,1])]} for k in range(2,13)},'checks':len(out)}
if __name__=='__main__':
    import json;print(json.dumps(replay(),indent=2))
