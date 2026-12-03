"""Outward fixed-point dual verification (integer operations, no floats).
Every rounding is accounted for in the residual enclosure.
"""
from fractions import Fraction as Q
from math import lcm,ceil
import joint18 as j
D=10**24

def triple_int(z):
    a,b=map(Q,z); d=lcm(a.denominator,b.denominator)
    return a.numerator*(d//a.denominator),b.numerator*(d//b.denominator),d

def powers(z):
    a,b,d=triple_int(z)
    assert a*a+b*b<=d*d
    x,y=D,0
    for k in range(1,j.N+1):
        x,y=(a*x-b*y)//d,(b*x+a*y)//d
        if k>=2:yield x,y

def add_product(res,k,x,y,a,b,d):
    res[k][0]+=(a*x-b*y)//d
    res[k][1]+=(b*x+a*y)//d

def point_lower(record):
    assert __debug__
    t,v=Q(record['t']),Q(record['v']);u,p=j.triple(t,v)
    res=[[0,0] for _ in range(j.N-1)]
    for atom,w in zip(u,p):
        z=j.scale(atom,j.R)
        a,b,d=triple_int((j.R*w,0))
        for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d*(k+1))
    rows=j.row_data(t,v,record.get('extra',[])); cost=Q(0);seen=set();total=Q(1)
    for i,ws in record['dual']:
        assert type(i) is int and 0<=i<len(rows) and i not in seen
        seen.add(i);w=Q(ws);assert w>=0
        kind,z,eta,rhs=rows[i];cost+=w*rhs;total+=w
        if kind=='a2':
            a,b,d=triple_int(j.scale(z,w));add_product(res,0,D,0,a,b,d)
        else:
            a,b,d=triple_int(j.scale(eta,w))
            for k,(x,y) in enumerate(powers(z),2):add_product(res,k-2,x,y,a,b,d)
    # Each floor of a coordinate incurs <1/D; one complex power step
    # incurs <2/D in modulus. |z|<=1 implies k steps incur <=2k/D.
    # |eta|=1; total scalar factors at each degree <= 1+sum w.
    # Round each weighted coordinate once more; use one integer bound.
    W=ceil(total);count=len(seen)+3
    err=sum(Q(abs(x)+abs(y)+2*(2*k*W+count),D)*j.coef_bound(k) for k,(x,y) in enumerate(res,2))
    tail=Q(34,25)*j.R**(j.N+2)*(1+Q(1,j.N+2))/(1-j.R)
    return j.R-cost-err-tail
