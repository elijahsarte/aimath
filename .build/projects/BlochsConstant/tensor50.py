"""Exact regressions for the box/ellipsoid support majorant and radial weak identity."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from ellipsoid50 import majorant

def check():
    ncap=nint=nell=nrays=nweak=0
    for e,w,l,b in product(map(Q,[0,1,2,5]),map(Q,['.25','1','2']),map(Q,['.1','1','3']),map(Q,['.25','1','3'])):
        for q in map(Q,['0','.125','.5','.875','1']):
            x=q*b;f=e*x-l*w*x*x
            if e>=2*l*w*b:
                assert f<=e*b-l*w*b*b;ncap+=1
            else:
                assert f<=e*e/(4*l*w);nint+=1
    for x,y in product(map(Q,['0','.25','.5','1']),repeat=2):
        for a,b in product(map(Q,['0','.5','1','3']),repeat=2):
            for l in map(Q,['.1','1','5']):
                w=(Q(1,2),Q(2,3));cap=w[0]*x*x+w[1]*y*y
                assert a*x+b*y<=majorant((a,b),cap,w,(Q(1),Q(1)),l);nell+=1
    # Polynomial ψ=(1-|z|²)^n*(c+a*x+b*y), n=1..4.
    # Along each rational unit ray its radial derivative is an exact polynomial.
    for t in range(-4,5):
        u=Q(1-t*t,1+t*t);v=Q(2*t,1+t*t);assert u*u+v*v==1
        for n,c,a,b in product(range(1,5),range(-1,2),range(-1,2),range(-1,2)):
            pol=[Q(0)]*(2*n+2)
            for j in range(n+1):
                q=Q((-1)**j*comb(n,j));pol[2*j]+=q*c;pol[2*j+1]+=q*(a*u+b*v)
            der=[i*pol[i] for i in range(1,len(pol))]
            assert sum(pol)==0
            assert -sum(q/Q(i+1) for i,q in enumerate(der))==c;nweak+=1
            for r in map(Q,['.01','.1','.3','.9']):
                x,y=r*u,r*v;rr=x*x+y*y
                z=c+a*x+b*y;h=(1-rr)**n
                gx=a*h-2*n*x*(1-rr)**(n-1)*z;gy=b*h-2*n*y*(1-rr)**(n-1)*z
                D=sum(q*r**i for i,q in enumerate(der))
                assert D==u*gx+v*gy
                assert r*((-x/rr)*gx+(-y/rr)*gy)==-D;nrays+=1
    return {'cap_majorants':ncap,'interior_majorants':nint,'joint_budget_checks':nell,'ray_pairing_checks':nrays,'weak_radial_integral_checks':nweak}
if __name__=='__main__':print(check())
