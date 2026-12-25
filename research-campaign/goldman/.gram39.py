from math import *
from functools import lru_cache
@lru_cache(None)
def support(m):
    A=2+3*m*2.07
    B=3*m
    best=(sqrt(A*A+B*B/2),0,0,0)
    for i in range(25,100):
        k=A*i/100
        for j in range(1,61):
            l=j*.005
            r=(A-k-k*l*l)/2
            if 2*r<=k*l*l:continue
            for rat in (1,1.04,1.10,1.20,1.30):
                p=r*rat
                c=k*(1+l*l/2)+p+(A-k)**2/(4*p+2*k*l*l)+(B-2*k*l)**2/(8*p)+k*k*l**4/(12*p)
                best=min(best,(c,k,l,p))
    return best
def radius(t,m):
    z=1/t
    lo,hi=z,z+2
    _,k,l,p=support(m)
    if k==0:return 100
    for _ in range(35):
        r=(lo+hi)/2
        A=2+3*m*r;B=3*m
        c=k*(1+l*l/2)+p+(A-k)**2/(4*p+2*k*l*l)+(B-2*k*l)**2/(8*p)+k*k*l**4/(12*p)
        e = r*r-z*z+m*(r**3-z**3)-c
        if (r-z)**2+max(e,0)**2/(2+3*m*m)>-log(1-t*t):
            hi=r
        else: lo=r
    return hi
for i in [67,72,76,78,80,82,84,86,88,89,90,91]:
    t=i/100
    r,m=min((radius(t,k/100),k/100) for k in range(15,81))
    print(t,r,m,support(m))
