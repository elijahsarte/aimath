"""Endpoint checks for isolated doubles and activated triples."""
from itertools import product
count=0
for e,d,l,h,u in product(range(9),repeat=5):
    b=max(2,e+d+2*l+h)
    x=max(0,2-u,2*(e+d),2*(d+h))
    if e+d+2*l+h:
        x=max(x,2)
    if d==1 and e==0 and b>=2 and x==2:
        # Remaining double is disjoint from every occupied singleton.
        if l+h: x=4
    n=max(8,2+u+x+b)
    if e+d+2*l+h==0:
        n=max(n,4+u)
    m=u+d+l
    for z in (2*e-1,2*e+4*m-1,2*e+4*m+6*h-1,2*e+4*m+6*h+7):
        if z<0: continue
        i=min(e,z//2)
        j=min(m,(z-2*i)//4)
        q=min(h,(z-2*i-4*j)//6)
        k=i+j+q+(z-2*i-4*j-6*q)//8
        N=z+u+3*e+2*d+2*l+h
        assert N<=max(n-1+4*k,8*k+7),(e,d,l,h,u,z,n,k,N)
        count+=1
print(count)
