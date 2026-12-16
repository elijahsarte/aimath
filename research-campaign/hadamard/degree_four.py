"""Exact incidence test in maximum degree four, order 23."""
from functools import lru_cache
from collections import Counter
from degree_three import n

def profiles(k):
    for n3 in range(n-k+1):
        for n2 in range(n-k-n3+1):
            for n1 in range(n3%2,n-k-n3-n2+1,2):
                yield n-k-n3-n2-n1,n1,n2,n3,k

@lru_cache(None)
def opts(k,par):
    if k==0:return [(0,0)]
    return sorted({(h+2*z*z-z,s+z) for h,s in opts(k-1,par) for z in range(-5+1-par,7,2) if h+2*z*z-z<=46})
def states(c):
    assert 1 <= len(c) <= 6
    a=[240//(24-4*i) for i in range(len(c))]
    m=sum(i*t for i,t in enumerate(c))//2
    x,y,z=[sum(w*t*i**j for i,(w,t) in enumerate(zip(a,c))) for j in range(3)]
    z+=60*m
    D=z*(240-x)+y*y
    assert D>0
    def visit(d,left,L,F,K,row):
        if d<0:
            if left%4==0 and (L*z-K*K-240*n*z)*D+(F*z-y*K)**2>=0:
                yield m,m-left,row
            return
        for cost,s in opts(c[d],(m+d)%2):
            if cost>left:break
            r=a[d]*(4*s-c[d])
            yield from visit(d-1,left-cost,L+a[d]*(8*cost+c[d]),F+r,K+d*r,[(cost,s)]+row)
    yield from visit(len(c)-1,m,0,0,0,[])
if __name__=='__main__':
    for k in range(1,24):
        total=Counter(m-h for c in profiles(k) for m,h,row in states(c))
        print(k,sum(total.values()),total,flush=True)
