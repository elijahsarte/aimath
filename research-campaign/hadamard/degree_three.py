"""Subcubic binary row Gram profiles at order 23."""
from degree_two import n,states
from collections import Counter
def profiles():
    for n3 in range(1,n+1):
        for n2 in range(n-n3+1):
            for n1 in range(n3%2,n-n3-n2+1,2):
                yield (n-n3-n2-n1,n1,n2,n3)
def energy(counts,L=12):
    d=[i for i,t in enumerate(counts) for _ in range(t)]
    m=sum(d)//2
    beta=16*(n*sum(i*i for i in d)-4*m*m)
    H=L*n*(n+8*m)-beta
    assert H>0
    for h,U,P in states(d,m):
        t=4*U-n
        w=n*(n+8*h)-t*t
        moment=4*((4*P-2*m)*n-2*m*t)
        if w*H+(L*n*t-moment)**2>=L*n*n*H:
            yield m,h,U,P
if __name__=='__main__':
    out={p:list(energy(p)) for p in profiles()}
    print(len(out),sum(bool(v) for v in out.values()),sum(map(len,out.values())))
    print(Counter(v[0][0] for v in out.values() if v))
    print([(p,v[:2]) for p,v in out.items() if v][:8])

def words(counts,m):
    def visit(d,left,U,P,row):
        if d==4:
            if left%4==0:
                yield m-left,U,P,row
            return
        opts={(0,0)}
        for _ in range(counts[d]):
            opts={(h+2*z*z-z,s+z) for h,s in opts for z in range(-5,7)
                  if (z-d-m)%2==0 and h+2*z*z-z<=left}
        for cost,s in opts:
            yield from visit(d+1,left-cost,U+s,P+d*s,row+[(cost,s)])
    yield from visit(0,m,0,0,[])
def weighted(c):
    good=set(energy(c))
    if not good:return
    s=list(enumerate(c))
    m=sum(i*t for i,t in s)//2
    a=[10,12,15,20]
    x=sum(a[i]*t for i,t in s)
    y=sum(a[i]*t*i for i,t in s)
    z=60*m+sum(a[i]*t*i*i for i,t in s)
    assert z*(240-x)+y*y>0
    for h,U,P,row in words(c,m):
        if (m,h,U,P) not in good: continue
        F=sum(a[i]*(4*row[i][1]-t) for i,t in s)
        K=sum(a[i]*i*(4*row[i][1]-t) for i,t in s)
        L=sum(a[i]*(8*row[i][0]+t) for i,t in s)
        if (L*z-K*K-240*n*z)*(z*(240-x)+y*y)+(F*z-y*K)**2>=0:
            yield (m,h,U,P),row
