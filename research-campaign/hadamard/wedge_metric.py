"""Adapt positive definite metric and scalar shift jointly."""
from wedge_shift import cores,blocks,det,RECORD,ceiling
from fractions import Fraction as F
from itertools import product

def adj(A):
    n=len(A)
    aug=[row+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    prev=1
    for i in range(n):
        pivot=aug[i][i]
        assert pivot>0
        for j in range(n):
            if i!=j:
                aug[j]=[(pivot*u-aug[j][i]*v)//prev for u,v in zip(aug[j],aug[i])]
        prev=pivot
    T=[row[n:] for row in aug]
    assert all(sum(u*v for u,v in zip(row,col))==prev*(i==j)
               for i,row in enumerate(A) for j,col in enumerate(T))
    return prev,T

def metric(A,a,b,steps):
    n=len(A)
    allowed=list(product((-1,3),repeat=n))
    allowed.extend((-1,-1,-5,*y) for y in product((-1,3),repeat=n-3))
    x=[0]*n
    M=[[0]*n for i in range(n)]
    for t in range(1,steps+1):
        z=(b-a)*t
        r=[-a*u for u in x]
        f=b*t*z
        B=[[f*A[i][j]-a*z*M[i][j]-r[i]*r[j] for j in range(n)] for i in range(n)]
        d,T=adj(B)
        def q(y):
            return sum(v*w*c for v,row in zip(y,T) for w,c in zip(y,row))
        cost,y=min((q([z*u-v for u,v in zip(y,r)]),y) for y in allowed)
        x=[u+v for u,v in zip(x,y)]
        M=[[w+u*v for w,v in zip(row,y)] for u,row in zip(y,M)]
        if t>steps*9//10:
            tr=sum(u*v for p,s in zip(A,T) for u,v in zip(p,s))
            yield F(d,f**n),F(f*(tr*z*z+q(r)),n*d*z*z),F(f*cost,n*d*z*z)

def cap(A,steps):
    n=len(A)
    tests=[t for a,b in [(69,112),(3,5),(5,8)] for t in metric(A,a,b,steps)]
    D=det(A)
    bound=D*blocks(19-n)[0][0]
    for k in (21-n,23-n):
        bound*=400
        for h,w,p in blocks(k):
            if h*D<=bound: break
            bound=max(bound,h*min(d*max(0,u-w*v)**n for d,u,v in tests))
    return bound


def verify():
    caps={}
    for key,A in cores():
        if key[:3]==((-1,-1),)*3 and key[-1]!=-5:
            value=cap(A,100)
            assert value<RECORD**2
            caps[key[-1]]=ceiling(value)
    assert caps=={-1:653227643,3:656661025}
    print(caps)


if __name__=='__main__':
    verify()
