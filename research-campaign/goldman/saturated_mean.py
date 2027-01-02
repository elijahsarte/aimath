"""OpenAI Codex. Jensen averaging of the early coefficient ratios."""
from fractions import Fraction as Q
from math import comb,factorial,isqrt
from saturated_kernel import size,bern
from saturated_split import lower
from saturated_seventh_window import root

u=Q(1,6)
rho=Q(45,1000)
v=Q(169,1000)
M=Q(417,100)
r=Q(999,1000)
scale=(1-1/(1+u/(2*(1-u)))**2)/(2*u)
K=24

def direct():
    R=Q(935,1000)
    assert size(u,u=u)<(1-R)/(1+R)
    gaps=[]
    pts=[935,940,945,950,955,960,965,970,975,980,985,990,995,997,998,999]
    for i,l in zip(pts,pts[1:]):
        R=Q(i,1000);X=Q(l,1000)
        b=Q(215 if i<960 else 207 if i<980 else 200,1000)
        m=R-b*root(1-R*R)
        w=u/m
        assert size(w,u=u)<b*b
        assert Q(101,100)**2*(1-b*b*(1-R*R)/m**2)>1
        phase=root(size(w,phase=True,u=0))*b*Q(101,100)/m
        top=(Q(19,2)-1-R*R)/(4*R*R)
        beta=Q(455,100)
        corr=lower(R)
        z=(6+18*top+corr-beta/8*(4*R*R*top+1+R*R-Q(16,100))**2)/(6*R**3)
        slope=(18-beta*R*R*(4*R*R*top+1+R*R-Q(16,100)))/(6*R**3)
        costSlope=2*w+3*w*w*slope
        price=max(2*w*top,2*w*top+3*w*w*z+min(0,costSlope)**2/(4*beta*w*w*R),3*w*w/R**3)
        cost=min(price+phase+root(size(w,4,u=0)/(1-X*X)),root(size(w,u=0)/(1-X*X)))
        delta=1-scale*(2*cost+b*root(size(w,u=0)))
        assert delta>0,(i,float(delta))
        gaps.append(delta)
    print('direct',float(min(gaps)))

def radial(k,v=v,M=M,cap=Q(63,100),bound=Q(81,100),neg=Q(21,100),
           limits=(Q(39,100),Q(30,100),Q(31,100)),
           deriv=(Q(80,100),8,6),n=30,first=4,geometric=False,slope=0):
    w=[0]+[sum((-1)**a*comb(j+a-2,2*a-2)*(1 if geometric else j)*v**(j-1)/2/a for j in range(max(2,a),k+1)) for a in range(1,k+1)]
    p=[0]+[w[a]*a for a in range(2,k+1)]
    for limit in (cap,*limits):
        assert max(map(abs,bern(p,M)),default=0)<=limit
        p=[j*p[j] for j in range(1,len(p))]
    assert w[1]<=-neg
    p=[0]+[w[a]*a for a in range(2,k+1)]
    for i in (0,1):
        p=[j*p[j] for j in range(1,len(p))]
        for t in (0,1):
            if not i:
                assert max(map(abs,bern([(1+2*j*t)*x for j,x in enumerate(p)],M)))<=deriv[0]
            q=[(3+2*j*t)*x for j,x in enumerate(p)]
            f=[0]+[sum(16*q[h]*q[j-h] for h in range(len(q)) if 0<=j-h<len(q)) for j in range(2*len(q)-1)]
            assert max(bern(f,M))<=deriv[i+1]**2
    assert n>k
    tail=0
    mat=[0]*(n+k)
    for d in range(k):
        c=sum(w[l+1]*(l+1)*(l-1)*comb(2*l,l+d) for l in range(max(d,1),k))
        arr=[sum(-2*(l+1)*w[l+1]*h*(h-d)*comb(l,h)*comb(l,h-d) for l in range(h,k)) for h in range(d+1,k)]
        tail+=2*(abs(c)+sum(map(abs,arr))/n)
        for i in range(1,n):
            j=i+d
            z=c+sum(x/(i+h) for h,x in enumerate(arr,d+1))
            b=sum((a-1)*w[a]*sum((2*l-a)*comb(a,l)*comb(a-2,l-i-j) for l in range(i+j,a+1)) for a in range(i+j,k+1))
            if i==j:mat[i]+=z+abs(b)+2*cap*i
            else:
                add=abs(z)+abs(b)
                mat[i]+=add*(10 if i==1 else 1)
                mat[j]+=add*(Q(1,10) if i==1 else 1)
    if slope:
        assert slope>0 and M>=4
        p=[0]+[w[a]*a for a in range(2,k+1)]
        p[0]+=slope*M
        p[1]-=slope
        assert max(bern(p,M))<=cap
        mat[2]-=2*slope*(M-Q(3,2))*4/6
    assert cap+tail<=(bound-cap)*(2*n-1)
    assert mat[1]<first and all(mat[i]<(2*i-1)*bound for i in range(2,n))
    return max(mat[i]/(2*i-1) for i in range(2,n))

def kernel():
    b=Q(19,100)
    m=r-b*rho
    assert 1-r*r<rho**2 and u/m<v
    a=Q(9,10)
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    for d in range(4):
        l=K+1
        e=Q(3,4)*l*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        assert Q(l+1,l)*2*v*Q(l+d+1,l-d)<Q(1,2)
        assert 2*e<Q(1,5000)
    print('max low row',float(max(radial(k) for k in range(3,K+1))))
    eta=Q(23,1000)
    h,j,d,t=Q(59,100),Q(34,100),Q(83,100),Q(43,100)
    assert eta**2>(1-r)/(1+r)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    assert Q(39,100)+2*eta*h+eta**2<t
    err=rho*t*(8*h/6+6*j/3+Q(32,10)*d)
    B=Q(205,100)
    tail=(1+(1+2*M)*h*h+2*(d*d+4*B*j*d+(1+2*M)*j*j))/5000
    price=Q(81,100)-Q(21,100)+4*eta**2+err+tail
    phase=root(size(v,phase=True,u=0))*b*Q(101,100)/m
    assert Q(101,100)**2*(1-b*b*(1-r*r)/m**2)>1
    assert size(v,u=u)<b*b
    loss=scale*(2*(max(price,2*v*(Q(19,2)-1-r*r)/(4*r*r))+phase)+b*root(size(v,u=0)))
    print('price, margin',float(price),float(1-loss))
    assert loss<1

if __name__=='__main__':
    assert __debug__
    direct()
    kernel()
