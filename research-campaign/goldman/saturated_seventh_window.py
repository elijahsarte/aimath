"""OpenAI Codex. Signed kernel with the degree-three Young and Hardy savings."""
from fractions import Fraction as Q
from math import comb,factorial,ceil,isqrt
from saturated_kernel import size,rows,bern
from saturated_split import lower
from functools import cache

u=Q(1,8)
v=Q(127,1000)
r=Q(998,1000)
M=Q(425,100)
rho=Q(64,1000)
b=Q(151,1000)
t0=Q(157,100)

def root(x):
    return Q(isqrt(x.numerator*10**12//x.denominator)+1,10**6)

@cache
def young(M0):
    cap=2*M0+Q(54,100)
    assert (2*cap-4*M0*Q(103,100))*41 >= cap+Q(140,42)
    d=Q(35,41)
    nxt=Q(103,4100)
    for k in range(40,2,-1):
        alpha=(cap*(2*k-1)-4*d)/(4*M0*k*k)
        base=Q(k-1,k*k)
        assert alpha>=nxt and alpha>base
        if k==3:
            a4=nxt
        nxt=alpha
        d=alpha*base/(alpha-base)
    gap=cap*3-4*d-4-(16*M0-16)*alpha
    slack=4*(alpha-a4)*(4*M0-8-4/(M0-1))
    return cap,gap+slack,alpha

def angular(R,X):
    a=Q(4,5)
    A=Q(103,1000)
    D=1-X*X
    assert sum(a**(2*k)/(2*k-1) for k in range(3,20))+a**40/39/(1-a*a)<A
    Y=(Q(19,2)-1-R*R)/(4*R*R)*(1-R*R)
    low=1+R*a-a*a*Y
    B=2*R*a-2*a*a*(4+a)*Y
    assert low>0 and B>0 and a**4*(1+2*(2+a)**2/B)<8*low
    assert a/2+a*a*t0>Q(4,3)
    h=1+a+(Q(4,3)-a/2-a*a*t0)*D-4*t0**2*D**2+3*A/16
    M0=Q(ceil(h*h/a*1000),1000)
    cap,save,alpha=young(M0)
    z=root((1/(D*t0*t0)-3)/5)
    a3=Q(2,9)
    assert a3/(alpha-a3)>2
    save+=4*(alpha-a3)*max(0,(a3/(alpha-a3)-2)*R-3*z)**2
    assert save>0
    return max(t0,(cap-1-R*R-save*D*t0*t0)/(4*R*R))

def direct():
    R0=Q(963,1000)
    assert size(u,u=u)<(1-R0)/(1+R0)
    gaps=[]
    for n in range(963,998):
        R=Q(n,1000)
        X=R+Q(1,1000)
        m=R-b*root(1-R*R)
        w=u/m
        assert size(w,u=u)<b*b
        assert Q(101,100)**2*(1-b*b*(1-R*R)/m**2)>1
        phase=root(size(w,phase=True,u=u))*b*Q(101,100)/m
        top=angular(R,X)
        beta=Q(455,100)
        corr=lower(R)
        z=(6+18*top+corr-beta/8*(4*R*R*top+1+R*R-Q(16,100))**2)/(6*R**3)
        slope=(18-beta*R*R*(4*R*R*top+1+R*R-Q(16,100)))/(6*R**3)
        assert (2-u)*w+(3-2*u)*w*w*slope>0
        price=max((2-u)*w*top+(3-2*u)*w*w*max(0,z),(3-2*u)*w*w/R**3)
        margin=1-b*b-2*(price+phase+root(size(w,4,u=u)/(1-X*X)))
        assert margin>0, (R,float(top),float(margin))
        gaps.append(margin)
    print('smallest direct margin',float(min(gaps)))

def derivative(k):
    p=[0]+[sum((-1)**a*comb(j+a-2,2*a-2)*j*v**(j-1)/2 for j in range(a,k+1)) for a in range(2,k+1)]
    for i in (0,1):
        p=[j*p[j] for j in range(1,len(p))]
        for t in (0,1):
            if not i:
                assert max(map(abs,bern([(1+2*j*t)*x for j,x in enumerate(p)],M)))<=Q(45,100)
            q=[(3+2*j*t)*x for j,x in enumerate(p)]
            f=[0]+[sum(16*q[h]*q[j-h] for h in range(len(q)) if 0<=j-h<len(q)) for j in range(2*len(q)-1)]
            assert max(bern(f,M))<=(4 if not i else 3)**2

def kernel():
    assert 1-r*r<rho**2 and u/(r-b*rho)<v
    a=Q(9,10)
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    for d in range(4):
        l=18
        e=Q(3,4)*l*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        assert Q(l+1,l)*2*v*Q(l+d+1,l-d)<Q(1,2)
        assert 2*e<Q(1,5000)
    cap=Q(461,1000)
    bound=Q(59,100)
    neg=Q(151,1000)
    for k in range(3,18):
        derivative(k)
    print('max low row',float(max(rows(k,v,M,cap,bound,neg,115,(Q(24,100),Q(13,100),Q(9,100))) for k in range(3,18))))
    eta=Q(32,1000)
    h,j,d,t=Q(59,100),Q(34,100),Q(83,100),Q(44,100)
    assert eta**2>(1-r)/(1+r)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    assert Q(39,100)+2*eta*h+eta**2<t
    err=rho*t*(4*h/6+3*j/3+Q(9,10)*d)
    B=Q(207,100)
    tail=(1+(1+2*M)*h*h+2*(d*d+4*B*j*d+(1+2*M)*j*j))/5000
    price=bound-neg+3*eta**2+err+tail
    m=r-b*rho
    phase=root(size(v,phase=True,u=u))*b*Q(101,100)/m
    assert Q(101,100)**2*(1-b*b*(1-r*r)/m**2)>1
    assert size(v,u=u)<b*b
    loss=(1-u/2)*max(price,2*v*(Q(19,2)-1-r*r)/(4*r*r))+phase
    print('price, loss, margin',float(price),float(loss),float(1-2*loss-b*b))
    assert 2*loss+b*b<1

if __name__=='__main__':
    assert __debug__
    direct()
    kernel()
