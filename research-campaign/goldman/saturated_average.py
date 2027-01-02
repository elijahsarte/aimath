"""OpenAI Codex. Three averages for the normalized ratio mean."""
from fractions import Fraction as Q
from math import factorial,comb
from saturated_mean import radial,root,size,lower
from saturated_seventh_window import angular

u=Q(1,5)
A,B,C=Q(51,100),Q(325,1000),Q(275,1000)
r=Q(99935,100000)
v=Q(202,1000)
M=Q(417,100)
rho=Q(37,1000)
K=33

def averages():
    def major(t):
        a=5*t/(4+t)
        l=a*(1-a/10)
        return l,l*l,l*a*a
    for n in range(1,180):
        rows=[major(Q(4*i,4*n-3)) for i in range(n)]
        assert all(sum(z)<cap*n for z,cap in zip(zip(*rows),(A,B,C)))
    rows=[major(Q(i,1000)) for i in range(1,1001)]
    assert all(sum(z)/1000+Q(1,180)<cap for z,cap in zip(zip(*rows),(A,B,C)))

def modulus(R):
    m=R-Q(31,100)*root(1-R*R)
    for _ in range(5):
        w=u/m
        b=root(size(w,u=u))
        assert Q(102,100)**2*(1-b*b*(1-R*R)/m**2)>1
        phase=root(size(w,phase=True,u=u))*b*Q(102,100)/m
        diff=(1-R*R)*((2-u)*w*(1+R*R)/(4*R*R)+phase)+root(size(w,3,u=u)*(1-R*R))
        new=Q(int(10**6*(R-diff)),10**6)
        if new<=m:break
        m=new
    w=u/m
    b=root(size(w,u=u))
    assert Q(102,100)**2*(1-b*b*(1-R*R)/m**2)>1
    phase=root(size(w,phase=True,u=u))*b*Q(102,100)/m
    assert R-m>=(1-R*R)*((2-u)*w*(1+R*R)/(4*R*R)+phase)+root(size(w,3,u=u)*(1-R*R))
    return m

def cubic(R,w,top):
    beta=Q(455,100)
    z=(6+18*top+lower(R)-beta/8*(4*R*R*top+1+R*R-Q(16,100))**2)/(6*R**3)
    slope=(18-beta*R*R*(4*R*R*top+1+R*R-Q(16,100)))/(6*R**3)
    return max(2*w*top,2*w*top+3*w*w*z+min(0,2*w+3*w*w*slope)**2/(4*beta*w*w*R),3*w*w/R**3)

def direct():
    assert size(u,u=u)<Q(90,1910)
    gaps=[]
    cuts=[*range(91000,95500,500),*range(95500,96300,50),*range(96300,99900,100),99900,99920,99935]
    for i,l in zip(cuts,cuts[1:]):
        R=Q(i,100000);X=Q(l,100000)
        m=modulus(R)
        w=u/m
        U=root(size(w,u=0))
        price=A*U*root(1/(1-X*X))
        if R>=Q(963,1000):
            phase=root(size(w,phase=True,u=0))*U*Q(102,100)/m
            t=angular(R,X)
            price=min(price,A*cubic(R,w,t)+B*phase+C*root(size(w,4,u=0)/(1-X*X)))
        gap=1-2*price-B*U**2
        assert gap>0,(i,float(gap))
        gaps.append(gap)
    print('direct',len(gaps),float(min(gaps)))

def kernel():
    m=modulus(r)
    assert u/m<v and 1-r*r<rho**2
    a=Q(9,10)
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    for d in range(4):
        l=K+1
        e=Q(3,4)*l*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        ratio=Q(l+1,l)*2*v*Q(l+d+1,l-d)
        assert ratio<Q(55,100) and e/(1-ratio)<Q(1,5000)
    cap,bound,neg=Q(72,100),Q(95,100),Q(27,100)
    eta=Q(19,1000)
    h,j,d,t=Q(59,100),Q(34,100),Q(83,100),Q(42,100)
    assert eta**2>(1-r)/(1+r)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    assert Q(39,100)+2*eta*h+eta**2<t
    err=rho*t*(13*h/6+14*j/3+Q(54,10)*d)
    tail=(1+(1+2*M)*h*h+2*(d*d+4*Q(205,100)*j*d+(1+2*M)*j*j))/5000
    p=bound-neg+5*eta**2+err+tail
    U=root(size(v,u=0))
    phase=root(size(v,phase=True,u=0))*U*Q(102,100)/m
    g=cubic(r,v,(Q(19,2)-1-r*r)/(4*r*r))
    price=A*max(p,g)+B*phase
    gap=1-2*price-B*U**2
    print('kernel, cubic, margin',float(p),float(g),float(gap))
    assert gap>0
    print('max low row',float(max(radial(k,v,M,cap,bound,neg,(1,1,1),(Q(135,100),13,14),38,5) for k in range(4,K+1))))

if __name__=='__main__':
    assert __debug__
    averages()
    direct()
    kernel()
