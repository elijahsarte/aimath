"""OpenAI Codex. Coefficient bound for 7(j-1) <= 2(2p-1)."""
from saturated_average import Q,root,angular,cubic,size,radial,comb,factorial

u=Q(2,9)
A,B,C,E=Q(1,2),Q(336,1000),Q(31,100),Q(37,100)
r=Q(9975,10000)
v=Q(225,1000)
rho=Q(71,1000)
M=Q(424,100)
K=40

def moments():
    def values(t):
        a=9*t/(7+2*t)
        l=a*(1-a/9)
        return l*l,l*a*a,l*a
    for n in range(5,115):
        rows=[values(Q(i,n-1)) for i in range(n)]
        assert all(sum(z)<cap*n for z,cap in zip(zip(*rows),(B,C,E)))
    rows=[values(Q(i,1000)) for i in range(1,1001)]
    assert all(sum(z)/1000+Q(1,115)<cap for z,cap in zip(zip(*rows),(B,C,E)))

def modulus(R,signed=False):
    m=R-Q(31,100)*root(1-R*R)
    for i in range(6):
        w=u/m
        b=root(size(w,u=u))
        assert Q(102,100)**2*(1-b*b*(1-R*R)/m**2)>1
        phase=root(size(w,phase=True,u=u))*b*Q(102,100)/m
        diff=(1-R*R)*((0 if signed else (2-u)*w*(1+R*R)/(4*R*R))+phase)+root(size(w,3,u=u)*(1-R*R))
        if i==5 or R-diff<=m:
            assert R-m>=diff
            return m
        m=Q(int(10**6*(R-diff)),10**6)

def direct():
    assert size(u,u=u)<Q(106,1894)
    gaps=[]
    cuts=[89400,*range(89500,95000,500),*range(95000,99500,50),*range(99500,99751,10)]
    for i,l in zip(cuts,cuts[1:]):
        R=Q(i,100000);X=Q(l,100000)
        for signed in (False,True):
            m=modulus(R,signed)
            w=u/m
            U=root(size(w,u=0))
            price=A*U*root(1/(1-X*X))
            phase=root(size(w,phase=True,u=0))*U*Q(102,100)/m
            if not signed or R>=Q(959,1000):
                t=Q(int(10000*angular(R,X))+1,10000) if signed else 0
                g=A*A/E*cubic(R,w*E/A,t) if signed else E*3*w*w/R**3
                price=min(price,g+B*phase+C*root(size(w,4,u=0)/(1-X*X)))
            gap=1-2*X*price-B*U**2
            gaps.append((gap,i,signed))
    g,i,s=min(gaps)
    print('direct',len(gaps),i,s,float(g))
    assert g>0

def rows():
    for k in range(4,K+1):
        cap,bound,neg,deriv=(84,107,32,(2,20,15)) if k==4 else (80,103,33,(Q(21,10),19,24)) if k==5 else (77,99,33,(Q(21,10),16,28))
        peak=radial(k,v,M,Q(cap,100),Q(bound,100),Q(neg,100),(1,1,2),deriv,44,5)
        print(k,float(peak),flush=True)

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
    eta=Q(36,1000)
    h,j,d,t,y=Q(59,100),Q(34,100),Q(83,100),Q(44,100),Q(20,100)
    assert eta**2>(1-r)/(1+r)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    assert Q(39,100)+2*eta*h+eta**2<t
    assert Q(39,100)*root(Q(1,5))+eta*h+eta**2*root(Q(1,3))<y
    assert Q(206,100)**2>M
    tail=(1+(1+2*M)*h*h+2*(d*d+4*Q(206,100)*j*d+(1+2*M)*j*j))/5000
    high=[]
    for diff,mixed,f1,f2 in [(75,2,20,15),(70,Q(21,10),19,24),(66,Q(21,10),16,28)]:
        err=rho*(t*f1*h/6+y*(f2*j/3+4*mixed*d))
        high.append(Q(diff,100)+5*eta**2+err+tail)
    p=max(high)
    U=root(size(v,u=0))
    phase=root(size(v,phase=True,u=0))*U*Q(102,100)/m
    from saturated_seventh_window import young
    assert young(M)[1]>0
    assert 2*M+Q(54,100)<Q(19,2)
    g=cubic(r,v,(2*M+Q(54,100)-1-r*r)/(4*r*r))
    price=A*g+C*max(0,p-g)+B*phase
    gap=1-2*price-B*U**2
    print('kernel, cubic, margin',float(p),float(g),float(gap))
    assert gap>0

if __name__=='__main__':
    assert __debug__
    moments()
    direct()
    kernel()
    rows()
