"""OpenAI Codex. Telescoping recurrence columns and common-space tangents."""
from saturated_half import Q,root,size,angular
from saturated_seventh_window import young,t0
from math import ceil,comb,factorial
from saturated_mean import radial

u=Q(1,4)
beta=Q(455,100)
phaseFactor=Q(102,100)
B=Q(34,100)

def tangent(lam):
    q=4*lam**2/beta
    c=9*beta/4-9
    y=q/6+lam/3-4*beta/3+3-4*c
    z=q/4-4*lam/5-c
    assert y>0 and z>0 and y*z>4*c*c
    assert q*3/10>4*lam/6

def cubic(R,X,t,lam=9):
    x=R*R;s=X*X
    g=1+4*s+s*s+(6*s+12*s*s)*t-lam*(1+x+4*x*t)+2*lam**2/beta+beta*(1-x)*50/30
    return g/(6*(R if g>=0 else X)**3)

def top(R,X):
    if R>=Q(959,1000):
        return Q(ceil(angular(R,X)*10000),10000)
    a=Q(73,100)
    A=Q(51,1000)
    D=1-X*X
    assert sum(a**(2*k)/(2*k-1) for k in range(3,20))+a**40/39/(1-a*a)<A
    Y=root((1-R*R)/3)
    low=1+R*a-a*a*Y
    b=2*R*a-2*a*a*(4+a)*Y
    assert low>0 and b>0 and a**4*(1+2*(2+a)**2/b)<8*low
    assert a/2+a*a*t0+8*t0*t0*D>Q(4,3)
    h=1+a+(Q(4,3)-a/2-a*a*t0)*D-4*t0**2*D**2+3*A/16
    M0=Q(ceil(h*h/a*1000),1000)
    cap,save,alpha=young(M0)
    z=root((1/(D*t0*t0)-3)/5)
    a3=Q(2,9)
    assert a3/(alpha-a3)>2
    save+=4*(alpha-a3)*max(0,(a3/(alpha-a3)-2)*R-3*z)**2
    assert save>0 and (cap-1-R*R-save*D*t0*t0)/(4*R*R)<t0
    return t0

def modulus(R,signed,u=u):
    m=R-Q(36,100)*root(1-R*R)
    for i in range(6):
        w=u/m
        b=root(size(w,u=u))
        assert phaseFactor**2*(1-b*b*(1-R*R)/m**2)>1
        phase=root(size(w,phase=True,u=u))*b*phaseFactor/m
        diff=(1-R*R)*((0 if signed else (2-u)*w*(1+R*R)/(4*R*R))+phase)+root(size(w,3,u=u)*(1-R*R))
        if i==5 or R-diff<=m:
            assert R-m>=diff
            return m
        m=Q(int(10**6*(R-diff)),10**6)

def norms(v,phase=False,u=u,B=B):
    return 4*B*v*v/3+sum((l-(l-1)*u)*v**(2*l-2)*(l-1 if phase else 1)**2/(2*l-1) for l in range(3,8))+Q(128,15)*v**14*(49 if phase else 1)

def tail(v):
    return v**6/7+v**8/9/(1-v*v)

def direct():
    tangent(9)
    assert size(u,u=u)<Q(130,1870)
    assert size(u/Q(87,100),u=0)/4 < Q(90,1910)
    assert size(u/Q(91,100),u=0)/4 < Q(60,1940)
    assert Q(5,16)+Q(1,40)<B
    for j in range(5,40):
        assert sum((2-18/(3+Q(i,j-1))**2)**2 for i in range(j))<B*j
    gaps=[]
    cuts=[*range(94000,99500,100),*range(99500,99801,10)]
    for i,l in zip(cuts,cuts[1:]):
        R=Q(i,100000);X=Q(l,100000)
        for signed in (False,True):
            m=modulus(R,signed)
            v=u/m
            U=norms(v)
            phase=root(U*norms(v,True))/R
            v=u/R
            if signed:
                t=top(R,X)
                g=cubic(R,X,t)
                assert g<0
                slope=(6*X**2+12*X**4-36*R**2)/(6*R**3)
                assert v+v*v*slope>0
                assert t/R+5*g/(4*X*X)>0
                price=v*t+u*u*g/X**2
            else:
                price=v*v/R**3
            price+=phase+root(tail(v)/(1-X*X))
            gap=1-2*X*price-U
            gaps.append((gap,i,signed))
    g,i,s=min(gaps)
    print('direct',len(gaps),i,s,float(g))
    assert g>0


def kernels():
    R=Q(998,1000)
    rho=Q(64,1000)
    v=Q(251,1000)
    M=Q(424,100)
    a=Q(9,10)
    assert u/R<v and 1-R*R<rho*rho
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    K=44
    eps=Q(1,100000)
    for d in range(4):
        l=K+1
        e=Q(3,4)*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        ratio=2*v*Q(l+d+1,l-d)
        assert ratio<Q(3,5) and e/(1-ratio)<eps
    eta=Q(32,1000)
    h,j,d,t,y=Q(59,100),Q(34,100),Q(83,100),Q(44,100),Q(20,100)
    assert eta**2>(1-R)/(1+R)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    assert Q(39,100)+2*eta*h+eta**2<t
    assert Q(39,100)*root(Q(1,5))+eta*h+eta**2*root(Q(1,3))<y
    assert Q(206,100)**2>M
    error=eps*(1+(1+2*M)*h*h+2*(d*d+4*Q(206,100)*j*d+(1+2*M)*j*j))
    cap,save,_=young(M)
    assert save>0
    top=(cap-1-R*R)/(4*R*R)
    slope=(18-36*R**2)/(6*R**3)
    assert v+v*v*slope>0
    low=v*top+v*v*cubic(R,Q(1),top)
    assert v*v/R**3<low
    target=Q(448,1000)
    assert v*top<target and low<target
    print('low',float(v*top),float(low),flush=True)
    for k in range(4,K+1):
        c,b,n,L,J,G=[(460,584,164,637,639,478),(427,542,166,635,518,683),
                      (442,562,167,593,405,746),(439,559,167,481,301,649)][min(k-4,3)]
        deriv=(Q(L,1000),Q(J,100),Q(G,100))
        peak=radial(k,v,M,Q(c,1000),Q(b,1000),Q(n,1000),(1,1,2),deriv,50,3,geometric=True)
        mixed,f1,f2=deriv
        err=rho*(t*f1*h/6+y*(f2*j/3+4*mixed*d))
        price=Q(b-n,1000)+3*eta**2+err+error
        print(k,float(peak),float(price),flush=True)
        assert price<target or (k==4 and 2*(price-target)<target-low)
    m=modulus(R,False)
    w=u/m
    U=norms(w)
    phase=root(U*norms(w,True))/R
    gap=1-U-2*(target+phase)
    print('kernel margin',float(gap))
    assert gap>0

def columns():
    count=0
    for D in range(13,101,2):
        for l in range(2,D//3+2):
            total=0
            for i in range(l,D//3+2):
                total+=Q((D*l+i)*comb(D+i-l,D),i*comb(D+i,D))
                assert total==i*Q(comb(i-1,l-1),comb(D+i,l-1))
                count+=1
    print('column checks',count)

if __name__=='__main__':
    assert __debug__
    columns()
    direct()
    kernels()
