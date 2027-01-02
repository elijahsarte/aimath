"""OpenAI Codex. Recover a Hardy prefix and certify Abel masses."""
from saturated_telescope import Q,root,top,cubic,tangent,modulus,norms,tail,size
from saturated_mean import radial,comb,factorial
from saturated_seventh_window import young

u=Q(8,31)
v=Q(259,1000)
B=Q(34,100)
R0=Q(997,1000)
M=Q(426,100)
K=48

def direct():
    tangent(10)
    tangent(9)
    r=Q(85,100);s=Q(90,100);t=Q(94,100)
    assert size(u,u=u)<(1-r)/(1+r)
    assert size(u/r,u=0)/4 < (1-s)/(1+s)
    assert size(u/s,u=0)/4 < (1-t)/(1+t)
    for n in list(range(4,39))+[1000]:
        rows=[((1-(1+Q(i,n)*8/23)**-2)/(2*u))**2 for i in range(n+1)]
        if n==1000:
            assert sum(rows)/n+Q(1,40)<B
        else:
            assert sum(rows)/(n+1)<B
    gaps=[]
    cuts=[*range(94000,99500,100),*range(99500,99701,10)]
    for i,l in zip(cuts,cuts[1:]):
        R=Q(i,100000);X=Q(l,100000)
        for signed in (False,True):
            m=modulus(R,signed,u)
            U=norms(u/m,False,u,B)
            phase=root(U*norms(u/m,True,u,B))/R
            w=u/R
            if signed:
                t=top(R,X)
                lam=10 if i>=99000 else 9
                g=cubic(R,X,t,lam)
                assert g<0
                slope=(6*X**2+12*X**4-4*lam*R**2)/(6*R**3)
                assert w+w*w*slope>0
                assert t/R+(1+u)*g/X**2>0
                price=w*t+u*u*g/X**2
            else:
                price=w*w/R**3
            price+=phase+root(tail(w)/(1-X*X))
            gap=1-2*X*price-U
            gaps.append((gap,i,signed))
    g,i,s=min(gaps)
    print('direct',len(gaps),i,s,float(g))
    assert g>0

params=[(478,26,171,702,726,536),(442,0,173,744,621,802),
        (456,31,174,710,495,914),(449,23,174,586,384,818),
        (452,35,174,445,281,737),(451,32,174,353,204,596),
        (451,34,174,319,192,485)]

def kernels():
    R=R0
    rho=Q(78,1000)
    a=Q(9,10)
    assert u/R<v and 1-R*R<rho*rho
    assert sum(a**(2*k)/(2*k-1) for k in range(2,40))+a**80/79/(1-a*a)<Q(52,100)
    assert (1+a+rho*Q(73,100))**2<M*a
    eps=Q(1,100000)
    for d in range(4):
        l=K+1
        e=Q(3,4)*v**(l-1)*comb(l+d,2*d+1)*2**(l-d-1)*factorial(d)
        ratio=2*v*Q(l+d+1,l-d)
        assert ratio<Q(3,5) and e/(1-ratio)<eps
    eta=Q(39,1000)
    h,j,d,t,y=Q(59,100),Q(34,100),Q(83,100),Q(44,100),Q(21,100)
    assert eta**2>(1-R)/(1+R)
    assert h*h>Q(1,3)+eta**2 and j*j>Q(1,9)+eta**2/2 and d*d>Q(2,3)+eta**2
    assert Q(39,100)+2*eta*h+eta**2<t
    assert Q(39,100)*root(Q(1,5))+eta*h+eta**2*root(Q(1,3))<y
    assert Q(207,100)**2>M
    error=eps*(1+(1+2*M)*h*h+2*(d*d+4*Q(207,100)*j*d+(1+2*M)*j*j))
    cap,save,_=young(M)
    assert save>0
    high=(cap-1-R*R)/(4*R*R)
    slope=(18-40*R**2)/(6*R**3)
    assert v+v*v*slope>0
    low=v*high+v*v*cubic(R,Q(1),high,10)
    assert v*v/R**3<low
    assert v*high<Q(prices[0],1000) and low<Q(prices[1],1000)
    print('low',float(v*high),float(low),flush=True)
    for k in range(4,K+1):
        c,s,n,L,J,G=params[min(k-4,6)]
        deriv=(Q(L,1000),Q(J,100),Q(G,100))
        bound=Q([575,562,542,543,533,535,532][min(k-4,6)],1000)
        peak=radial(k,v,M,Q(c,1000),bound,Q(n,1000),(1,1,2),deriv,52,3,True,Q(s,1000))
        mixed,f1,f2=deriv
        err=rho*(t*f1*h/6+y*(f2*j/3+4*mixed*d))
        price=bound-Q(n,1000)+3*eta**2+err+error
        assert price<Q(prices[min(k-2,6)],1000)
        print(k,float(peak),float(price),flush=True)

prices=[461,365,482,471,446,435,412]

def masses():
    m=modulus(R0,False,u)
    U=norms(u/m,False,u,B)
    phase=root(U*norms(u/m,True,u,B))/R0
    limit=(1-U)/2-phase
    print('limit',float(limit))
    def bound(n,a,b):
        x=Q(1,n) if n else 0
        y=x if n else Q(1,100)
        low=high=Q(1)
        price=0
        for k,p in enumerate(prices):
            low*=max(0,1-k*y)*a/(1-k*y*a)/v
            high*=max(0,1-k*x)*b/(1-k*x*b)/(R0*v)
            gap=p-(prices[k-1] if k else 0)
            price+=gap*(high if gap>0 else low)
        assert isinstance(price,Q)
        return price/1000
    def check(n,a,b,depth):
        z=bound(n,a,b)
        if z<limit-Q(1,1000):
            return z,1
        assert depth,(n,float(a),float(b),float(z))
        l,i=check(n,a,(a+b)/2,depth-1)
        r,j=check(n,(a+b)/2,b,depth-1)
        return max(l,r),i+j
    pairs=[check(n,Q(0),u/(1+u/n) if n else u,15) for n in [0,*range(4,100)]]
    print('boxes',sum(j for _,j in pairs),'price',float(max(z for z,_ in pairs)))

if __name__=='__main__':
    assert __debug__
    direct()
    masses()
    kernels()
