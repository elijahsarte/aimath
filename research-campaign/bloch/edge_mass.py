"""Exact Green energy on a chain of crossed triangles."""
from strip_certs import C,Q,k,n,zero,S,one,step,ctr,sqrt,box
M=10**9
m=C-box(sqrt(k.lo()-1).lo(),sqrt(k.hi()-1).hi())
rho=(C-box(sqrt(k.lo()-4).lo(),sqrt(k.hi()-4).hi()))/2
r2=rho*rho
t2=(r2-m*rho+m*m)*(one-m*rho+m*m*r2).inv()
t=box(sqrt(t2.lo()).lo(),sqrt(t2.hi()).hi())
assert t.hi()<Q('.565') and rho.hi()<Q('.606')
def span(a):
    l,h=int(a.lo()*M)-1,int(a.hi()*M)+1
    assert h-l<=4
    return l,h

def logterm(x,y):
    # x/y in [0,1): return bounds scaled by M on atanh.
    assert x>=0 and x*10<9*y
    z=M*x//y
    q=z*z//M
    r=z
    s=0
    for j in range(20):
        s+=r//(2*j+1)
        r=r*q//M
    # Error in r at iteration j <= 1+4j.
    return s,s+2000+1+(r+81)*M//(41*(M-q-3))

def edge(V,label,N=1024):
    L=V[0]*n[label].cc()
    Z=(L-m)*(one-m*L).inv()
    x,X=span(Breal(Z))
    y,Y=span(Bimag(Z))
    u,U=span(Z*Z.cc())
    assert x*X>0 and 0<u<=U<=M
    total=0
    # Parameter intervals are midpoint samples enlarged by h.
    a,T=span(t)
    assert T-a<=2
    h=(T+N-1)//N+4
    for i in range(N):
        j=((2*i+1-N)*a)//N
        # D1 and D2 change by at most 4h scaled, but use the local derivative.
        d=X*X+(j-Y)**2
        e=M*M-2*j*Y+j*j*U//M
        H=35*M+2*abs(j-Y)*h+h*h
        G=35*M+2*abs(j*U//M-Y)*h+h*h
        assert d>H and e>G
        if x>0:
            p=M*M-min(M,max(0,abs(j)-h))**2
            l=logterm((M-u)*p, M*(d-H+e-G))[1]
            total+=1+X*(M-u)*p*l//((d-H)*(e-G))
        else:
            p=M*M-(abs(j)+h)**2
            l=logterm((M-U)*p,M*(d+H+e+G))[0]
            total-=(-X)*(M-U)*p*l//((d+H)*(e+G))
    return Q(2*(T if total>=0 else a)*total,N*M*M)

def Breal(Z):
    return (Z+Z.cc())/2
def Bimag(Z):
    from strip_certs import B
    return (Z-Z.cc())*B(0,-S)*sqrt(Q(3)).inv()/2

def mass(path,L=14):
    V=(zero,0,0)
    for i in path: V=step(V,int(i))
    total=edge(V,3-sum(ctr(V)))
    tail=Q(0)
    for a in (0,1):
        U=V
        for i in range(L):
            U=step(U,ctr(U)[a])
            total+=edge(U,3-sum(ctr(U)))
        total+=edge(U,ctr(U)[a])
        tail+=Q(200)*(1-(U[0]*U[0].cc()).lo())**2
    assert total>0
    result=total/Q('6.28318')+tail
    print(path,float(result),float(tail))
    return result
if __name__=='__main__':
    assert __debug__
    print(float(sum(mass(p) for p in ('12','202','0101','021','1020','1201','2120'))*6))
