"""Independent Simpson enclosure of strip energies."""
from edge_mass import m,n,t,Breal,Bimag
from strip_certs import Q,one,step,zero,ctr,B,S,C,k
from math import comb,factorial
M=10**14

def angle(d):
    terms=[Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(16)]
    return sum(terms),sum(terms[:-1])

a,b=angle(5)
c,h=angle(239)
assert Q('6.283185307179')<32*a-8*h<32*b-8*c<Q('6.283185307180')

def scaled(a):
    l=a.lo()*M
    d=l.numerator//l.denominator
    assert d<=l<=a.hi()*M<d+2
    return d

def atanh(a,b):
    # Return upper and lower endpoint, scaled by M.
    q=a*M//b
    assert 0<=q<=M*9//10
    z=q*q//M
    v=q
    r=0
    for j in range(64):
        r+=v//(2*j+1)
        v=v*z//M
    return r+1000+(v+257)*M//(129*(M-z-3)),r

def deriv(j):
    if j==0:return Q(2)
    return 2*factorial(j-1)*Q(10,3)**j

bound=sum(comb(4,j)*deriv(j)*deriv(5-j) for j in range(5))
T=scaled(t)
def edge(V,label,N=1024):
    assert __debug__ and N%2==0
    L=V[0]*n[label].cc()
    Z=(L-m)*(one-m*L).inv()
    x=scaled(Breal(Z))
    y=scaled(Bimag(Z))
    assert abs(x)>3 and (Z*Z.cc()).hi()<1
    assert (abs(x)-2)**2+max(0,abs(y)-T-4)**2>=9*M*M//100
    assert T+2<565*M//1000
    hi=lo=0
    for i in range(N+1):
        j=(2*i-N)*T//N
        # exact t differs by <=3; x and y errors <=2 in integer units.
        d=x*x+(j-y)**2
        e=(M*M-j*y)**2+(j*x)**2
        e//=M*M
        D,E=30*M,40*M
        assert d>D and e>E and e-d>E+D
        # p=e-d. theta' log modulus = x p/(e d) atanh(p/(e+d)).
        u=atanh(e-d+E+D,e+d-E-D)[0]
        l=atanh(e-d-E-D,e+d+E+D)[1]
        A=u*(e-d+E+D)
        B=l*(e-d-E-D)
        a=(d-D)*(e-E)
        b=(d+D)*(e+E)
        U=(x+2)*M*(A if x>0 else B)//(a if x>0 else b)+1
        L=(x-2)*M*(B if x>0 else A)//(b if x>0 else a)
        w=1 if i in (0,N) else 2+2*(i%2)
        hi+=w*U;lo+=w*L
    error=Q(113,100)*Q(113,100*N)**4*bound/45
    return (Q(2*(T if lo>=0 else T+2)*lo,3*N*M*M)-error,
            Q(2*(T+2 if hi>=0 else T)*hi,3*N*M*M)+error)

def integral(path,L=14,N=1024):
    V=zero,0,0
    for i in path:V=step(V,int(i))
    records=[edge(V,3-sum(ctr(V)),N)]
    tail=Q(0)
    for side in (0,1):
        U=V
        for _ in range(L):
            U=step(U,ctr(U)[side])
            records.append(edge(U,3-sum(ctr(U)),N))
        records.append(edge(U,ctr(U)[side],N))
        w=U[0]*n[ctr(U)[side]].cc()
        if side==1:w=w.cc()
        center=B(-73*S//100,39*S//100)
        assert (w-center).upper<S//20
        assert (n[1]*(C*center.cc()-one)*(center.cc()-C).inv()-center).upper<S//40
        assert 2*(k.hi()-1)<(C.lo()+Q('.68'))**2
        assert (center*center.cc()).lo()>Q('.95')**2
        tail+=Q(20)*(1-(U[0]*U[0].cc()).lo())**2
    l,h=map(sum,zip(*records))
    assert 0<l<h and Q(1,2)*Q('.606')**2*Q(4,3)/((Q('.9')-Q('.606'))*(1-Q('.606')))**2<20
    return l/Q('6.283185307180'),h/Q('6.283185307179')+tail

def simpson_price():
    from tensor_price import costs,R,K,H,floors
    W=[0,3927,3777,1003,0,0,3411,0]
    caps={1:73700460,2:33707327,3:22458936,6:2395557}
    assert __debug__
    assert 3*(Q(max(W),10**6)+R*Q(max(W),10**6)**2)<Q('.012')
    costs(W,R,K,H,R)
    gain=0
    for i,(p,l,r) in floors.items():
        a,b=integral(p)
        print(p,float(a),float(b),flush=True)
        assert b<Q(caps[i],10**9)
        u=Q(W[i],10**6)
        gain+=6*((u+R*u**3)*Q(l,10**9)+u**2*(H[i]*Q(r,10**9)-K[i]*Q(caps[i],10**9)))
    upper=Q('.471861653452682')/(1+gain)
    assert gain>Q('.00000556908064') and upper<Q('.471859025632')
    print(float(gain),float(upper))
    return gain

if __name__=='__main__':
    simpson_price()
