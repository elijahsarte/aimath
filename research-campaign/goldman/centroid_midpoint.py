"""OpenAI Codex. Rational interval controls for the adaptive target certificate."""
from fractions import Fraction as F
from math import comb

class I:
    def __init__(self,a,b=None):
        self.lo=F(a)
        self.hi=self.lo if b is None else F(b)
        assert self.lo<=self.hi

    @staticmethod
    def box(a):
        return a if isinstance(a,I) else I(a)

    def __add__(self,a):
        a=I.box(a)
        return I(self.lo+a.lo,self.hi+a.hi)

    __radd__=__add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,a):
        return self+(-a)

    def __rsub__(self,a):
        return a+(-self)

    def __mul__(self,a):
        a=I.box(a)
        v=[x*y for x in (self.lo,self.hi) for y in (a.lo,a.hi)]
        return I(min(v),max(v))

    __rmul__=__mul__

    def __truediv__(self,a):
        a=I.box(a)
        assert a.lo>0
        return self*I(1/a.hi,1/a.lo)

    def __rtruediv__(self,a):
        return I.box(a)/self

    def __abs__(self):
        return max(abs(self.lo),abs(self.hi))


def moments(c,k,j):
    n=5-k-j
    return sum((I(1),2*c,c*c)[i]*comb(8-j,n-i)
               for i in range(min(n+1,3)))*F((-1)**(j-1),comb(8,4-k))


def expansion(e,v):
    # w^7 (1-t^2)^4 (1+t) sum v_j (2t/(1-t))^j / (1+2e*t)^2.
    a=[I(0)]*10
    for j in range(5):
        for i in range(5-j):
            for l in range(6):
                a[9-j-i-l]+=v[j]*F((-1)**i*comb(4-j,i)*comb(5,l),2**(i+l))
    h=[I(0)]*9
    for i in range(7,-1,-1):
        h[i+1]=a[i+2]/(i+1)
        a[i+1]-=2*e*a[i+2]
        a[i]-=e*e*a[i+2]
    return h+[a[1],e*a[1]-a[0]]


def bounds(eps,N):
    c=I(F(3,5),F(3,5)+eps)
    e=(1+c)/(2*(1-c))
    X=1/((1-c)*(1-c))
    D=2*e-F(1,2)
    g=[moments(c,k,1) for k in range(1,5)]
    J=2*g[0].hi/(1+2*c.hi-3*c.hi*c.hi)
    V=max(2*v.hi/(1+2*c.hi-3*c.hi*c.hi) for v in g[1:])
    eta=(J-2)/(J-V)
    assert V<2 and eta<1
    delta=F(8,N+3)
    diff=sum((1-F(comb(N+2-m,7),comb(N+2,7)))*(m+2-(m+1)*c.lo)*c.lo**(m+1)
             for m in range(1,25))/(D.hi-F(1,2))
    assert (1-eta)*(F(6,(N+1)*(N+3))+F(3,8)*delta*diff)>F(3,2)*(J-2)
    v=F(8,N+4)
    loss=(1+v/2)*(J-2)/(1-(D.hi-F(1,2))*v)
    assert 1-(D.hi-F(1,2))*v>0 and 0<loss<2
    norm=eta*X.hi/(2-loss)
    dr=D.hi*loss/(2-loss)
    da2=dr*(2*D.hi+dr)
    da=F(1,10000)
    while da*da<da2:
        da+=F(1,10000)
    assert eta<F(44,1000) and loss<F(67,10000)
    assert norm<F(138,1000) and dr<F(12,1000) and da<F(287,1000)
    first=[moments(c,1,j)/g[0] for j in range(2,5)]
    bs=expansion(e,[I(1),D]+[D*w for w in first])
    ba=expansion(e,[I(0),I(1)]+first)
    bk=[expansion(e,[I(0),I(0)]+[moments(c,k,j)-g[k-1]*first[j-2] for j in range(2,5)])
        for k in range(2,5)]
    # Leading two coefficients are exact.
    bs[8],bs[7],ba[7]=I(F(1,8)),I(0),I(F(1,7))
    upper=[abs(bs[i])+da*abs(ba[i])+norm*max(abs(w[i]) for w in bk) for i in range(11)]
    real=[bs[i]+I(0,dr)*ba[i]+I(-norm,norm)*max(abs(w[i]) for w in bk) for i in range(11)]
    return upper,real


def disks(upper,real,T,rho):
    H=[upper[i]/T**(8-i) for i in range(9)]
    rem=(upper[9]*(T*F(11,10)/2)+upper[10]/2)/T**8
    D=sum(H[1:8:2])
    realD=sum((-1)**((i-1)//2)*real[i]/T**(8-i) for i in range(1,8,2))
    r=D+rho
    def tail(R):
        return ((1+R)**8-1-8*R)/8
    err=tail(r)+sum(H[i]*((1+r)**i-1) for i in range(1,8))+rem
    R=F(1,20)
    inner=tail(R)+sum(H[i]*(1+R)**i for i in range(1,8))+sum(H[2:8:2])+rem
    assert D<F(48,10000) and realD.lo>F(54,100000)>rho
    assert r<F(1,100) and err<F(45,100000)<rho
    assert inner<F(28,1000)<R
    print("adaptive radius, certified upper endpoint",rho,F(601,1000))


if __name__=='__main__':
    assert __debug__
    u,r=bounds(F(1,1000),79)
    disks(u,r,12,F(1,2000))
