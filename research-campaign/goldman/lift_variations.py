"""OpenAI Codex. Componentwise bounds in the Euler kernel and path law."""
from fractions import Fraction as Q
from dataclasses import dataclass
from math import comb, isqrt

@dataclass(frozen=True)
class Cap:
    m: Q
    i: Q=0
    r: Q=0
    def __add__(self,b):
        if not isinstance(b,Cap):
            b=Cap(b)
        return Cap(self.m+b.m,self.i+b.i,self.r+b.r)
    __radd__=__add__
    def __mul__(self,b):
        if not isinstance(b,Cap):
            b=Cap(b)
        return Cap(self.m*b.m,self.m*b.i+self.i*b.m,
                   self.m*b.r+self.i*b.i+self.r*b.m)
    __rmul__=__mul__
    def __pow__(self,n):
        return Cap(1) if n==0 else self*self**(n-1)
    def show(self):
        return tuple(float(x) for x in (self.m,self.i,self.r))

def kernels(stop):
    H=[Cap(1),Cap(2,0,2),Cap(5,4,16)]
    for m in range(3,stop+1):
        c=Q(2,m)
        for r in range(1,m):
            c*=Q(3*r+2,r)
        H.append(c*Cap(1,1+isqrt(2*m**3),m**3))
    W=[(n+1)*h for n,h in enumerate(H)]
    def inv(X):
        out=[Cap(1)]
        for n in range(1,len(X)):
            out.append(sum(X[i]*out[n-i] for i in range(1,n+1)))
        return out
    def prod(X,Y):
        return [sum(X[i]*Y[n-i] for i in range(n+1)) for n in range(stop+1)]
    U=inv(H)
    L=prod([n*h for n,h in enumerate(H)],U)
    L[2]=Cap(6,8,16)
    A=prod([Cap(0),Cap(0),2*Cap(1,4,8)]+[2*x for x in prod(W,H)[3:]],prod(U,inv(W)))
    A[0]=Cap(1)
    J=prod(A,[(n+1)*L[n+1] for n in range(stop)]+[Cap(0)])
    return H,L,A,J


def certify():
    from lift_euler import bounds
    c=64
    H,L,A,J=kernels(40)
    inv=Cap(Q(7,10),Q(1,8),Q(1))
    t=inv*Q(1,c)
    add=sum(t**(i-1)*L[i] for i in range(2,41))
    tail=sum(t**i*(J[i]+A[i+1]*Q((i+1)**2,c))*Q(1,2) for i in range(1,40))
    R=Q(1,24)
    a=(inv.m+inv.i+inv.r)/c
    B,F,K=bounds(R)
    eps=(a/R)**40
    assert (Q(42,41)**2)*a/R < 1
    jb=eps*(K+41**2*B/(2*c*R))
    def check(x,extra,limits):
        assert all(v+extra<l for v,l in zip((x.m,x.i,x.r),limits))
    check(add,eps*F,[Q(8,100),Q(15,100),Q(51,100)])
    check(tail,jb,[Q(9,100),Q(20,100),Q(71,100)])
    low=Q(8,5)-Q(8,100)
    assert 1/low<inv.m and Q(15,100)/low**2<inv.i
    assert Q(251,100)/(low*(2-Q(1,c)))+Q(15,100)**2/low**3 < inv.r
    assert Q(149,100)*low > Q(15,100)**2
    assert (1-Q(71,100))*(Q(4,5)-Q(9,100))>Q(20,100)**2
    assert Q(8,5)+Q(8,100)<Q(9,5)<2-Q(1,c)
    assert Q(4,5)+Q(9,100)<1-Q(9,100)
    M=1/(1-8*a)-4*a-39*a*a
    assert a*c*(2+Q(1,c))*M<5
    s=1023
    assert (32*s**3)**22<2**s and Q(s+1,s)**66<2
    assert 1+6*16+5+Q(25,2)<120
    tau=(2+Q(1,c))/s
    T=tau/(1-tau)
    assert 2*T<Q(1,10)
    factor=2*(1+2*T)*120*tau/(1-120*tau)
    assert factor<Q(63,100)
    print("exact comparison passed",add.show(),tail.show(),float(jb),factor)


if __name__=='__main__':
    certify()
