"""OpenAI Codex. Exact checks for nonconstant phase and complex pole pairs."""
from fractions import Fraction as Q
from math import comb


def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def scale(t,z):
    return t*z[0],t*z[1]


def add(*zs):
    return tuple(map(sum,zip(*zs)))


def conj(z):
    return z[0],-z[1]


def quotient(z,w):
    return scale(1/mul(w,conj(w))[0],mul(z,conj(w)))


def phase(T,x,y):
    # H(z)=(1-(x-iy)z)/(1-(x+iy)z) and V=(1+z)(H-1)/z.
    D=(1-x*T,-y*T)
    H=quotient(conj(D),D)
    H1=quotient((0,2*y),mul(D,D))
    H2=scale(2,quotient(mul((x,y),H1),D))
    V1=mul((1+x,y),H1)
    V2=mul((1+x,y),H2)
    assert add(scale(2,V1),scale(T,V2))==add(scale(2,H1),scale(1+T,H2))
    g=mul(conj(H),H1)
    assert g[0]==0
    assert mul(conj(H),add(scale(2,V1),scale(T,V2)))[0]==-(1+T)*g[1]**2
    assert mul(H,conj(H))==(1,0)


def tail(p,k,x,y):
    theta=Q(p-k,p+k)
    r=2
    ratio=lambda j: Q(comb(2*p,p-k-r-j),comb(2*p,p-k-r)) if j<=p-k-r else Q(0)
    a=ratio(2)+2*x*ratio(1)+x*x+y*y
    b=(theta+x)**2+y*y
    assert b>0 and abs(a-b)<=Q(30,p)
    # The signed convolution need only be positive for sufficiently large p.
    if p*y*y>30:
        assert a>0
    j=7
    d=[1,2*x,x*x+y*y]
    direct=sum(u*(theta**(j-i)+theta**(j-i-1)) for i,u in enumerate(d))
    assert direct==theta**(j-2)*(1+1/theta)*b


if __name__=='__main__':
    assert __debug__
    count=0
    for p in (5,11,23,47,191,991):
        for k in range(1,p-1):
            for x,y in ((Q(-1,2),Q(1,3)),(Q(2,5),Q(1,2)),(Q(-1,5),Q(3,4))):
                phase(Q(k,p),x,y)
                tail(p,k,x,y)
                count+=1
    print(count,'phase and signed-tail systems passed')
