"""Exact certificates for logarithmic averaging on the exponent interval [0,2/3]."""
from fractions import Fraction as Q
from math import factorial, isqrt
from cones import BASE, CONES, bound, growth, test
from double_tail import S, loglow, logupper
from tail import ceildiv

def derivative():
    terms = [
        [(1,11),(-2,9),(2,5),(-1,3)],
        [(-2,6),(2,4),(2,2),(-2,0),(-2,9),(4,7),(-2,5)],
        [(-10,6),(14,4),(2,2),(-6,0)],
        [(12,5),(-4,1)]]
    def part(n,k,a,b):
        return factorial(n)//factorial(n-k)*a*b**(n-k)
    for n in range(30):
        assert sum(part(n,k,a,b) for k,row in enumerate(terms) if n>=k for a,b in row)>=0
    assert 11**30 > sum(part(30,k,-a,b) for k,row in enumerate(terms) for a,b in row if a<0)
    assert 9*31 < 11*28

def integral(N=2000,X=5):
    lo = sum(Q((-1)**j,N**j*factorial(j)) for j in range(10))
    hi = lo+Q(1,N**10*factorial(10))
    d=10**22
    u=ceildiv(d*hi.numerator,hi.denominator)
    v=d*lo.numerator//lo.denominator
    upper=lower=d
    total=2*d
    for i in range(1,N*X):
        upper=ceildiv(upper*u,d)
        lower=lower*v//d
        total+=ceildiv(2*upper**6,d*(d**4-upper**4))
        total-=2*N*lower**5//(i*d*d*(d*d+lower*lower))
        total+=ceildiv(N*N*d*(d*d-lower*lower),2*i*i*(d*d+lower*lower))
    return Q(total,N*d)+Q(1,2*X)+Q(1,3*2**(6*X)) / (1-Q(1,2**(4*X)))

def endpoint(p,j,a,b,c,d):
    size=bound(a,b,c,d)+ceildiv(3*S*c*a,200*d*b)
    assert size<S and c<=2*d
    test(p,j,a,b,c,d,growth(size,c,d))

def short():
    end=3
    for lo,hi,*args in BASE[:2]+[(22,30,88,100,3,4)]:
        assert lo==end
        for j in (lo,hi):
            endpoint(2,j,*args)
        end=hi
    assert end==30
    end=1
    for start,lo,hi,*args in CONES[:2]+[(3,15,30,9,10,3,5)]:
        assert start==3 and end==lo
        for p in range(3,6):
            for j in (lo*p,hi*p):
                endpoint(p,j,*args)
        end=hi
    assert end==30

D=10**6
def estimate(a):
    # At radius r=(a/D)^3, use powers of s=a/D.
    t=2*loglow(D,a)
    T=2*logupper(D,a)
    N=ceildiv(10*D,3*(D-a))
    q=Q0=S
    x=y=z=0
    for n in range(1,N+1):
        q=q*a//D
        Q0=ceildiv(Q0*a,D)
        if n==1: continue
        x+=ceildiv(T*Q0**6,S*S*(S**4-Q0**4))
        y+=ceildiv(2*Q0**3,n*(S*S+Q0**2))
        z+=ceildiv(S*S*(S*S-q*q),t*n*n*(S*S+q*q))
    x+=ceildiv(T*Q0**6*D**6,S*S*(S**4-Q0**4)*(D**6-a**6))
    y+=ceildiv(2*Q0**3*D**3,S*S*N*(D**3-a**3))
    z+=ceildiv(S*S,t*N)
    return y+2*(isqrt(x*z)+1)

def radial():
    a=790000
    last=999667
    assert 2*a**3<D**3 and 1000*last**3>=999*D**3
    count=0
    while a<last:
        b=min(last,a+ceildiv(D-a,90))
        lh=2*estimate(b)+12*S//100
        rh=loglow(7*D**15,25*b**3*(D**3-a**3)**4)
        assert lh<rh,(a,b,lh,rh)
        a=b
        count+=1
    return count

def compare():
    def W(n):
        return Q(27,4)*(1-Q(1,n*n))*Q(n,n+3)**(n+3)
    assert W(33)>Q(7,25)*(1+4*Q(3,36)**3)
    assert W(2997)>Q(334,1000)*(1+4*Q(1,1000)**3)
    x=2*(2*Q(999,1000)-Q(1388,1000)-Q(6,100))
    assert Q(334,1000)*sum(x**i/factorial(i) for i in range(16))>1
    A=Q(3,5)
    assert A*A*Q(4,5)>Q(7,25) and A*A*Q(999,1000)>Q(334,1000)
    E=Q(68,25)
    C=5*Q(5,19)**5+Q(3,5)*Q(19,18)
    assert A**3*C*factorial(5)*E**5<5**5
    C=5*Q(5,16)**7+Q(4,7)*Q(16,15)
    assert 7*(C*E*A**4)**2<1 and 9*A*A<7

if __name__=='__main__':
    derivative()
    print('Upper integral',integral())
    assert integral()<Q(1388,1000)
    short()
    compare()
    print('24 endpoints and tail comparisons passed')
    print(radial(),'radial intervals')
