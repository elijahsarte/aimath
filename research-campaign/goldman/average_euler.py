"""OpenAI Codex. Average adjacent deficits, exact Koebe denominator."""
from fractions import Fraction as Q
from math import comb
from log_paths import logs, Cap
from lift_euler import bounds
from reciprocal import goodman


def norm(a):
    return a.m+a.i/Q(10)+a.r/Q(100)


def high():
    N=60
    H,L,A,J=logs(N)
    R=Q(".08")
    z=8*R
    W=sum((i+1)*norm(h)*R**i for i,h in enumerate(H))
    W+=z**(N+1)*((N+2)/(1-z)+z/(1-z)**2)
    assert W<Q("1.6")
    assert 1+2*W**2/(2-W)**2<34
    assert 8/(1-z)**2<62
    for c,k,u in [(16,15,(".655",".224","1.36")),(17,10,(".65",".2","1.25")),
                  (20,4,(".65",".17","1.2")),(25,1,(".65",".17","1.2"))]:
        x=Q(1,c)
        U=Cap(*map(Q,u))
        t=U*x
        rho=norm(t)/R
        assert rho*Q(N+2,N+1)**2<1
        err=100*rho**N*(62+34*(62+(N+1)**2/(400*R)))
        assert err<Q("0.000001")
        l=j=Cap(err,err,err)
        power=Cap(1)
        for i in range(1,N):
            power=power*t
            l+=power*L[i+1]
            j+=power*(J[i]+A[i+1]*Q((i+1)**2,200))*Q(1,2)
        y=Q("1.72")-l.m
        assert 1/y<U.m and l.i/y**2<U.i and (2+l.r)/y/(2-x)+l.i**2/y**3<U.r
        assert (2-l.r)*(y+2-x)>l.i**2 and l.r<2 and j.m<Q(".86") and j.r>=1
        sav=(2*(Q("3.72")-x)-(2*l.m+l.r*(Q("3.72")-x)+l.i**2)/2)/(2+x)**2
        loss=((j.r-1)*(2+2*j.m)+j.i**2)/(1-x)**2
        assert k*sav>loss
        a=x/Q("1.72")
        assert a<t.m and (5+18*a/(1-3*a))/Q("1.72")<Q("3.4")
        mu=Q(".86")+j.m+Q("1.2")*a*bounds(a)[0]
        assert ((Q("1.72")+Q("1.7")*x)/(2-x))**k*mu<1-x
        print(c,l.show(),j.show(),float(loss/sav))


def koebe():
    for p in range(1,42):
        for k in range(p):
            for h in range(23):
                num=(k+h+1)*goodman(p,k,h+1)
                den=2*p*comb(2*p,k)*comb(2*p+h-1,h)
                assert num*2*p*p*(2*p+h+1-k)==den*(p-k)*(2*p+h+1)*(2*p+h)


if __name__=='__main__':
    high()
    koebe()
