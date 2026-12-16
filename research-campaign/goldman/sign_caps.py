"""OpenAI Codex. Split variation bounds by the sign of the path."""
from fractions import Fraction as Q
from math import isqrt
from lift_variations import Cap
from log_paths import logs
from lift_euler import bounds


def caps(n):
    H,L,A,J=logs(n)
    H[2]=Cap(Q("4"),Q("2.7"),8)
    for k in range(3,9):
        path=[(0,0,0,1)]
        for i in range(1,k+1):
            path=[(i,q+(i-r)**2,l+1,b*Q(2*(r+1),i)) for r,q,l,b in path]+([] if i==k else path)
        for arr in (L,H):
            real=[0,0]; imag=0
            for r,q,l,b in path:
                weight=2**l if arr is L else b
                real[l%2]+=weight*(k if l==k else k*q)
                if l!=k:
                    imag+=weight*(isqrt(2*k*q)+1)
            arr[k]=Cap(arr[k].m,min(arr[k].i,imag),min(arr[k].r,max(real)))
    W=[(i+1)*h for i,h in enumerate(H)]
    def inv(X):
        out=[Cap(1)]
        for i in range(1,len(X)):
            out.append(sum(X[k]*out[i-k] for k in range(1,i+1)))
        return out
    def prod(X,Y):
        return [sum(X[i]*Y[k-i] for i in range(k+1)) for k in range(n+1)]
    A=prod([Cap(0),Cap(0),2*Cap(1,Q("2.7"),8)]+[2*x for x in prod(W,H)[3:]],prod(inv(H),inv(W)))
    A[0]=Cap(1)
    J=prod(A,[(i+1)*L[i+1] for i in range(n)]+[Cap(0)])
    return H,L,A,J


def norm(a):
    return a.m+a.i/Q(10)+a.r/Q(100)


def high():
    N=80
    H,L,A,J=caps(N)
    R=Q(".08")
    z=8*R
    W=sum((i+1)*norm(h)*R**i for i,h in enumerate(H))
    W+=z**(N+1)*((N+2)/(1-z)+z/(1-z)**2)
    assert W<Q("1.6")
    assert 1+2*W**2/(2-W)**2<34
    assert 8/(1-z)**2<62
    for c,k,u in [(14,13,(".673",".254","1.375")),(15,9,(".663",".211","1.22")),
                  (18,5,(".65",".17","1.2")),(25,1,(".65",".17","1.2"))]:
        x=Q(1,c)
        U=Cap(*map(Q,u))
        t=U*x
        rho=norm(t)/R
        assert rho*Q(N+2,N+1)**2<1
        err=100*rho**N*(62+34*(62+(N+1)**2/(360*R)))
        assert err<Q("0.000001")
        l=j=Cap(err,err,err)
        power=Cap(1)
        for i in range(1,N):
            power=power*t
            l+=power*L[i+1]
            j+=power*(J[i]+A[i+1]*Q((i+1)**2,180))*Q(1,2)
        y=Q("1.72")-l.m
        assert 1/y<U.m and l.i/y**2<U.i and (2+l.r)/y/(2-x)+l.i**2/y**3<U.r
        assert (2-l.r)*(y+2-x)>l.i**2 and l.r<2 and j.m<Q(".86")
        sav=(2*(Q("3.72")-x)-(2*l.m+l.r*(Q("3.72")-x)+l.i**2)/2)/(2+x)**2
        loss=((max(j.r,1)-1)*(2+x/2+j.m)+j.i**2)/(1-x)**2
        print(c,l.show(),j.show(),float(loss/sav));assert k*sav>loss
        a=x/Q("1.72")
        assert a<t.m and (5+18*a/(1-3*a))/Q("1.72")<Q("3.5")
        mu=Q(".86")+j.m+Q("1.2")*a*bounds(a)[0]
        assert ((Q("1.72")+Q("1.75")*x)/(2-x))**k*mu<1-x


if __name__=='__main__':
    high()
