"""OpenAI Codex. Exact complex algebra for the large-valence Poisson transfer."""
from fractions import Fraction as R
from math import comb
from centroid_analytic import one,zero,total,scale,mul,add,product,divide,norm_square


def sub(a,b):
    return add(a,scale(b,-1))


def quotient(a,b):
    return scale(mul(a,(b[0],-b[1])),1/norm_square(b))


def value(poly,x):
    return total(scale(z,x**i) for i,z in enumerate(poly))


def column(Q,p,k):
    m=p-k
    D=comb(2*p,m)
    W=(-1)**m*D
    P=[zero]*(k-1)+[scale(c,R((-1)**i,W)) for i,c in enumerate(divide(Q,2*p+1,m))]
    S=total(P)
    H=divide(Q,2*p,m)
    A=product(P,Q)
    for z in [R(-4,5),R(1,10),R(1,3)]:
        extra=total(scale(c,(-1)**(m-i)/z**(m-i+1)) for i,c in enumerate(H))
        assert sub(scale(value(P,z),1/z**p),S)==scale(extra,(1-z)/D)
        rho=R(m,2*p-m)
        u=z/(1-z)**2
        assert abs(1-z)**(2*p)/(D*abs(z)**m)==abs(z)**k/(abs(u)**p*D)
        assert rho/(1+rho)**2<=R(1,4)
    for n in [p+1,2*p,4*p]:
        h=comb(n+p-1,2*p)
        r=[R(comb(n+p-1-j,2*p),h) if j<n-p else R(0) for j in range(len(Q))]
        T=total(scale(c,R(comb(n+p-1-j,2*p),h))
                for i,c in enumerate(A) if (j:=i-p)<n-p)
        E=total(scale(mul(Q[l],H[m-i]),R((-1)**i,D)*(r[l-1-i]-r[l-i]))
                for l in range(1,len(Q)) for i in range(min(m+1,l)))
        assert T==add(E,add(scale(one,R(p+k,n-k)),mul(S,total(scale(c,t) for c,t in zip(Q,r)))))
    return 6


def limiting(Q,x):
    zx=(x-1)/(x+1)
    a=quotient(scale(one,1+x),value(Q,zx))
    S=mul(a,(R(1,8),R(1,16)))
    assert quotient(a,S)[0]>1
    bound=scale(mul(value(Q,zx),a),1/(1+x))
    assert bound==one
    for t in [R(1),R(11,10),R(2),R(99)]:
        z=(t-1)/(t+1)
        T=mul(value(Q,z),add(S,scale(a,1/(t-x))))
        E=scale(sub(quotient(value(Q,z),value(Q,zx)),one),(1-z)/(z-zx))
        assert T==add(E,add(scale(one,(1+x)/(t-x)),mul(value(Q,z),S)))
        f=scale(T,(t*t-x*x)/(2*t*(t+1)))
        assert scale(T,1-1/t)==scale(f,2*(t*t-1)/(t*t-x*x))
        assert f==scale(mul(value(Q,z),add(scale(S,t-x),a)),(t+x)/(2*t*(t+1)))
    return 4


if __name__=='__main__':
    assert __debug__
    cases=0
    for b in (R(-4,5),R(0),R(1,3),R(3,4)):
        Q=[one]
        for _ in range(3):
            Q=product(Q,[one,(R(0),b)])
            cases+=sum(column(Q,p,k) for p in range(1,11) for k in range(1,p+1))
            cases+=sum(limiting(Q,R(i,13)) for i in range(13))
    print('exact Poisson transfer controls',cases)
