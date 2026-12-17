"""OpenAI Codex. Rational controls for the repeated-pole centroid argument."""
from fractions import Fraction as Q
from math import comb
from derivative_prefix import goodman


def columns():
    rows = 0
    for p in range(1,21):
        d = 2*p+1
        for k in range(1,p+1):
            s = p-k
            W = (-1)**s*comb(d-1,s)
            a = [0]*(k-1)+[(-1)**i*comb(d,i) for i in range(s+1)]
            assert sum(a)==W
            assert sum((p-i)*c for i,c in enumerate(a))==Q(p+k,2*p)*W
            for t in range(1,31):
                n = p+t
                h = comb(d+t-2,t-1)
                out = sum(c*comb(d+n-2-i,n-1-i) for i,c in enumerate(a))
                assert out==h*W*Q(n+p,n-k)
                assert h*abs(W)*(Q(p+k,n-k)+Q(p+k,p))<=n*goodman(p,k,n)/k
                rows += 1
    return rows


def family():
    rows = 0
    for p in range(1,11):
        # F = ((z+c)/(1-z)^2)^p minus the constant term.
        for c in [Q(-3,4),Q(-1,2),Q(-1,3),Q(0),Q(1,2),Q(2)]:
            a = [comb(p,i)*c**(p-i) for i in range(p+1)]
            b = [sum(a[i]*comb(2*p+n-i-1,n-i)
                     for i in range(min(n,p)+1)) for n in range(2*p+1)]
            W = [(-1)**(p-k)*comb(2*p,p-k)*k*b[k] for k in range(1,p+1)]
            U = 2*p*sum(a)
            assert sum(Q(p+k,2*p)*w for k,w in enumerate(W,1)) == (
                p*U-(2*p-1)*sum(i*x for i,x in enumerate(a)))
            if c>=0:
                assert abs(U)<=sum(Q(p+k,p)*abs(w) for k,w in enumerate(W,1))
            for n in range(p+1,2*p+1):
                h = comb(n+p-1,n-p-1)
                assert n*b[n]==h*(U+sum(Q(p+k,n-k)*w for k,w in enumerate(W,1)))
                if c>=0:
                    assert abs(b[n])<=sum(goodman(p,k,n)*abs(b[k]) for k in range(1,p+1))
                rows += 1
    return rows


if __name__=='__main__':
    assert __debug__
    print("column identities and polynomial rows", columns(), family())
