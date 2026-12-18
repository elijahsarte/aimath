"""OpenAI Codex. Rational local Hessian and weak-composition identities."""
from math import comb
from fractions import Fraction as Q

def composition(m,d):
    if d==1:
        yield m,
        return
    for i in range(m+1):
        for tail in composition(m-i,d-1):
            yield (i,)+tail

def audit(p,m):
    d=2*p
    N=m+d-1
    den=comb(N,d)
    a=[Q(comb(N-i,d),den) if i<m else Q(0) for i in range(8*m+6)]
    q=[u-v for u,v in zip(a,a[1:])]
    def diff(j):
        return q[j]-2*q[j+1]+q[j+2]
    assert diff(0)>0 and all(diff(j)>=0 for j in range(m+1))
    t=a.copy()
    for i in reversed(range(m)):
        t[i]=a[i]-t[i+1]
    # Fourier coefficients of twice the dual derivative.
    weights=[0]+[sum((-1)**(l-1)*comb(k+l-2,2*l-2)*a[k-1] for k in range(l,m+1))/l for l in range(1,m+1)]
    for i in range(m):
        assert t[i]==sum(l*weights[l]*(-1)**i*comb(2*l-2,l-1+i) for l in range(i+1,m+1))
    assert sum(t[i] for i in range(m))>0
    def block(n,k):
        s=n+k
        return (m-s-1)*a[s]+(abs(n-k)+1)*a[max(n,k)]+2*sum(a[max(n,k)+1:s+1])
    def rest(n,k):
        s=n+k
        return (s+1)*(t[abs(n-k)]-t[s])+m*a[s]-block(n,k)
    tests=0
    if m<=6 and d<=6:
        z=list(composition(m,d))
        assert len(z)==comb(N,d-1)
        X=[[sum(max(0,r-i) for r in row) for row in z] for i in range(m+1)]
        for i in range(m+1):
            assert sum(X[i])==m*len(z)*a[i]
            for k in range(i+1):
                assert sum(x*y for x,y in zip(X[i],X[k]))==m*len(z)*block(i,k)
                tests+=1
    pairs=0
    for n in range(1,2*m+2):
        assert rest(n,0)==rest(0,n)==0
        for k in range(1,n+1):
            s=n+k
            if n>k:
                cross=rest(n,k)-rest(n-1,k)-rest(n,k-1)+rest(n-1,k-1)
                assert cross==q[s-1]-q[n-1]-s*sum(diff(i) for i in range(n-k-1,s-1,2))
                assert cross<=0 and (n>k+1 or cross<0)
            # Direct quadratic coefficient of -Q_Psi on imaginary perturbations.
            area=0
            for l in range(1,m+1):
                first=(s+1)*l*(-1)**(n-k)*comb(2*l-2,l-1+n-k)
                second=(l-1)*(-1)**s*sum((l-2*i)*comb(l,i)*comb(l-2,i-s-2) for i in range(s+2,l+1))
                area+=weights[l]*(first+second)
            assert area==(s+1)*(t[n-k]+t[s+1])
            C=comb(2*p+m-1,m)
            coef=Q(2*p*(2*p+1)*comb(2*p+1+m-s-2,m-s-2),m*C) if m>=s+2 else 0
            assert area+coef==rest(n,k)+block(n,k)
            pairs+=1
    return tests,pairs

if __name__=='__main__':
    assert __debug__
    rows=[audit(p,m) for p in range(2,6) for m in range(1,10)]
    print('composition moments, Hessian pairs',*map(sum,zip(*rows)))
