"""OpenAI Codex. Exact controls for the two endpoint transfer criterion."""
from fractions import Fraction as F
from math import comb
from centroid_product import mul, polynomial, divide


def parameters(bs,ds):
    X=F(1)
    alpha=F(0)
    Z=F(1)
    for b in bs:
        X*=1+b
        alpha+=b/(1+b)
    for d in ds:
        X/=1-d
        alpha+=d/(1-d)
    for w in bs+ds:
        Z*=(1+w)/(1-w)
    return X,alpha,Z


def check(bs,ds):
    X,alpha,Z=parameters(bs,ds)
    assert X<=1+2*alpha and Z<=2*(1+2*alpha)
    H=polynomial(bs)
    Q=divide(ds,H+[F(0)]*28)
    prefix=[sum(Q[:m+1]) for m in range(14)]
    count=0
    def kernel(theta):
        # Evaluate each factor contribution before summing the suffix expansions.
        v=[F(0)]*14
        factors=[(b,True) for b in bs]+[(d,False) for d in ds]
        suffix=[F(1)]+[F(0)]*13
        Y=F(1)
        for w,num in reversed(factors):
            if num:
                Y/=1-w*theta
            else:
                suffix=divide([w],suffix)
            v=[a+w*Y*b for a,b in zip(v,suffix)]
            if num:
                suffix=mul(suffix,[1,w])[:14]
            else:
                Y*=1+w*theta
        return v,Y
    weights,_=kernel(-1)
    assert weights==[1-r/X for r in prefix]
    for p in range(1,9):
        for k in range(1,p+1):
            s=p-k
            x=F(s,p)
            theta=x/(2-x)
            B,Y=kernel(theta)
            assert all(B[i]*weights[j]>=B[j]*weights[i] for i in range(14) for j in range(i))
            L=(2-x)*X*Y/(1+2*alpha)
            assert L<=2
            W=(-1)**s*comb(2*p,s)
            v=mul([comb(2*p+1,i) for i in range(s+1)],polynomial(ds))
            P=[0]*(k-1)+[(-1)**i*e for i,e in enumerate(divide(bs,v[:s+1]))]
            g=sum((p-i)*a for i,a in enumerate(P))/W
            assert 0<=g<=(1-x/2)*Y
            A=mul(P,Q)
            for n in range(p+1,p+15):
                h=comb(n+p-1,2*p)
                r=[F(comb(n+p-1-j,2*p),h) for j in range(n-p)]+[F(0)]
                R=sum(a*b for a,b in zip(Q,r))
                D=sum((a-b)*z for a,b,z in zip(r,r[1:],B))
                T=sum(a*comb(n+2*p-1-i,2*p) for i,a in enumerate(A[:n]))/(h*W)
                E=T-R*sum(P)/W-F(p+k,n-k)
                assert 0<=E<=D
                assert D*alpha<=(1-R/X)*(X*Y-1)/(1+theta)
                assert R*g/(F(1,2)+alpha)+E<=2+x*F(p,n+p-1)
                count+=1
    return count


def failures():
    # Only the centroid constraint is imposed on the saturated column.
    samples=[([], [F(7,10)]*2,1,1), ([F(3,5)],[],100,1)]
    for bs,ds,p,k in samples:
        X,alpha,Z=parameters(bs,ds)
        s=p-k
        g=divide(bs,mul(polynomial(ds),[comb(2*p-1,i) for i in range(s+1)])[:s+1])[-1]/comb(2*p,s)
        assert X*g>1+2*alpha
        if p==1:
            assert X>1+2*alpha
        else:
            assert X<=1+2*alpha and Z>2*(1+2*alpha)


if __name__=='__main__':
    assert __debug__
    tests=[([],[]),([F(1,2)],[]),([],[F(1,2)]*2),([],[F(99,100)]),
           ([F(1,6)]*2,[F(9,10)]),([F(1,10)]*3,[F(1,8),F(1,6)])]
    print("exact monotone transfers",sum(check(bs,ds) for bs,ds in tests))
    failures()
    print("two leading violations")
