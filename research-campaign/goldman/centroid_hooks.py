"""OpenAI Codex. Rational checks for analytic hook-positive multipliers."""
from fractions import Fraction as F
from math import comb
from centroid_product import polynomial, divide, mul


def check(H,ds,c):
    X=sum(H)
    Z=X/sum(a*(-1)**i for i,a in enumerate(H))
    alpha=sum(i*a for i,a in enumerate(H))/X
    for d in ds:
        X/=1-d
        Z*=(1+d)/(1-d)
        alpha+=d/(1-d)
    assert Z<=2 and X<=1+2*alpha
    u=alpha+c/(1-c)
    Q=divide(ds+[c],H+[F(0)]*25)
    count=0
    for p in range(1,8):
        for k in range(1,p+1):
            s=p-k
            x=F(s,p)
            theta=x/(2-x)
            Y=1/sum(a*(-theta)**i for i,a in enumerate(H))
            for d in ds:
                Y*=1+d*theta
            assert X*Y<=min(2,X*(1+theta))
            W=(-1)**s*comb(2*p,s)
            def inverse(row):
                v=mul(row,polynomial(ds+[c]))[:s+1]
                for i in range(len(v)):
                    v[i]-=sum(H[j]*(-1)**j*v[i-j] for j in range(1,min(i+1,len(H))))
                return v
            P=[0]*(k-1)+[(-1)**i*e for i,e in
                enumerate(inverse([comb(2*p+1,i) for i in range(s+1)]))]
            g=sum((p-i)*a for i,a in enumerate(P))/W
            assert 0<=g<=(1-x/2)*(1+c*theta)*Y
            A=mul(P,Q)
            for m in range(12):
                tail=inverse([(-1)**j*Q[m+1+j] for j in range(s+1)])
                assert min(tail)>=0
                assert sum(b*theta**i for i,b in enumerate(tail))<=Y*(X-(1-c)*sum(Q[:m+1]))
            for n in range(p+1,p+13):
                h=comb(n+p-1,2*p)
                R=sum(Q[j]*comb(n+p-1-j,2*p) for j in range(n-p))/h
                T=sum(a*comb(n+2*p-1-i,2*p) for i,a in enumerate(A[:n]))/(h*W)
                E=T-R*sum(P)/W-F(p+k,n-k)
                assert 0<=E<=Y*(X-(1-c)*R)
                assert R*g/(F(1,2)+u)+E<=2
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    ex=mul([F(1),F(1,5)],[F(1),F(1,10),F(1,100)])
    cases=[(ex,[]),(ex,[F(1,25)]),(polynomial([]),[F(1,3)]),
           (polynomial([F(1,12)]*2),[F(1,12)]*2),
           (polynomial([F(1,20)]),[F(1,35)]*10)]
    print("exact hook transfers",sum(check(h,ds,c) for h,ds in cases
          for c in [F(0),F(1,2),F(99,100)]))
