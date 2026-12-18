"""OpenAI Codex. Rational checks for the extension with a second pole."""
from fractions import Fraction as F
from math import comb
from centroid_product import polynomial, divide, mul


def check(bs,c):
    H=polynomial(bs)
    X=sum(H)
    Z=X/sum(a*(-1)**i for i,a in enumerate(H))
    assert Z<=2
    alpha=sum(b/(1+b) for b in bs)
    u=alpha+c/(1-c)
    Q=divide([c],H+[F(0)]*25)
    count=0
    for p in range(1,9):
        for k in range(1,p+1):
            s=p-k
            x=F(s,p)
            theta=x/(2-x)
            Y=1/sum(a*(-theta)**i for i,a in enumerate(H))
            W=(-1)**s*comb(2*p,s)
            d=2*p+1
            data=mul([F(1),c],[comb(d,i) for i in range(s+1)])
            P=[0]*(k-1)+[(-1)**i*e for i,e in enumerate(divide(bs,data[:s+1]))]
            g=sum((p-i)*a for i,a in enumerate(P))/W
            assert 0<=g<=(1-x/2)*(1+c*theta)*Y
            A=mul(P,Q)
            # Expand the nonnegative kernel as a series in y.
            for m in range(12):
                row=[(-1)**j*Q[m+1+j] for j in range(s+1)]
                kernel=divide(bs,mul(row,[F(1),c])[:s+1])
                assert min(kernel)>=0
                R=sum(Q[:m+1])
                E=sum(b*comb(2*p,s-i) for i,b in enumerate(kernel))/abs(W)
                assert E<=sum(b*theta**i for i,b in enumerate(kernel))
                assert E<=Y*(X-(1-c)*R)
                assert R*g/(F(1,2)+u)+E<=2
            for n in range(p+1,p+13):
                h=comb(n+p-1,2*p)
                r=[F(comb(n+p-1-j,2*p),h) for j in range(n-p)]+[F(0)]
                R=sum(a*b for a,b in zip(Q,r))
                T=sum(a*comb(n+2*p-1-i,2*p) for i,a in enumerate(A[:n]))/(h*W)
                E=T-R*sum(P)/W-F(p+k,n-k)
                assert 0<=E<=Y*(X-(1-c)*R),(bs,c,p,k,n,E,Y*(X-(1-c)*R),P,R,T)
                assert R*g/(F(1,2)+u)+E<=2
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    data=[[],[F(1,3)],[F(1,6)]*2,[F(1,5),F(1,10),F(1,25)],[F(1,30)]*10]
    print("exact second pole transfers",sum(check(bs,c) for bs in data
          for c in [F(0),F(1,4),F(1,2),F(99,100)]))
