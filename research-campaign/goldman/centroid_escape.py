"""OpenAI Codex. Rational controls for the unbounded logarithmic derivative case."""
from fractions import Fraction as F
from math import comb
from centroid_product import divide, mul, polynomial
from centroid_sharp import parameters


def check(bs,ds,c):
    XB,a,ZB=parameters(bs,ds)
    assert ZB>=2
    X,alpha,Z=parameters(bs,ds+[c])
    Y=Z/X
    e=F(1,2)+c/(1-c)
    assert alpha==a+e-F(1,2)
    assert X==(e+F(1,2))*XB and Z==2*e*ZB
    assert Z/(1+2*alpha)==ZB/(1+a/e)
    assert alpha-a>=alpha-(Z-1-2*alpha)/(2*alpha)
    # In t=1/w the limit has no constant term in the reversed moments.
    num=polynomial([F(-1,2),F(1,2)]+[F(1,2)-b/(1+b) for b in bs]+[F(1,2)]*len(ds))
    denom=[F(1,2)]*len(bs)+[F(1,2)+d/(1-d) for d in ds]
    assert divide([-w for w in denom],num[:2])==[1,-a]
    count=0
    for p in range(1,12):
        inv=divide(bs,polynomial(ds+[c])+[F(0)]*p)
        Q=divide(ds+[c],polynomial(bs)+[F(0)]*(p+12))
        g=mul(inv,[comb(2*p-1,i) for i in range(p)])
        for k in range(1,p+1):
            s=p-k
            D=comb(2*p,s)
            G=g[s]/D
            assert G<=Y/2-F(k,2*p)*(Y-2)
            K=[]
            for m in range(12):
                tail=[(-1)**j*Q[m+1+j] for j in range(s+1)]
                row=mul(mul(tail,inv[:s+1]),[comb(2*p,j) for j in range(s+1)])
                K.append(row[s]/D)
            for n in range(p+1,p+13):
                weights=[F(comb(n+p-2-i,2*p-1),comb(n+p-1,2*p)) for i in range(n-p)]
                E=sum(x*y for x,y in zip(weights,K))
                assert 0<=E<=X*G/alpha<=Z/(2*alpha)
                count+=1
    return count


if __name__=='__main__':
    assert __debug__
    rows=0
    for bs,ds in [([F(1,3)],[]),([],[F(1,3)]),([F(1,5)],[F(1,7)])]:
        for c in [F(9,10),F(99,100),F(9999,10000)]:
            rows+=check(bs,ds,c)
    for c in [F(9,10),F(99,100),F(9999,10000)]:
        ratio=2+4*(1-c)/(1+c)
        b=(ratio-1)/(ratio+1)
        X,alpha,Z=parameters([b],[c])
        assert Z>2*(1+2*alpha)
        rows+=check([b],[],c)
    print("exact escaping pole controls",rows)
