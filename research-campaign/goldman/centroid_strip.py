"""OpenAI Codex. Exact controls for the limiting slit-strip argument."""
from fractions import Fraction as F
from math import comb
from centroid_product import divide, mul, polynomial
from centroid_sharp import parameters


def replay(bs,ds):
    X,alpha,Z=parameters(bs,ds)
    D=F(1,2)+alpha
    Y=Z/X
    u=[b/(1+b) for b in bs]
    v=[d/(1-d) for d in ds]
    half=F(1,2)
    num=polynomial([-half,D]+[half-x for x in u]+[half]*len(v))
    denom=[half]*len(u)+[half+x for x in v]
    series=divide([-w for w in denom],(num+[0]*4)[:4])
    cubic=(D**3-half**3+sum((half-x)**3-half**3 for x in u)
           +sum(half**3-(half+x)**3 for x in v))/3
    assert series[0]==1 and series[1]==0 and series[3]==cubic
    assert cubic>=sum(x*x for x in u)
    assert (cubic==0)==(not bs and len(ds)<2)
    if Z<=2*(1+2*alpha) and bs+ds:
        assert X<1+2*alpha
    rows=0
    for p in range(1,12):
        inv=divide(bs,polynomial(ds)+[F(0)]*p)
        for k in range(1,p+1):
            s=p-k
            W=(-1)**s*comb(2*p,s)
            v=mul([comb(2*p+1,i) for i in range(s+1)],inv)
            P=[F(0)]*(k-1)+[(-1)**i*v[i]/W for i in range(s+1)]
            for j in range(1,p+1):
                M=sum(comb(p-i,j)*a for i,a in enumerate(P))
                col=sum(comb(2*p-j,s+1-j-l)*inv[l] for l in range(s+2-j))/abs(W)
                assert M==(-1)**(j-1)*col and col<=Y
                if j==1:
                    assert M<=1+F(s,2*p)*(Y-2)
                rows+=1
    return rows


if __name__=='__main__':
    assert __debug__
    samples=[([],[]),([],[F(3,5)]),([F(1,3)],[]),([],[F(6,11)]*2),
             ([F(1,5),F(1,4)],[F(1,8)]),([F(1,10)]*4,[F(1,5)]*3)]
    print("exact strip moments",sum(replay(bs,ds) for bs,ds in samples))
