"""OpenAI Codex. Exact pole, multiplier and pushforward calculations."""
from fractions import Fraction as F
from math import comb
from itertools import combinations


def pole(z,p,k):
    m=p-k
    D=comb(2*p,m)
    # A simple reciprocal pole at -z contributes the full binomial;
    # the tail corrects the interior coefficient.
    direct=sum(comb(2*p,i)*(-1/z)**(m-i) for i in range(m+1))/D
    tail=sum(comb(2*p,i)*(-z)**(i-m) for i in range(m+1,2*p+1))/D
    assert direct+tail==(1-z)**(2*p)/((-z)**m*D)
    if z<=F(m,2*p-m) and z<1:
        assert abs(direct+tail)<=(2*p+1)*((1-z)**2/(4*z))**p
    return 1


def factor(s,y):
    v=s*s
    z=(s-1)/(s+1)
    r=(y-1)/(y+1)
    Q=1-z/r
    K=1-y*y/v
    assert Q/K==2*v/((1-y)*(s+1)*(s+y))
    return 1


def push(xs):
    normal=sum(2/(1+x) for x in xs)
    weights=[2/(1+x)/normal for x in xs]
    cs=[(1-x)/(1+x) for x in xs]
    assert sum(weights)==1
    for s in (F(1,7),F(2,3),F(1),F(3),F(20)):
        z=(s-1)/(s+1)
        assert sum((s+1)/(s+x) for x in xs)/normal==sum(w/(1+c*z) for w,c in zip(weights,cs))
    coeff=[sum(w*c**j for c,w in zip(cs,weights)) for j in range(13)]
    for j in range(1,13):
        assert (sum(coeff[i]*coeff[j-i] for i in range(j+1))>0)==(min(xs)<1)
    return 1


if __name__=='__main__':
    assert __debug__
    a=sum(pole(z,p,k) for z in (F(1,5),F(1,3),F(3,5),F(1))
          for p in range(1,21) for k in range(1,p+1))
    b=sum(factor(F(i,7),F(j,3)) for i in range(1,39) for j in range(5,18)
          if 3*i!=7*j)
    c=sum(push(xs) for n in range(1,5) for xs in combinations([F(j,9) for j in range(10)],n))
    print('exact pole, correction, Stieltjes checks',a,b,c)
