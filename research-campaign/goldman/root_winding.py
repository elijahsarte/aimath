"""OpenAI Codex. Rational phase lifts measured in turns."""
from fractions import Fraction as Q
from math import comb


def floor(x):
    return x.numerator//x.denominator


def count(u,v,beta):
    return 1+floor(u-beta)-floor(v-beta)


def verify():
    systems=rows=0
    for p in range(1,14):
        for i in range(-12,13):
            for j in range(-12,13):
                u,v=Q(i,9),Q(j,9)
                beta=Q(1,317)
                ns=[count(u,v,beta+Q(k,p)) for k in range(p)]
                assert sum(ns)==p+floor(p*(u-beta))-floor(p*(v-beta))
                if max(ns)>1:
                    assert min(ns)>=1 and sum(ns)>p
                systems+=1
    coef=[1]+[0]*80
    for p in range(1,21):
        coef=[sum(j*coef[n-j] for j in range(1,n+1)) for n in range(81)]
        for n in range(p+1,81):
            assert coef[n]==comb(n+p-1,2*p-1)
            assert coef[n]*(n*n-p*p)==2*p*(n+p)*comb(n+p-1,2*p)
            rows+=1
    print(systems,'phase systems and',rows,'coefficient rows passed')


if __name__=='__main__':
    assert __debug__
    verify()
