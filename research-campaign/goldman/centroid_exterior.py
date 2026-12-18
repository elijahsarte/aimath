"""OpenAI Codex. Exact denominator and residue comparisons."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb


def product(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j]+=u*v
    return c


def denominator(cs):
    d=[1]
    for c in cs:
        d=product(d,[1,c])
    return d


def check(p,k,cs):
    m=p-k
    a=[Q(comb(2*p,m-j),comb(2*p,m)) for j in range(1,m+1)]
    d=denominator(cs)
    D=[(-1)**j*y for j,y in enumerate(d)]
    h=sum(c>0 for c in cs)
    b=product(d,a) if a else [0]*(len(cs)+1)
    if a:
        assert max(i+1 for i,x in enumerate(b) if x)==h+m
    z=Q(k,3*p)
    def at(c,x):
        return sum(y*x**j for j,y in enumerate(c))
    assert at(D,z)*(2+(1-z)*at(a,-z))==2*at(D,z)+(1-z)*at(b,-z)
    for degree in (len(cs),len(cs)+1,len(cs)+2):
        tail=b[degree:] or [0]
        assert (tail[0]>0)==(m+h>degree)
        assert all(y>=w>=0 for y,w in zip(tail,tail[1:]))
        if m>degree:
            assert tail[0]>=a[degree]


def shifted(cs):
    # Polynomial part of E(s)/(s-y) from its divided difference.
    lam=[(1+c)/(1-c) for c in cs]
    e=[1]
    for a in [1]*4+2*lam:
        e=product(e,[a,1])
    for j in range(-9,11):
        y=Q(j,10)
        E=lambda t: sum(v*t**i for i,v in enumerate(e))
        assert E(y)>0
        s=Q(7,3)
        poly=sum(v*sum(s**(i-l-1)*y**l for l in range(i)) for i,v in enumerate(e))
        assert (poly+E(y)/(s-y))/E(s)==1/(s-y)
        if y>0:
            assert 1/(s-y)+1/(s+y)==2*s/(s*s-y*y)


if __name__=='__main__':
    assert __debug__
    n=m=0
    for cs in combinations_with_replacement([Q(0),Q(1,5),Q(1,2),Q(7,8)],3):
        shifted(cs)
        n+=20
        for p in range(5,23):
            for k in range(1,p+1):
                check(p,k,cs)
                m+=1
    print(n,'residues and',m,'denominator systems passed')
