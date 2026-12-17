"""OpenAI Codex. Finite checks of the uniform hook allowance."""
from fractions import Fraction as Q
from math import comb
from itertools import combinations_with_replacement
from projection_hook import times,plus


def norm(x):
    return x[0]**2+x[1]**2


def check(nodes):
    n=len(nodes)
    e=[(1,0)]+[(0,0)]*n
    h=[(1,0)]+[(0,0)]*12
    for x in nodes:
        for j in range(n,0,-1):
            e[j]=plus(e[j],times(x,e[j-1]))
        for j in range(1,len(h)):
            h[j]=plus(h[j],times(x,h[j-1]))
    d=1-Q(norm(e[1]),n*n)
    for j in range(1,n):
        assert norm(e[j])<=(comb(n,j)*(1-n*d/(4*(n-1))))**2
    for j in range(1,len(h)):
        assert norm(h[j])<=comb(n+j-1,j)**2*(1-n*d/(n+1))


def budget(p):
    n=2*p
    assert Q(n*n,2*(n+1)**2)>=Q(2,9)
    for j in range(p):
        gain=Q(n)*(comb(n,j+1)+(comb(n,j-1) if j>1 else 0))/(4*(n-1)*comb(n,j))
        assert gain>=Q(4,9)


if __name__=='__main__':
    assert __debug__
    count=0
    for p in range(1,7):
        for nodes in combinations_with_replacement([(1,0),(-1,0),(0,1),(0,-1)],2*p):
            check(nodes)
            count+=1
    for p in range(1,101):
        budget(p)
    print(count,'node systems and',5050,'column margins passed')
