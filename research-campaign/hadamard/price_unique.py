"""OpenAI Codex. Exhaust the upper endpoint and test Gram determinant squares."""
from price_extend import run,positive
from math import isqrt

def determinant(edges):
    M=[[24*int(i==j)-1 for i in range(23)] for j in range(23)]
    for i,j in edges:
        M[i][j]+=4
        M[j][i]+=4
    last=1
    for k in range(23):
        pivot=M[k][k]
        assert pivot>0
        for i in range(k+1,23):
            for j in range(k+1,23):
                M[i][j],r=divmod(pivot*M[i][j]-M[i][k]*M[k][j],last)
                assert not r
        last=pivot
    return last

def check(c,t):
    leaves=[]
    ok,stats,_=run(c,t,leaves)
    assert ok and len(leaves)==1
    edges=leaves[0]
    assert len(edges)==len(set(tuple(sorted(e)) for e in edges))==30
    assert all(0<=i<23 and 0<=j<23 and i!=j for i,j in edges)
    assert sorted(sum(i in e for e in edges) for i in range(23))==[
        d for d,n in enumerate(c+(2,)) for _ in range(n)]
    assert positive([0]*23,edges,t-1) and not positive([0]*23,edges,t)
    det=determinant(edges)
    assert isqrt(det)**2<det
    print(c,sum(stats.values()),det,det//2**44)

if __name__=='__main__':
    assert __debug__
    check((0,4,3,14),9672242)
    check((1,3,2,15),9701082)
