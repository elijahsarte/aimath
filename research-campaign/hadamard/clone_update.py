"""One-row adjugate updates for inverse clone tests."""
from math import isqrt
from reverse import LIMIT,N,data,enumerate_core,terminal,adjugate,maximum_clone
from partial_support import partial_predecessors


def update(G,V,A,H,W,n):
    changes=[(i,j) for i in range(N) for j in range(i) if H[i][j]!=G[i][j]]
    v=next(i for i in changes[0] if all(i in pair for pair in changes))
    delta=[(i,x-y) for i,(x,y) in enumerate(zip(H[v],G[v])) if x!=y]
    a=A[v]
    gamma=a[v]
    c=[sum(row[j]*t for j,t in delta) for row in A]
    b=[u-(gamma*w-u*c[v])//V for u,w in zip(a,c)]
    def entry(i,j):
        K=(gamma*A[i][j]-a[i]*a[j])//V
        return (W*K+b[i]*b[j])//gamma
    diagonal=[entry(i,i) for i in range(N)]
    for i in range(n,N):
        for j in range(n,i):
            if H[i][j]!=3: continue
            x,y=diagonal[i],diagonal[j]
            if 40*W*max(x,y)-400*(x*y-entry(i,j)**2)>V*W:
                return None
    return [[entry(i,j) for j in range(N)] for i in range(N)]


def verify(t):
    core,allowed,_=data(t)
    n=len(core)
    out=enumerate_core(t)
    seen=set()
    counts={}
    def visit(G,V,A,depth):
        key=tuple(map(tuple,G))
        if key in seen: return
        seen.add(key)
        assert isqrt(V)**2!=V and V>=LIMIT
        counts[depth]=counts.get(depth,0)+1
        for H,W in partial_predecessors(G,V,allowed,A,True):
            assert LIMIT<=W<V
            B=update(G,V,A,H,W,n)
            w,M=adjugate(H)
            assert w==W
            assert (B is None)==(maximum_clone(H,M,W,n)>V)
            if B is not None:
                assert B==M
                visit(H,W,B,depth+1)
    for rows,V in out.items():
        G=terminal(t,rows)
        v,A=adjugate(G)
        assert v==V
        visit(G,V,A,0)
    return counts


if __name__=='__main__':
    assert 69*(529-69)**22<22**22*LIMIT
    for t,expected in [(-1,[184,162,3]),(3,[70,87,1]),(0,[125,247,25])]:
        counts=verify(t)
        assert counts==dict(enumerate(expected))
        print(t,counts,flush=True)
