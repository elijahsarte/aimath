"""OpenAI Codex — final graph replay at 25 edges."""
from pair25 import both
from graphs28 import reduce,graphs
from shape_four import solve
from math import isqrt

def replay(K,g,kernel=None,*,minimum_nullity=0,symmetric_bound=False, group_bound=False, forced_rank=False):
    order=sorted(range(len(K)),key=lambda i:K[i][0])
    vals=[(0,[r for k,r,_ in g if k==i], [0]*K[i][0]) for i in range(len(K))]
    # Relabel vertices by type size, keeping original type indices.
    vals=[(0,[tuple(sorted(order.index(j) for j in r))for r in vals[i][1]],vals[i][2])for i in order]
    r=[4*K[k][3]-1 for k in order for _ in range(K[k][0])]
    n=checks=hits=0
    maximum_rank = None
    if minimum_nullity:
        nonisolates = sum(bool(row) for _, rows, _ in vals for row in rows)
        maximum_rank = nonisolates - minimum_nullity
        # A simple adjacency matrix has even rank over the field of two elements.
        maximum_rank -= maximum_rank % 2
        if maximum_rank < 0:
            return n,checks,hits
    for E in graphs(vals, maximum_rank=maximum_rank, symmetric_bound=symmetric_bound, group_bound=group_bound, forced_rank=forced_rank):
        n+=1
        if kernel is None:
            H=[[23*(24*(i==j)-1+4*(j in E[i]))-x*y for j,y in enumerate(r[:i+1])] for i,x in enumerate(r)]
            if reduce(H,23,0):continue
        elif kernel.passes(E,r):
            continue
        checks+=1
        R=[[24*(i==j)-1+4*(j in E[i])for j in range(23)]for i in range(23)]
        x,N=solve(R,r)
        if sum(a*b for a,b in zip(x,r))==23*N and isqrt(N)**2==N:hits+=1
    return n,checks,hits

if __name__=='__main__':
    a=list(both())
    # Any dual surviving all the same tests must be this same refinement.
    assert len(a)==1
    K,g,o=a[0]
    assert (K,g) in o
    result=replay(K,g)
    print(result)
    assert result==(3057,46,0)
