"""Inverse moves preserving a seven adjacent to a negative five."""
from mixed import data, bounds
from grouped import predecessors
from terminals import enumerate_attachments
from reverse import (adjugate, groups, binary_predecessors, maximum_clone,
                     terminal_matrix, LIMIT, N)
from lone import inspect_column
from math import isqrt


def verify():
    t=75
    _,allowed,_=data(t)
    out=enumerate_attachments(t,data)
    counts={}
    squares=[]
    seen=set()

    def visit(G,V,old,level):
        key=tuple(tuple(row) for row in G)
        if key in seen:
            return
        total,A=adjugate(G)
        assert total==V and V>=LIMIT
        if maximum_clone(G,A,V,3)!=old:
            return
        seen.add(key)
        counts[level]=counts.get(level,0)+1
        if isqrt(V)**2==V:
            classes=[[0],[1],[2]]+groups(G,3)
            order=sum(classes,[])
            assert sorted(order)==list(range(N))
            def permute(M):
                return [[M[i][j] for j in order] for i in order]
            sizes=list(map(len,classes))
            valid=inspect_column(permute(G),V,permute(A),sizes)
            squares.append((level,isqrt(V)//2**22,valid))
            print(squares[-1],flush=True)
        for H,value in predecessors(G,V,allowed,A):
            assert LIMIT<=value<V
            visit(H,value,V,level+1)
    for i,(key,V) in enumerate(out.items()):
        visit(terminal_matrix(t,key,data),V,V,0)
        if (i+1)%100==0:
            print(i+1,counts,len(squares),flush=True)
    return counts,squares


if __name__=='__main__':
    bounds()
    print(verify(),flush=True)
