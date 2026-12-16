"""Square and moment obstruction at one inverse clone, symmetric crosses."""
from itertools import product
from math import isqrt
from disjoint_metric import EXPECTED,terminals
from partial_support import partial_predecessors
from disjoint_reverse import (adjugate,data,terminal_matrix,maximum_clone,
                              inspect_column,groups,RECORD)

def inspect(G,V,M):
    classes=[[i] for i in range(4)]+groups(G,4)
    perm=[i for g in classes for i in g]
    def reorder(B):
        return [[B[i][j] for j in perm] for i in perm]
    return inspect_column(reorder(G),V,reorder(M),list(map(len,classes)))

def verify(key,A):
    visits,out=terminals(A)
    assert (visits,len(out))==EXPECTED[key][:2]
    allowed=list(product((-1,3),repeat=4))
    count=squares=0
    survivors=[]
    for j,(rows,V) in enumerate(out.items()):
        if j%250==0: print(key,j,count,squares,flush=True)
        G=terminal_matrix(key,rows,lambda _:(A,None,None))
        v,M=adjugate(G)
        assert v==V
        for H,W in partial_predecessors(G,V,allowed,M,True):
            count+=1
            assert RECORD**2<=W<V
            if isqrt(W)**2!=W: continue
            squares+=1
            w,T=adjugate(H)
            assert w==W
            if maximum_clone(H,T,W,4)!=V: continue
            survivors.append((isqrt(W),inspect(H,W,T)))
    return count,squares,sorted(survivors)

if __name__=='__main__':
    assert 69*(529-69)**22<22**22*RECORD**2
    key=(-1,-1,-1,-1)
    result=verify(key,dict(data())[key])
    assert result==(16121,0,[])
    print(key,result)
