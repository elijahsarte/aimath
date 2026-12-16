"""Full inverse clone descent with partial support and adjugate updates."""
from collections import Counter
from itertools import product
from math import isqrt
from disjoint_level import data,EXPECTED,terminals,adjugate,terminal_matrix,inspect,RECORD
from clone_update import update,maximum_clone
from partial_support import partial_predecessors

def verify(key):
    A=dict(data())[key]
    visits,out=terminals(A)
    assert (visits,len(out))==EXPECTED[key][:2]
    allowed=list(product((-1,3),repeat=4))
    counts=Counter()
    squares=[]
    seen=set()
    def visit(G,V,M,depth):
        identifier=bytes(z+5 for i,row in enumerate(G) for z in row[:i])
        if identifier in seen: return
        seen.add(identifier)
        counts[depth]+=1
        if isqrt(V)**2==V:
            assert adjugate(G)==(V,M)
            number=inspect(G,V,M)
            squares.append((depth,isqrt(V),number))
            print("square",squares[-1],flush=True)
        for H,W in partial_predecessors(G,V,allowed,M,True):
            assert RECORD**2<=W<V
            B=update(G,V,M,H,W,4)
            if B is not None:
                assert maximum_clone(H,B,W,4)==V
                visit(H,W,B,depth+1)
    for i,(rows,V) in enumerate(out.items()):
        if i%200==0: print(key,i,dict(counts),flush=True)
        G=terminal_matrix(key,rows,lambda _:(A,None,None))
        v,M=adjugate(G)
        assert v==V
        visit(G,V,M,0)
    return dict(counts),sorted(squares)


if __name__=='__main__':
    assert 69*(529-69)**22<22**22*RECORD**2
    result=verify((-1,-1,-1,-1))
    assert result==({0:3006,1:12930,2:4319,3:54},[])
    print(result,flush=True)
