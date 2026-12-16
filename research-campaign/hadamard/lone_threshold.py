"""Lower bound on the final determinant after maximizing exterior clones."""
from itertools import product
from collections import Counter
from math import isqrt
from terminals import enumerate_attachments,ceiling
from reverse import terminal_matrix,adjugate,maximum_clone,LIMIT
from partial_support import partial_predecessors
from clone_update import update
from disjoint_level import inspect

def data(t):
    assert t==7
    return [[23,7],[7,23]],list(product((-1,3),repeat=2)),None

def run(targets):
    out=enumerate_attachments(7,data)
    assert len(out)==11164
    print(Counter(ceiling(V)//1000000 for V in out.values()),flush=True)
    _,allowed,_=data(7)
    states=sorted((V,rows) for rows,V in out.items())
    seen=set()
    counts=Counter()
    squares=[]
    def visit(G,V,A,depth):
        label=bytes(z+1 for i,row in enumerate(G) for z in row[:i])
        if label in seen: return
        seen.add(label)
        counts[depth]+=1
        if isqrt(V)**2==V:
            assert adjugate(G)==(V,A)
            number=inspect(G,V,A)
            squares.append((depth,isqrt(V),number))
        for H,W in partial_predecessors(G,V,allowed,A,True):
            assert LIMIT<=W<V
            B=update(G,V,A,H,W,2)
            if B is not None:
                assert maximum_clone(H,B,W,2)==V
                visit(H,W,B,depth+1)
    i=0
    for target in targets:
        while i<len(states) and states[i][0]<=(target*10**6*2**22)**2:
            V,rows=states[i]
            G=terminal_matrix(7,rows,data)
            v,A=adjugate(G)
            assert v==V
            visit(G,V,A,0)
            i+=1
        print(target,dict(counts),sorted(squares),flush=True)
        if target==667:
            assert counts=={0:4779,1:19417,2:2588,3:7}
            assert sorted(squares)==[
                (0,2785280000000000,84),(0,2791833600000000,15),
                (0,2793799680000000,0),(1,2783969280000000,5),
                (1,2783969280000000,5),(2,2780823552000000,0)]

if __name__=='__main__':
    assert 69*(529-69)**22<22**22*LIMIT
    run(range(663,668))
