"""Exact cross-check of the twin-energy filter on one hundred lone-seven terminals."""
from itertools import zip_longest
from lone_bands import data
from clone_interval import partial_predecessors
from terminals import enumerate_attachments
from reverse import terminal_matrix,adjugate

def check():
    out=enumerate_attachments(7,data)
    assert len(out)==11164
    _,allowed,_=data(7)
    states=sorted((V,rows) for rows,V in out.items())
    calls=[0,0,0]
    total=0
    for i in range(100):
        V,rows=states[i*(len(states)-1)//99]
        G=terminal_matrix(7,rows,data)
        w,A=adjugate(G)
        assert w==V
        base=partial_predecessors(G,V,allowed,A,True)
        test=partial_predecessors(G,V,allowed,A,True,twin_counts=calls)
        for x,y in zip_longest(base,test):
            assert x==y
            total+=1
    assert sum(calls[1:]) and total
    print('100 terminals',calls,'matching raw changes',total)
    return calls,total

if __name__=='__main__':
    assert check()==([155764,4401,12287],8591)
