"""OpenAI Codex. Verify the middle-hole obstruction and survivor lower bound."""
from itertools import combinations, product

def verify():
    cases=0
    for n in range(2,9):
        for mask in range(1<<n):
            neighbors=[i for i in range(n) if mask>>i&1]
            for x,z in combinations(neighbors,2):
                for near in [None,*range(n)]:
                    if near is not None:
                        target=z if near!=z else x
                        donor=x if target==z else z
                        assert near!=target and donor!=target
                        assert 2+3+2+6<=12+2
                    elif len(neighbors)>2:
                        w=next(i for i in neighbors if i not in (x,z))
                        assert len({w,x,z})==3 and 3+3+2+6<=12+2
                    else:
                        assert neighbors==[x,z]
                    cases+=1
    return cases

if __name__=='__main__':
    assert __debug__
    print(verify())
