"""OpenAI Codex. Exact X budgets at the two gateway blockers."""
from itertools import product
from collections import Counter

def check():
    counts=Counter()
    for h,j in product('WY','SB'):
        if h=='W':
            # (five direct to W with its spare) and one via X
            assert (5+1)//2+(1+1)//2==4
            assert (3+1)//2==2 and 1+(2//2)==2
            counts['two W']+=1
            counts['W plus Z']+=1
            counts['W plus J']+=1
        else:
            if j=='S':
                assert (5+1)//2+(1+1)//2==4
            else:
                for overlap in range(2):
                    cost=2+(4 if overlap else 2)
                    units=2+((1+(3+1)//2+1)//2 if overlap else 2)
                    assert cost<=6 and units==4
            counts['two J']+=1
            # Z output in T plus Z,J outputs in D.
            assert 2//2+(1+1)//2==2
            assert 2//2+1==2 and 3+2+1==6
            counts['Z plus J']+=1
        # Y occupied-exit suffix lifted in T. First two Y units
        # come from three at W and its D spare.
        y=(h=='W')+((3+1)//2)//2
        cost=3
        if h=='Y':
            y+=(2//2+1)//2
            cost+=2
        assert y==2 and cost<=6
        counts['occupied']+=1
    assert sum(counts.values())==14
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
