"""OpenAI Codex. Three-pair ancestry and the selected path budget."""
from collections import Counter
from itertools import product
from six_cut import check
from six_ordinary import cuts,trees,paths

def audit():
    tests=Counter()
    for leaves in (1,2,3):
        # A receipt subtree is a unary-binary tree with 'leaves'
        # original pairs. Its joins partition along a specified path.
        for before,after,off in product(range(3),repeat=3):
            if before+after+off!=leaves-1:
                continue
            for other in range(4-leaves):
                # other=0 means a terminal spare, otherwise another
                # receipt with this many leaves.
                tests['receipt']+=1
                if before:
                    if other:
                        assert (before,after,off,other)==(1,0,0,1)
                        tests['empty shift']+=1
                    else:
                        assert after<=1
                        tests['occupied shift']+=1
                if other:
                    assert min(leaves,other)==1
                    tests['empty ordinary']+=1
    # Two outputs at b consume disjoint receipts and at most one spare.
    for sizes in product(range(4),repeat=4):
        if sum(sizes)<=3 and sizes.count(0)<=1:
            assert sorted(sizes)==[0,1,1,1]
            tests['saturation']+=1
    # Three disjoint paths have at most two nonroot holes at h=3.
    for blockers in product(range(4),repeat=3):
        if sum(blockers)<=2:
            assert 0 in blockers
            tests['three holes']+=1
    return tests

if __name__=='__main__':
    assert __debug__
    assert check()==(552,2)
    assert cuts()==([(0,0,1,0,0,1)],[])
    assert trees()=={(1,1,1):3} and paths()==2660
    result=audit()
    assert result=={'receipt':15,'three holes':10,'empty ordinary':5,
                    'occupied shift':4,'saturation':4,'empty shift':1}
    print(result)
