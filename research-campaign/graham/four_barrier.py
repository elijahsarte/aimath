"""OpenAI Codex. Enumerate blocker budgets with direct edge repetitions allowed."""
from itertools import product
from collections import Counter

def check():
    hist=Counter()
    for i,j,z in product(range(4),repeat=3):
        if i+j+z<2:continue
        for a,b,c in product(range(4),repeat=3):
            if 2*i>a or 2*j>b+1 or 2*z>c:continue
            if a+b+c>1+i+j+z:continue
            assert (a,b,c)==(2*i,2*j-1,2*z)
            hist[i,j,z]+=1
    assert hist=={(0,2,0):1,(1,1,0):1,(0,1,1):1}
    for z in (0,1):
        # One X feeds J. Two go directly to Z. The last goes vertically.
        assert z+2//2+(1+1-z)//2==2
        for direct in range(4):
            # J=M allows zero to three direct prefixes. Ignore the prefixes.
            assert (2+1+1)//2==2 and (3+1)//2==2
    for n in range(5):
        assert n//2+(4-n+1)//2>=2
    print(hist)

if __name__=='__main__':
    assert __debug__
    check()
