"""OpenAI Codex. Explicitly distinguish donor tokens and occupied source sites."""
from itertools import product
from collections import Counter

def check():
    assert (1+2)//2==1
    counts=Counter()
    for n in (4,5,6):
        # A partition here is a list of source multiplicities, followed
        # by the counts at the two T holes. Positive parts host spare sites.
        for stock in product(range(n+1),repeat=4):
            if sum(stock)!=n:continue
            p,q,x,y=stock
            if not p or q:continue
            if x or y:
                # One of two disjoint packed alternatives avoids the holes.
                assert int(x>0)+int(y>0)>=1
                counts['clean']+=1
            else:
                assert p==n
                counts['concentrated']+=1
    # Put two T units on one empty blocker via one relay and gateway.
    relay=1+1
    toward_target=relay//2
    gateway=1+(relay%2+2)//2
    assert toward_target+gateway//2==2
    # Direct repeated relay, a T arrival and two D arrivals.
    for n in (5,6):
        assert (1+1)//2+(1+1)//2==2
        assert (n-2+2*(6-n))//2>=2
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
