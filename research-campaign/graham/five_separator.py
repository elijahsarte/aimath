"""OpenAI Codex. Terminal cut alternatives and last-site resource splits."""
from itertools import product,permutations
from collections import Counter

def cuts():
    seen=set()
    for x,t,s in product(range(7),range(6),range(3)):
        if x+t+3*s>5 or x<2*(2-s):
            continue
        if s==0 and not t: # all donors have a path to a target
            continue
        seen.add((x,t,s))
    assert seen=={(4,1,0),(2,0,1)}
    return sorted(seen)

def suffixes():
    counts=Counter()
    # An occupied last mark consumes a pair of i. j=-1 is a spare exit.
    for i,j in product(range(3),range(-1,3)):
        k=next(u for u in range(3) if u not in (i,j))
        stock=[2]*3
        stock[i]-=1
        if j>=0:stock[j]-=1
        stock[k]-=2
        assert min(stock)>=0 and sum(stock)>=2
        counts['occupied']+=1
    # At z use a chosen i -> k transfer with k not the destination.
    for dest in product(*[[k for k in range(3) if k!=i] for i in range(3)]):
        for j in range(-1,3):
            i=next(u for u,k in enumerate(dest) if k!=j)
            k=dest[i]
            stock=[2]*3
            stock[k]-=2
            stock[i]-=1
            if j>=0:stock[j]-=1
            assert min(stock)>=0 and sum(stock)>=2
            counts['vacant']+=1
    return counts

def separated():
    for a,b,c in permutations(range(3)):
        # Removing gateway a separates b from both other sources.
        # A horizontal route either into b or from b to c violates it.
        for i in range(3):
            opts=[j for j in range(3) if j!=i and j!=b and (i!=b or j!=c)]
            assert len(opts)==1
    return 6

if __name__=='__main__':
    assert __debug__
    print(cuts(),suffixes(),separated())
