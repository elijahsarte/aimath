"""OpenAI Codex. Partitions of three ordered pairs with distinct endpoints."""
from itertools import permutations,product
from collections import Counter

def patterns(s=()):
    if len(s)==6:
        yield s
        return
    for x in range(max(s,default=-1)+2):
        if len(s)%2 and s[-1]==x:continue
        yield from patterns(s+(x,))

def feasible(s):
    a,b=set(s[::2]),set(s[1::2])
    for row in product(s[:2],s[2:4],s[4:]):
        if len(set(row))!=3:continue
        if any(x in a and y in b and z in b for x,y,z in permutations(row)):
            return True
    return False

if __name__=='__main__':
    assert __debug__
    counts=Counter()
    for s in patterns():
        short=len(set(s))==2
        single=len(set(s[1::2]))==1
        assert feasible(s)==(not short and not single)
        counts[short,single]+=1
    print(counts)
