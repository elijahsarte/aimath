"""OpenAI Codex. Six donors at vacant Z. Check stocks and path replacements."""
from itertools import product
from collections import Counter

def check():
    cases=Counter()
    for z in (0,1):
        for x in range(7):
            for y in range(7-x):
                # x,y and optionally a third stock at target holes.
                for w in range(7-x-y):
                    if x<y or y<w or (not z and w):continue
                    live=6-x-y-w
                    # Each pair sent vertically to a target spare supplies one
                    # unit to Z. Two at one target hole have the same effect.
                    if live>=2-z or (z and x>=2):continue
                    assert not z and x>=3 and (y or x>=5)
                    cases['stocks']+=1
    # Reserve two X pairs. Remaining donors outside X use chosen relays.
    # A relay may intersect any subset of the three disjoint paths, but
    # can hit at most one. Each packed path uses only one relay.
    for x in range(3,7):
        n=6-x
        for labels in product(range(3),repeat=n):
            groups=Counter(labels)
            arrivals=sum((v+1)//2 for v in groups.values())
            for hit in product(range(4),repeat=len(groups)):
                clean=3-len(set(hit)-{3})
                assert arrivals+min(x-2,clean)>=3
                cases['replacement']+=1
    # A clean alternative avoiding A is blocked by all other relays.
    # Send three to the last such relay, then split to A and the suffix.
    for n in range(1,5):
        for positions in product(range(n),repeat=3):
            # Start at the last relay. An earlier site can feed A.
            last=max(positions)
            if len(set(positions))>1:
                assert any(i<last for i in positions)
            else:
                assert (positions.count(last)+1)//2==2
            cases['suffix']+=1
    assert cases=={'stocks':7,'replacement':805,'suffix':100}
    print(cases)

if __name__=='__main__':
    assert __debug__
    check()
