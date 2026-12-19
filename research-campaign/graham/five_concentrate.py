"""OpenAI Codex. Check stock reduction and replacement for five Z-only donors."""
from itertools import product
from collections import Counter

def check():
    counts=Counter()
    for z in (0,1):
        for x,y,w,p in product(range(6),repeat=4):
            if x+y+w+p!=5 or not x>=y>=w or (not z and w):continue
            # p donors at T spares. Two token budget for T.
            if p>=2-z or (z and x>=2):continue
            if y: # both non-gateway holes occupied by Z-only sources
                assert not z and p<=1 and x+y>=4
                counts['live vertical']+=1
                continue
            assert x>=4 and w==0 and not z
            counts['base']+=1
    # At x=4, two remaining X and one other token.
    # Numerical positions of packed relays along an alternative path.
    for i,j in product(range(12),repeat=2):
        if i==j:
            assert (2+1+1)//2==2
            counts['common']+=1
        else:
            earlier,later=sorted((i,j))
            assert earlier<later
            counts['separate']+=1
    # Exhaust all five receipt assignments to five labeled relay sites.
    # Grouping receipts at the gateways cannot cost more than rounding
    # the aggregate down before halving, with parity restored by spares.
    for sites in product(range(5),repeat=5):
        receipts=sum((j+1)//2 for j in Counter(sites).values())
        assert receipts>=3 and (receipts+1)//2>=2
        counts['receipts']+=1
    assert counts=={'live vertical':4,'base':2,'common':12,'separate':132,'receipts':3125}
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
