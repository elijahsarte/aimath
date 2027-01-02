"""OpenAI Codex. Four offers and one outside token at four holes."""
from collections import Counter
from itertools import product

def check():
    assert __debug__
    counts=Counter()
    # Four A offers. Consume one and the spare for a transfer.
    # Three remaining A and L, via A or another gateway.
    for same in (0,1):
        assert (3+same)//2+(1-same)==2
        counts['A']+=1
    # Each A donor may see neither, b, c, or both. L sees b
    # alone or c alone or both. Bits 1 and 2 label b and c.
    for rows in product(range(4),repeat=4):
        for L in (1,2,3):
            p=sum(bool(x&1) for x in rows)
            q=sum(bool(x&2) for x in rows)
            if (p==4 and L&1) or (q==4 and L&2):continue
            if 0 in rows:
                # Hypothetical spare b, either a direct b offer,
                # three singletons, or three direct c offers.
                m=rows.count(0)
                if not p and not L&1:
                    assert m>=3 or q+1>=3
                    if m>=3:
                        assert 4>=m>=3 and 4-3>=1
                    counts['indirect']+=1
                else:
                    assert 4-1-1>=1
                    counts['direct']+=1
            elif L==1:
                assert p+q>=4 and p<=3 and q>=1
                if p<=1:
                    assert q>=3 and (p==1 or q==4)
                if q<=1:assert q==1 and p+1>=4
                if p>0:
                    assert any(i!=j and x&1 and y&2
                               for i,x in enumerate(rows) for j,y in enumerate(rows))
                else:assert q==4
                counts['outside']+=1
    # Base paths ending at an occupied exit cannot have
    # two independent input subtrees each merging at A.
    for i,j in product((1,2,3),repeat=2):
        if i+j<=3:
            assert i<2 or j<2
            counts['branch']+=1
    # X at J plus a reverse A receipt. Common gateway J
    # with a direct transfer and an independent T prefix.
    assert 1+(((1+1)//2+1)//2)==2
    for transit in range(3):
        t=1
        for _ in range(transit):t=(t+1)//2
        assert ((1+1)//2+t)//2==1
        counts['supplement']+=1
    # Two packed offers via the same relay and an empty J
    # cannot both arrive there. A reverse route is needed.
    assert (2+1)//2==1
    assert ((1+1)//2+(1+1)//2)//2==1
    print(counts)

if __name__=='__main__':check()
