"""OpenAI Codex. Exhaust the equality types of two reverse-route obstructions."""
from itertools import product
from collections import Counter

def check():
    stats=Counter()
    for n in range(2,5):
        # Source names 0,...,n-1. All A relays lie outside that set.
        for relays in product(range(n,n+n),repeat=n):
            for w,v in product(range(2*n+2),repeat=2):
                if any(h!=u and h!=r for h in (w,v) for u,r in enumerate(relays)):
                    stats['reverse']+=1
                    continue
                assert w==v and set(relays)=={w}
                stats['common']+=1
    for split in product(range(5),repeat=5):
        receipts=sum((x+1)//2 for x in Counter(split).values())
        assert receipts>=3 and (receipts+1)//2>=2
        stats['five offers']+=1
    assert stats['common']==2+3+4
    print(stats)

if __name__=='__main__':
    assert __debug__
    check()
