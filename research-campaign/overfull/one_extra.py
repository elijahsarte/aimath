"""OpenAI Codex. Port reservations and single extra omission on odd shores."""
from collections import Counter
from itertools import combinations


def audit():
    counts = Counter()
    for n in range(13, 52, 2):
        k = n-2
        for t in range(4,k+2):
            for s in range(1,min(t,n-t)+1):
                upper = 2*(n-t-s)//(t-1)
                if k+2 <= t+s+upper:
                    assert upper == 0 and t+s == n
                    counts['cover'] += 1
                if k+1 <= t+s+upper:
                    assert upper == 0 and n-t-s <= 1 and t-1 > 2*(n-t-s)
                    counts['saturated'] += 1
                counts['high'] += 1
        for h in (0,1):
            assert n > 4*h+4
            assert n-2-3 >= 5
            assert k-2-2 >= 4
            counts['window'] += 1
        assert n-2-2-1 >= 5
        # All n missing edges meet one of 0,1. Two sites miss both.
        for a in range(n-3):
            t = [a+2,n-a-2]+[2,2]+[1]*(n-4)
            for i,j in combinations(range(4),2):
                if i >= 2 or j >= 2:
                    # A deficient site has degree at least two. A
                    # center cannot be paired with a common missing
                    # neighbor using a present edge.
                    if i < 2:
                        counts['nonedge'] += 1
                    else:
                        assert t[0]+t[1]-2 == k
                        counts['triangle'] += 1
                    continue
                p = [d-1-int(v in (i,j)) for v,d in enumerate(t)]
                assert min(p)>=0 and sum(p)==k
                colors = [set(range(sum(p[:v]),sum(p[:v+1]))) for v in range(n)]
                free = set(range(k))-colors[0]-colors[1]
                assert len(free) == 2 and free == colors[2]|colors[3]
                counts['reserve'] += 1
    return counts


if __name__ == '__main__':
    assert __debug__
    print(audit())
