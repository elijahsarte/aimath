"""OpenAI Codex. Exhaust small rigid lists with pairwise but no global overlap."""
from itertools import combinations
from collections import Counter

def check():
    count=0
    for n in range(3,6):
        masks=range(1,1<<n)
        for k in range(3,6):
            for rows in combinations(masks,k):
                if not all(a&b for a,b in combinations(rows,2)):
                    continue
                if any(all(m>>i&1 for m in rows) for i in range(n)):
                    continue
                for root in rows:
                    choices=Counter((m&root)&-(m&root) for m in rows if m!=root)
                    assert sum(2*v for v in choices.values())>2*k-4
                    assert all(sum(bool(m&f) for m in rows)>=v+1 for f,v in choices.items())
                count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(check())
