"""OpenAI Codex. Low degree fan budgets and auxiliary signs."""
from collections import Counter
from itertools import combinations_with_replacement,combinations

def audit():
    stats=Counter()
    for k in range(11,102,2):
        for j in range((2*k-4)//3+1):
            assert k-2-j>=3
            stats['first']+=1
        for t in range(3,k):
            for u in range(1,min(t,k-t)+1):
                for j in range(max(0,k-t-u),(2*k-2*t-2*u)//(t-1)+1):
                    if 2*(t+u)+j*t>2*k+min(t,j):continue
                    assert j==0 and t+u==k
                    stats['cover']+=1
    # Exact orientation check for every multigraph up to six edges on
    # four auxiliary vertices with at most one positive and one negative unit.
    for m in range(7):
        for edges in combinations_with_replacement(combinations(range(4),2),m):
            deg=[sum(i in e for e in edges) for i in range(4)]
            odd=[i for i,d in enumerate(deg) if d%2]
            if len(odd)>2:continue
            for plus in odd or [None]:
                need=[d//2+int(i==plus) for i,d in enumerate(deg)]
                assert sum(need)==m
                assert any([sum(e[(mask>>j)&1]==i for j,e in enumerate(edges)) for i in range(4)]==need
                           for mask in range(1<<m))
                stats['orientation']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
