"""Endpoint budgets in the minimum-two direct argument."""
from itertools import combinations
for m in range(4,101):
    for holes in range(m+1):
        for d in range(8):
            if d<=m+holes:
                gain=min(d,m-holes)+max(0,d-m+holes)//2
                assert gain>=d-holes
            elif d<=m+holes+1:
                assert d<2*(m-1)+holes+2
            if holes<=1:
                assert m-holes>=3
            assert max(2,2*(m-holes))+holes>3
for n in range(4,7):
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        g=[set(e) for i,e in enumerate(edges) if mask>>i&1]
        if len(set().union(*g))<n: continue
        if not any(a.isdisjoint(b) for a,b in combinations(g,2)):
            assert set.intersection(*g)
print('budgets through 100, intersection graphs through 6 passed')
