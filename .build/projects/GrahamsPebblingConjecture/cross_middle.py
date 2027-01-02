"""Local checks independent of regularity for the middle-edge count."""
from itertools import product
for r,s in [(2,3),(3,3),(3,4),(4,4)]:
    for m in range(1<<(r*s)):
        pairs=[(i,j) for i,j in product(range(r),range(s)) if (m>>(s*i+j))&1]
        if any(i!=k and j!=l for i,j in pairs for k,l in pairs):
            continue
        good=sum(sum(x==i for x,y in pairs)<2 and sum(y==j for x,y in pairs)<2
                 for i,j in product(range(r),range(s)))
        assert good >= r*s-max(r,s)
print('middle edge star bounds passed')
