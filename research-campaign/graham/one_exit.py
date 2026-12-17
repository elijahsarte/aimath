"""OpenAI Codex. Three-hole single-exit allocations."""
from itertools import combinations, combinations_with_replacement, product

def send(rows):
    return any(sum((1+choice.count(g))//2 for g in set(choice))>=2
               for choice in product(*rows))

def check(n):
    sets=[frozenset(t) for k in range(2,n+1) for t in combinations(range(n),k)]
    count=0
    for rows in combinations_with_replacement(sets,4):
        sites=set.union(*map(set,rows))
        assert all(send(pair) for pair in combinations(rows,2))
        for i,row in enumerate(rows):
            for g in row:
                assert send([r-{g} for j,r in enumerate(rows) if j!=i])
        if len(sites)<=3:
            assert any(set.union(*(set(r) for j,r in enumerate(rows) if j!=i))==sites
                       for i in range(4))
        count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print([check(n) for n in range(2,6)])
