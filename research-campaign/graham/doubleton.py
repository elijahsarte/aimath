"""OpenAI Codex. Verify the last gateway reassignment and suffix costs."""
from itertools import combinations,combinations_with_replacement,product

def audit(n):
    sets=[frozenset(s) for k in range(2,n+1) for s in combinations(range(n),k)]
    counts=[0,0]
    for rows in combinations_with_replacement(sets,3):
        for a in set.union(*map(set,rows)):
            ok=False
            for i,r in enumerate(rows):
                if a in r:
                    b,c=rows[:i]+rows[i+1:]
                    ok|=any(u!=v for u,v in product(b-{a},c-{a}))
            assert (not ok)==(len(set(rows))==1 and len(rows[0])==2)
            counts[int(ok)]+=1
    return counts

def along(n,spares):
    for spare in spares:
        n=n//2+spare
    return n//2

if __name__=='__main__':
    for n in range(1,101):
        assert along(2,[1]*n)==1
        for w in range(n):
            stock=along(2,[1]*w)
            restarted=stock+(stock+1)//2
            assert along(restarted,[1]*(n-w-1))==1
    print([audit(n) for n in range(2,6)])
