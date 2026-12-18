"""OpenAI Codex. Check stars, the collision alternative, and small hole budgets."""
from itertools import combinations

def audit():
    tests=0
    for n in range(2,9):
        for donors in range(1,1<<n):
            for exits in range(1,1<<n):
                pairs=[(u,v) for u in range(n) if donors>>u&1
                       for v in range(n) if exits>>v&1 and u!=v]
                clash=any((donors & ~(1<<v)).bit_count()>=2
                          for v in range(n) if exits>>v&1)
                if not clash and pairs:
                    assert set.intersection(*map(set,pairs))
                if len({tuple(sorted(p)) for p in pairs})==n*(n-1)//2 and n>=3:
                    assert clash and donors.bit_count()>=n-1 and exits.bit_count()>=n-1
                    # If there are exactly two donors, the only possible
                    # collision destination is the third vertex.
                tests+=1
    return tests

if __name__=='__main__':
    assert __debug__
    print(audit())
