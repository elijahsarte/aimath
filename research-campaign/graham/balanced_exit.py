"""OpenAI Codex. Three-exit assignments admitting a transferable pair."""
from itertools import combinations,combinations_with_replacement
from collections import Counter

def audit():
    counts=Counter()
    for rows in combinations_with_replacement(tuple(combinations(range(3),2)),5):
        degrees=[sum(i in r for r in rows) for i in range(3)]
        key=tuple(sorted(degrees,reverse=True))
        safe=[r for r in rows if all(degrees[i]>=3 for i in r)]
        if min(degrees)>=2:
            assert safe
            for row in safe:
                assert min(degrees[i]-int(i in row) for i in range(3))>=2
            if key==(4,3,3):
                assert len(set(safe))==3
            elif key==(4,4,2):
                assert len(safe)==3 and len(set(safe))==1
            else:
                assert key==(5,3,2) and len(safe)==3
        counts[key]+=1
    return counts

if __name__=='__main__':
    print(audit())
