"""OpenAI Codex. Pairing choices and reservations for the one-exit test."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def check():
    count=0
    rows=list(map(set,combinations('abc',2)))
    for seq in combinations_with_replacement(rows,6):
        c=Counter(x for row in seq for x in row)
        assert list(c.values()).count(1)<=1
        for i,j in combinations(range(6),2):
            a,b,d,e=[seq[k] for k in range(6) if k not in (i,j)]
            assert a&b and d&e
            count+=1
    for p in range(6):
        for n in range(3):
            for u in combinations(range(6),n):
                assert len(set(range(6))-{p}-set(u))>=3
                count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(check())
