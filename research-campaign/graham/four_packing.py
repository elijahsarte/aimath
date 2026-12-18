"""OpenAI Codex. Exhaust exit-incidence multisets for the five-hole split."""
from itertools import combinations_with_replacement,combinations

def verify():
    total={}
    for b in range(1,5):
        states=0
        for rows in combinations_with_replacement(range(1,1<<b),6):
            degree=[sum(x>>i&1 for x in rows) for i in range(b)]
            if max(degree)>2:
                continue
            def good(a,c):
                if degree[a]!=2 or degree[c]!=2:
                    return False
                mask=(1<<a)|(1<<c)
                return not any(x&mask==mask for x in rows) and all(
                    x&mask or x.bit_count()==1 for x in rows)
            assert any(good(a,c) for a,c in combinations(range(b),2)),rows
            states+=1
        total[b]=states
    return total

if __name__=='__main__':
    assert __debug__
    print(verify())
