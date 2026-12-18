"""OpenAI Codex. Direct incidence capacity and price-eight vertical masks."""
from itertools import combinations_with_replacement,product
from collections import Counter

def check():
    cases=Counter()
    for r in combinations_with_replacement(range(1,8),5):
        if any(sum(m>>j&1 for m in r)>2 for j in range(3)):
            continue
        profile=tuple(sorted(m.bit_count() for m in r))
        assert profile in ((1,1,1,1,1),(1,1,1,1,2))
        if profile[-1]==2:
            t=next(m for m in r if m.bit_count()==2)
            assert sorted(m for m in r if m!=t)==sorted([j for j in (1,2,4) for _ in range(2-int(bool(j&t)))])
        cases[profile]+=1
    masks=[]
    for b,c,y,z,t,other in product(range(2),repeat=6):
        if b+c+y+z+t+other<=2 and (b or y and t) and (c or z and t):
            masks.append((b,c,y,z,t,other))
    assert masks==[(1,1,0,0,0,0)]
    print(cases,masks)

if __name__=='__main__':
    assert __debug__
    check()
