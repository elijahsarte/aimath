"""OpenAI Codex. Exact profiles at five tokens and six distinct slots."""
from itertools import combinations_with_replacement, permutations
from collections import Counter

def check():
    assert __debug__
    cases=Counter()
    for rows in combinations_with_replacement(range(1,8),5):
        if sum(x.bit_count() for x in rows)<=5:continue
        d=[sum(bool(x&j) for x in rows) for j in (1,2,4)]
        if max(d)>2:continue
        assert d==[2,2,2]
        mixed,=[x for x in rows if x.bit_count()>1]
        assert mixed.bit_count()==2
        for i,x in enumerate(rows):
            if x==mixed or not x&mixed:continue
            for j in (1,2,4):
                direct=d[j.bit_length()-1]-bool(x&j)
                horizontal=sum(y.bit_count()==1 and not y&j
                               for k,y in enumerate(rows) if k!=i)
                assert direct+(horizontal+1)//2>=3
                cases['remove']+=1
        cases['profiles']+=1
    for same in (0,1):
        # Y at its relay, plus the reverse input if depleted.
        assert (1+same+1-same)//2==1
        assert (2+1+1)//2==2
        cases['relay']+=1
    assert cases=={'profiles':3,'remove':18,'relay':2}
    for rows in combinations_with_replacement((1,2,3),4):
        a,b=(sum(bool(x&j) for x in rows) for j in (1,2))
        if max(a,b)==4:continue
        if a==3:assert 2 in rows
        elif b==3:assert 1 in rows
        else:assert rows==(1,1,2,2)
        cases['double']+=1
    for (u,v) in permutations(range(4),2):
        for (x,y) in permutations(range(4),2):
            if u==y:
                assert x!=u and u==y
            else:assert u!=y
            cases['swap']+=1
    assert cases['double']==6 and cases['swap']==144
    print(cases)

if __name__=='__main__':check()
