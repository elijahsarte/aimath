"""OpenAI Codex. Exact residual T stocks and route counts for three_extra.md."""
from itertools import product
from collections import Counter
from three_spread import classify
from itertools import combinations_with_replacement

def check():
    counts=Counter()
    for row in combinations_with_replacement((1,2,3,5,6,7),3):
        if any(all(x&b for x in row) for b in (1,2)):continue
        counts[classify(row)]+=1
    assert counts=={'singleton':14,'two AZ':4,'AB':2}
    for x,l,n,a,b,m in product(range(2),repeat=6):
        if x+l+n>1 or sum((x,l,n,a,b,m))<4:continue
        assert a and b and m
        counts['AB stocks']+=1
    for same in range(2):
        for x,a,l,m,r in product(range(2),repeat=5):
            if same and l!=m:continue
            if x+l+(not same)*m>1:continue
            if a and (l or m):continue
            if x and a and r:continue
            if x and a and not r:
                # R is a hole distinct from all AZ sites by the R test
                extra=1
            else:extra=0
            holes=1-x+1-a+1-l+(not same)*(1-m)+extra
            if holes>2:continue
            assert same and holes==2
            if x:assert not l and (not a or not r)
            else:assert not a or not l
            counts['AZ stocks']+=1
    # D receipts after making the T arrival by a clean path.
    for x in range(2):
        for depleted in range(2-x):
            horizontal=2+x
            direct=2-x
            assert direct+(horizontal+1-depleted)//2>=3
            assert 2+direct+x>=4
            counts['clean path']+=1
    assert (counts["AZ stocks"],counts["AB stocks"],counts["clean path"])==(7,3,3)
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
