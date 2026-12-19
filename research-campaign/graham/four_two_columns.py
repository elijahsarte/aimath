"""OpenAI Codex. Exact local tests at direct profile (3,2,0)."""
from four_triangle import Counter,product,receipts

def check():
    assert __debug__
    counts=Counter()
    for a,b in product(range(1,4),range(1,3)):
        # a,b count distinct sources in the A,B columns.
        for x,y,A,B in product(range(a+1),range(b+1),range(2),range(2)):
            if x+y+A+B>2 or (x<a and not A) or (y<b and not B):continue
            assert x+A==y+B==1
            assert not x or a==x==1
            assert not y or b==y==1
            counts['blocker']+=1
    for k in (0,2,3):
        for r in product(range(5-k),repeat=5-k):
            assert k+receipts(r)>=3
            counts['exit']+=1
    for direct in (2,3):
        for r in product(range(5-direct),repeat=5-direct):
            assert direct-1+receipts(r)>=3
            counts['vertical']+=1
    for r in product(range(3),repeat=2):
        assert 2+receipts(r,0)>=3
        counts['depleted']+=1
    assert (3+1)//2==(2+1+1)//2==2
    assert counts=={'blocker':12,'exit':3156,'vertical':31,'depleted':9}
    print(counts)

if __name__=='__main__':check()
