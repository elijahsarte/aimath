"""OpenAI Codex. Choices and local stock checks for three_both.md."""
from itertools import product
from collections import Counter

def check():
    counts=Counter()
    for r,s,w in product(range(4),repeat=3):
        if r==s or w==0 or r==0 or s==0:continue
        assert r!=w or s!=w
        counts['reverse']+=1
    for mixed,same,a,b,l,m,n in product(range(2),repeat=7):
        if same and (mixed or l!=m):continue
        if l or n or (not mixed and m):continue
        if mixed and m and (a or b):continue
        if a:continue
        if 5-sum((a,b,l,m,n))-same>3:continue
        assert same and b and not mixed
        counts['holes']+=1
    for i,j,z in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(2,0,0)):
        x=(2*i-1 if i else 0)+j+2*z
        assert x<=3 and j<=1 and (i>0)+1<=2
        counts['budgets']+=1
    assert counts=={'reverse':18,'budgets':6,'holes':1}
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
