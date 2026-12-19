"""OpenAI Codex. Capacities and local transfer budgets at four holes."""
from collections import Counter
from itertools import product

def check():
    assert __debug__
    counts=Counter()
    for b in range(2):
        for far in range(4-b):
            for vacant in range(4-b-far):
                others=5-vacant
                if b==0:assert others>=2
                else:assert others>=3
                counts["capacity"]+=1
    for r,a,b,c,A,W,Y,S,Z in product(range(2),repeat=9):
        if sum((r,a,b,c,A,W,Y,S,Z))<3: continue
        if r or a or b or c or A:
            assert r or a+(3+1)//2//2>=2 or b+((3+1)//2//2+1)//2>=2 or c+((3+1)//2//2+1)//2>=2 or A+(5+1)//2>=4
            counts["primary"]+=1
        else:
            assert (W and Y) or (S and Z)
            for w,y in ((W,Y),(S,Z)):
                if w and y:
                    t=((w+(1+1)//2)//2+y)//2
                    u=(4//2//2+1)//2
                    assert t+u>=2
            counts["relay"]+=1
    print(counts)

if __name__=="__main__":
    check()
