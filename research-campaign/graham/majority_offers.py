"""OpenAI Codex. Exact small budgets for two simultaneous exit tests."""
from itertools import combinations_with_replacement

def verify():
    tests = prices = 0
    for W in range(4,65):
        for H in range((W-4)//2+1):
            slack = W-2*H-4
            for L,M in combinations_with_replacement(range(W//2+1,W+1),2):
                q,t = (L-H+1)//2,(M-H+1)//2
                assert q>=2 and L-2>H
                assert 2*(q-1)+2*(t-1)>slack
                tests+=1
    for a,b,c,d in combinations_with_replacement(range(1,11),4):
        h=7+a+b+c+d
        assert h+2>=16 or (b==1 and h+2>=13)
        prices+=1
    return tests,prices

if __name__=='__main__':
    assert __debug__
    print(verify())
