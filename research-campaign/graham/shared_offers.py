"""OpenAI Codex. Local relay schedules, sorted by intermediate type."""
from itertools import combinations_with_replacement

def test():
    count=0
    choices=[(t,d) for t in range(1,7) for d in (0,1)]
    for m in range(1,7):
        for state in combinations_with_replacement(choices,m):
            L=sum(t for t,d in state)
            H=sum(d for t,d in state)
            prices=[]
            for t,d in state:
                spare=1-d
                while t+spare>=2:
                    prices.append(4-spare)
                    t-=2-spare
                    spare=0
            assert L<=2*len(prices)+H
            if L>=2*(H+2):
                assert len(prices)>=2
                if H==0:
                    assert sum(sorted(prices)[:2])<=7
                assert sum(sorted(prices)[:2])+2<=10
                if len(prices)>=3:
                    assert sum(sorted(prices)[:3])+1<=13
            count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(test())
