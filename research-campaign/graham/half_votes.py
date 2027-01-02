"""OpenAI Codex. Verify a balanced branch with zero deficit."""
from itertools import combinations,combinations_with_replacement

def check():
    tests=0
    for m in range(2,9):
        for state in combinations_with_replacement(((0,0),(0,1),(0,2),(0,3),
                                                   (1,0),(1,1),(1,2),(3,0)),m):
            if sum(s==0 for s,t in state)!=1:
                continue
            emitted=sum((s+t)//2 for s,t in state)
            for frozen in range(2-emitted):
                R=sum((s+1)//2+t for s,t in state)
                if R+frozen<m+1:
                    continue
                for pair in combinations(range(m),2):
                    prices=[]
                    for dest in pair:
                        costs=[4]*frozen
                        for i,(s,t) in enumerate(state):
                            units=[1]*s+[2]*t+[4]*(dest==i)
                            costs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                        if len(costs)>=2:
                            prices.append(sum(sorted(costs)[:2]))
                    assert prices and min(prices)<=10
                    tests+=1
    return tests

if __name__=='__main__':
    assert __debug__
    print(check())
