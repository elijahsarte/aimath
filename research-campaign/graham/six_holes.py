"""OpenAI Codex. Exhaust the forced original receipt at six holes."""
from itertools import combinations_with_replacement

def verify():
    rows=tight=0
    for m in range(1,10):
        states=[(1,0),(1,1),(1,2),(3,0)]
        for stock in combinations_with_replacement(states,m):
            out=sum((s+t)//2 for s,t in stock)
            if out!=1:
                continue
            for g in range(m):
                costs=[]
                for j,(s,t) in enumerate(stock):
                    units=[1]*s+[2]*t+[3]*(g==j)
                    costs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                rows+=1
                if len(costs)<2 or sum(sorted(costs)[:2])>8:
                    assert stock[g]==(1,1)
                    assert all(i==g or st==(1,0) for i,st in enumerate(stock))
                    tight+=1
    return rows,tight

if __name__=='__main__':
    assert __debug__
    print(verify())
