"""OpenAI Codex. Audit the cost of assigning multi-exit gateways to branches."""
from itertools import combinations_with_replacement

def replay():
    count=0
    for m in range(1,7):
        states=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for stock in combinations_with_replacement(states,m):
            emits=sum((s+t)//2 for s,t in stock)
            if emits>1:
                continue
            Z=stock.count((0,0))
            value=sum((s+1)//2+t for s,t in stock)
            assert m+emits<=value+Z
            for q in range(1,5):
                for p in combinations_with_replacement(range(m),q):
                    outputs=[]
                    for i,(s,t) in enumerate(stock):
                        costs=[1]*s+[2]*t+[3]*p.count(i)
                        outputs.extend((x+y,int(not s)) for x,y in zip(costs[::2],costs[1::2]))
                    if len(outputs)<2:
                        continue
                    pair=sorted(outputs)[:2]
                    hole=max(h for c,h in pair)
                    price=sum(c for c,h in pair)
                    d=max(0,2*(m+1-value))
                    assert price<=9+hole+(d+1)//2
                    count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(replay())
