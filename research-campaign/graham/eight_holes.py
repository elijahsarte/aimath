"""OpenAI Codex. Direct count of ordinary branch receipts and price thresholds."""
from itertools import combinations_with_replacement,product

def verify():
    counts=[0,0,0]
    for m in range(1,6):
        opts=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for stock in combinations_with_replacement(opts,m):
            emits=sum((s+t)//2 for s,t in stock)
            for b in range(2-emits):
                for exit_stock in range(2-emits-b):
                    R=exit_stock+sum((s+1)//2+t for s,t in stock)
                    d=max(0,2*(m+1-b-R))
                    for q in range(1,5):
                        for p in combinations_with_replacement(range(m),q):
                            outputs=[1]*exit_stock+[4]*b
                            for i,(s,t) in enumerate(stock):
                                units=[1]*s+[2]*t+[3]*p.count(i)
                                outputs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                            if len(outputs)<2:
                                assert q<=d or (d==0 and q==1 and not exit_stock)
                                counts[0]+=1
                            elif sum(sorted(outputs)[:2])>10:
                                assert not emits+b+exit_stock and d>=2
                                counts[1]+=1
                            else:
                                counts[2]+=1
    return counts

if __name__=='__main__':
    assert __debug__
    print(verify())
