"""OpenAI Codex. Check delivery budgets including one-choice transfers."""
from itertools import combinations_with_replacement,product

def replay():
    tests=0
    for m in range(1,8):
        states=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for stock in combinations_with_replacement(states,m):
            emits=sum((s+t)//2 for s,t in stock)
            a=sum(s==0 for s,t in stock)
            R=sum((s+1)//2+t for s,t in stock)
            for b in range(2-emits):
                for occupied in range(2-emits-b):
                    d=max(0,2*(m+1-b-R-occupied))
                    h=5+2+(d+1)//2+a
                    for q in range(1,5):
                        for p in combinations_with_replacement(range(m),q):
                            pairs=[1]*occupied+[4]*b
                            for i,(s,t) in enumerate(stock):
                                units=[1]*s+[2]*t+[3]*p.count(i)
                                pairs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                            if len(pairs)>=2:
                                assert sum(sorted(pairs)[:2])<=h+2
                            else:
                                assert 2*q<=d+2
                                if 2*q>d:
                                    for j,f in enumerate(p):
                                        for g in range(m):
                                            if g==f:
                                                continue
                                            new=p[:j]+(g,)+p[j+1:]
                                            assert occupied+b+sum((s+t+new.count(i))//2
                                                for i,(s,t) in enumerate(stock))>=2
                            tests+=1
    return tests

if __name__=='__main__':
    assert __debug__
    print(replay())
