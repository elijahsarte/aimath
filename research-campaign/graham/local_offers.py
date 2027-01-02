"""OpenAI Codex. Local alternative destination, capacity, and price audit."""
from itertools import combinations,combinations_with_replacement,product

def branches():
    tests=0
    for m in range(2,5):
        states=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for state in combinations_with_replacement(states,m):
            emitted=sum((s+t)//2 for s,t in state)
            R=sum((s+1)//2+t for s,t in state)
            a=sum(s==0 for s,t in state)
            for b in range(2-emitted):
                for occupied in range(2-emitted-b):
                    d=max(0,2*(m+1-b-R-occupied))
                    q=d//2+1
                    if q>5:
                        continue
                    for offers in combinations_with_replacement(list(combinations(range(m),2)),q):
                        limit=9 if occupied else 10 if not a or d<=1 else 12 if d<=3 else 13 if a==1 else 14 if d<=5 else 16
                        for p in product(*offers):
                            costs=[1]*occupied+[4]*b
                            for i,(s,t) in enumerate(state):
                                units=[1]*s+[2]*t+[4]*p.count(i)
                                costs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                            if len(costs)>=2 and sum(sorted(costs)[:2])<=limit:
                                break
                        else:
                            raise AssertionError((state,b,occupied,d,q,offers,limit))
                        tests+=1
    return tests

def relays():
    count=0
    for donors in product(range(5),repeat=3):
        for x,y in product(range(5),repeat=2):
            if x==donors[0] or y==donors[1]:
                continue
            assert any(sum(i!=f for i in donors)>=2 for f in (x,y))
            count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print(branches(),relays())
