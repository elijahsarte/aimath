"""OpenAI Codex. Exhaust representative-vacancy incidence and reserve prices."""
from itertools import product, combinations_with_replacement

def check():
    masks=prices=0
    for n,m in product(range(1,5),repeat=2):
        for rows in product(range(1<<m),repeat=n):
            spare={}
            used=set()
            for x,row in enumerate(rows):
                for y in range(m):
                    if row>>y&1 and y not in spare:
                        used.add(x)
                        spare[y]=x
                        break
            assert len(used)==len(spare)<=m
            for x,row in enumerate(rows):
                if x not in used:
                    assert all(y in spare for y in range(m) if row>>y&1)
            masks+=1
    # A reserve costs three. Other post-receipt units cost at most two.
    for m in range(1,6):
        for stock in combinations_with_replacement(((),(1,),(2,),(3,),(1,2),(2,2),
                                                    (1,2,2),(2,2,2),(1,1,1)),m):
            if (3,) not in stock:
                continue
            direct=sum(len(s)//2 for s in stock)
            if direct>1:
                continue
            for q in range(1,5):
                for destinations in combinations_with_replacement(range(m),q):
                    pairs=[]
                    for i,s in enumerate(stock):
                        units=s+(3,)*destinations.count(i)
                        pairs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                    if len(pairs)>=2:
                        assert sum(sorted(pairs)[:2])<=(10 if direct else 12)
                        prices+=1
    return masks,prices

if __name__=='__main__':
    assert __debug__
    print(check())
