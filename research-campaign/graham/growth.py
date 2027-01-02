"""OpenAI Codex. Exact local terminal-branch checks with repeated destinations."""
from itertools import combinations_with_replacement, combinations, product

def branches():
    counts=[0,0,0]
    for m in range(1,6):
        states=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for stock in combinations_with_replacement(states,m):
            R=sum((s+1)//2+t for s,t in stock)
            direct=sum((s+t)//2 for s,t in stock)
            for b in range(2-direct):
                for c in range(2-b-direct):
                    # c is initial exit stock, b a frozen block.
                    d=max(0,2*(m+1-R-c-b))
                    for q in range(1,5):
                        for dest in combinations_with_replacement(range(m),q):
                            piles=[s+t+dest.count(i) for i,(s,t) in enumerate(stock)]
                            if b+c+sum(u//2 for u in piles)>=2:
                                continue
                            counts[0]+=1
                            if 2*q<=d:
                                continue
                            assert b==c==0 and sorted(piles)==[1]*(m-1)+[3]
                            for i in dest:
                                for j in range(m):
                                    if i==j:
                                        continue
                                    assert sum((p+int(k==j)-int(k==i))//2 for k,p in enumerate(piles))>=2
                                    counts[1]+=1
                            if q>d:
                                assert q==1 and d==0 and R==m+1
                                emitter=piles.index(3)
                                assert stock[emitter][1]>=1
                                counts[2]+=1
    return counts

def votes():
    rows=0
    for n in range(1,6):
        for offers in product(range(n),repeat=4):
            for removed in range(16):
                counts=[sum(f==i and not (removed>>j&1) for j,f in enumerate(offers))
                        for i in range(n)]
                points=sum(min(2,t) for t in counts)
                # Any two surviving routes give two points even at one exit.
                assert points>=min(2,4-removed.bit_count())
                rows+=1
    return rows

if __name__=='__main__':
    assert __debug__
    print(branches(),votes())
