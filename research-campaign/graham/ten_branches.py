"""OpenAI Codex. Classify the one-transfer equality and the second arrival."""
from itertools import combinations_with_replacement

def check():
    rows=second=0
    for m in range(1,10):
        opts=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for stock in combinations_with_replacement(opts,m):
            R=sum((s+1)//2+t for s,t in stock)
            if R<m+1 or sum((s+t)//2 for s,t in stock)>1:
                continue
            for i in range(m):
                piles=[s+t+int(i==j) for j,(s,t) in enumerate(stock)]
                if sum(x//2 for x in piles)>1:
                    continue
                assert R==m+1 and sorted(piles)==[1]*(m-1)+[3]
                k=piles.index(3)
                assert stock[k][1]>=2-int(i==k)
                for j in range(m):
                    assert sum((x+int(j==l))//2 for l,x in enumerate(piles))>=2
                    if j!=k:
                        assert sum((x+int(j==l)-int(k==l))//2 for l,x in enumerate(piles))>=2
                    second+=1
                rows+=1
    return rows,second

if __name__=='__main__':
    assert __debug__
    print(check())
