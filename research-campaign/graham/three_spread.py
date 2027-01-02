"""OpenAI Codex. Check live-offer classifications and reverse choices."""
from itertools import combinations_with_replacement,permutations,product
from collections import Counter

def classify(row):
    # A,B,Z bits 1,2,4. One singleton can be placed on the doubled side.
    for a,b in ((1,2),(2,1)):
        for x,y,z in permutations(row):
            if not(x&a and y&a and z&b):continue
            if x==a:return 'singleton'
            if x==y==a+4:return 'two AZ'
            if x&3==3 and y==a+4 and z==b+4:return 'AB'
    raise AssertionError(row)

def verify():
    counts=Counter()
    for row in combinations_with_replacement((1,2,3,5,6,7),3):
        if any(all(x&b for x in row) for b in (1,2)):continue
        counts[classify(row)]+=1
    assert counts=={"singleton":14,"two AZ":4,"AB":2}
    print(counts)
    for rx,sx,ry,sy in product(range(4),repeat=4):
        if rx==sx or ry==sy:continue
        assert rx!=sy or (sy==rx and ry!=sy)
    for n,direct in ((3,1),(5,0),(2,2)):
        for relays in product(range(n),repeat=n):
            receipts=sum((j+1)//2 for j in Counter(relays).values())
            assert (receipts+direct+1)//2>=2

if __name__=='__main__':
    assert __debug__
    verify()
