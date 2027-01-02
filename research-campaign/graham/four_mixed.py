"""OpenAI Codex. Mixed profile necessary conditions at h=4."""
from itertools import combinations_with_replacement,permutations,product
from collections import Counter

cols=(1,2,4)
special=(1,1,6,6,6)
balanced=(1,1,2,2,3)

def profiles():
    seen=set()
    for r in combinations_with_replacement(range(1,8),5):
        d=[sum(bool(x&j) for x in r) for j in cols]
        if max(d)!=3 or max(x.bit_count() for x in r)==1 or min(x.bit_count() for x in r)!=1:continue
        if r in seen:continue
        for perm in permutations(cols):
            seen.add(tuple(sorted(sum(v for i,v in enumerate(perm) if x>>i&1) for x in r)))
        yield r

def stock(r,j,low=False):
    mix=[x for x in r if x not in cols and not x&j]
    offers={x for x in r if x in cols and x!=j}
    assert all(x==7-j for x in mix)
    rev=min(len(mix),len(offers))
    return sum(bool(x&j) for x in r)+(sum(x in cols and x!=j for x in r)+rev+1-low)//2

def check():
    assert __debug__
    counts=Counter()
    for r in profiles():
        counts['profiles']+=1
        for j in cols:
            if stock(r,j)<3:
                assert r==special and j==1
                counts['initial reverse']+=1
        forced=set()
        for x in set(r):
            s=list(r);s.remove(x)
            if all(stock(s,j)>=3 or (r==special and x==6 and j==1) for j in cols):
                if any(y&x for y in s):forced.add(x)
        left=[]
        # -j indicates any gateway hole to exit j, 0 another
        # unused gateway, positive labels are far hole types.
        for h in combinations_with_replacement((-4,-2,-1,*range(8)),2):
            counts['labels']+=1
            if not forced.issubset(h):continue
            ok=True
            for j in cols:
                if -j in h:continue
                for x in set(r):
                    s=list(r);s.remove(x)
                    if stock(s,j)>=3 and x&j and x not in h:
                        ok=False;break
                    if x in cols and x!=j and stock(s,j,low=True)>=3 and not any(y>0 and y&j for y in h):
                        ok=False;break
                if not ok:break
            if ok:left.append(h)
        if not left:
            counts['immediate']+=1
            continue
        if r==balanced:
            assert left==[(-2,-1)]
            for x in (1,2):
                s=list(r);s.remove(x)
                assert stock(s,1)>=3 and stock(s,2)>=3
            counts['base']+=1
            continue
        assert r.count(1)>=2 and r.count(6)>=2 and 6 in forced
        s=list(r);s.remove(1)
        assert stock(s,2,True)>=3 and stock(s,4,True)>=3
        direct=sum(bool(x&1) for x in s)
        indirect=s.count(6)+s.count(2)
        assert direct+(indirect+1)//2>=3
        for sites in product(range(indirect),repeat=indirect):
            assert direct+sum((m+1)//2 for m in Counter(sites).values())>=3
            counts['final routes']+=1
        counts['reverse']+=1
    assert counts=={'profiles':22,'initial reverse':1,'labels':1452,
                    'immediate':16,'base':1,'reverse':5,'final routes':66}
    print(counts)
if __name__=='__main__':check()
