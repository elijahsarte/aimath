"""OpenAI Codex. Allow an unassigned gateway hole to serve any packed route."""
from four_mixed import profiles,stock,cols,Counter,combinations_with_replacement,product,special,balanced
def crossing():
    count=0
    for R in product(range(4),repeat=4):
        if R[0]==R[1] or R[2]==R[3]:continue
        for H in product(range(4),repeat=4):
            if H[0]==H[1] or H[2]==H[3]:continue
            def ways(i,j):
                return [(r,g) for r in R[2*i:2*i+2]
                        for q,g in zip(R,H) if q==r and g in H[j::2]]
            assert any(a!=b and c!=d for i in range(2)
                       for a,c in ways(0,i) for b,d in ways(1,1-i))
            count+=1
    return count

def check():
    assert __debug__
    counts=Counter()
    for r in profiles():
        forced=set()
        direct=[]
        horizontal=[]
        for x in set(r):
            s=list(r);s.remove(x)
            if all(stock(s,j)>=3 or (r==special and x==6 and j==1) for j in cols):
                if any(y&x for y in s):forced.add(x)
            for j in cols:
                if stock(s,j)>=3 and x&j:direct.append((x,j))
                if x in cols and x!=j and stock(s,j,low=True)>=3:horizontal.append((x,j))
        left=[]
        for h in combinations_with_replacement((-7,-4,-2,-1,*range(8)),2):
            counts['labels']+=1
            if not forced.issubset(h):continue
            if any(x not in h and -j not in h for x,j in direct):continue
            def blocks(x,j,m):
                return bool(abs(h[m])&j)
            if any(not any(blocks(x,j,m) for m in (0,1)) for x,j in horizontal):continue
            if any(all((x,j) in horizontal for j in cols if x!=j)
                   and any(not any(blocks(x,j,m) for j in cols if j!=x) for m in (0,1))
                   for x in cols): continue
            left.append(h)
        if left:
            if r==balanced:
                assert left==[(-2,-1)]
            else:
                assert r.count(1)>=2 and r.count(6)>=2 and 6 in forced
                assert all(6 in h for h in left)
                s=list(r);s.remove(1)
                assert stock(s,2,True)>=3 and stock(s,4,True)>=3
                assert sum(bool(x&1) for x in s)+(s.count(6)+s.count(2)+1)//2>=3
        counts[len(left)]+=1
    assert counts=={'labels':1716,0:16,9:2,1:2,2:2}
    pairs=crossing()
    assert pairs==20736
    print(counts,pairs)
if __name__=='__main__':check()
