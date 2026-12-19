"""OpenAI Codex. Reuse all complete nonsquare witnesses up to the next split."""
from price_extend import run,positive
from price_bracket import build,c_int,Counter

def next_split(c,floor):
    test=build()
    best=11000000
    visits=Counter()
    def terminal(a,d,edges):
        visits[sum(x!=0 for x in d)]+=1
        return True
    def prune(d,edges,t):
        nonlocal best
        n=len(edges)
        assert sum(d)==2*(30-n) and t==floor
        D=(c_int*23)(*d)
        E=(c_int*(2*n))(*(v for e in edges for v in e))
        def ok(q):
            value=test(D,E,n,q)
            assert value in (-1,0,1)
            return value>0 if value else positive(d,edges,q)
        if not ok(t):return False
        visits['prune']+=1
        if ok(best):return True
        lo,hi=t,best
        while hi-lo>1:
            mid=(hi+lo)//2
            if ok(mid):lo=mid
            else:hi=mid
        assert positive(d,edges,lo) and not positive(d,edges,hi)
        best=lo
        return True
    assert run(c,floor,prune=prune,exhaust=True,tail=terminal)[0]
    print(c,best,visits,flush=True)
    return best,visits

if __name__=='__main__':
    assert __debug__
    for c,floor in [((0,4,3,14),9677000),((1,3,2,15),9708000)]:
        top,stats=next_split(c,floor)
        expected={9677000:(9677015,324,[37289,2799,242,24,3,1]),
                  9708000:(9708098,240,[40392,3074,271,28,4,1])}[floor]
        assert (top,stats.pop("prune"),[stats[i] for i in range(0,12,2)])==expected
        assert set(stats)==set(range(0,12,2))
