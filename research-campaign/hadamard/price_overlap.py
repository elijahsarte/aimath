"""OpenAI Codex. Condition spectral floors on hub adjacency and common neighbors."""
from price_hubs import patterns,test
from collections import defaultdict

def floors(counts):
    groups=defaultdict(list)
    for e in (0,1):
        for p in patterns(counts,4-e):
            groups[e,sum(k for i,j,k in p)].append(p)
    assert sorted(groups)==[(e,r) for e in (0,1) for r in range(5-e)]
    bounds=[]
    for (e,r),cases in sorted(groups.items()):
        lo,hi=9300,12000
        while hi-lo>1:
            mid=(lo+hi)//2
            if all(test(counts,e,p,mid) for p in cases):
                lo=mid
            else:
                hi=mid
        assert all(test(counts,e,p,lo) for p in cases)
        assert any(not test(counts,e,p,hi) for p in cases)
        bounds.append(lo)
    return bounds,sum(map(len,groups.values()))

if __name__=='__main__':
    assert __debug__
    from price_shift import inputs
    from collections import Counter
    records=list(inputs(30))
    for i,counts,expected in [
        (9,(0,4,3,14),([9722,9666,9646,9641,9671,10089,10095,10095,10095],315)),
        (14,(1,3,2,15),([9771,9716,9658,9644,9671,10047,10058,10057,10078],195))]:
        assert Counter(x for x,_ in records[i][0])==Counter(dict(enumerate(counts+(2,))))
        assert floors(counts)==expected
        print(i,expected)
