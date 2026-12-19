"""OpenAI Codex. Generate 7+7 strict cuts before incidence enumeration."""
from collections import Counter,defaultdict
from itertools import combinations
from fourteen_shores import completions,core,low_catalog
from four_ledger import ROWS as FOUR
from five_ledger import ROWS as FIVE
from six_ledger import ROWS as SIX

def seed_cuts(ds,dem,mask,cap):
    r=len(ds)
    n=14-r
    masks=[m for m in range(1<<r) if all(m.bit_count()<=d-1
           for i,d in enumerate(ds) if m>>i&1)]
    bit=[tuple(m>>i&1 for i in range(r)) for m in masks]
    side=[mask>>i&1 for i in range(r)]
    costs=[[sum(x for i,x in enumerate(bits) if side[i]!=s) for bits in bit]
           for s in (0,1)]
    def step(start,left,b,rem,seed,shore):
        slots=n-len(seed)
        if not slots:
            if not any(left) and not b:yield seed,shore,rem
            return
        if max(left)>slots or sum(left)>3*slots:return
        if sum(max(0,x-(b if side[i] else slots-b)) for i,x in enumerate(left))>rem:return
        for s in (0,1):
            if not (b if s else slots-b):continue
            more=shore+(len(seed),) if s else shore
            for j in range(start,len(masks)):
                cost=costs[s][j]
                if cost>rem:continue
                nxt=tuple(x-y for x,y in zip(left,bit[j]))
                if min(nxt)>=0:
                    yield from step(j,nxt,b-s,rem-cost,seed+(masks[j],),more)
    yield from step(0,dem,7-mask.bit_count(),cap,(),())

def audit(ds,rows):
    tally=Counter()
    for i,(low,_) in enumerate(low_catalog(ds,14)):
        assert all(ds[u]==ds[v]==4 for u,v in low)
        found=defaultdict(list)
        dem=tuple(x-y for x,y in zip(ds,core.degrees(len(ds),low)))
        for mask in range(1<<len(ds)):
            defect=sum(5-x for k,x in enumerate(ds) if not (mask>>k)&1)
            cap=3-defect-sum((mask>>u ^ mask>>v)&1 for u,v in low)
            if cap<0:continue
            for seed,left,rem in seed_cuts(ds,dem,mask,cap):
                deg=tuple(5-m.bit_count() for m in seed)
                for cross,edges in completions(deg,left,rem):
                    cut=3-defect-rem+cross
                    assert cut+defect in (1,3)
                    found[seed,edges].append((defect,cut))
        counts=Counter(tuple(sorted(x)) for x in found.values())
        print(ds,i,len(found),counts,flush=True)
        assert len(found)==rows[i][4]
        tally+=counts
    print('TOTAL',ds,tally,flush=True)
    return tally

if __name__=='__main__':
    assert __debug__
    for code,rows in [('3344',FOUR),('34444',FIVE),('444444',SIX)]:
        actual=audit(tuple(map(int,code)),rows)
        d,b,t={'3344':(2,171,396),'34444':(15,143,0),'444444':(109,219,0)}[code]
        assert actual==Counter({((3,0),(3,0)):d,((2,1),):b,((1,2),):t})
