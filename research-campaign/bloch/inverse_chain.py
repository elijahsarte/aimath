"""OpenAI Codex. Ceiling of the fixed thirty-arc interpolation test."""
import json
from inverse_stationary_gate import CHAIN, FILE, Q, read, rows_from_reflection, replay, s, LEVEL
from unequal_affine_center import interval_passes
from mirrored_shift import comparisons, test


def priced(indices=CHAIN):
    records=json.loads(FILE.read_text())
    grid=rows_from_reflection(range(256))
    data=read('shifted_circle52.json')
    priced=[]
    cache={}
    for i in indices:
        point,ids=grid[i]
        for k in ids:
            if k in cache:
                continue
            if str(k) in records:
                v,m=replay(k,data,records[str(k)])
            else:
                r=data['records'][k]
                assert r['i']==k
                v,m=s.lower(r,data['extra']),Q(r['lambda'])
            cache[k]=v,m
        priced.append((point,[cache[j] for j in ids]))
    return priced


def search(rows):
    floor=[(point,[(Q(v*10**20//1,10**20),m) for v,m in row]) for point,row in rows]
    limits=comparisons(rows)
    n=len(rows)
    signs=[]
    for i in range(n):
        x,y=[limits[j%n][2] for j in (i,i+1)]
        assert x*y>=0 and x+y!=0
        signs.append(1 if x+y>0 else -1)
    rank=list(range(n))
    def propose(target):
        low,high=0,10**12
        while high-low>1:
            z=(low+high)//2
            center=Q(z,10**13)
            failed=next((j for j in rank if not interval_passes(floor,limits,j,target,center)),None)
            if failed is None:
                return center
            rank.remove(failed)
            rank.insert(0,failed)
            if signs[failed]>0:
                low=z
            else:
                high=z
        return None
    lo,hi=448620000000,449000000000
    center=propose(LEVEL)
    assert center is not None
    while hi-lo>1:
        z=(hi+lo)//2
        offset=propose(Q(z,10**12))
        if offset is not None:
            lo=z
            center=offset
        else:
            hi=z
    lower,upper=Q(lo,10**12),Q(hi,10**12)
    assert test(rows,limits,lower,lower,center)
    print('passes',lo,center,flush=True)
    for c in [center+Q(i,10**12) for i in [0,1,10,100,1000,-1,-10,-100,-1000]]:
        print(c,[(i,signs[i]) for i in range(n) if not interval_passes(rows,limits,i,upper,c)],flush=True)


LOW=Q('.448620279150')
HIGH=Q('.448620279151')
CENTER=Q('.0454686015842')


def separation():
    assert __debug__ and LOW+Q(1,10**12)==HIGH
    rows=priced()
    limits=comparisons(rows)
    assert len(rows)==30 and all(m>=0 for _,row in rows for _,m in row)
    assert all(c>Q('.449') and 0<w<1 for c,w,_ in limits)
    assert test(rows,limits,LOW,LOW,CENTER)
    for i,sign in [(8,1),(15,-1)]:
        assert all(sign*limits[j][2]>0 for j in (i,i+1))
        assert not interval_passes(rows,limits,i,HIGH,CENTER)
    print('fixed chain separation',LOW,HIGH,CENTER,flush=True)


if __name__=='__main__':
    separation()
