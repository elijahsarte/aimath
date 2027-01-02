"""OpenAI Codex. Reconcile the final quintic census and classify disconnected exceptions."""
from cycle_census import remaining, census, low_catalog, core, degrees
from quintic_r82_checks import incidence, ordered_count
from math import factorial, prod
from collections import Counter
from profile_closure import check
from functools import cache
from math import comb
from seven_low import masks

# Historical replay totals. A census check alone does not check colorings.
rows = {
    '222': (51087240,48442,0),
    '233': (134114216,764932,0),
    '2344': (23507442,1514349,0),
    '244': (173258934,1003624,1),
    '3334': (127164060,6380759,0),
    '334': (660577426,7026909,490),
    '3444': (419253821,29887601,70),
    '44444': (330360920,32459050,97),
    '4444444': (10438090,1204415,0),
}

@cache
def splits(ds,low):
    return tuple(possible(ds,low))

def possible(ds,low):
    # Component of size six is unique. Every major has a major neighbor
    # and every low vertex has a major neighbor, so no component is smaller.
    r=len(ds)
    for mask in range(1<<r):
        defect=sum(5-d for i,d in enumerate(ds) if mask>>i&1)
        # The seven-side must be strict overfull.
        if defect<sum(5-d for d in ds)-3 or defect%2:
            continue
        if any((mask>>u^mask>>v)&1 for u,v in low):
            continue
        yield mask

def disconnected(ds,low,seed):
    total=0
    for mask in splits(ds,low):
        if any(m&mask and m&~mask for m in seed):
            continue
        left=[5-m.bit_count() for m in seed if m&mask]
        right=[5-m.bit_count() for m in seed if m&~mask]
        z=seed.count(0)
        k=6-mask.bit_count()-len(left)
        if 0<=k<=z:
            total+=comb(z,k)*core.degree_count(tuple(sorted(left+[5]*k)))*core.degree_count(tuple(sorted(right+[5]*(z-k))))
    return total

def audit(ds):
    r=len(ds)
    n=13-r
    graphs=orbits=disc=0
    for low,_ in low_catalog(ds,13):
        dem=tuple(d-h for d,h in zip(ds,degrees(r,low)))
        labels,count=census(ds,low)
        ordered=weighted=0
        for seed in (masks(dem) if r==7 else set(incidence(ds,n,dem))):
            m=factorial(n)//prod(factorial(x) for x in Counter(seed).values())
            g=core.degree_count(tuple(sorted(5-x.bit_count() for x in seed)))
            ordered+=m
            weighted+=m*g
            graphs+=g
            disc+=disconnected(ds,low,seed)
        assert weighted==labels
        if r<7:
            assert ordered==ordered_count(ds,n,dem)
        orbits+=count
    return graphs,orbits,disc

if __name__=='__main__':
    assert __debug__
    check()
    assert remaining()==[tuple(map(int,k)) for k in rows]
    total=78687196
    bad=separate=0
    for k,(g,r,b) in rows.items():
        x,y,z=audit(tuple(map(int,k)))
        assert (x,y)==(g,r) and z<=b
        print(k,x,y,z,b-z,flush=True)
        total+=x
        bad+=b
        separate+=z
    print('TOTAL',total,total-bad,bad,separate,bad-separate)
