"""OpenAI Codex. Generate strict witnesses independently from the cut side."""
from itertools import combinations
from collections import Counter,defaultdict
from functools import cache
from fourteen_orbits import core,incidence,low_catalog
from five_ledger import DS,ROWS

@cache
def fill(deg):
    if not deg:return ((),)
    if min(deg)<0 or max(deg)>=len(deg) or sum(deg)%2:return ()
    out=[]
    for subset in combinations(range(1,len(deg)),deg[0]):
        rem=tuple(deg[i]-int(i in subset) for i in range(1,len(deg)))
        for rest in fill(rem):
            out.append(tuple((0,j) for j in subset)+tuple((u+1,v+1) for u,v in rest))
    return tuple(out)

def completions(deg,left,budget):
    right=tuple(i for i in range(len(deg)) if i not in left)
    pairs=[(i,j) for i in left for j in right]
    for k in range(sum(deg[i] for i in left)%2,budget+1,2):
        for cross in combinations(pairs,k):
            d=list(deg)
            for i,j in cross:
                d[i]-=1
                d[j]-=1
            if min(d)<0:continue
            for l in fill(tuple(d[i] for i in left)):
                for r in fill(tuple(d[i] for i in right)):
                    edges=cross+tuple((left[i],left[j]) for i,j in l)+tuple((right[i],right[j]) for i,j in r)
                    yield k,tuple(sorted(tuple(sorted(e)) for e in edges))

def audit(index,low):
    r=len(DS)
    n=14-r
    dem=tuple(x-y for x,y in zip(DS,core.degrees(r,low)))
    seeds=set(incidence(DS,n,dem))
    found=defaultdict(list)
    for mask in range(1<<r):
        # mask denotes the low vertices in the complement of the witness.
        defect=sum(5-x for i,x in enumerate(DS) if not mask>>i&1)
        cut=sum((mask>>i ^ mask>>j)&1 for i,j in low)
        # 5 |A| - defect - cut >= 5(|A|-1)+2.
        budget=3-defect-cut
        if budget<0:continue
        for seed in seeds:
            base=sum(min((m&mask).bit_count(),(m&~mask).bit_count()) for m in seed)
            if base>budget:continue
            deg=tuple(5-m.bit_count() for m in seed)
            def choose(i,left,cap):
                if cap<0 or len(left)+mask.bit_count()>7:return
                if i==n:
                    b=len(left)+mask.bit_count()
                    if b%2!=1:return
                    for k,edges in completions(deg,left,cap):
                        crossing=3-defect-cap+k
                        assert defect+crossing<=3 and (defect+crossing)%2==1
                        found[seed,edges].append((14-b,defect,crossing))
                    return
                m=seed[i]
                choose(i+1,left+(i,),cap-(m&~mask).bit_count())
                choose(i+1,left,cap-(m&mask).bit_count())
            choose(0,(),budget)
    assert len(found)==ROWS[index][4],(index,len(found))
    print(index,len(seeds),len(found),Counter(tuple(sorted(x)) for x in found.values()),flush=True)
    return found

if __name__=='__main__':
    assert __debug__
    tally=Counter()
    for i,(low,_) in enumerate(low_catalog(DS,14)):
        assert all(x and y for x,y in low)
        found=audit(i,low)
        tally.update(tuple(sorted(w)) for w in found.values())
    assert tally=={((7,3,0),(7,3,0)):15,((7,2,1),):143}
    print('total',tally)
