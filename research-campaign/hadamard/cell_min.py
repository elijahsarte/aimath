"""OpenAI Codex. Minimize the cell recursion count over adaptive pivot choices."""
from functools import cache
from collections import Counter
from completion28 import size,branches
from fixed30 import groups
from fixed_orbits import candidates
from price_shift import inputs,contents,json,options

def first(c,i):
    return (c[i],)+c[:i]+c[i+1:]

@cache
def best(c):
    if not c:return 1,0
    costs=[]
    for i,cell in enumerate(c):
        if i and cell==c[i-1]:continue
        child=Counter(more for picks,more in branches(first(c,i)))
        costs.append((sum(t*best(more)[0] for more,t in child.items()),i))
    return min(costs)

def collect(idx,frequencies=False):
    r,K,b,vs=list(inputs(30))[idx]
    labels=[i for i,a in enumerate(K) for _ in range(a[0])]
    counts=Counter()
    lists=0
    for i,L,rows in json.loads(contents(30)):
        if i!=idx or not tuple(options(r,K,vs,L,30)):continue
        for row in rows:
            lists+=1
            seen=set()
            for f,d,key in candidates(labels,row):
                if key in seen:continue
                seen.add(key)
                counts[groups(f,d)[0]]+=1
    old=sum(t*size(c) for c,t in counts.items())
    print('initial',idx,lists,len(counts),sum(counts.values()),old,flush=True)
    new=sum(t*best(c)[0] for c,t in counts.items())
    assert all(best(c)[0]<=size(c) for c in counts)
    print('optimized',idx,new,best.cache_info(),flush=True)
    if idx==14:
        assert (lists,len(counts),sum(counts.values()),old,new)==(3871,407,7312,42181655863,42181638271)
    if idx==9:
        assert (lists,len(counts),sum(counts.values()),old,new)==(16540,397,26359,38711044816,38711039080)
    if frequencies:return counts
    return lists,old,new

if __name__=='__main__':
    assert __debug__
    for idx in (14,9):collect(idx)
