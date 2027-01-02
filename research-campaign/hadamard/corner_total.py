"""OpenAI Codex. Couple projected column signatures across all five positions."""
from corner_stubs import attain,patterns,projected,viable,groups,Counter,inputs
from functools import lru_cache

@lru_cache(None)
def wide(x):
    assert 0<=x<9**4
    return sum((x//9**h%9)*41**h for h in range(4))

def joined(v,lo,hi,target):
    bins=[]
    for a,b,z in v:
        available=attain(lo,hi,a,b)
        values=tuple(wide(x) for x in z if x in available)
        if not values:return False
        bins.append(values)
    bins.sort(key=len)
    low=sum(x[0]for x in bins)
    high=sum(x[-1]for x in bins)
    if not low<=target<=high:return False
    seen={u+v for u in bins[2] for v in bins[3]}
    return any(target-a-b-c in seen for a in bins[0]for b in bins[1]for c in bins[4])

def valid(exc,o,w,A,leaf,h,lo,hi):
    target=2*wide(sum(lo))+3*wide(sum(hi))
    for T,variants in patterns(exc,o,w,A).items():
        if not viable(*projected(exc,len(lo),A,leaf,h),T):continue
        if any(joined(v,lo,hi,target)for v in variants):return True
    return False

def records():
    data=list(inputs(30))
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        n=o.count(1)
        K=data[i][1]
        letters=tuple(sorted(set(labels[:5]),key=lambda j:(K[j][3],K[j][1])))
        assert tuple((K[j][3]-1,K[j][1])for j in letters)==tuple(dict.fromkeys(exc))
        values=[sum(9**letters.index(k)for k in r if k in letters)for r in row[5:]]
        lo=tuple(sorted(values[:n]))
        hi=tuple(sorted(values[n:]))
        h=sum(q.count(labels[5])for q in row[5:5+n])
        yield i,exc,o,dual,graphs,leaf,h,lo,hi

def run():
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        hist[i,'before']+=int(bool(dual))
        hist[i,'after']+=int(any(valid(exc,o,w,A,leaf,h,lo,hi)for A in graphs for w in dual))
    print(hist)

if __name__=='__main__':run()
