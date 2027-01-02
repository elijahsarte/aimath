"""OpenAI Codex. Burnside enumeration of the remaining order-14 quintic profiles."""
from cycle_census import profiles,low_catalog,classes,size,fixed,census
from collections import Counter
from math import factorial
from itertools import permutations,product
from functools import cache

@cache
def group_types(ds,edges):
    # Independently enumerate degree-preserving automorphisms by matching
    # vertex signatures, then verifying all edges.
    n=len(ds)
    adj=[set() for _ in ds]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    sig=[(d,tuple(sorted(ds[j] for j in adj[i]))) for i,d in enumerate(ds)]
    blocks=[tuple(i for i in range(n) if sig[i]==s) for s in sorted(set(sig))]
    types=Counter()
    for images in product(*(permutations(b) for b in blocks)):
        p=dict(zip(sum(blocks,()),sum(images,())))
        if any(p[i] not in adj[p[j]] for i,j in edges):
            continue
        unseen=set(range(n))
        cs=[]
        while unseen:
            i=min(unseen)
            j=i
            a=0
            while j in unseen:
                unseen.remove(j)
                a+=1
                j=p[j]
            assert j==i
            cs.append((ds[i],a,ds[i]-len(adj[i])))
        types[tuple(sorted(cs))]+=1
    return types

def count(ds,edges,order):
    n=order-len(ds)
    types=group_types(ds,edges)
    total=labels=0
    for parts in classes(n):
        sites=tuple((b,5,3) for b in parts)
        for low,m in types.items():
            num=fixed(low,sites)
            if len(parts)==n and len(low)==len(ds):
                labels=num
            total+=size(parts)*m*num
    den=factorial(n)*sum(types.values())
    assert total%den==0 and (total>0)==(labels>0)
    return labels,total//den

def profile(ds,n):
    vals=[]
    for edges,_ in low_catalog(ds,n):
        a=count(ds,edges,n)
        if n==13:
            assert a==census(ds,edges)
        vals.append(a)
    return len(vals),sum(x>0 for x,y in vals),sum(x for x,y in vals),sum(y for x,y in vals)

def remaining():
    return [d for d,*_ in profiles(5,14) if d[0]>2 or sum(5-x for x in d)<10]

if __name__=='__main__':
    assert __debug__
    assert profile((3,4,4,4),13)[-1]==29887601
    assert profile((4,)*5,13)[-1]==32459050
    rows=remaining()
    assert len(rows)==20
    results=[]
    for d in rows:
        r=profile(d,14)
        print(''.join(map(str,d)),*r,flush=True)
        results.append(r)
    assert tuple(map(sum,zip(*results)))==(206,95,23786063335934200,1583214998)
    print('TOTAL',*map(sum,zip(*results)))
