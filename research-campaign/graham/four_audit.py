"""OpenAI Codex. Check labeled profile coverage and a coherent exit example."""
from itertools import product,permutations,combinations
from collections import Counter
from functools import cache
from four_mixed import profiles,cols

def labeled():
    counts=Counter()
    mixed=set()
    for r in profiles():
        for p in permutations(cols):
            mixed.add(tuple(sorted(sum(v for i,v in enumerate(p) if x>>i&1) for x in r)))
    for rows in product(range(1,8),repeat=5):
        n=sum(x in cols for x in rows)
        ds=tuple(sorted((sum(bool(x&j) for x in rows) for j in cols),reverse=True))
        if not n:key='two_gateway'
        elif ds[0]==5:key='universal'
        elif ds[0]==4:key='almost'
        elif n==5:
            key={(3,1,1):'triangle',(3,2,0):'two_columns',(2,2,1):'last_singletons'}[ds]
        elif ds[0]<=2:
            assert ds==(2,2,2) and n==4
            key='balanced'
        else:
            assert tuple(sorted(rows)) in mixed
            key='mixed'
        counts[key]+=1
    print('labeled profiles',counts)
    assert sum(counts.values())==7**5
    assert counts==dict(almost=8220,mixed=4830,universal=2343,two_gateway=1024,
                        balanced=180,last_singletons=90,two_columns=60,triangle=60)

def example():
    r,a,b,c,A,B,C,x,y,z=range(10)
    g=[set() for i in range(10)]
    def add(i,j):
        assert i!=j
        g[i].add(j);g[j].add(i)
    for layer in ((a,b,c),(A,B,C),(x,y,z)):
        for i,j in combinations(layer,2):add(i,j)
    for e in (a,b,c):
        for j in (r,B,C):add(e,j)
    add(A,a)
    add(x,A)
    for v in (y,z):
        for j in (A,B,C):add(v,j)
    exits=g[r]
    gateways=set.union(*(g[i] for i in exits))-exits-{r}
    assert gateways=={A,B,C}
    assert g[x]&gateways=={A} and g[A]&exits=={a}
    assert len(g[x])==3 and g[B]&exits=={a,b,c}
    paths=((x,A,a,r),(x,y,B,b,r),(x,z,C,c,r))
    seen=set()
    for path in paths:
        assert all(j in g[i] for i,j in zip(path,path[1:]))
        assert not seen.intersection(path[1:-1])
        seen.update(path[1:-1])
    equal=((b,c),(B,C),(y,z))
    assert all(g[i]-{j}==g[j]-{i} for i,j in equal)
    def canonical(stock):
        return all(stock[i]<=stock[j] for i,j in equal)
    def configs(n,m):
        if n==1:
            yield (m,)
        else:
            for v in range(m+1):
                for tail in configs(n-1,m-v):yield (v,)+tail
    def test(t):
        dist={t:0}
        for k in range(4):
            for i in list(dist):
                for j in g[i]:dist.setdefault(j,dist[i]+1)
        assert len(dist)==10
        moves=sorted(((i,j) for i in range(10) for j in g[i]),
                     key=lambda p:(dist[p[1]]-dist[p[0]],dist[p[1]]))
        @cache
        def solve(stock):
            if stock[t]:return True
            for i,j in moves:
                if stock[i]<2:continue
                left=list(stock)
                left[i]-=2;left[j]+=1
                if solve(tuple(left)):return True
            return False
        checked=0
        for stock in pool:
            if not stock[t]:
                assert solve(stock),(t,stock)
                checked+=1
        solve.cache_clear()
        return checked
    # All targets are tested for each representative configuration.
    pool=[s for s in configs(10,10) if canonical(s)]
    total=sum(test(t) for t in range(10))
    assert (len(pool),total)==(25102,120978)
    print('representatives',len(pool),'target tests',total)

if __name__=='__main__':
    assert __debug__
    labeled()
    example()
