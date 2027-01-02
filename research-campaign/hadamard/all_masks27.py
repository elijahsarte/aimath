"""OpenAI Codex. Realize all marked isolate columns in the same graph."""
from collections import Counter
from itertools import combinations_with_replacement,product
from functools import lru_cache
from one_four import picks
from pair_masks27 import ordered


@lru_cache(None)
def options(n,sums):
    # Counts of all bit patterns in a single group.
    if not sums:return ((n,),)
    ans=[]
    for prev in options(n,sums[:-1]):
        for marked in picks(prev,sums[-1]):
            ans.append(tuple(a-b for a,b in zip(prev,marked))+tuple(marked))
    return tuple(ans)


def assignments(g,a,profiles):
    groups=ordered(g)
    counts=Counter((i,r)for i,r,_ in g)
    assert tuple(counts[t]for t in groups)==tuple(a)
    s=len(profiles)
    pairs=[(i,j)for i in range(s)for j in range(i)]
    parts=[]
    for (i,r),n,sums in zip(groups,a,zip(*profiles)):
        opts=[]
        for freq in options(n,tuple(sums)):
            entrants=tuple((i,m,r,(len(r)//2,)*s)for m,t in enumerate(freq)for _ in range(t))
            overlap=tuple(sum(t for m,t in enumerate(freq)if m>>j&1 and m>>k&1)for j,k in pairs)
            opts.append((overlap,entrants))
        parts.append(opts)
    parts.sort(key=len)
    def rec(h,left):
        if h==len(parts):
            if not any(left):yield ()
            return
        for overlap,entrants in parts[h]:
            rem=tuple(u-v for u,v in zip(left,overlap))
            if min(rem)<0:continue
            for tail in rec(h+1,rem):
                yield entrants+tail
    yield from rec(0,(3,)*len(pairs))


@lru_cache(maxsize=1024)
def residual(demand,s,n):
    vals=tuple(k-(s>>i&1)for i,k in enumerate(demand))
    return vals if 0<=min(vals) and max(vals)<n else None


def moves(state,x):
    i,s,r,demand=x
    counts=Counter(state)
    counts[x]-=1
    pools={}
    for y,n in counts.items():
        j,m,h,need=y
        if n and i in h and j in r:
            after=residual(need,s,len(h))
            if after is None:continue
            k=h.index(i)
            pools.setdefault(j,[]).append((y,(j,m,h[:k]+h[k+1:],after)))
    todo=sorted(r,key=lambda j:len(pools.get(j,())))
    updated=[]
    def rec(t,want,first):
        if t==len(r):
            yield tuple(sorted(updated+[y for y,n in counts.items()for _ in range(n)]))
            return
        opts=pools.get(todo[t],())
        for k in range(first,len(opts)):
            y,z=opts[k]
            if not counts[y]:continue
            need=residual(want,y[1],len(r)-t)
            if need is None:continue
            counts[y]-=1
            if z[2]:updated.append(z)
            yield from rec(t+1,need,k if t+1<len(r) and todo[t]==todo[t+1] else 0)
            if z[2]:updated.pop()
            counts[y]+=1
    return rec(0,demand,0)


@lru_cache(maxsize=50000)
def feasible(state):
    if not state:return True
    best=None
    for x in set(state):
        bag=set()
        for nxt in moves(state,x):
            bag.add(nxt)
            if best is not None and len(bag)>=len(best):break
        if not bag:return False
        if best is None or len(bag)<len(best):best=bag
    return any(feasible(s) for s in best)


def candidates(g,a,opts,count):
    def compatible(p,q):
        return sum(max(x+y-n,0)for x,y,n in zip(p,q,a))<=3<=sum(map(min,p,q))
    def cliques(v,t):
        if not t:
            yield ()
            return
        for i,p in enumerate(v):
            for tail in cliques([q for q in v[i:] if compatible(p,q)],t-1):
                yield (p,)+tail
    for seq in cliques(opts,count):
        for rows in assignments(g,a,seq):
            if feasible(tuple(sorted(x for x in rows if x[2]))):yield rows


def check():
    from itertools import combinations
    n=4
    edges=list(combinations(range(n),2))
    data=set()
    for bits in range(1<<len(edges)):
        adj=[[]for _ in range(n)]
        for l,(i,j)in enumerate(edges):
            if bits>>l&1:
                adj[i].append(j)
                adj[j].append(i)
        good=[m for m in range(1<<n)if all(sum(m>>j&1 for j in a)==len(a)//2 for a in adj)]
        for cols in product(good,repeat=3):
            data.add(tuple(sorted((sum((m>>i&1)<<l for l,m in enumerate(cols)),len(a))
                                   for i,a in enumerate(adj))))
    count=0
    for profile in combinations_with_replacement(product(range(8),range(4)),n):
        state=tuple((0,s,(0,)*d,(d//2,)*3)for s,d in profile if d)
        assert feasible(state)==(profile in data),profile
        count+=1
    return count,len(data)

if __name__=='__main__':
    result=check()
    print(result)
    assert result==(52360,415)
    # Four sets with pairwise intersection three in a graph of degree two plus isolates.
    g=[(0,(0,0),0)]*8+[(1,(),0)]*2
    witness=next(candidates(g,(8,2),[(4,1)],4))
    for i in range(4):
        assert sum(m>>i&1 for _,m,_,_ in witness)==5
        for j in range(i):
            assert sum((m>>i&1)*(m>>j&1)for _,m,_,_ in witness)==3
