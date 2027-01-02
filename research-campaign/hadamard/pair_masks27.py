"""OpenAI Codex. Two simultaneous isolate positive sets on one simple graph."""
from collections import Counter
from functools import lru_cache
from itertools import product


def ordered(g):
    counts=Counter((i,r)for i,r,_ in g)
    groups=sorted(counts,key=counts.get,reverse=True)
    orders=[[],[]]
    sizes=[1,1]
    for p in groups:
        k=int(sizes[0]>sizes[1])
        sizes[k]*=counts[p]+1
        orders[k].append(p)
    return orders[0]+orders[1]


def allocations(groups,a,p,q):
    # z is the number with both signs positive in a group.
    rows=[]
    for (i,r),t,u,v in zip(groups,a,p,q):
        opts=[]
        for z in range(max(0,u+v-t),min(u,v,3)+1):
            opts.append((z,tuple((i,s,r,len(r)//2,len(r)//2)
                                for s,n in enumerate([t-u-v+z,u-z,v-z,z]) for _ in range(n))))
        rows.append(opts)
    for seq in product(*rows):
        if sum(z for z,_ in seq)==3:
            yield tuple(sorted(r for _,vs in seq for r in vs if r[2]))


def accept(v,s):
    return (0<=v[3]-(s&1)<len(v[2]) and 0<=v[4]-(s>>1)<len(v[2]))


def successors(state,x):
    i,s,r,u,v=x
    counts=Counter(state)
    counts[x]-=1
    pools={}
    for y,n in counts.items():
        if n and i in y[2] and y[0] in r and accept(y,s):
            pools.setdefault(y[0],[]).append(y)
    todo=sorted(r,key=lambda j:len(pools.get(j,())))
    updated=[]
    def rec(t,a,b,first):
        if t==len(r):
            yield tuple(sorted(updated+[y for y,n in counts.items()for _ in range(n)]))
            return
        opts=pools.get(todo[t],())
        for k in range(first,len(opts)):
            y=opts[k]
            if not counts[y]:continue
            j,m,h,c,d=y
            na,nb=a-(m&1),b-(m>>1)
            if not (0<=na<len(r)-t and 0<=nb<len(r)-t):continue
            idx=h.index(i)
            z=j,m,h[:idx]+h[idx+1:],c-(s&1),d-(s>>1)
            counts[y]-=1
            if z[2]:updated.append(z)
            yield from rec(t+1,na,nb,k if t+1<len(r) and todo[t]==todo[t+1] else 0)
            if z[2]:updated.pop()
            counts[y]+=1
    return rec(0,u,v,0)


@lru_cache(maxsize=50000)
def feasible(state):
    if not state:return True
    best=None
    for x in set(state):
        bag=set()
        for nxt in successors(state,x):
            bag.add(nxt)
            if best is not None and len(bag)>=len(best):break
        if not bag:return False
        if best is None or len(bag)<len(best):best=bag
    return any(feasible(s) for s in best)


def check():
    from itertools import combinations,combinations_with_replacement
    edges=list(combinations(range(4),2))
    allowed=set()
    for bits in range(64):
        adj=[[]for _ in range(4)]
        for l,(i,j) in enumerate(edges):
            if bits>>l&1:
                adj[i].append(j)
                adj[j].append(i)
        for m in product(range(4),repeat=4):
            if all(sum((m[j]>>k)&1 for j in a)==len(a)//2 for a in adj for k in range(2)):
                allowed.add(tuple(sorted((s,len(a))for a,s in zip(adj,m))))
    count=0
    for profile in combinations_with_replacement(product(range(4),repeat=2),4):
        state=tuple((0,s,(0,)*d,d//2,d//2)for s,d in profile if d)
        assert feasible(state)==(profile in allowed),profile
        count+=1
    return count,len(allowed)

if __name__=='__main__':
    result=check()
    print(result)
    assert result==(3876,60)


def supported(g,a,opts,count):
    groups=ordered(g)
    sizes=Counter((i,r)for i,r,_ in g)
    assert list(a)==[sizes[t]for t in groups]
    @lru_cache(None)
    def match(p,q):
        if sum(max(x+y-n,0)for x,y,n in zip(p,q,a))>3:return False
        if sum(map(min,p,q))<3:return False
        return any(feasible(state)for state in allocations(groups,a,p,q))
    def visit(candidates,t):
        if t<=1:return bool(candidates)
        return any(visit([q for q in candidates[i:] if match(p,q)],t-1)
                   for i,p in enumerate(candidates))
    return visit(opts,count)
