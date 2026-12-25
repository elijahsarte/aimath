"""OpenAI Codex. Exact cover costs for a seven-vertex partner."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product


def check():
    # Vertex zero meets the central triangle. Each outer site misses one center.
    V=range(7)
    centers=range(1,4)
    adj=[set() for i in V]
    for i in centers:
        for j in V:
            if j not in (i,i+3):
                adj[i].add(j)
                adj[j].add(i)
    for i,j in combinations(range(4,7),2):
        adj[i].add(j)
        adj[j].add(i)
    n,p=16,9
    room=n*p-(n-1)*len(V)-4*(p-1)-1
    assert room==6
    @cache
    def solve(t,word):
        if word[t]:
            return True
        for i,v in enumerate(word):
            if v<2:
                continue
            for j in adj[i]:
                nxt=list(word)
                nxt[i]-=2
                nxt[j]+=1
                if solve(t,tuple(nxt)):
                    return True
        return False
    for mass in (7,p):
        count=0
        for row in combinations_with_replacement(V,mass):
            word=tuple(row.count(i) for i in V)
            for t in V:
                assert solve(t,word)
                count+=1
        print(mass,count)
    costs=[]
    for t in V:
        L=[0 if i==t else 1 if i in adj[t] else 3 for i in V]
        for i in V:
            assert L[i]<3 or adj[i]&adj[t]
        sets=[a|{i} for i,a in enumerate(adj)]+[{i} for i in V]
        prices=[max(0,8*l+12-n) for l in L]+[max(0,4*l+8-n) for l in L]
        # Exhaust all integral selections of positive price, taking all free sets.
        free=set().union(*(s for s,c in zip(sets,prices) if not c))
        pos=[(s,c) for s,c in zip(sets,prices) if c]
        def cost(q):
            return min(sum(x*c for x,(_,c) in zip(weights,pos))
                       for weights in product(range(q+1),repeat=len(pos))
                       if all(sum(x for x,(s,_) in zip(weights,pos) if i in s)>=q
                              for i in set(V)-free))
        costs.append((cost(1),cost(2)))
    print(costs)
    assert costs[0]==(8,12) and all(x<=2*room for _,x in costs)


if __name__=='__main__':
    check()
