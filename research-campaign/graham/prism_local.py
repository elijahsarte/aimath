"""OpenAI Codex. Strict local-selection witness with 44 vertices."""
from itertools import combinations
from collections import Counter

def audit():
    r=0
    exits=set(range(1,8))
    G=8
    A=list(range(9,16))
    Y=list(range(16,23))
    idx=range(7)
    X=dict(zip(combinations(idx,2),range(23,44),strict=True))
    V=set(range(44))
    adj={v:set() for v in V}
    def edge(i,j):
        assert i!=j
        adj[i].add(j);adj[j].add(i)
    for layer in (exits|{G}|set(A),Y,X.values()):
        for i,j in combinations(layer,2):edge(i,j)
    for e in exits:edge(e,r)
    for i in idx:
        edge(Y[i],A[i]);edge(Y[i],G)
    for (i,j),v in X.items():
        for u in (Y[i],Y[j],G):edge(u,v)
    gateways=set.union(*(adj[e] for e in exits))-exits-{r}
    far=V-gateways-exits-{r}
    assert adj[r]==exits and gateways==set(A)|{G}
    assert adj[G]==V-{r,G}
    assert {v for v in far if len(adj[v]&gateways)==1}==set(X.values())
    for (i,j),x in X.items():
        opts={(y,g) for y in adj[x]&far for g in adj[y]&gateways-{G}}
        assert opts=={(Y[i],A[i]),(Y[j],A[j])}
    counts=Counter()
    # Every proper subset is contained in one of these maximal subsets.
    for i,j in X:
        choices=dict(zip((A[k] for k in idx if k!=j),range(2,8),strict=True))
        choices[G]=1
        choices[A[j]]=choices[A[i]]
        for (u,v),x in X.items():
            if (u,v)==(i,j):continue
            used=set()
            for prefix in ((x,G),(x,Y[u],A[u]),(x,Y[v],A[v])):
                path=prefix+(choices[prefix[-1]],r)
                assert all(b in adj[a] for a,b in zip(path,path[1:]))
                assert used.isdisjoint(path[1:-1])
                used.update(path[1:-1])
            counts['packed']+=1
    assert len(gateways)>len(exits)
    # Seven pairwise disjoint links at each of the two clique boundaries.
    for links in (list(zip(A,Y)),[(Y[i],X[tuple(sorted((i,(i+1)%7)))]) for i in idx]):
        assert len(set().union(*links))==14
        assert all(j in adj[i] for i,j in links)
        counts['links']+=len(links)
    for a in range(5):
        assert a//2+4-a>=2
        counts['pairs']+=1
    return counts

if __name__=='__main__':
    assert __debug__
    result=audit()
    assert result==dict(packed=420,links=14,pairs=5)
    print(result)
