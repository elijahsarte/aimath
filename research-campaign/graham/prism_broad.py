"""OpenAI Codex. Broad singleton obstruction and a strict example."""
from collections import Counter
from itertools import combinations_with_replacement,combinations,product

def check():
    stats=Counter()
    for k,num in ((2,4),(3,5)):
        for row in combinations_with_replacement(range(1,1<<k),num):
            count=[sum(bool(x&(1<<i)) for x in row) for i in range(k)]
            if max(count)>2:continue
            assert min(count)>0 and sum(x.bit_count()==1 for x in row)>=4
            if k==2:assert count==[2,2]
            else:assert sorted(count) in ([1,2,2],[2,2,2])
            stats[k]+=1
    r=0
    exits=set(range(1,7))
    G,H,A,B=range(7,11)
    aux=set(range(11,17))
    gates={G,H,A,B}|aux
    index=dict(enumerate((H,A,B,11,12,13,A,A,B,B,H),17))
    relays=set(index)
    X,Y=28,29
    V=set(range(30))
    adj={i:set() for i in V}
    def add(v,w):
        assert v!=w
        adj[v].add(w)
        adj[w].add(v)
    for layer in (exits,gates,relays):
        for v,w in combinations(layer,2):add(v,w)
    for v,w in product(exits,{r,G}|aux):add(v,w)
    for v,w in ((A,1),(B,2),(H,1),(H,2),(X,Y),(X,G),(Y,G)):add(v,w)
    for v,i in index.items():
        add(v,G);add(v,i)
        if i in (H,A):add(v,X)
        if i in (H,B):add(v,Y)
    assert adj[G]==V-{G,r}
    assert set.union(*(adj[v] for v in exits))-exits-{r}==gates
    assert {i for i in V-gates-exits-{r} if len(adj[i]&gates)==1}=={X,Y}
    choices={}
    for v,i in ((X,A),(Y,B)):
        assert len(adj[v]&(relays|{G}))==6
        alternatives={(w,j) for w in adj[v] & (relays|{X,Y}) for j in adj[w]&gates-{G}}
        assert {j for w,j in alternatives}=={H,i}
        choices[v]={(e,h) for e,h,f in product(exits,adj[H]&exits,adj[i]&exits)
                    if len({e,h,f})==3}
        assert len(choices[v])==4
        stats['packing']+=len(choices[v])
    assert not choices[X]&choices[Y]
    for links in (list(zip(sorted(aux),sorted(exits))),list(index.items())[:6]):
        assert len(set().union(*links))==12 and all(v in adj[u] for u,v in links)
        stats['links']+=len(links)
    for a in range(5):
        assert a//2+4-a>=2
        stats['pairs']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(check())
