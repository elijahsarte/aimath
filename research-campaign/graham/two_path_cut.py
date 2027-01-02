"""OpenAI Codex. Two-path exception with a variable four-site cut."""
from collections import Counter
from itertools import combinations

def classify(N):
    # r=0, exits=1,2, gateways=3,4, source=5.
    # Directed distance counts holes strictly before the arrival.
    n=len(N)
    D=[2]*n
    D[5]=0
    for _ in range(n):
        for u in range(n):
            for v in N[u]:
                D[v]=min(D[v],D[u]+int(1<=u<=4))
    def reach(v,allowed):
        seen={v}
        for _ in range(n):
            seen.update(set().union(*(N[x] for x in seen))&allowed)
        return seen
    open_sites=set(range(5,n))
    root=reach(0,open_sites|{0})
    source=reach(5,open_sites)
    if 5 in root:
        assert D[0]==0
        return 'direct'
    if any(N[i]&root for i in (3,4)):
        assert D[0]<=1 and (1+5)//2>=2
        return 'target'
    if any(N[i]&source for i in (1,2)):
        # One bypass pair and one direct pair give two at this exit.
        # The other three pairs give two at the complementary exit.
        assert D[0]<=1 and (1+3)//2==2 and (1+1)//2==1
        return 'opposite'
    assert D[0]==2
    # Exact move increments, both parities at every site.
    def weight(i,k):
        return (1<<D[i])*(k if i<5 else k//2)
    assert weight(5,7)==3<weight(0,1)
    for u in range(n):
        for v in N[u]:
            assert min(weight(u,j+2)-weight(u,j) for j in (0,1))>=max(
                weight(v,j+1)-weight(v,j) for j in (0,1))
    return 'obstruction'

def check(n):
    forced={(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)}
    optional=sorted(set(combinations(range(n),2))-forced)
    stats=Counter()
    for mask in range(1<<len(optional)):
        N=[set() for _ in range(n)]
        for a,b in forced|{e for i,e in enumerate(optional) if mask>>i&1}:
            N[a].add(b)
            N[b].add(a)
        stats[classify(N)]+=1
    return stats

if __name__=='__main__':
    for n in (6,7):
        print(n,check(n))
