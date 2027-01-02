"""OpenAI Codex. Check all insertion slack counts for short missing cycles."""
from itertools import combinations,product
from collections import Counter

def audit():
    stats=Counter()
    for n in range(12,33,2):
        k=n-1
        for m in range(3,k+1):
            if k-m in (1,2):continue
            holes=set()
            for cycle in (list(range(m)),list(range(m,k))):
                for i,u in enumerate(cycle):
                    holes.add(frozenset((u,cycle[i-1])))
            assert len(holes)==k
            for j in range(1,1+(1 if m==3 else 2)):
                B={0,j}
                A=set(range(n))-B
                D={i:sum(frozenset((i,b)) in holes for b in B) for i in A}
                c=list(D.values()).count(2)
                assert all(sum(frozenset((i,b)) in holes and D[i]==1 for i in A)<=1 for b in B)
                ordinary=[i for i in sorted(A,key=lambda i:(-D[i],i)) if i!=k]
                edges=[(i,u) for i,u in combinations(ordinary,2) if frozenset((i,u)) not in holes]
                edges.extend((u,k) if D[u]==2 else (k,u) for u in ordinary)
                free={u:k-(0 if u==k else 2) for u in A}
                for v,u in edges:
                    # Each additional leaf accounts for its own joining edge
                    # unless its free count vanishes.
                    zero=sum(x==0 for x in free.values())
                    assert free[u]-zero>(0 if v==k else 2)
                    free[u]-=1
                    free[v]-=1
                    stats['edges']+=1
                assert all(free[i]==2-D[i] for i in A)
                stats['patterns']+=1
                stats['double']+=int(c==2)
    for m in range(3,11):
        for row in product(range(3),repeat=m):
            if any(row[i]==row[i-d] for i in range(m) for d in (1,2)):continue
            assert m%3==0 and all(row[i]==row[i-3] for i in range(m))
            stats['periodic']+=1
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
