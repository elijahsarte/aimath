"""OpenAI Codex. Root distances after bounded vertex deletions."""
from itertools import combinations
from collections import Counter


def example(short,long):
    # Cliques A and B, matched in short positions. Independent relay
    # vertices connect all of A to all of B by two-edge paths.
    n = short+long
    a = set(range(1,n+1))
    b = set(range(n+1,2*n+1))
    c = set(range(2*n+1,2*n+1+long))
    adj = [set() for _ in range(2*n+long+2)]
    for i in a:
        adj[i] = (a-{i})|{0}|c
        if i <= short:
            adj[i].add(i+n)
    for i in b:
        adj[i] = (b-{i})|{len(adj)-1}|c
        if i <= n+short:
            adj[i].add(i-n)
    adj[0],adj[-1] = a,b
    for i in c:
        adj[i] = a|b
    assert all(i in adj[j] for i,row in enumerate(adj) for j in row)
    return adj


def check(adj,gap):
    total = Counter()
    for k in range(5-gap):
        for remove in combinations(range(1,len(adj)),k):
            visited = {0}|set(remove)
            frontier = {0}
            depth = 0
            while len(visited)<len(adj):
                frontier = set.union(*(adj[i] for i in frontier))-visited
                assert frontier
                depth += 1
                visited.update(frontier)
            assert depth <= max(3,k+2+gap)
            total[k,depth]+=1
    print(len(adj),gap,sum(total.values()),dict(total))


if __name__ == '__main__':
    check(example(2,3),0)
    check(example(2,2),1)
