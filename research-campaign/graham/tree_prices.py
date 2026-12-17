"""OpenAI Codex. Rooted tree price bounds and equality constructions."""
from functools import lru_cache
from prism_prices import compositions


def rooted(n):
    levels = [[] for _ in range(n+1)]
    def forest(size, start):
        if not size:
            yield ()
        for m in range(1,size+1):
            for tree in levels[m]:
                if tree >= start:
                    for rest in forest(size-m,tree):
                        yield (tree,)+rest
    for m in range(1,n+1):
        levels[m] = list(forest(m-1,()))
    return levels[n]


def bound(d, holes):
    k = max(0,d-holes)
    return 2**d-2**(k+1)+k+2


def audit(tree):
    adj = []
    def build(t,parent=-1):
        i = len(adj)
        adj.append([])
        if parent >= 0:
            adj[i].append(parent)
            adj[parent].append(i)
        return max((1+build(child,i) for child in t), default=0)
    d = build(tree)
    n = len(adj)
    @lru_cache(None)
    def price(c):
        if c[0]:
            return 1
        best = 100
        for i,x in enumerate(c):
            if x >= 2:
                for j in adj[i]:
                    a = list(c)
                    a[i] -= 2
                    a[j] += 1
                    best = min(best,1+price(tuple(a)))
        return best
    count = solved = tight = 0
    for size in range(10):
        for raw in compositions(n-1,size):
            c = (0,)+raw
            m = price(c)
            count += 1
            if m <= size:
                solved += 1
                assert m <= bound(d,c.count(0))
                tight += m == bound(d,c.count(0))
    return count,solved,tight


def extremal(d,n,s):
    # d-edge path from root plus n-d-1 additional leaves at root.
    k = max(0,d+s-n)
    path = [0]*(d-1-k)+[1]*k+[2**d-2**(k+1)+2]
    assert 0 <= s-k-1 <= n-d-1
    assert sum(path) == bound(d,n-s)
    assert sum(x*2**i for i,x in enumerate(reversed(path))) == 2**d


if __name__ == '__main__':
    for n,number in zip(range(2,7),(1,2,4,9,20)):
        shapes = rooted(n)
        assert len(shapes) == number == len(set(shapes))
        print(n,number,*map(sum,zip(*(audit(t) for t in shapes))))
    cases = 0
    for n in range(2,51):
        for d in range(1,n):
            for s in range(1,n):
                extremal(d,n,s)
                cases += 1
    print(cases,'equality profiles')
