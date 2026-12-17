"""OpenAI Codex. Exhaustive rooted price screens for small prisms."""
from functools import lru_cache
from itertools import product, combinations
from math import comb
from collections import Counter


def compositions(n, m):
    if n == 1:
        yield (m,)
    else:
        for i in range(m+1):
            for tail in compositions(n-1,m-i):
                yield (i,)+tail


def audit(adj, p, fast=False):
    n = len(adj)

    @lru_cache(None)
    def price(c):
        # Minimum number of original pebbles needed for one root pebble.
        if c[0]:
            return 1
        best = 2*p+1
        for i,v in enumerate(c):
            if v < 2:
                continue
            for j in adj[i]:
                a = list(c)
                a[i] -= 2
                a[j] += 1
                best = min(best,1+price(tuple(a)))
        return best

    def halves(c):
        return tuple(v//2 for v in c)

    def add(c,d):
        return tuple(x+y for x,y in zip(c,d))

    def double(c):
        return any(price(a) <= sum(a) and price(d) <= sum(d)
                   for a in product(*(range(v+1) for v in c))
                   for d in [tuple(x-y for x,y in zip(c,a))] if sum(a) <= sum(d))

    assert all(price(c) <= p for c in compositions(n,p))
    assert any(price(c) > p-1 for c in compositions(n,p-1))
    def candidates():
        if not fast:
            for c in compositions(2*n-2,2*p):
                yield (0,)+c[:n-1], (0,)+c[n-1:]
            return
        # 2|F| = 2p + |T| - odd(B). In failure |F| < p.
        for m in range(max(0,p-(n-1)//2),p):
            for a in compositions(n-1,m):
                f = (0,)+a
                if price(f) <= m:
                    continue
                for size in range(n-2*(p-m)):
                    for raw in compositions(n-1,size):
                        if any(x>y for x,y in zip(raw,a)):
                            continue
                        for odd in combinations(range(n-1),2*(p-m)+size):
                            b = tuple(2*(y-x)+(i in odd) for i,(x,y) in enumerate(zip(raw,a)))
                            yield (0,)+raw,(0,)+b

    counts = Counter()
    examples = {}
    for t,b in candidates():
        f = add(t,halves(b))
        if price(f) <= sum(f):
            key = 'forward'
        else:
            back = add(b,halves(t))
            assert price(b) <= p-sum(t)
            if price(back) <= sum(back)-p:
                key = 'price'
            elif double(back):
                key = 'double'
            else:
                key = 'unresolved'
        counts[key] += 1
        examples.setdefault(key,(t,b))
    total = comb(2*p+2*n-3,2*n-3)
    if fast:
        assert not counts['forward']
        counts['forward'] = total-sum(counts.values())
    assert sum(counts.values()) == total
    print(n,p,dict(counts),examples.get('unresolved'),flush=True)
    return counts


if __name__ == '__main__':
    for n,p in ((4,4),(5,5),(6,8),(7,11)):
        adj = [((i-1)%n,(i+1)%n) for i in range(n)]
        row = audit(adj,p,True)
        if n <= 5:
            assert row == audit(adj,p)
