"""Explicit integral detachment for triangular-star quotients."""
from itertools import combinations
from collections import Counter


def split(k, r, stubs, loops):
    # Each ordinary group has r stubs. The apex can have fewer.
    edges = {}
    while r:
        groups = [v for v,colors in stubs.items() if len(colors)==r]
        slots = groups + [None]*(r-1)
        owner = {}
        def assign(i,seen):
            v = slots[i]
            for c in sorted(loops if v is None else stubs[v]):
                if c in seen:
                    continue
                seen.add(c)
                if c not in owner or assign(owner[c],seen):
                    owner[c] = i
                    return True
            return False
        for i in range(len(slots)):
            assert assign(i,set())
        before = Counter(c for colors in stubs.values() for c in colors)
        required = {c for c in range(k) if before[c]+2*loops[c]==r}
        if 0 not in groups:
            slots.append(0)
        used = {i:c for c,i in owner.items()}
        def cover(c,seen):
            for i,v in enumerate(slots):
                if i in seen or c not in (loops if v is None else stubs[v]):
                    continue
                seen.add(i)
                if i not in used or used[i] not in required or cover(used[i],seen):
                    used[i] = c
                    return True
            return False
        for c in sorted(required):
            if c not in used.values():
                assert cover(c,set())
        owner = {c:i for i,c in used.items()}
        assert len(owner)==len(used)
        stubs[-r] = set()
        for c,i in owner.items():
            v = slots[i]
            if v is None:
                loops[c] -= 1
                if not loops[c]:
                    del loops[c]
                stubs[-r].add(c)
            else:
                stubs[v].remove(c)
                edges[v,-r] = c
        r -= 1
        assert sum(loops.values()) == r*(r-1)//2
        count = Counter(c for colors in stubs.values() for c in colors)
        assert all(count[c]+2*loops[c] <= r for c in range(k))
    assert not any(stubs.values())
    return edges


def complete(k,m,r):
    # Core K_a, plus a port star, then r interchangeable zero vertices.
    a = len(m)
    palette = set(range(k))
    free = {v:palette.copy() for v in range(a+1)}
    edges = []
    for v,x in enumerate(m,1):
        for _ in range(x):
            c = min(free[0]&free[v])
            edges.append((0,v,c))
            free[0].remove(c)
            free[v].remove(c)
    for u,v in combinations(range(1,a+1),2):
        c = min(free[u]&free[v])
        edges.append((u,v,c))
        free[u].remove(c)
        free[v].remove(c)
    stubs = {v:set(sorted(free[v])[:r]) for v in range(1,a+1)}
    stubs[0] = set(sorted(free[0])[:min(r,len(free[0]))])
    count = Counter(c for colors in stubs.values() for c in colors)
    loops = Counter()
    left = r*(r-1)//2
    for c in range(k):
        take = min(left,(r-count[c])//2)
        if take:
            loops[c] = take
            left -= take
    assert left == 0
    edges.extend((u,v,c) for (u,v),c in split(k,r,stubs,loops).items())
    seen = set()
    pairs = Counter()
    for u,v,c in edges:
        assert u!=v and 0<=c<k
        for w in (u,v):
            assert (w,c) not in seen
            seen.add((w,c))
        pairs[tuple(sorted((u,v)))] += 1
    assert sum(pairs[v,0] for v in range(-r,0)) == min(r,k-sum(m))
    for u,v in combinations(range(-r,a+1),2):
        expected = (m[v-1] if u==0 else int(pairs[u,v]>0)) if 0 in (u,v) else 1
        assert pairs[u,v] == expected


if __name__=='__main__':
    for q in range(2,11):
        k = (q+1)*(q+2)
        a = q+2
        complete(k,[q+1]*a,k-q-a)
        complete(k+1,[q+1]*a,k+1-q-a)
    print('18 full exterior coloring certificates')
