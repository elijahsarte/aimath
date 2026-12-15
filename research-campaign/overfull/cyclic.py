"""Exact assignment for the dense exterior regime. Zero through t-1 are vertices."""
from math import gcd


def extend(m, k):
    t = len(m)
    support = [v for v in range(t) if m[v]]
    labels = support + [v for v in range(t) if not m[v]]
    private = min(len(support), t // gcd(t, 2))
    if k < t or sum(m) > k - t + private:
        return None
    ports = [[] for _ in m]
    free = iter(range(t, k))
    for i, v in enumerate(support):
        if i < private:
            ports[v].append(2*i % t)
        ports[v].extend(next(free) for _ in range(m[v]-len(ports[v])))
    edges = {(u,v): (i+j) % t for i,u in enumerate(labels)
             for j,v in enumerate(labels) if i < j}
    return ports, edges


def partitions(n, parts, cap):
    if not parts:
        if not n:
            yield ()
        return
    for x in range(min(n,cap),-1,-1):
        if x*parts < n:
            break
        for rest in partitions(n-x,parts-1,x):
            yield (x,)+rest


if __name__ == '__main__':
    total = new = 0
    for t in range(3,17):
        for k in range(t,21):
            for c in range(1,k+1):
                for m in partitions(c,t,k-t+1):
                    result = extend(m,k)
                    if result is None:
                        continue
                    ports, edges = result
                    assert tuple(map(len,ports)) == m
                    assert len(set(sum(ports,[]))) == c
                    assert len(edges) == t*(t-1)//2
                    for v in range(t):
                        colors = ports[v]+[a for e,a in edges.items() if v in e]
                        assert len(set(colors)) == len(colors) == m[v]+t-1
                        assert min(colors) >= 0 and max(colors) < k
                    total += 1
                    new += k-c < t-2
    print(total,new)
