"""Cyclic coloring with a deleted vertex and disjoint doubling pairs."""
from cyclic import partitions, extend


def matching(t):
    assert t % 2 == 0
    seen = set()
    pairs = []
    for i in range(1, t+1):
        cycle = []
        while i not in seen:
            seen.add(i)
            cycle.append(i)
            i = 2*i % (t+1)
        pairs.extend(zip(cycle[::2], cycle[1::2]))
    return pairs


def phantom(m, k):
    t = len(m)
    if t % 2 or k <= t:
        return None
    heavy = [i for i, count in enumerate(m) if count >= 2]
    vacant = [i for i, count in enumerate(m) if not count]
    assignments = list(zip(heavy, vacant, matching(t)))
    if sum(m) > k-1-len(vacant)+len(assignments):
        return None
    labels = {}
    extra = {}
    for v, w, (a, b) in assignments:
        labels[v], labels[w] = a, b
        extra[v] = b
    left = iter(sorted(set(range(1, t+1))-set(labels.values())))
    for i in range(t):
        if i not in labels:
            labels[i] = next(left)
    unused = iter(range(t+1, k))
    ports = []
    for v, count in enumerate(m):
        colors = [labels[v]] if count else []
        if v in extra:
            colors.append(extra[v])
        colors.extend(next(unused) for _ in range(count-len(colors)))
        ports.append(colors)
    edges = {(v,w): (labels[v]+labels[w]) % (t+1)
             for v in range(t) for w in range(v+1,t)}
    return ports, edges


def verify():
    accepted = new = 0
    for t in range(4,17,2):
        for k in range(t+1,21):
            for c in range(1,k+1):
                for m in partitions(c,t,k-t+1):
                    result = phantom(m,k)
                    if result is None:
                        continue
                    ports, edges = result
                    assert len(edges) == t*(t-1)//2
                    assert tuple(map(len,ports)) == m
                    assert len(set(sum(ports,[]))) == c
                    for i in range(t):
                        colors = ports[i]+[color for e,color in edges.items() if i in e]
                        assert len(set(colors)) == t-1+m[i]
                        assert min(colors) >= 0 and max(colors) < k
                    accepted += 1
                    new += extend(m,k) is None
    print(accepted,new)


if __name__ == '__main__':
    verify()
