"""Port assignment using missing consecutive labels, one color of slack."""
from cyclic import partitions, extend
from phantom import phantom


def consecutive(m, k):
    t, width = len(m), max(m)
    if not width or width > k-t or sum(m) >= k:
        return None
    mod = t+width
    last = m.index(width)
    labels, ports = {}, [[] for _ in m]
    current, spare = width, mod
    for v, count in enumerate(m):
        if not count or v == last:
            continue
        take = min(count, mod-1-current)
        if take:
            labels[v] = current
            ports[v] = list(range(current,current+take))
            current += take
        ports[v].extend(range(spare,spare+count-take))
        spare += count-take
    labels[last] = mod-1
    ports[last] = [mod-1]+list(range(width-1))
    free = iter(sorted(set(range(width,mod))-set(labels.values())))
    for i in range(t):
        if i not in labels:
            labels[i] = next(free)
    return ports, {(i,j): (labels[i]+labels[j]) % mod
                   for i in range(t) for j in range(i+1,t)}


if __name__ == '__main__':
    total = fresh = 0
    for t in range(3,17):
        for k in range(t+1,21):
            for c in range(1,k):
                for m in partitions(c,t,k-t):
                    ports, edges = consecutive(m,k)
                    assert tuple(map(len,ports)) == m
                    assert len(set(sum(ports,[]))) == c
                    assert len(edges) == t*(t-1)//2
                    for v in range(t):
                        colors = ports[v]+[color for e,color in edges.items() if v in e]
                        assert len(set(colors)) == t-1+m[v]
                        assert min(colors) >= 0 and max(colors) < k
                    total += 1
                    fresh += extend(m,k) is None and phantom(m,k) is None
    print(total, fresh)
