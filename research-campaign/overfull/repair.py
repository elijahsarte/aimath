"""One alternating path in an exterior with a single uncolored port."""
from intervals import consecutive
from cyclic import partitions


def complete(m, k):
    t = len(m)
    if sum(m) != k:
        raise ValueError(m)
    for x in range(t):
        if not m[x]:
            continue
        reduced = tuple(a-(i==x) for i,a in enumerate(m))
        first = consecutive(reduced,k)
        if first is None:
            continue
        ports, edges = first
        free, = set(range(k))-set(sum(ports,[]))
        missing = set(range(k))-set(ports[x])-{c for e,c in edges.items() if x in e}
        for other in sorted(missing):
            component = {x}
            while True:
                old = len(component)
                for e,c in edges.items():
                    if c in (free,other) and component.intersection(e):
                        component.update(e)
                if old==len(component):
                    break
            if other != free and any(other in ports[i] for i in component):
                continue
            for e,c in edges.items():
                if e[0] in component and c in (free,other):
                    edges[e] = free+other-c
            ports[x].append(free)
            return ports,edges
    return None


def verify(t,k,m,result):
    ports, edges = result
    assert tuple(map(len,ports)) == m
    assert sorted(sum(ports,[])) == list(range(k))
    assert set(edges)=={(x,y) for x in range(t) for y in range(x+1,t)}
    for v in range(t):
        colors = ports[v]+[c for e,c in edges.items() if v in e]
        assert len(set(colors)) == t-1+m[v]
        assert 0 <= min(colors) and max(colors)<k


if __name__ == '__main__':
    good = 0
    bad = []
    for t in range(3,17):
        for k in range(t+1,21):
            for m in partitions(k,t,k-t):
                result = complete(m,k)
                if result is None:
                    assert m[2] == 0 and 1+m[0]+m[1] > k
                    bad.append((t,k,m))
                    continue
                verify(t,k,m,result)
                good += 1
    assert (good,len(bad)) == (12755,204)
    print(good, "constructed,",len(bad),"overfull triples")
