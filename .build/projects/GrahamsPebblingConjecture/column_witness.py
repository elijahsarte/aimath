"""Exact subset witnesses for the column inequality on diameter-two graphs."""

from itertools import combinations
from column_heights import profiles
from height_cuts import distances


def robust(g):
    for missing in g:
        live = set(g) - {missing}
        seen = {min(live)}
        while True:
            new = seen.union(*(g[v] for v in seen)) & live
            if new == seen:
                break
            seen = new
        if seen != live:
            return False
    return True


def marked_witness(graph, m, t):
    z = m.index(0)
    if m[t] == 0:
        return {t}
    if z in graph[t]:
        return {t, z}
    common = sorted(graph[t] & graph[z])
    x = common[0]
    if not m[x]:
        return {t, x}
    if m[t] == 1:
        return {t, x, z}
    if len(common) >= 2:
        return {t, x, z, common[1]}
    a = min(graph[t]-{x})
    if m[a] <= 1:
        return {t, x, z, a}
    b = min(graph[z]-{x})
    return {t, x, z, a, b}


def verify_witnesses():
    totals = []
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        graphs = tested = 0
        for mask in range(1 << len(pairs)):
            g = {i: set() for i in range(n)}
            for i, (x, y) in enumerate(pairs):
                if mask >> i & 1:
                    g[x].add(y)
                    g[y].add(x)
            if not all(y in g[x] or g[x] & g[y] for x, y in pairs) or not robust(g):
                continue
            graphs += 1
            ds = [distances(g, t) for t in g]
            for m in profiles(g, 2):
                active = sum(any(m[u] < m[v] for u in g[v]) for v in g)
                for t in g:
                    sites = marked_witness(g, m, t)
                    levels = [ds[t][v]+m[v] for v in sites]
                    if len(sites) > active+1 or max(levels) > 3 or sum(8 >> k for k in levels) < 8:
                        raise ValueError((g, m, t, sites))
                    tested += 1
        totals.append((graphs, tested))
    if totals != [(1, 6), (1, 21), (10, 696), (238, 49090)]:
        raise ValueError("Incomplete small graph coverage")
    print(totals)


if __name__ == "__main__":
    verify_witnesses()
