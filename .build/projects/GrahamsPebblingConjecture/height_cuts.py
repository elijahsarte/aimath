"""Exact minimum number of vertices with a strictly lower neighbor."""

from collections import Counter, deque
from finite_checks import LEMKE, adjacency


def distances(graph, root):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    if len(dist) != len(graph):
        raise ValueError("Disconnected input")
    return dist


def minimum_active(graph, root, zero, d):
    # Each level has two nodes per vertex for height and neighborhood minimum.
    n = len(graph)
    size = 2*n*d
    start, end = size-2*n+2*root, 2*zero
    arcs = {}
    for i in range(d):
        for v, row in enumerate(graph):
            h = 2*(i*n+v)
            arcs[h, h+1] = 1
            arcs[h+1, h] = n+1
            for u in row:
                arcs[h+1, 2*(i*n+u)] = n+1
            if i:
                arcs[h, h-2*n+1] = n+1
    residual = [{} for _ in range(size)]
    for (u, v), capacity in arcs.items():
        residual[u][v] = capacity
        residual[v].setdefault(u, 0)
    value = 0
    while True:
        parent = {start: start}
        queue = deque([start])
        while queue and end not in parent:
            u = queue.popleft()
            for v, cap in residual[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if end not in parent:
            break
        v = end
        while v != start:
            u = parent[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
        value += 1
        if value > n:
            raise ValueError("Infeasible height")

    # Replay the lower certificate using only original arcs and net flows.
    balance = [0]*size
    for (u, v), cap in arcs.items():
        flow = max(0, cap-residual[u][v])
        if flow > cap:
            raise ValueError("Capacity exceeded")
        balance[u] += flow
        balance[v] -= flow
    balance[start] -= value
    balance[end] += value
    if any(balance):
        raise ValueError("Flow imbalance")
    # Independent matching upper certificate in the original graph.
    h = [sum(2*(i*n+v) in parent for i in range(d)) for v in range(n)]
    if h[root] != d or h[zero] or any(abs(h[v]-h[u]) > 1
            for v, row in enumerate(graph) for u in row):
        raise ValueError("Invalid witness")
    if sum(any(h[u] < h[v] for u in row) for v, row in enumerate(graph)) != value:
        raise ValueError("Cut mismatch")
    return value


def square(i, j):
    a, b = [adjacency(8, ((x-1, y-1) for x, y in LEMKE[k])) for k in (i, j)]
    return tuple(tuple(8*x+v for x in a[u]) + tuple(8*u+y for y in b[v])
                 for u in range(8) for v in range(8))


def census(graph):
    counts = Counter()
    for r in range(len(graph)):
        for z, length in distances(graph, r).items():
            for d in range(1, length+1):
                active = minimum_active(graph, r, z, d)
                if active < 2**d-1:
                    raise ValueError((r, z, d, active))
                counts[d, active] += 1
    return [(d, sum(c for (k, _), c in counts.items() if k == d),
             min(a for k, a in counts if k == d)) for d in sorted({k for k, _ in counts})]


def verify_height_cuts():
    from verify_python import Cache, HERE, SOURCES
    cache = Cache()
    total = 0
    for i in range(3):
        for j in range(i, 3):
            graph = square(i, j)
            if len(graph) != 64 or any(v not in graph[u] for v, row in enumerate(graph) for u in row):
                raise ValueError("Product geometry")
            histogram = Counter(k for r in range(64) for k in distances(graph, r).values())
            if max(histogram) != 6 or sum(histogram.values()) != 4096:
                raise ValueError("Distance coverage")
            expected = [[d, sum(c for k, c in histogram.items() if k >= d), minimum]
                        for d, minimum in enumerate(MINIMA[i, j], 1)]
            result = cache.verify("certificate", f"pebbling/height-cuts/{i}/{j}",
                                  {"first": LEMKE[i], "second": LEMKE[j]},
                                  lambda: [list(row) for row in census(graph)],
                                  validate=lambda rows: rows == expected,
                                  files={"proof": HERE / "height_cuts.py",
                                         "geometry": HERE / "finite_checks.py",
                                         "reduction": SOURCES / "Dyadic.lean"},
                                  assumptions=[], complete=True,
                                  configuration={"mass": 64, "all_heights": True})
            if result != expected:
                raise ValueError("Height coverage")
            total += sum(c for _, c, _ in result)
            print("Height cuts", i, j, result, flush=True)
    print("Verified height cuts", total)


MINIMA = {
    (0, 0): (1, 5, 10, 23, 40, 63),
    (0, 1): (1, 5, 9, 22, 38, 63),
    (0, 2): (1, 5, 10, 23, 40, 63),
    (1, 1): (1, 5, 9, 21, 38, 63),
    (1, 2): (1, 5, 9, 23, 38, 63),
    (2, 2): (1, 5, 11, 23, 41, 63),
}


if __name__ == "__main__":
    verify_height_cuts()
