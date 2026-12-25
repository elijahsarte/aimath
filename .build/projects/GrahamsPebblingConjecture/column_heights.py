"""Parity obstructions on products with an unrestricted first factor."""
from finite_checks import LEMKE, adjacency
from height_cuts import distances
from nine_checks import representatives


def profiles(graph, diameter):
    values = []
    def visit(v):
        if v == len(graph):
            if min(values) == 0:
                yield tuple(values)
            return
        prior = [values[u] for u in graph[v] if u < v]
        for m in range(max([0]+[u-1 for u in prior]), min([diameter]+[u+1 for u in prior])+1):
            values.append(m)
            yield from visit(v+1)
            values.pop()
    yield from visit(0)


def check_columns(graph):
    n = len(graph)
    ds = [distances(graph, t) for t in range(n)]
    diameter = max(max(row.values()) for row in ds)
    count = cases = 0
    minima = [1 << (2*diameter+2)]*(2*diameter)
    for m in profiles(graph, diameter):
        count += 1
        active = sum(any(m[u] < m[v] for u in row) for v, row in enumerate(graph))
        if active >= n:
            raise ValueError("Minimum missing")
        for t, dist in enumerate(ds):
            shifts = [dist[v]+m[v] for v in range(n)]
            for d in range(1, 2*diameter+1):
                cases += 1
                total = active + sum((1 << (d-s))-1 for s in shifts if s < d)
                if total < (1 << d)-1:
                    raise ValueError((m, t, d, total))
                minima[d-1] = min(minima[d-1], total)
    return count, cases, minima


def verify_columns():
    groups = [(8, i, edges) for i, edges in enumerate(LEMKE)]
    groups.extend((9, i, edges) for i, (edges, _) in representatives().items())
    if len(groups) != 22:
        raise ValueError("Representative coverage")
    count = total = 0
    for n, i, edges in groups:
        graph = adjacency(n, ((u-1, v-1) for u, v in edges))
        profiles_count, cases, minima = check_columns(graph)
        if len(minima) != 6 or cases != profiles_count * 6 * n:
            raise ValueError("Height range")
        print(n, i, profiles_count, cases, minima, flush=True)
        count += profiles_count
        total += cases
    if (count, total) != (23496, 1259346):
        raise ValueError("Incomplete column coverage")
    print("Column profiles and cases", count, total)


if __name__ == "__main__":
    verify_columns()
