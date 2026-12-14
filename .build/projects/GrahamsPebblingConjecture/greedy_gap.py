"""Exactly 64 pebbles requiring one lateral move at every original square root."""

from collections import Counter
from height_cuts import distances, square


def witness(graph, ds, r):
    d = ds[r]
    for a in sorted(d, key=lambda v: -d[v]):
        k = d[a]
        if k < 2:
            continue
        interval = {v for v in d if ds[a][v]+d[v] == k}
        if (1 << k) - len(interval) < 2:
            continue
        for x in graph[a]:
            if d[x] != k:
                continue
            for y in graph[x]:
                if d[y] != k-1 or y in interval:
                    continue
                for z in graph[y]:
                    if z in interval and d[z] == k-2:
                        return a, x, y, z, interval
    raise ValueError(("No detour", r))


def check_root(graph, ds, r):
    d = ds[r]
    a, x, y, z, interval = witness(graph, ds, r)
    k = d[a]
    c = [0]*64
    c[a] = (1 << k)-2
    sites = [x, y] + sorted(set(d)-interval-{x, y})
    for v in sites[:64-c[a]]:
        c[v] += 1
    initial = c.copy()
    if sum(c) != 64 or c[r]:
        raise ValueError("Invalid initial stock")
    weight = [(1 << (k-d[v])) if v in interval else 0 for v in range(64)]
    if sum(w*q for w, q in zip(weight, c)) >= weight[r]:
        raise ValueError("Weight obstruction missing")
    for v, row in enumerate(graph):
        if not weight[v] and c[v] > 1:
            raise ValueError("External pair")
        for u in row:
            if weight[v] and d[u] < d[v] and not 0 < weight[u] <= 2*weight[v]:
                raise ValueError("Forward closure")

    moves = []
    def send(u, v, number):
        if v not in graph[u] or number < 0 or c[u] < 2*number:
            raise ValueError(("Illegal route", u, v, number))
        if number:
            moves.append((u, v, number))
            c[u] -= 2*number
            c[v] += number

    send(a, x, 1)
    send(x, y, 1)
    send(y, z, 1)
    middle = next(v for v in graph[a] if z in graph[v])
    packets = (1 << d[z])-1
    send(a, middle, 2*packets)
    send(middle, z, packets)
    while z != r:
        u = next(v for v in graph[z] if d[v]+1 == d[z])
        send(z, u, 1 << d[u])
        z = u
    if not c[r] or sum(n for u, v, n in moves if d[v] >= d[u]) != 1:
        raise ValueError("Detour count")
    return k, [(i, q) for i, q in enumerate(initial) if q], moves


def verify_detours():
    graph = square(0, 0)
    ds = [distances(graph, v) for v in range(64)]
    rows = [check_root(graph, ds, r) for r in range(64)]
    histogram = Counter(row[0] for row in rows)
    if histogram != {3: 1, 4: 36, 5: 27}:
        raise ValueError("Donor depth coverage")
    print("Single lateral move by donor depth", histogram)
    return rows


def detour_declarations():
    return "\n".join(f"example : Pebbling.lemkePlanAccepts {r} {stock} {moves} = true := by decide"
                     for r, (_, stock, moves) in enumerate(verify_detours()))+"\n"


if __name__ == "__main__":
    verify_detours()
