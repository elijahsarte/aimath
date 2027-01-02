"""Exact independent check of DenseFan on all connected labelled graphs through five vertices."""
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def connected(adj, mask):
    seen = mask & -mask
    while True:
        old = seen
        for v in bits(old):
            seen |= adj[v] & mask
        if old == seen:
            return seen == mask


def paths(adj, x, r, allowed):
    if adj[x] & r:
        yield x
    for y in bits(adj[x] & allowed & ~x):
        for rest in paths(adj, y, r, allowed ^ x):
            yield x | rest


def verify(n):
    full = (1 << n) - 1
    edges = list(combinations(bits(full), 2))
    graphs = supports = pairs = 0
    for code in range(1 << len(edges)):
        adj = {x: 0 for x in bits(full)}
        for i, (x, y) in enumerate(edges):
            if code >> i & 1:
                adj[x] |= y
                adj[y] |= x
        if not connected(adj, full):
            continue
        graphs += 1
        k = min((n - s.bit_count() for s in range(1, full)
                 if not connected(adj, s)), default=n - 1)
        for s in range(1, full + 1):
            if s.bit_count() + k <= n:
                continue
            for r in bits(full):
                supports += 1
                routes = {x: list(paths(adj, x, r, s & ~r)) for x in bits(s & ~r)}
                if not all(routes.values()):
                    raise ValueError((code, s, r))
                if r & s:
                    continue
                for x, px in routes.items():
                    for y, py in routes.items():
                        pairs += 1
                        if not any(a & b == x & y for a in px for b in py):
                            raise ValueError((code, s, r, x, y))
    return graphs, supports, pairs


if __name__ == "__main__":
    for order in range(2, 6):
        print(order, verify(order))
