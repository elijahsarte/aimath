"""Exact finite checks for clique products of graphs of small order."""

from collections import deque
from functools import lru_cache
from math import comb


# One-based edge lists in Pulaj, Wood and Yerger, get_lemke_graph.
# https://github.com/KenanWood/Bilevel-Programming-for-Pebbling-Numbers/blob/af7e35c4829a3b1cd78892152c9ba803b3003bd1/pebbling_number_bilevel.py
LEMKE = (
    ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 1),
     (3, 6), (3, 8), (4, 7), (5, 7), (5, 8), (7, 8)),
    ((1, 2), (1, 6), (2, 3), (2, 6), (3, 4), (3, 7),
     (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)),
    ((1, 2), (1, 6), (2, 3), (3, 4), (3, 7), (3, 5), (4, 5),
     (4, 7), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)),
)


def compositions(total, parts):
    """All ordered nonnegative vectors, once each."""
    if parts == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for tail in compositions(total - head, parts - 1):
            yield (head,) + tail


def adjacency(order, edges):
    rows = [set() for _ in range(order)]
    for u, v in edges:
        if not (0 <= u < order and 0 <= v < order) or u == v or v in rows[u]:
            raise ValueError("Invalid undirected edge")
        rows[u].add(v)
        rows[v].add(u)
    return tuple(tuple(sorted(row)) for row in rows)


def prism(rows):
    n = len(rows)
    return tuple(tuple(i * n + y for y in neighbors) + ((1 - i) * n + x,)
                 for i in range(2) for x, neighbors in enumerate(rows))


def solver(rows, root, demand):
    """Every recursive branch spends one pebble. Distance only orders moves and
    supplies a sound upper bound. All edge directions remain available."""
    n = len(rows)
    dist = [-1] * n
    dist[root] = 0
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in rows[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                queue.append(v)
    if min(dist) < 0:
        raise ValueError("Disconnected input")
    largest = max(dist)
    weight = [1 << (largest - d) for d in dist]
    order = sorted(range(n), key=dist.__getitem__, reverse=True)
    parent = {v: min(rows[v], key=dist.__getitem__) for v in order if v != root}
    arcs = sorted(((u, v) for u in range(n) for v in rows[u]),
                  key=lambda edge: (dist[edge[1]] - dist[edge[0]], dist[edge[1]]))

    @lru_cache(maxsize=120_000)
    def reaches(state):
        if state[root] >= demand:
            return True
        if sum(c * w for c, w in zip(state, weight)) < demand * weight[root]:
            return False
        work = list(state)
        for u in order:
            if u != root:
                sent, work[u] = divmod(work[u], 2)
                work[parent[u]] += sent
        if work[root] >= demand:
            return True
        for u, v in arcs:
            if state[u] >= 2:
                after = list(state)
                after[u] -= 2
                after[v] += 1
                if reaches(tuple(after)):
                    return True
        return False

    return reaches


def rooted_check(edges, root, n=8):
    rows = adjacency(n, ((u - 1, v - 1) for u, v in edges))
    one = solver(rows, root, 1)
    base_count = 0
    for state in compositions(n, n):
        if not one(state):
            raise ValueError(("Base upper bound failed", root, state))
        base_count += 1
    one.cache_clear()

    two = solver(rows, root, 2)
    exceptional = []
    profiles = 0
    for u in compositions(n + 1, n):
        state = tuple(max(0, 2 * a - 1) for a in u)
        if not two(state):
            exceptional.append(state)
        profiles += 1
    two.cache_clear()

    # The first copy is the target layer. Interchanging the two copies
    # covers targets in the other layer. An exceptional donor contains one
    # of the minimal odd profiles above coordinatewise.
    product = solver(prism(rows), root, 1)
    extensions = 0
    for state in exceptional:
        if 2 * (1 + sum(a // 2 for a in state)) <= n:
            raise ValueError(("The exact-size reduction allows two exceptional donors", root, state))
        surplus = 2 * n - sum(state)
        if surplus < 0:
            continue
        count = 0
        for extra in compositions(surplus, 2 * n):
            placement = extra[:n] + tuple(a + b for a, b in zip(state, extra[n:]))
            if not product(placement):
                raise ValueError(("Unsolved prism configuration", root, placement))
            count += 1
        if count != comb(surplus + 2 * n - 1, 2 * n - 1):
            raise ValueError("Incomplete prism extension coverage")
        extensions += count
    product.cache_clear()
    return dict(root=root + 1, base=base_count, profiles=profiles,
                exceptional=exceptional, extensions=extensions)


def validate_root(result, root, n=8):
    if (result["root"] != root + 1 or result["base"] != comb(2 * n - 1, n - 1)
            or result["profiles"] != comb(2 * n, n - 1)):
        raise ValueError("Root or composition coverage mismatch")
    required = 0
    for state in result["exceptional"]:
        if (len(state) != n or any(a < 0 or (a and a % 2 == 0) for a in state)
                or sum((a + 1) // 2 for a in state) != n + 1
                or 2 * (1 + sum(a // 2 for a in state)) <= n):
            raise ValueError("Invalid exceptional profile")
        if sum(state) <= 2 * n:
            required += comb(4 * n - 1 - sum(state), 2 * n - 1)
    if len(set(result["exceptional"])) != len(result["exceptional"]) or result["extensions"] != required:
        raise ValueError("Exception or prism coverage mismatch")
    return True
