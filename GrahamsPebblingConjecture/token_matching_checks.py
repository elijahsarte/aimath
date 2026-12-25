"""Exact inward pebbling via maximum cardinality matching. Standard library only."""

from collections import deque
from itertools import combinations, combinations_with_replacement, product

from exit_quota_checks import replay, route


def maximum_matching(adj):
    """Edmonds' alternating tree search on a simple undirected graph."""
    n = len(adj)
    mate = [-1] * n

    def augment(root):
        parent = [-1] * n
        base = list(range(n))
        outer = {root}
        queue = deque([root])

        def ancestors(v):
            while True:
                v = base[v]
                yield v
                if mate[v] == -1:
                    return
                v = parent[mate[v]]

        def mark(v, other, top, cycle):
            while base[v] != top:
                cycle.update((base[v], base[mate[v]]))
                parent[v] = other
                other = mate[v]
                v = parent[other]

        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if base[v] == base[w] or mate[v] == w:
                    continue
                if w in outer:
                    path = set(ancestors(v))
                    top = next(x for x in ancestors(w) if x in path)
                    cycle = set()
                    mark(v, w, top, cycle)
                    mark(w, v, top, cycle)
                    for i in range(n):
                        if base[i] in cycle:
                            base[i] = top
                            if i not in outer:
                                outer.add(i)
                                queue.append(i)
                elif parent[w] == -1:
                    parent[w] = v
                    if mate[w] == -1:
                        while w != -1:
                            v = parent[w]
                            mate[w], mate[v], w = v, w, mate[v]
                        return
                    outer.add(mate[w])
                    queue.append(mate[w])

    for i in range(n):
        if mate[i] == -1:
            augment(i)
    return mate


def optimal_route(mid, far, exits):
    """Return maximum middle output and a replayable destination per far pair."""
    masks = []
    for x, edge in zip(far, exits, strict=True):
        mask = frozenset(edge)
        if not mask or not mask.issubset(range(len(mid))):
            raise ValueError("each far vertex needs valid middle exits")
        masks.extend([mask] * (x // 2))
    count = len(masks)
    masks.extend(frozenset([i]) for i, x in enumerate(mid) if x % 2)
    adj = [[] for _ in masks]
    for i, j in combinations(range(len(masks)), 2):
        if not masks[i].isdisjoint(masks[j]):
            adj[i].append(j)
            adj[j].append(i)
    mate = maximum_matching(adj)
    schedule = [min(masks[i] & masks[j]) if j >= 0 else min(masks[i])
                for i, j in enumerate(mate[:count])]
    return sum(x // 2 for x in mid) + sum(i < j for i, j in enumerate(mate)), schedule


def check_matching():
    def brute(vertices):
        if not vertices:
            return 0
        i = min(vertices)
        rest = vertices - {i}
        return max([brute(rest)] + [1 + brute(rest - {j}) for j in adj[i] if j in rest])

    edges = list(combinations(range(6), 2))
    for bits in range(1 << len(edges)):
        adj = [[] for _ in range(6)]
        for k, (i, j) in enumerate(edges):
            if bits >> k & 1:
                adj[i].append(j)
                adj[j].append(i)
        mate = maximum_matching(adj)
        assert all(j == -1 or (j in adj[i] and mate[j] == i) for i, j in enumerate(mate))
        assert sum(i < j for i, j in enumerate(mate)) == brute(set(range(6)))


def check_routes():
    masks = [e for d in range(1, 4) for e in combinations(range(3), d)]
    tested = gaps = 0
    for n in range(5):
        for edges in combinations_with_replacement(masks, n):
            far = (2,) * n
            for mid in product((0, 1), repeat=3):
                score, path = optimal_route(mid, far, edges)
                assert replay(mid, far, edges, path) == score
                assert score == max(replay(mid, far, edges, p) for p in product(*edges))
                approx = max(replay(mid, far, edges, p) for p in route(mid, far, edges))
                gaps += approx < score
                tested += 1
    assert optimal_route((2, 3), (7,), ((0, 1),))[0] == 4
    print(tested, "instances,", gaps, "strict improvements over both schedules")


if __name__ == "__main__":
    check_matching()
    check_routes()
