"""Optimize Discounted.lean certificates on finite graphs rooted at zero."""

from collections import deque
from functools import cache
from itertools import combinations, permutations


def levels(graph, source, free):
    """0-1 shortest paths, capped at the order for unreachable vertices."""
    n = len(graph)
    dist = [n] * n
    dist[source] = 0
    todo = deque([source])
    while todo:
        x = todo.popleft()
        cost = int(x not in free)
        for y in graph[x]:
            if dist[x] + cost < dist[y]:
                dist[y] = dist[x] + cost
                (todo.append if cost else todo.appendleft)(y)
    if dist[0] == n:
        raise ValueError("source cannot reach root")
    assert all(dist[y] <= dist[x] + (x not in free)
               for x, row in enumerate(graph) for y in row)
    return dist


def certificates(graph, q):
    """Yield lower bounds and boards one below them, for positive q."""
    if q < 1:
        raise ValueError("quota must be positive")
    for c in range(1, len(graph)):
        options = set(range(1, len(graph))) - {c}
        for size in range(len(options)+1):
            for subset in combinations(sorted(options), size):
                free = set(subset)
                d = levels(graph, c, free)[0]
                board = [int(x in free) for x in range(len(graph))]
                board[c] = q * 2**d - 1
                yield q * 2**d + size, tuple(board)


def check(graph):
    @cache
    def maximum(a):
        best = a[0]
        for x, row in enumerate(graph):
            if a[x] >= 2:
                for y in row:
                    b = list(a)
                    b[x] -= 2
                    b[y] += 1
                    best = max(best, maximum(tuple(b)))
        return best

    count = 0
    for q in (1, 2):
        for bound, a in certificates(graph, q):
            assert sum(a)+1 == bound and maximum(a) < q, (graph, q, a)
            count += 1
    maximum.cache_clear()
    return count


def graphs(n, directed):
    edges = list((permutations if directed else combinations)(range(n), 2))
    for bits in range(1 << len(edges)):
        graph = [[] for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            if bits >> i & 1:
                graph[x].append(y)
                if not directed:
                    graph[y].append(x)
        reached = {0}
        for _ in range(n-1):
            reached |= {x for x, row in enumerate(graph) if reached.intersection(row)}
        if len(reached) == n:
            yield graph


def cartesian(g, h):
    n = len(h)
    return [[u*n+j for u in row] + [i*n+v for v in col]
            for i, row in enumerate(g) for j, col in enumerate(h)]


if __name__ == "__main__":
    for order, directed in [(3, True), (4, False)]:
        counts = [check(g) for g in graphs(order, directed)]
        print(order, len(counts), sum(counts))

    # P3 times a star rooted at its center.
    path = [[1], [0, 2], [1]]
    for leaves in range(1, 5):
        star = [list(range(1, leaves+1))] + [[0] for _ in range(leaves)]
        grid = cartesian(path, star)
        for q in (1, 2):
            bound, board = max(certificates(grid, q))
            n = len(grid)
            assert bound == max(2*q+n-2, 4*q+n-4, 8*q+2*(leaves-1))
            print(leaves, q, bound, board)
