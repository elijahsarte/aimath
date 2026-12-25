"""Polynomial optimization of the discounted stack family, rooted at 0."""

from collections import deque
from itertools import combinations

from discounted_checks import cartesian, graphs, levels


def min_cut(capacity, source, sink):
    """Return flow value and residual source side by augmenting paths."""
    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            x = queue.popleft()
            for y, cap in capacity[x].items():
                if cap and y not in parent:
                    parent[y] = x
                    queue.append(y)
        if sink not in parent:
            return flow, set(parent)
        path = []
        y = sink
        while y != source:
            x = parent[y]
            path.append((x, y))
            y = x
        amount = min(capacity[x][y] for x, y in path)
        flow += amount
        for x, y in path:
            capacity[x][y] -= amount
            capacity[y][x] += amount


def threshold(graph, c, k):
    """Maximize free vertices subject to discounted distance at least k."""
    n = len(graph)
    if not 0 < c < n or k < 1:
        raise ValueError("need a nonroot source and positive threshold")
    capacity = {}
    source, sink = 'source', 'sink'

    def arc(x, y, cost=n):
        capacity.setdefault(x, {})[y] = cost
        capacity.setdefault(y, {}).setdefault(x, 0)

    # (x,i) means level[x] >= i. A gate shares the unit penalty
    # across all successors that force this threshold.
    arc(source, (0, k))
    arc((c, 1), sink)
    for x, row in enumerate(graph):
        for i in range(1, k+1):
            gate = ('gate', x, i)
            if i > 1:
                arc((x, i), (x, i-1))
                arc(gate, (x, i-1))
            for y in row:
                arc((y, i), gate)
            if x not in (0, c):
                arc(gate, (x, i), 1)

    cost, side = min_cut(capacity, source, sink)
    if cost >= n:
        return None
    label = [sum((x, i) in side for i in range(1, k+1)) for x in range(n)]
    free = {x for x in range(1, n) if x != c and
            all(label[y] <= label[x] for y in graph[x])}
    assert label[c] == 0 and label[0] == k
    assert all(label[y] <= label[x]+1 for x, row in enumerate(graph) for y in row)
    assert len(free) == n-2-cost
    return free


def profile(graph):
    """Yield (exponent, source, singleton set) for each feasible exponent."""
    distances = {c: levels(graph, c, set())[0] for c in range(1, len(graph))}
    for k in range(1, max(distances.values(), default=0)+1):
        free, c = max(((threshold(graph, x, k), x)
                       for x, d in distances.items() if d >= k),
                      key=lambda pair: len(pair[0]))
        yield k, c, free


def best(graph, q):
    if q < 1 or len(graph) < 2:
        raise ValueError("need positive quota and at least two vertices")
    k, c, free = max(profile(graph), key=lambda p: q*2**p[0]+len(p[2]))
    board = [int(x in free) for x in range(len(graph))]
    board[c] = q*2**k-1
    return sum(board)+1, tuple(board)


def check(graph):
    tests = 0
    for c in range(1, len(graph)):
        options = sorted(set(range(1, len(graph))) - {c})
        brute = [(levels(graph, c, s)[0], size)
                 for size in range(len(options)+1)
                 for s in combinations(options, size)]
        for k in range(1, max(brute)[0]+2):
            expected = max((size for d, size in brute if d >= k), default=None)
            free = threshold(graph, c, k)
            assert (None if free is None else len(free)) == expected
            assert free is None or levels(graph, c, free)[0] >= k
            tests += 1
    return tests


if __name__ == '__main__':
    for n, directed in [(4, True), (5, False)]:
        print(n, directed, sum(check(g) for g in graphs(n, directed)))
    for leaves in (1, 2, 7, 30):
        star = [list(range(1, leaves+1))] + [[0] for _ in range(leaves)]
        grid = cartesian([[1], [0, 2], [1]], star)
        sizes = [len(s) for _, _, s in profile(grid)]
        assert sizes == [len(grid)-2, len(grid)-4, 2*(leaves-1)]
        print(leaves, sizes, best(grid, 3)[0])

    for rows in range(2, 10):
        path = [[j for j in range(rows) if abs(i-j) == 1] for i in range(rows)]
        for leaves in (1, 2, 3, 6):
            star = [list(range(1, leaves+1))] + [[0] for _ in range(leaves)]
            grid = cartesian(path, star)
            sizes = [len(s) for _, _, s in profile(grid)]
            assert sizes == [len(grid)-2*k-(leaves-1)*max(k-2, 0)
                             for k in range(1, rows+1)], (rows, leaves, sizes)
    print("32 path-star profiles passed")
