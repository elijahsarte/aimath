"""Exact discounted profiles for a path times a graph with a universal root."""

from itertools import combinations, permutations

from discounted_checks import cartesian, levels
from discounted_cut import profile, threshold


def cone_profile(h, graph):
    """Yield (threshold, source, free set) in row-major order, root at zero."""
    n = len(graph)
    if h < 2 or n < 2 or not all(x in graph[0] and 0 in graph[x]
                                  for x in range(1, n)):
        raise ValueError("need at least two rows and a two-way universal root")
    s = min(range(1, n), key=lambda x: len(set(graph[x]) - {x}))
    neighbors = set(graph[s]) - {s}
    degree = len(neighbors)
    offsets = [0 if x == s else 1 if x in neighbors else 2 for x in range(n)]
    source = (h-1)*n+s
    for k in range(1, h+1):
        free = {i*n+x for i in range(h) for x in range(n)
                if i*n+x and h-1-i+offsets[x] >= k}
        assert len(free) == h*n-1-k-degree*(k-1)-(n-1-degree)*max(k-2, 0)
        yield k, source, free


def cones(n, directed):
    edges = list((permutations if directed else combinations)(range(1, n), 2))
    for size in range(len(edges)+1):
        for chosen in combinations(edges, size):
            graph = [list(range(1, n))] + [[0] for _ in range(n-1)]
            for x, y in chosen:
                graph[x].append(y)
                if not directed:
                    graph[y].append(x)
            yield graph


def check(h, graph):
    path = [[j for j in range(h) if abs(i-j) == 1] for i in range(h)]
    grid = cartesian(path, graph)
    expected = list(cone_profile(h, graph))
    actual = list(profile(grid))
    assert [(k, len(f)) for k, _, f in actual] == [
        (k, len(f)) for k, _, f in expected], (h, graph)
    for k, source, free in expected:
        assert source not in free and 0 not in free
        assert levels(grid, source, free)[0] == k
        assert len(threshold(grid, source, k)) == len(free)
    n = len(graph)
    degree = min(map(len, graph[1:]))
    for q in (1, 3):
        assert max(q*2**k+len(f) for k, _, f in actual) == max(
            2*q+h*n-2, 4*q+h*n-3-degree, q*2**h+2*n-3-degree)


if __name__ == '__main__':
    for n, directed in [(4, True), (5, False)]:
        count = 0
        for graph in cones(n, directed):
            for h in (2, 3, 5):
                check(h, graph)
                count += 1
        print(n, directed, count, "profiles passed")
