"""Exact arithmetic certificates for the two blocked-row tests on rooted examples."""
from itertools import combinations


def family(depth, clique_tips, leaves):
    # A path of depth-1 edges, then a clique including its endpoint.
    n = depth + clique_tips + leaves
    graph = [set() for _ in range(n)]
    for i, j in [*zip(range(depth-1), range(1, depth)),
                 *combinations(range(depth-1, depth+clique_tips), 2),
                 *((0, j) for j in range(depth+clique_tips, n))]:
        graph[i].add(j)
        graph[j].add(i)
    dist = list(range(depth)) + [depth]*clique_tips + [1]*leaves
    assert all(any(dist[j]+1 == dist[i] for j in graph[i]) for i in range(1, n))
    return graph, dist


def check(graph, dist, p, odd):
    n = len(graph)
    c, a = 4-2*odd, 1+odd
    threshold, target = a*p, 5*p+odd
    caps = [(a << d)-1 for d in dist]
    closed = [sum(1 << j for j in row | {i}) for i, row in enumerate(graph)]
    last = c*(threshold-1)+4*n-target
    worst, total = 0, 0
    for size in range(min(n, last)+1):
        for subset in combinations(range(n), size):
            mask = sum(1 << i for i in subset)
            cost = sum(x if (s & ~mask).bit_count() <= 1 else min(x, a)
                       for s, x in zip(closed, caps))
            if c*min(threshold-1, cost)+4*n >= target+size:
                raise ValueError((p, odd, subset, cost))
            worst = max(worst, cost)
            total += 1
    # Larger masks satisfy the strict test even at the global cap.
    assert c*(threshold-1)+4*n < target+last+1
    return total, worst


if __name__ == '__main__':
    for depth, tips, leaves in [(5, 5, 1), (6, 13, 2), (6, 14, 2)]:
        graph, dist = family(depth, tips, leaves)
        p = 2**depth+tips-1+leaves
        assert p+min(map(len, graph))+3 < 4*len(graph)
        d = 4*len(graph)-p-2
        cost = sum((1 << x)-1 if len(row) < d else min(1, (1 << x)-1)
                   for x, row in zip(dist, graph))
        assert 4*cost+6*len(graph) <= 5*p
        print(depth, tips, leaves, p, [check(graph, dist, p, o) for o in (0, 1)], flush=True)
