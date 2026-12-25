"""Optimal inward routing with two fixed exits per far pile."""

from itertools import combinations, combinations_with_replacement, product

from pooled_star_checks import boards


def route(mid, far, edges):
    """Return root deliveries and the number sent to each first endpoint."""
    assert len(far) == len(edges)
    adj = [[] for _ in mid]
    first = [x // 2 for x in far]
    for i, (a, b) in enumerate(edges):
        assert 0 <= a < len(mid) and 0 <= b < len(mid) and a != b
        if first[i]:
            adj[a].append((b, i))
            adj[b].append((a, i))

    # Start with every pair assigned to its first exit.
    piles = list(mid)
    for (a, _), count in zip(edges, first):
        piles[a] += count

    seen = set()
    optimum = 0
    for root in range(len(mid)):
        if root in seen:
            continue
        seen.add(root)
        order = [root]
        tree = []
        for v in order:
            for w, i in adj[v]:
                if w not in seen:
                    seen.add(w)
                    order.append(w)
                    tree.append((w, i))
        optimum += sum(piles[v] for v in order) // 2
        # Reversing a tree assignment toggles both endpoint parities.
        for child, i in reversed(tree):
            if piles[child] % 2:
                a, b = edges[i]
                first[i] -= 1
                piles[a] -= 1
                piles[b] += 1
    assert sum(x // 2 for x in piles) == optimum
    return optimum, tuple(first)


def replay(mid, far, edges, first):
    piles = list(mid)
    for x, (a, b), k in zip(far, edges, first, strict=True):
        assert 0 <= k <= x // 2
        piles[a] += k
        piles[b] += x // 2 - k
    return sum(x // 2 for x in piles)


def check(mid, far, edges):
    u, first = route(mid, far, edges)
    assert replay(mid, far, edges, first) == u
    choices = product(*(range(x // 2 + 1) for x in far))
    assert u == max(replay(mid, far, edges, c) for c in choices)
    size = len(mid) + len(far) + 1
    assert sum(mid + far) < size + 4*u
    assert sum((x+1)//2 for x in mid + far) <= size + 4*(u//2)


if __name__ == "__main__":
    count = 0
    for h in range(2, 5):
        for f in range(4):
            for edges in combinations_with_replacement(combinations(range(h), 2), f):
                for total in range(9):
                    for board in boards(h+f, total):
                        check(board[:h], board[h:], edges)
                        count += 1
    check((3, 0, 1, 2), (11, 7, 4, 5), ((2, 0), (1, 2), (0, 1), (3, 2)))
    print(count + 1, "boards checked against exhaustive splits")
