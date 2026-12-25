"""Check cyclic clique certificates and compare with deletion on six vertices."""
from collections import Counter
from itertools import combinations

from star_layers_checks import bits, layers


def clique(n, depth):
    """Aggregate equal-size child bounds. Check every load in each cyclic orbit."""
    assert n >= 2 and depth >= 0
    if depth == 0:
        assert n <= 3
        rows = list(combinations(range(n), 2))
        value = 1
    else:
        width = min(n, 1 + (1 << depth))
        value = clique(width, depth - 1)
        rows = [tuple((i + j) % n for j in range(width)) for i in range(n)]
    loads = [0] * n
    for row in rows:
        assert len(set(row)) == len(row)
        for v in row:
            loads[v] += 1
    cap = max(loads)
    total = value * len(rows)
    assert (n - 2) * cap < total <= (n - 1) * cap
    return n - 1


def run():
    for n in range(2, 514):
        depth = max(0, (n - 2).bit_length() - 1)
        assert clique(n, depth) == n - 1
        if depth:
            assert n > 1 + (1 << depth)

    pairs = tuple(a | b for a, b in combinations(bits(63), 2))
    fives = [frozenset(e for e in pairs if not e & u) for u in bits(63)]
    covers = sorted(range(64), key=int.bit_count)
    stats = Counter()
    for mask in range(1 << len(pairs)):
        edges = tuple(e for i, e in enumerate(pairs) if mask >> i & 1)
        exact = next(s.bit_count() for s in covers if all(s & e for e in edges))
        base, one, *_ = layers(63, edges)
        if any(five.issubset(edges) for five in fives):
            one = max(one, clique(5, 1))
        two = clique(6, 2) if edges == pairs else one
        assert base <= one <= two == exact
        stats[(base, one, two).index(exact)] += 1
    assert stats == {0: 31069, 1: 1698, 2: 1}
    print(stats)


if __name__ == "__main__":
    run()
