"""Iterate rounded deletion inequalities on all labelled six-vertex graphs."""
from collections import Counter
from functools import cache
from itertools import combinations

from star_blocks_checks import bits, bounds


@cache
def layers(vertices, edges):
    """Best bounds by deletion depth, allowing disjoint sums at every depth."""
    n = vertices.bit_count()
    base = bounds(vertices, edges)[1]
    scores = [base] * 4
    if n <= 3:
        return tuple(scores)

    def child(s):
        return layers(s, tuple(e for e in edges if e & s == e))

    deleted = [child(vertices ^ u) for u in bits(vertices)]
    for depth in range(1, len(scores)):
        total = sum(row[depth - 1] for row in deleted)
        scores[depth] = max(base, (total + n - 2) // (n - 1))

    right = vertices ^ (vertices & -vertices)
    s = right
    while s:
        t = vertices ^ s
        if min(s.bit_count(), t.bit_count()) >= 2:
            for depth, (a, b) in enumerate(zip(child(s), child(t))):
                scores[depth] = max(scores[depth], a + b)
        s = (s - 1) & right
    return tuple(scores)


def run():
    pairs = tuple(a | b for a, b in combinations(bits(63), 2))
    covers = sorted(range(64), key=int.bit_count)
    stats = Counter()
    for mask in range(1 << len(pairs)):
        edges = tuple(e for i, e in enumerate(pairs) if mask >> i & 1)
        exact = next(s.bit_count() for s in covers if all(s & e for e in edges))
        scores = layers(63, edges)
        assert tuple(sorted(scores)) == scores and scores[-1] <= exact
        depth = scores.index(exact) if exact in scores else None
        stats[depth] += 1
        if depth == 2:
            assert sorted(sum(bool(u & e) for e in edges) for u in bits(63)) == [0] + [4] * 5
        if depth == 3:
            assert edges == pairs
    assert stats == {0: 31069, 1: 1692, 2: 6, 3: 1}
    print(stats)


if __name__ == "__main__":
    run()
