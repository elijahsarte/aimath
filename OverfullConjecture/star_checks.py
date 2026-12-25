"""Realize miss antichains by odd induced stars with unit demands."""
from collections import Counter

from basis_checks import minimal_masks
from quota_checks import matchings
from refutation_checks import antichains, refute, replay


def realize(n, family):
    # Vertex zero is the centre. Two universal leaves give feasibility.
    labels = (0, 0) + tuple(m for m in family for _ in range(2))
    edges = [(0, v, 1 | (1 << v)) for v in range(1, len(labels) + 1)]
    sets = [1 | sum(1 << v for v, m in enumerate(labels, 1) if not m & (1 << i))
            for i in range(n)]
    assert all(s.bit_count() >= 3 and s.bit_count() % 2 for s in sets)
    failures = [sum(1 << i for i, s in enumerate(sets)
                    if not any(e & s == e for e in matching))
                for matching in matchings(edges)]
    assert failures.count(0) == 2
    assert tuple(sorted(minimal_masks(failures))) == family
    return tuple(sorted(set(failures) - {0}))


def census(n):
    depths = Counter()
    for family in antichains(1, 1 << n):
        if not family:
            continue
        actual = realize(n, family)
        size = n
        for kept in range(1 << n):
            detects = all(kept & m for m in actual)
            assert detects == all(kept & m for m in family)
            if detects:
                size = min(size, kept.bit_count())
        # Retain even the redundant empty-matching pivot during search.
        tree = refute(actual, size - 1)
        replay(actual, size - 1, tree)
        assert tree[0] == refute(family, size - 1)[0]
        depths[tree[0]] += 1
    return dict(sorted(depths.items()))


if __name__ == "__main__":
    counts = census(5)
    assert counts == {0: 6851, 1: 726, 2: 2}
    print("Odd induced stars by minimum split depth", counts)
