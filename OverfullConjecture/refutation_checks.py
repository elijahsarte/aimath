"""Minimum split depth with capacity-two leaves for small quota systems."""
from collections import Counter
from functools import cache

from overlap_checks import double_pack


def antichains(start, stop, family=()):
    """Enumerate increasing incomparable masks, each family exactly once."""
    yield family
    for m in range(start, stop):
        if all(m & s != s for s in family):
            yield from antichains(m + 1, stop, family + (m,))


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


@cache
def refute(family, budget):
    """Return (depth, leaf witnesses, branches) or None if feasible."""
    witnesses = double_pack(family)
    if len(witnesses) > 2 * budget:
        return 0, witnesses, ()
    best = None
    for pivot in family:
        children = []
        for bit in bits(pivot):
            child = refute(tuple(m for m in family if not m & bit), budget - 1)
            if child is None:
                # One successful extension already hits the entire family.
                return None
            children.append((bit, child))
        depth = 1 + max(child[0] for _, child in children)
        if best is None or depth < best[0]:
            best = depth, (), tuple(children)
            if depth == 1:
                break
    return best


def replay(family, budget, tree):
    depth, witnesses, branches = tree
    if witnesses:
        assert depth == 0 and not branches and len(witnesses) > 2 * budget
        assert all(m in family for m in witnesses)
        loads = Counter(bit for m in witnesses for bit in bits(m))
        assert max(loads.values()) <= 2
        return
    assert budget > 0 and branches
    pivot = sum(bit for bit, _ in branches)
    assert pivot in family and list(bits(pivot)) == [bit for bit, _ in branches]
    assert depth == 1 + max(child[0] for _, child in branches)
    for bit, child in branches:
        replay(tuple(m for m in family if not m & bit), budget - 1, child)


def census(n):
    counts = Counter()
    deep = set()
    for family in antichains(1, 1 << n):
        size = min(b.bit_count() for b in range(1 << n)
                   if all(b & m for m in family))
        assert refute(family, size) is None
        if size:
            tree = refute(family, size - 1)
            assert tree is not None
            replay(family, size - 1, tree)
            counts[tree[0]] += 1
            if tree[0] >= 2:
                deep.add(family)
    return dict(sorted(counts.items())), deep


if __name__ == '__main__':
    counts, deep = census(5)
    assert counts == {0: 6851, 1: 726, 2: 2}
    assert deep == {tuple(m for m in range(1, 32) if m.bit_count() == r)
                    for r in (2, 3)}
    print("Five-row families by minimum split depth", counts)
