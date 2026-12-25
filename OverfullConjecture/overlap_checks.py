"""Exact capacity-two dual certificates for simultaneous quota bases."""
from functools import cache
from itertools import combinations
from random import Random

from basis_checks import minimal_masks, minimum_basis, separated
from quota_checks import matchings


def double_pack(failures):
    """Maximize witness multiplicity subject to two uses per row."""
    masks = minimal_masks(failures)

    @cache
    def solve(i, once, twice):
        if i == len(masks):
            return ()
        m = masks[i]
        skip = solve(i + 1, once, twice)
        if m & twice:
            return skip
        take = (m,) + solve(i, once | m, twice | (once & m))
        return max(take, skip, key=len)

    return solve(0, 0, 0)


def check(failures):
    witnesses = double_pack(failures)
    once = twice = 0
    for m in witnesses:
        assert m and m in failures and not m & twice
        twice |= once & m
        once |= m
    lower = (len(witnesses) + 1) // 2
    upper = minimum_basis(failures)
    assert all(upper & m for m in failures)
    old = len(separated(failures))
    assert 2 * old <= len(witnesses) and lower <= upper.bit_count()
    return old, lower, upper.bit_count()


def branch_bound(family):
    if not family:
        return 0
    pivot = family[0]
    bounds = []
    while pivot:
        bit = pivot & -pivot
        pivot ^= bit
        residual = [m for m in family if not m & bit]
        bounds.append(1 + (len(double_pack(residual)) + 1) // 2)
    return min(bounds)


def exhaustive():
    # All antichains of nonempty subsets of four rows, including the empty family.
    families = {minimal_masks(i+1 for i in range(15) if bits >> i & 1)
                for bits in range(1 << 15)}
    improved = tight = 0
    for family in families:
        old, lower, upper = check(family)
        assert upper == min(b.bit_count() for b in range(16)
                            if all(b & m for m in family))
        improved += lower > old
        assert max(lower, branch_bound(family)) == upper
        tight += lower == upper
    assert (len(families), improved, tight) == (167, 30, 165)
    print('families, improved, tight', len(families), improved, tight)


def graph_failures(n, edges):
    degree = max(sum(e >> v & 1 for _, _, e in edges) for v in range(n))
    if degree * 3 <= n:
        return None
    rows = []
    for s in range(1 << n):
        half = s.bit_count() // 2
        q = sum(e & s == e for _, _, e in edges) - (degree - 1) * half
        if q > half:
            return None
        if q > 0:
            rows.append((s, q))
    failures = {sum(1 << i for i, (s, q) in enumerate(rows)
                    if sum(e & s == e for e in matching) < q)
                for matching in matchings(edges)}
    failures.remove(0)
    return failures


if __name__ == '__main__':
    exhaustive()
    rng = Random(87)
    for n in (7, 8):
        pairs = [(u, v, (1 << u) | (1 << v)) for u, v in combinations(range(n), 2)]
        tested = improved = gaps = 0
        for _ in range(1000):
            edges = rng.sample(pairs, rng.randrange(n, len(pairs)+1))
            failures = graph_failures(n, edges)
            if failures is None:
                continue
            old, lower, upper = check(failures)
            tested += 1
            improved += lower > old
            gaps += lower < upper
        print('order, accepted draws, improved, gaps', n, tested, improved, gaps)
