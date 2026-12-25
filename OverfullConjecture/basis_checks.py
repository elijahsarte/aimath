"""Minimum simultaneous quota bases. Run directly for the labeled census."""
from collections import Counter
from functools import cache
from itertools import combinations

from quota_checks import matchings, reduce_rows


def minimal_masks(failures):
    """Smaller missed sets suffice for both hitting and disjoint packing."""
    minimal = []
    for mask in sorted(set(failures) - {0}, key=lambda m: (m.bit_count(), m)):
        if not any(m & mask == m for m in minimal):
            minimal.append(mask)

    return tuple(minimal)


def separated(failures):
    """Return a maximum family of pairwise disjoint nonempty missed sets."""
    @cache
    def pack(todo):
        if not todo:
            return ()
        first, *rest = todo
        take = (first,) + pack(tuple(m for m in rest if not m & first))
        if first.bit_count() == 1 or len(take) == len(todo):
            return take
        return max(take, pack(tuple(rest)), key=len)

    return pack(minimal_masks(failures))


def minimum_basis(failures):
    """Each nonempty bit mask is the set of rows missed by one matching."""
    @cache
    def solve(todo):
        if not todo:
            return 0
        choices = todo[0]
        candidates = []
        while choices:
            bit = choices & -choices
            choices ^= bit
            candidates.append(bit | solve(tuple(m for m in todo if not m & bit)))
        return min(candidates, key=int.bit_count)

    return solve(minimal_masks(failures))


def census(n):
    stats = Counter()
    pairs = [(u, v, (1 << u) | (1 << v)) for u, v in combinations(range(n), 2)]
    universe = (1 << n) - 1
    inside = [sum(1 << i for i, (_, _, e) in enumerate(pairs) if e & s == e)
              for s in range(1 << n)]
    for graph in range(1 << len(pairs)):
        k = max((graph & ~inside[universe ^ (1 << v)]).bit_count() for v in range(n))
        if 3*k <= n:
            continue
        rows = {}
        for s, internal in enumerate(inside):
            half = s.bit_count() // 2
            q = (graph & internal).bit_count() - (k-1)*half
            if q > half:
                break
            if q > 0:
                rows[s] = q
        else:
            edges = [p for i, p in enumerate(pairs) if graph >> i & 1]
            failures = set()
            for matching in matchings(edges):
                failures.add(sum(1 << i for i, (s, q) in enumerate(rows.items())
                                 if sum(e & s == e for e in matching) < q))
            assert 0 in failures
            failures.remove(0)
            basis = minimum_basis(failures)
            size = basis.bit_count()
            witnesses = separated(failures)
            used = 0
            for mask in witnesses:
                assert mask in failures and not used & mask
                used |= mask
            assert len(witnesses) <= size
            stats['separated'] += len(witnesses)
            stats['gap_graphs'] += len(witnesses) < size
            stats['nontrivial_certificates'] += (
                len(witnesses) == size and any(m.bit_count() > 1 for m in witnesses))
            # Independent exhaustive oracle. A mask is insufficient iff it
            # lies in the downward closure of a bad matching's passed rows.
            full = (1 << len(rows)) - 1
            insufficient = {full ^ m for m in failures}
            for mask in range(full, 0, -1):
                if mask in insufficient:
                    bits = mask
                    while bits:
                        bit = bits & -bits
                        insufficient.add(mask ^ bit)
                        bits ^= bit
            assert basis <= full and basis not in insufficient
            assert min(m.bit_count() for m in range(full+1) if m not in insufficient) == size
            removed = {s for s, _, _ in reduce_rows(n, edges, rows)}
            greedy = sum(1 << i for i, s in enumerate(rows) if s not in removed)
            assert greedy not in insufficient
            stats['graphs'] += 1
            stats['rows'] += len(rows)
            stats['priced'] += greedy.bit_count()
            stats['minimum'] += size
            stats['strict'] += greedy.bit_count() > size
            stats['max_basis'] = max(stats['max_basis'], size)
            stats['max_gap'] = max(stats['max_gap'], greedy.bit_count() - size)
            mandatory = sum(m for m in failures if m.bit_count() == 1)
            assert mandatory & basis == mandatory
            stats['unsafe_parallel'] += mandatory in insufficient
    return dict(stats)


if __name__ == '__main__':
    # Three unit rows, each credited by its own edge of a three-edge star.
    triangle = {0b111, 0b110, 0b101, 0b011}
    assert len(separated(triangle)) == 1
    assert minimum_basis(triangle).bit_count() == 2
    # Taking the first minimal mask greedily would lose a witness here.
    assert len(separated({3, 5, 10, 15})) == 2
    for order in (5, 6):
        result = census(order)
        print(order, result, flush=True)
        assert result['gap_graphs'] == 0
        assert result['nontrivial_certificates'] == result['unsafe_parallel']
        assert (result['graphs'], result['minimum'], result['unsafe_parallel']) == {
            5: (925, 1005, 80), 6: (30304, 28706, 296)
        }[order]
