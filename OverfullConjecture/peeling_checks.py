"""Dominant pivot elimination. The atlas census uses NetworkX."""
from collections import Counter
from basis_checks import minimal_masks, minimum_basis, separated
from overlap_checks import graph_failures


def pivots(family):
    for pivot in family:
        common = pivot
        for other in family:
            if other & pivot:
                common &= other
        if common:
            yield pivot, common & -common


def check(failures, stats):
    family = minimal_masks(failures)
    chosen = used = 0
    while family:
        step = next(pivots(family), None)
        if step is None:
            break
        pivot, row = step
        assert not used & pivot and pivot in failures and pivot & row
        chosen |= row
        used |= pivot
        family = tuple(m for m in family if not row & m)
        assert all(not m & used for m in family)
    size = chosen.bit_count()
    completion = chosen | minimum_basis(family)
    assert all(completion & m for m in failures)
    assert completion.bit_count() == minimum_basis(failures).bit_count()
    assert size + len(separated(family)) == len(separated(failures))
    stats['cases'] += 1
    stats['peeled'] += size
    stats['core'] += bool(family)
    stats['core_gap'] += len(separated(family)) < minimum_basis(family).bit_count()
    stats['nonunit'] += used != chosen


def antichains(todo):
    yield ()
    for i, mask in enumerate(todo):
        # Numeric order puts every proper subset before its supersets.
        rest = [m for m in todo[i+1:] if m & mask != mask]
        for tail in antichains(rest):
            yield (mask,) + tail


def atlas():
    from networkx import graph_atlas_g
    stats = Counter()
    for graph in graph_atlas_g():
        if len(graph) != 7:
            continue
        stats['graphs'] += 1
        edges = [(u, v, (1 << u) | (1 << v)) for u, v in graph.edges]
        failures = graph_failures(7, edges)
        if failures is not None:
            check(failures, stats)
    return stats


if __name__ == '__main__':
    stats = Counter()
    for family in antichains(list(range(1, 32))):
        check(family, stats)
        assert minimum_basis(family).bit_count() == min(
            b.bit_count() for b in range(32) if all(b & m for m in family))
    print(stats)
    assert (stats['cases'], stats['core'], stats['core_gap']) == (7580, 4752, 3132)
    census = atlas()
    print(census)
    assert (census['graphs'], census['cases'], census['core']) == (1044, 975, 0)
    assert (census['peeled'], census['nonunit']) == (746, 15)
