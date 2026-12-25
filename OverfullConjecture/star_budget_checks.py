"""Compare induced-row extensions with residual hitting sets on three indices."""
from collections import Counter

from quota_checks import matchings


def search(masks, pool, budget):
    """Branch on a pool bit of the first outstanding leaf."""
    if not masks:
        return True
    if not budget:
        return False
    choices = masks[0] & pool
    while choices:
        bit = choices & -choices
        if search([m for m in masks[1:] if not m & bit], pool, budget - 1):
            return True
        choices ^= bit
    return False


def census(*, partial=False):
    counts = Counter()
    for code in range(1, 128):
        masks = [m for m in range(1, 8) if code & (1 << (m - 1))]
        labels = [0, 0] + masks * 2
        edges = [(0, v, 1 | (1 << v)) for v in range(1, len(labels) + 1)]
        rows = [1 | sum(1 << v for v, m in enumerate(labels, 1) if not m & i)
                for i in (1, 2, 4)]
        for i, row in zip((1, 2, 4), rows):
            assert row.bit_count() == 3 + 2 * sum(not m & i for m in masks)
        # Collapse equal induced sets before optimizing the graph problem.
        missed = [{s for s in rows if not any(e & s == e for e in packing)}
                  for packing in matchings(edges)]
        selected = [{s for j, s in enumerate(rows) if x & (1 << j)}
                    for x in range(8)]
        for pool in range(1, 8):
            active = [m for m in masks if pool & m]
            if not active or (len(active) != len(masks)) != partial:
                continue
            for kept in range(8):
                graph = min(len(extra) for extra in selected if extra <= selected[pool]
                            and all(not (bad & selected[pool]) or bad & (extra | selected[kept])
                                    for bad in missed))
                hit = min(x.bit_count() for x in range(8) if not x & ~pool
                          and all((x | kept) & m for m in active))
                remaining = [m for m in active if not kept & m]
                for k in range(4):
                    assert search(remaining, pool, k) == (graph <= k), (code, pool, kept, k)
                assert graph == hit, (masks, pool, kept)
                counts[hit] += 1
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    counts = census()
    assert counts == {0: 1255, 1: 1291, 2: 326, 3: 16}
    print(counts)
    partial = census(partial=True)
    assert partial == {0: 2208, 1: 1668, 2: 156}
    print(partial)
