"""Exact necessary block-consistency filter for paired order-23 refinements.

Each paired refinement supplies admissible aggregate sign vectors for the
columns in every transpose class and, in the reverse direction, for rows.
For a fixed row-class/column-class rectangle, their coordinate projections
must be the column and row degree sequences of one simple bipartite graph.
This script checks that necessary condition by exact Gale--Ryser inequalities.
It deliberately forgets dependencies between different rectangles, so a pass
is only a necessary-condition survivor.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement

from collision import cross
from lift28 import check


@lru_cache(None)
def multisets(allowed, length):
    return tuple(combinations_with_replacement(allowed, length))


def bipartite_graphical(columns, rows):
    """Gale--Ryser for column degrees and row degrees of a 0/1 block."""
    x = tuple(sorted(columns, reverse=True))
    y = tuple(sorted(rows, reverse=True))
    if sum(x) != sum(y):
        return False
    for k in range(1, len(x) + 1):
        if sum(x[:k]) > sum(min(k, d) for d in y):
            return False
    return True


def coordinate_degrees(options, coordinate, class_size):
    vals = {(z[coordinate] + class_size) // 2 for z in options}
    assert all(0 <= x <= class_size for x in vals)
    return tuple(sorted(vals))


def block_check(col_options, row_options, nrows, ncols):
    """Check whether any projected margins make this rectangle graphical."""
    col_degrees = coordinate_degrees(col_options, 0, nrows)
    row_degrees = coordinate_degrees(row_options, 0, ncols)
    col_margins = multisets(col_degrees, ncols)
    row_margins = multisets(row_degrees, nrows)
    by_total = {}
    for seq in row_margins:
        by_total.setdefault(sum(seq), []).append(seq)
    for cols in col_margins:
        for rows in by_total.get(sum(cols), ()):
            if bipartite_graphical(cols, rows):
                return True, len(col_margins), len(row_margins)
    return False, len(col_margins), len(row_margins)


def audit_pair(a, b):
    cols = check(a, b)
    rows = check(b, a)
    if not cols or not rows:
        return {"one_sided_empty": True, "blocks": 0, "failed_blocks": 1}
    assert len(cols) == len(b[1])
    assert len(rows) == len(a[1])
    failed = []
    domain_counts = []
    for i, nr in enumerate(a[1]):
        for j, nc in enumerate(b[1]):
            # col vectors have coordinates indexed by row classes of a;
            # row vectors have coordinates indexed by column classes of b.
            col_options = [z for z in cols[j]]
            row_options = [z for z in rows[i]]
            # Project just the relevant coordinate. block_check expects
            # coordinate zero, so map that coordinate to the first entry.
            col_options = [(z[i],) for z in col_options]
            row_options = [(z[j],) for z in row_options]
            ok, ncdom, nrdom = block_check(col_options, row_options, nr, nc)
            domain_counts.append((ncdom, nrdom))
            if not ok:
                failed.append((i, j, nr, nc, coordinate_degrees(col_options, 0, nr),
                               coordinate_degrees(row_options, 0, nc), ncdom, nrdom))
    return {"one_sided_empty": False, "blocks": len(a[1]) * len(b[1]),
            "failed_blocks": len(failed), "failed": tuple(failed),
            "domains": tuple(domain_counts)}


def main():
    total_pairs = 0
    survivors = 0
    empty_blocks = Counter()
    failed_blocks = Counter()
    checked_blocks = 0
    largest_margin_domain = 0
    for index, (a, b) in enumerate(cross()):
        total_pairs += 1
        result = audit_pair(a, b)
        if result["one_sided_empty"]:
            empty_blocks[index] += 1
            continue
        checked_blocks += result["blocks"]
        largest_margin_domain = max(
            largest_margin_domain,
            max(max(x) for x in result["domains"]) if result["domains"] else 0)
        if result["failed_blocks"]:
            failed_blocks[index] = result["failed_blocks"]
        else:
            survivors += 1
    assert total_pairs == 54
    print({"pairs": total_pairs, "survivors": survivors,
           "one_sided_empty_pairs": dict(empty_blocks),
           "pairs_with_infeasible_rectangles": dict(failed_blocks),
           "rectangles_checked": checked_blocks,
           "largest_multiset_domain": largest_margin_domain})


if __name__ == "__main__":
    main()
