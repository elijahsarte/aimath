"""Check budget-dependent sunflower reductions against all feasible witnesses."""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def compress(masks, pool, budget):
    """Find a block of budget + 1 petals and contract it, repeating to stability."""
    rows = [m & pool for m in masks]
    if budget == 0:
        return rows
    while True:
        for indices in combinations(range(len(rows)), budget + 1):
            core = rows[indices[0]] & rows[indices[1]]
            if all(rows[i] & rows[j] == core for i, j in combinations(indices, 2)):
                rows = [m for i, m in enumerate(rows) if i not in indices] + [core]
                break
        else:
            return rows


def witnesses(rows, pool, budget):
    return {x for x in range(pool + 1) if x & pool == x and x.bit_count() <= budget
            and all(x & m for m in rows)}


def census():
    counts = Counter()
    for size in range(6):
        for rows in combinations_with_replacement(range(8), size):
            for pool in range(8):
                for k in range(4):
                    reduced = compress(rows, pool, k)
                    expected = witnesses(rows, pool, k)
                    assert witnesses(reduced, pool, k) == expected, (rows, pool, k)
                    counts['cases'] += 1
                    if len(reduced) < size:
                        counts['shortened'] += 1
                        counts['empty_core'] += 0 in reduced and all(m & pool for m in rows)
    # A contraction valid at budget two loses the three private choices at three.
    rows = [3, 5, 9]
    assert compress(rows, 15, 2) == [1]
    assert witnesses(rows, 15, 3) - witnesses([1], 15, 3) == {14}
    assert compress(rows, 15, 3) == rows
    return counts


if __name__ == "__main__":
    print(census())
