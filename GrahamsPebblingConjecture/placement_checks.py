"""Exact directed two-layer thresholds for fixed exit neighborhoods."""

from itertools import combinations_with_replacement

from fiber_checks import compositions
from graph_routing_checks import move_search


def obstruction(h, masks, k):
    """A largest placement delivering only k, ordered middle then far."""
    i = min(range(len(masks)), key=lambda j: masks[j].bit_count())
    exits = masks[i]
    d = exits.bit_count()
    if k < 0 or d < 2 or any(not 0 < m < 1 << h for m in masks):
        raise ValueError("need nonnegative k and valid masks of width >= 2")
    far = [1] * len(masks)
    if d <= 2*k + 2:
        mid = [1 - ((exits >> j) & 1) for j in range(h)]
        far[i] += 2*(2*k + 1)
    else:
        mid = [1] * h
        far[i] += 2*k
    return tuple(mid + far)


def check():
    graphs = boards = witnesses = 0
    for h in range(2, 6):
        options = [m for m in range(1 << h) if m.bit_count() >= 2]
        for f in range(1, 4 if h <= 3 else 3 if h == 4 else 2):
            for masks in combinations_with_replacement(options, f):
                graphs += 1
                score = move_search(h, masks)
                d = min(map(int.bit_count, masks))
                for k in range(3):
                    limit = h + f + max(2*k, 4*k + 2 - d)
                    bad = obstruction(h, masks, k)
                    assert sum(bad) == limit and score(bad) == k, (masks, bad)
                    witnesses += 1
                    for board in compositions(limit + 1, h + f):
                        assert score(board) > k, (masks, k, board)
                        boards += 1
                score.cache_clear()
    print(f"{graphs} graphs, {witnesses} obstructions, {boards} winning boards")


if __name__ == "__main__":
    check()
