"""First quota at which the distance term is sharp for singleton ends."""

from itertools import product

from clique_product_checks import replay
from layer_capacity_checks import quota_certificate, required


def distance_quota(widths):
    """Return the first positive quota and a binding prefix length."""
    widths = sorted(widths, reverse=True)
    if any(w < 1 for w in widths):
        raise ValueError("positive widths required")
    slope = 1 << (len(widths) + 1)
    prefix = 0
    quota, witness = 1, 0
    for j, width in enumerate(widths, 1):
        prefix += width
        gap = slope - (slope >> j)
        needed = (prefix + gap - 1) // gap
        if needed > quota:
            quota, witness = needed, j
    return quota, witness


def recurrence(widths, q):
    if not widths:
        return 2*q
    tail = widths[1:]
    return max(widths[0] + recurrence(tail, q), recurrence(tail, 2*q))


def check():
    cases = failures = 0
    assert distance_quota((1, 13, 1, 13)) == (2, 2)
    for depth in range(6):
        for widths in product((1, 3, 9, 19, 43), repeat=depth):
            first, j = distance_quota(widths)
            slope = 1 << (depth + 1)
            for q in (first, first + 1):
                assert recurrence(widths, q) == slope*q
            if first > 1:
                q = first - 1
                prefix = sum(sorted(widths, reverse=True)[:j])
                assert prefix + (slope >> j)*q > slope*q
                cost, board = quota_certificate(widths, q)
                assert cost == recurrence(widths, q) > slope*q
                assert board[0][0] // 2 < required(board[1:-1], q)
                failures += 1
            sizes = (1, *widths, 1)
            v = sum(sizes)
            board = [[0]*v, [2*slope*first] + [0]*(v-1)]
            assert replay(sizes, board, first) == "double"
            cases += 1
    print(f"{cases} transitions and corner plays, {failures} preceding losses")


if __name__ == "__main__":
    check()
