"""Joint frontier of sent pairs and sweep loss, target-first widths."""
from functools import cache
from itertools import product


def frontier(widths, m, k):
    """Yield (sent, loss, zero row indices) in decreasing sent order."""
    if m < 1 or k < 0 or any(w < 1 for w in widths):
        raise ValueError("positive widths and nonnegative delivery required")
    order = sorted(range(len(widths)), key=widths.__getitem__)
    sent = ((k + 1) << len(order)) - 1
    padding = m
    best = -1
    for j in range(len(order), -1, -1):
        loss = sent + padding
        if loss > best:
            yield sent, loss, order[:j]
            best = loss
        if j:
            padding += widths[order[j - 1]]
            sent //= 2


def minimum_delivery(widths, m, sent, loss):
    """Return the least cap and witness zero indices, preferring fewer zeros."""
    if min(sent, loss) < 0 or m < 1 or any(w < 1 for w in widths):
        raise ValueError("positive widths and nonnegative thresholds required")
    order = sorted(range(len(widths)), key=widths.__getitem__)
    padding = m + sum(widths)
    best = max(sent, loss - padding)
    count = 0
    for j, index in enumerate(order, 1):
        padding -= widths[index]
        cap = max(sent, loss - padding) >> j
        if cap < best:
            best, count = cap, j
    return best, order[:count]


@cache
def exact(widths, output):
    """One source pile, empty target. Keep best loss per exact pair count."""
    if not widths:
        return {output: output + 1}
    scores = {}
    for incoming in range(2 * output + 2):
        for odd in range(widths[0] + 1):
            used = min(incoming, odd)
            pairs = output - used - (incoming - used) // 2
            if pairs < 0:
                continue
            for p, loss in exact(widths[1:], incoming).items():
                scores[p + pairs] = max(scores.get(p + pairs, 0),
                                        loss + pairs + odd)
    return scores


def check(widths, m, k):
    scores = {}
    for target in range(k + 1):
        for output in range(k - target + 1):
            for p, loss in exact(widths, output).items():
                sent = p + target // 2
                value = loss + m - 1 + (target + 1) // 2
                scores[sent] = max(scores.get(sent, 0), value)
    expected = {(p, v) for p, v in scores.items()
                if all(q <= p or w < v for q, w in scores.items())}
    points = list(frontier(widths, m, k))
    assert {(p, v) for p, v, _ in points} == expected, (widths, m, k)
    # Check the corners and the first infeasible lattice points above
    # each horizontal step of the exact DP boundary.
    previous = -1
    for p, value in sorted(expected):
        for a, b, feasible in ((p, value, True), (previous + 1, value + 1, False)):
            cap, zeros = minimum_delivery(widths, m, a, b)
            assert (cap <= k) == feasible, (widths, m, k, a, b)
            sent = ((cap + 1) << len(zeros)) - 1
            padding = m + sum(w for i, w in enumerate(widths) if i not in zeros)
            assert sent >= a and sent + padding >= b
        previous = p
    assert minimum_delivery(widths, m, previous + 1, 0)[0] > k
    for p, loss, zeros in points:
        rows = [[int(i not in zeros)] * w for i, w in enumerate(widths)]
        source = [2 * p + 1] + [1] * (m - 1)
        b = 0
        total = 0
        for row in [source, *reversed(rows)]:
            total += sum(row)
            b = min(b + sum(x // 2 for x in row), (b + sum(row)) // 2)
        assert b == k and total == p + loss


if __name__ == "__main__":
    count = 0
    for depth in range(5):
        for widths in product((1, 4, 11), repeat=depth):
            for m, k in product((1, 3), range(6)):
                check(widths, m, k)
                count += 1
    print(f"{count} joint frontiers and their witnesses verified")
