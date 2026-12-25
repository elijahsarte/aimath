"""Exhaustive checks for PooledStar.lean. Rows run from source to target."""

from layer_capacity_checks import capacity, rooted_number


def boards(size, total):
    if size == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for tail in boards(size - 1, total - x):
            yield (x,) + tail


def output(board, widths, outer):
    incoming = sum(x // 2 for x in board[:outer])
    rows = []
    start = outer
    for w in widths:
        rows.append(board[start:start+w])
        start += w
    assert start == len(board) - 1
    return board[-1] + capacity(rows, incoming)


def scores(copies, widths, outer):
    home, *donors = copies
    gathered = tuple(x + sum(y // 2 for y in ys)
                     for x, *ys in zip(home, *donors))
    routes = [output(b, widths, outer) // 2 for b in donors]
    return output(gathered, widths, outer), sum(routes), max(routes)


def budget(widths, outer, n, q):
    return (2 * rooted_number(widths, q, outer)
            + (n - 1) * rooted_number(widths, 1, outer))


def check():
    count = 0
    for widths, outer, n, q in [
        ((), 1, 2, 2), ((), 2, 2, 2), ((), 1, 3, 3),
        ((1,), 1, 2, 2), ((2,), 1, 2, 1),
    ]:
        size = outer + sum(widths) + 1
        for board in boards(size * (n+1), budget(widths, outer, n, q)):
            copies = [board[i:i+size] for i in range(0, len(board), size)]
            sweep, pooled, _ = scores(copies, widths, outer)
            assert max(sweep, pooled) >= q, copies
            count += 1

    # A pair from each donor target reaches home directly. To separate
    # pooling from gathering, instead build each pair inside its donor.
    assert scores([(0, 0), (3, 1), (3, 1)], (), 1) == (1, 2, 1)

    for outer in range(1, 7):
        for n in range(1, 7):
            for q in range(1, 10):
                copies = [(0,) + (1,)*(outer-1) + (0,), (4*q-1,) + (1,)*(outer-1) + (0,)]
                copies += [(1,) * (outer+1)] * (n-1)
                assert sum(map(sum, copies)) == budget((), outer, n, q) - 1
                assert scores(copies, (), outer) == (q-1, q-1, q-1)
    print(count, "threshold boards and 324 below-threshold examples passed")


if __name__ == "__main__":
    check()
