"""Cross-check LayerCapacity.lean against forward and unrestricted moves."""

from functools import cache
from itertools import product


def capacity(layers, arrivals):
    for row in layers:
        if not row:
            raise ValueError("empty layer")
        pairs = sum(x // 2 for x in row)
        odds = sum(x % 2 for x in row)
        arrivals = pairs + min(arrivals, (arrivals + odds) // 2)
    return arrivals


def required(layers, goal):
    for row in reversed(layers):
        if not row:
            raise ValueError("empty layer")
        extra = max(0, goal - sum(x // 2 for x in row))
        goal = max(extra, 2 * extra - sum(x % 2 for x in row))
    return goal


def forward_moves(rows):
    """Mutate nonempty rows and yield each move as two vertex coordinates."""
    for level, (left, right) in enumerate(zip(rows, rows[1:])):
        odd = [j for j, x in enumerate(right) if x % 2]
        for i in range(len(left)):
            while left[i] >= 2:
                j = odd.pop() if odd else 0
                left[i] -= 2
                right[j] += 1
                yield (level, i), (level + 1, j)


def oracle(widths, reverse=False, cliques=False, source_width=1):
    # A source with 2b pebbles realizes b freely assignable arrivals.
    rows = []
    start = 0
    for size in (source_width, *widths, 1):
        rows.append(range(start, start + size))
        start += size
    edges = [(i, j) for left, right in zip(rows, rows[1:])
             for i in left for j in right]

    if reverse:
        edges += [(j, i) for i, j in edges.copy()]

    if cliques:
        edges.extend((i, j) for row in rows for i in row for j in row if i != j)

    @cache
    def best(state):
        result = state[-1]
        for i, j in edges:
            if state[i] >= 2:
                child = list(state)
                child[i] -= 2
                child[j] += 1
                result = max(result, best(tuple(child)))
        return result

    return best


def check():
    cases = 0
    for widths in [(), (1,), (3,), (2, 2), (1, 2, 1), (2, 1, 2)]:
        best = oracle(widths)
        unrestricted = oracle(widths, reverse=True)
        for stock in product(range(4), repeat=sum(widths)):
            it = iter(stock)
            layers = [tuple(next(it) for _ in range(w)) for w in widths]
            for b in range(7):
                actual = best((2 * b, *stock, 0))
                assert actual == capacity(layers, b), (layers, b, actual)
                assert required(layers, actual) <= b < required(layers, actual + 1)
                assert unrestricted((2 * b, *stock, 0)) == actual, (layers, b)
                cases += 1
        best.cache_clear()
        unrestricted.cache_clear()
    print(f"{cases} source and stock combinations passed")


def check_witness(rows, optimum):
    moves = 0
    replay = [row.copy() for row in rows]
    for (a, i), (b, j) in forward_moves(rows):
        assert b == a + 1 and replay[a][i] >= 2
        replay[a][i] -= 2
        replay[b][j] += 1
        assert replay == rows
        assert rows[-1][0] + capacity(rows[:-1], 0) == optimum
        moves += 1
    assert rows[-1] == [optimum]
    return moves


def check_cliques():
    cases = 0
    for widths in [(), (3,), (2, 2), (1, 2, 1), (2, 1, 2)]:
        best = oracle(widths, reverse=True, cliques=True)
        for state in product(range(4), repeat=sum(widths) + 2):
            it = iter(state)
            rows = [[next(it) for _ in range(w)] for w in (1, *widths, 1)]
            source, target = state[0], state[-1]
            layers = rows[1:-1]
            optimum = target + capacity(layers, source // 2)
            assert best(state) == optimum, (widths, state)
            assert required(layers, optimum - target) <= source // 2
            assert required(layers, optimum + 1 - target) > source // 2
            check_witness(rows, optimum)
            cases += 1
        best.cache_clear()
    print(f"{cases} clique configurations and forward witnesses passed")


def check_multiple_sources():
    cases = moves = 0
    for sizes in [(3, 1), (2, 3, 1), (3, 1, 1, 1), (2, 2, 1, 1)]:
        best = oracle(sizes[1:-1], reverse=True, cliques=True, source_width=sizes[0])
        for state in product(range(4), repeat=sum(sizes)):
            it = iter(state)
            rows = [[next(it) for _ in range(w)] for w in sizes]
            optimum = best(state)
            budget = sum(x // 2 for x in rows[0])
            demand = optimum - state[-1]
            assert required(rows[1:-1], demand) <= budget
            assert required(rows[1:-1], demand + 1) > budget
            moves += check_witness(rows, optimum)
            cases += 1
        best.cache_clear()
    print(f"{cases} multi-source configurations and {moves} individual moves passed")


def _winning_term(widths, quota, source_width):
    if quota < 1 or source_width < 1 or any(w < 1 for w in widths):
        raise ValueError("positive quota and widths required")
    order = sorted(range(len(widths)), key=widths.__getitem__, reverse=True)
    power = quota << (len(widths) + 1)
    best, count, prefix = power, 0, 0
    for j, i in enumerate(order, 1):
        prefix += widths[i]
        if prefix + (power >> j) > best:
            best, count = prefix + (power >> j), j
    return best + source_width - 1, power >> count, set(order[:count])


def rooted_number(widths, quota, source_width=1):
    return _winning_term(widths, quota, source_width)[0]


def quota_certificate(widths, quota, source_width=1):
    """Return threshold and a failing configuration in source-to-root order."""
    threshold, stack, full = _winning_term(widths, quota, source_width)
    source = [stack - 1] + [1] * (source_width - 1)
    layers = [[int(i in full)] * w for i, w in enumerate(widths)]
    return threshold, [source, *layers, [0]]


def product_obstruction(left, right, quota=1):
    """Factor distance counts start at the root. Return a completion certificate."""
    if any(not a or a[0] != 1 or min(a) < 1 for a in (left, right)):
        raise ValueError("expected positive distance counts starting at one")
    counts = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            counts[i + j] += x * y
    if len(counts) == 1:
        return quota, [[quota - 1]]
    return quota_certificate(counts[-2:0:-1], quota, counts[-1])


def check_extremal():
    @cache
    def bound(widths, k):
        if not widths:
            return 2 * k + 1
        tail = widths[:-1]
        return max(widths[-1] + bound(tail, k), bound(tail, 2 * k + 1))

    for depth in range(6):
        for widths in product((1, 3, 8, 19), repeat=depth):
            for quota in (1, 2, 5):
                threshold, rows = quota_certificate(widths, quota, 3)
                assert rooted_number(widths, quota, 3) == threshold
                assert threshold == bound(widths, quota - 1) + 3
                assert sum(map(sum, rows)) == threshold - 1
                assert capacity(rows[:-1], 0) == quota - 1

    def compositions(total, count):
        if count == 1:
            yield (total,)
            return
        for head in range(total + 1):
            for tail in compositions(total - head, count - 1):
                yield (head, *tail)

    cases = 0
    for widths, quota, m in [
        ((), 3, 1), ((5,), 1, 1), ((2,), 2, 1), ((1, 2), 1, 1), ((2, 1), 1, 1),
        ((), 3, 4), ((2,), 2, 3), ((5,), 1, 2), ((1, 1), 1, 2),
    ]:
        best = oracle(widths, reverse=True, cliques=True, source_width=m)
        threshold, rows = quota_certificate(widths, quota, m)
        assert best(tuple(x for row in rows for x in row)) == quota - 1
        for total in (threshold - 1, threshold):
            minimum = quota
            for state in compositions(total, sum(widths) + m + 1):
                minimum = min(minimum, best(state))
                cases += 1
            assert minimum == quota - (total < threshold), (widths, quota, total)
        best.cache_clear()
    print(f"{cases} boundary configurations and 4095 recurrence checks passed")


if __name__ == "__main__":
    check()
    check_cliques()
    check_multiple_sources()
    check_extremal()
    for left, right, expected in [
        ((1,), (1,), 1), ((1, 5, 1), (1, 5, 1), 49),
        ((1, 2), (1, 3), 12), ((1, 1, 2), (1, 1), 9),
    ]:
        threshold, rows = product_obstruction(left, right)
        assert threshold == expected
        assert sum(map(len, rows)) == sum(left) * sum(right)
        assert sum(map(sum, rows)) == threshold - 1
        assert capacity(rows[:-1], 0) + rows[-1][0] == 0
