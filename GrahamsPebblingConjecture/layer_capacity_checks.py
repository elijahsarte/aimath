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


def oracle(widths, reverse=False):
    # A source with 2b pebbles realizes b freely assignable arrivals.
    rows = []
    start = 0
    for size in (1, *widths, 1):
        rows.append(range(start, start + size))
        start += size
    edges = [(i, j) for left, right in zip(rows, rows[1:])
             for i in left for j in right]

    if reverse:
        edges += [(j, i) for i, j in edges.copy()]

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


if __name__ == "__main__":
    check()
