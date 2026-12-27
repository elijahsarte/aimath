"""Star products at arbitrary roots, with explicit inward routing."""
from itertools import product
from math import prod
from random import Random
from universal_product import charge


def threshold(sizes):
    # Target 0, center 1. K2 is handled as a universal target.
    return prod(s+1 if s >= 3 else s for s in sizes)


def route(board, sizes, quota):
    n = threshold(sizes)
    assert (quota == 1 and sum(board.values()) >= n or
            quota == 2 and charge(board) > n)
    if not sizes:
        return
    h = sizes[-1]
    n = threshold(sizes[:-1])
    parts = [{v[:-1]: x for v, x in board.items() if v[-1] == i}
             for i in range(h)]
    home, center = parts[:2]
    root = (0,)*(len(sizes)-1)

    def inside(i, q):
        for a, b in route(parts[i], sizes[:-1], q):
            yield a+(i,), b+(i,)

    def sweep(indices, destination, amount):
        for i in indices:
            for v, x in parts[i].items():
                take = min(x//2, amount)
                parts[i][v] -= 2*take
                parts[destination][v] += take
                amount -= take
                for _ in range(take):
                    yield v+(i,), v+(destination,)
                if not amount:
                    return
        assert not amount

    def cross(i):
        yield root+(i,), root+(1 if i > 1 else 0,)

    def supplement():
        i = next(j for j in range(2, h) if charge(parts[j]) > n)
        yield from inside(i, 2)
        yield from cross(i)

    need = max(0, n-sum(home.values()))
    if quota == 2:
        if charge(home) > n:
            yield from inside(0, 2)
            return
        reserve = 0 if h == 2 else max(0, 3*n-charge(home)-charge(center))
        yield from sweep(range(2, h), 1, reserve)
        yield from sweep([1], 0, need)
        yield from inside(0, 1)
        if charge(center) > n:
            yield from inside(1, 2)
        else:
            yield from inside(1, 1)
            yield from supplement()
        yield from cross(1)
        return
    if not need:
        yield from inside(0, 1)
        return
    # Evaluate the full sweep before committing to it.
    full = {v: x+sum(b[v]//2 for b in parts[2:]) for v, x in center.items()}
    if charge(full) > n or sum(x//2 for x in full.values()) >= need:
        yield from sweep(range(2, h), 1, sum(full.values())-sum(center.values()))
        if charge(center) > n:
            yield from inside(1, 2)
            yield from cross(1)
        else:
            yield from sweep([1], 0, need)
            yield from inside(0, 1)
    else:
        yield from sweep(range(2, h), 1, max(0, n-sum(center.values())))
        yield from inside(1, 1)
        yield from supplement()
        yield from cross(1)


def check(sizes, board, quota):
    stock = board.copy()
    for a, b in route(board, sizes, quota):
        change = [(x, y) for x, y in zip(a, b) if x != y]
        assert len(change) == 1 and stock[a] >= 2
        x, y = change[0]
        assert y == (1 if x > 1 else 0)
        stock[a] -= 2
        stock[b] += 1
    assert stock[(0,)*len(sizes)] >= quota


if __name__ == "__main__":
    rng = Random(31)
    count = 0
    for sizes in ((2,), (3,), (4,), (3, 3), (2, 4, 3), (5, 2, 3, 4), (3,)*5):
        nodes = list(product(*map(range, sizes)))
        n = threshold(sizes)
        for _ in range(150):
            subset = rng.sample(nodes, rng.randint(1, len(nodes)))
            for q in (1, 2):
                board = dict.fromkeys(nodes, 0)
                if q == 1:
                    for j in range(n):
                        board[rng.choice(subset)] += 1
                else:
                    for v in subset:
                        board[v] = 1
                    for j in range(n+1-len(subset)):
                        board[rng.choice(subset)] += 2
                check(sizes, board, q)
                count += 1
    print(count, "leaf schedules passed")
