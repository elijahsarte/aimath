"""Inward pebbling with universal targets in any number of factors."""
from itertools import product
from random import Random


def charge(b):
    return sum((x+1)//2 for x in b.values())


def route(board, quota):
    """Yield individual moves on a full rectangular board, target all zeros."""
    dimension = len(next(iter(board)))
    if not dimension:
        assert board[()] >= quota
        return
    n = len(board)
    assert (quota == 1 and sum(board.values()) >= n or
            quota == 2 and charge(board) > n)
    fibers = [{} for _ in range(1+max(v[-1] for v in board))]
    for v, x in board.items():
        fibers[v[-1]][v[:-1]] = x
    home = fibers[0]
    size = len(home)
    root = (0,)*(dimension-1)

    def internal(i, q):
        for a, b in route(fibers[i], q):
            yield a+(i,), b+(i,)

    def donor(i):
        yield from internal(i, 2)
        yield root+(i,), root+(0,)

    if quota == 1:
        for i in range(1, len(fibers)):
            if charge(fibers[i]) > size:
                yield from donor(i)
                return
    elif charge(home) > size:
        yield from internal(0, 2)
        return

    # Stop as soon as the home fiber has the ordinary threshold.
    need = max(0, size-sum(home.values()))
    for i, fiber in enumerate(fibers[1:], 1):
        for v, x in fiber.items():
            take = min(x//2, need)
            fiber[v] -= 2*take
            home[v] += take
            need -= take
            for _ in range(take):
                yield v+(i,), v+(0,)
        if not need:
            break
    assert not need
    yield from internal(0, 1)
    if quota == 2:
        i = next(j for j in range(1, len(fibers)) if charge(fibers[j]) > size)
        yield from donor(i)


def check(board, quota):
    stock = board.copy()
    for a, b in route(board, quota):
        assert stock[a] >= 2
        assert sum(x != y for x, y in zip(a, b)) == 1
        assert all(y == x or y == 0 for x, y in zip(a, b))
        stock[a] -= 2
        stock[b] += 1
    assert stock[(0,)*len(next(iter(stock)))] >= quota


if __name__ == "__main__":
    checked = 0
    keys = list(product(range(2), repeat=2))
    for piles in product(range(9), repeat=4):
        board = dict(zip(keys, piles))
        for quota, ok in [(1, sum(piles) >= 4), (2, charge(board) > 4)]:
            if ok:
                check(board, quota)
                checked += 1
    rng = Random(713)
    for sizes in ((1,), (2, 3, 4), (3, 2, 1, 3), (2,)*5, (3,)*5, (2,)*8):
        keys = list(product(*map(range, sizes)))
        for _ in range(100):
            for quota in (1, 2):
                board = dict.fromkeys(keys, 0)
                for i in range(len(keys)+(quota == 2)):
                    board[rng.choice(keys)] += quota
                check(board, quota)
                checked += 1
    print(checked, "inward schedules verified")
