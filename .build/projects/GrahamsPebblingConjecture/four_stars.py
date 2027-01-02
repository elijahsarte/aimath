"""Even-quota certificate on the three-star center product."""
from itertools import combinations, product
from random import Random


def charge(board):
    return sum((x+1)//2 for x in board.values())


def layers(sizes):
    return [tuple((i, j) for i, j in enumerate(point) if j)
            for point in product(*(range(n+1) for n in sizes))]


def delivery(board):
    # Keys are tuples of noncentral coordinates with their leaf labels.
    mid = {v[0]: x for v, x in board.items() if len(v) == 1}
    piles = {v: x for v, x in board.items() if len(v) == 2}
    incoming = []
    for v, x in board.items():
        if len(v) == 3:
            incoming.extend([tuple(combinations(v, 2))]*(x//2))
    assigned = []
    for choices in incoming:
        e = max(choices, key=lambda edge: piles[edge] % 2)
        assigned.append((e, choices))
        piles[e] += 1
    slack = sum(board[e]//2 + int(x % 2 == 0) for e, x in piles.items())
    assert slack >= min(2, len(incoming))

    def components():
        groups = {v: {v} for v in mid}
        for (i, j), x in piles.items():
            if x >= 2:
                group = groups[i] | groups[j]
                for v in group:
                    groups[v] = group
        for i, group in groups.items():
            if min(group) == i:
                mass = sum(mid[j] for j in group)
                pairs = sum(x//2 for (j, _), x in piles.items() if j in group)
                yield group, mass, pairs

    parts = list(components())
    if slack == 2 and all(len(g) <= 2 for g, _, _ in parts):
        for group, mass, pairs in parts:
            if pairs < 3 or mass:
                continue
            edge = tuple(sorted(group))
            arrivals = [opts for e, opts in assigned if e == edge]
            other = {e for opts in arrivals for e in opts if e != edge}
            target = max(other, key=piles.get)
            amount = 1 if piles[target] else 2
            assert sum(target in opts for opts in arrivals) >= amount
            piles[edge] -= amount
            piles[target] += amount
            break
    return board[()] + sum((m+p)//2 for _, m, p in components())


if __name__ == "__main__":
    rng = Random(109)
    for sizes in ((1, 1, 1), (1, 2, 3), (3, 3, 3)):
        keys = layers(sizes)
        for _ in range(5000):
            board = {v: rng.choice((0, 0, 1, 1, 1, 2, 3, 7, 21)) for v in keys}
            assert charge(board) <= len(keys)+8*(delivery(board)//2)
    keys = layers((1, 1, 1))
    for x, y, z, incoming in product(range(6), range(2), range(2), range(32)):
        board = dict(zip(keys, (0, 0, 0, x, 0, y, z, 2*incoming+1)))
        assert charge(board) <= len(keys)+8*(delivery(board)//2)
    print("15000 boards and 768 sparse configurations passed")
