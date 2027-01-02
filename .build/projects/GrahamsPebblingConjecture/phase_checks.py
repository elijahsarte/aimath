"""Concrete witnesses and a phase-aware move oracle for mixed trees."""

from functools import cache
from itertools import combinations, product

from layer_capacity_checks import forward_moves, quota_certificate
from tree_checks import collect_moves, mixed_certificate, mixed_inverse


def worst_board(fibers, parents, mass):
    """Construct an exact-mass board attaining the minimum optimal delivery."""
    k, threshold, caps = mixed_inverse(fibers, parents, mass)
    board = [quota_certificate(ws, cap + 1, width)[1]
             for (ws, width), cap in zip(fibers, caps)]
    excess = threshold - 1 - mass
    for rows in board:
        for row in rows:
            for i, x in enumerate(row):
                remove = min(excess, x)
                row[i] -= remove
                excess -= remove
                if not excess:
                    return k, board
    raise AssertionError("insufficient witness mass")


def obstruction(fibers, parents, quota):
    """Return the threshold and actual piles in source-to-target order."""
    threshold, caps = mixed_certificate(fibers, parents, quota)
    return threshold, [quota_certificate(ws, k + 1, width)[1]
                       for (ws, width), k in zip(fibers, caps)]


def schedule(board, parents, root=0):
    """Yield moves between (fiber, row, pile) addresses without changing board."""
    if len(board) != len(parents) + 1 or any(
        len(rows) < 2 or len(rows[-1]) != 1 or
        any(not row or any(x < 0 for x in row) for row in rows)
        for rows in board
    ):
        raise ValueError("need one nonempty chain with singleton target per vertex")
    targets = [(i, len(rows)-1, 0) for i, rows in enumerate(board)]
    stocks = []
    for i, rows in enumerate(board):
        work = [list(row) for row in rows]
        for a, b in forward_moves(work):
            yield (i, *a), (i, *b)
        stocks.append(work[-1][0])
    for i, j in collect_moves(parents, stocks, root):
        yield targets[i], targets[j]


def check_case(fibers, parents, quota):
    threshold, witness = obstruction(fibers, parents, quota)
    addresses = [(i, j, k) for i, rows in enumerate(witness)
                 for j, row in enumerate(rows) for k in range(len(row))]
    targets = [addresses.index((i, len(rows)-1, 0))
               for i, rows in enumerate(witness)]
    # Allow both directions and clique edges within rows in phase one.
    local = {(a, b) for a, (i, j, _) in enumerate(addresses)
             for b, (u, v, _) in enumerate(addresses)
             if a != b and i == u and abs(j-v) <= 1}
    tree = {(targets[i], targets[p]) for i, p in enumerate(parents, 1)}
    tree |= {(b, a) for a, b in tree}

    unrestricted = local | tree

    @cache
    def best(state, switched):
        # None permits either kind of move at every step.
        result = state[targets[0]] if switched is not False else best(state, True)
        edges = unrestricted if switched is None else (tree if switched else local)
        for a, b in edges:
            if state[a] >= 2:
                nxt = list(state)
                nxt[a] -= 2
                nxt[b] += 1
                result = max(result, best(tuple(nxt), switched))
        return result

    def replay(state):
        board = [[[0]*len(row) for row in rows] for rows in witness]
        for (i, j, k), x in zip(addresses, state):
            board[i][j][k] = x
        piles = list(state)
        switched = False
        for src, dst in schedule(board, parents):
            a, b = addresses.index(src), addresses.index(dst)
            switched |= (a, b) in tree
            assert (a, b) in (tree if switched else local) and piles[a] >= 2
            piles[a] -= 2
            piles[b] += 1
        assert piles[targets[0]] == best(state, False) == best(state, None)

    losing = tuple(witness[i][j][k] for i, j, k in addresses)
    assert sum(losing) == threshold - 1 and best(losing, False) == quota - 1
    replay(losing)
    count = 0
    for mass in range(threshold + 1):
        k, board = worst_board(fibers, parents, mass)
        state = tuple(board[i][j][u] for i, j, u in addresses)
        assert sum(state) == mass and best(state, None) == k
        assert (k >= quota) == (mass == threshold)
        # Stars and bars over every initial pile, including tree vertices.
        end = mass + len(addresses) - 1
        for cuts in combinations(range(end), len(addresses)-1):
            state = tuple(b-a-1 for a, b in zip((-1, *cuts), (*cuts, end)))
            assert best(state, None) >= k
            replay(state)
            count += 1
    best.cache_clear()
    return count


if __name__ == "__main__":
    types = [((), 1), ((), 2), ((2,), 1)]
    total = sum(check_case(fs, (0,), 1) for fs in product(types, repeat=2))
    total += check_case(types[:2], (0,), 2)
    for parents in ((0, 0), (0, 1)):
        total += check_case([types[0]]*3, parents, 1)
    print(f"12 cases and {total} configurations through threshold passed with and without interleaving")
