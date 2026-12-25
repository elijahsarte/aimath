"""Replay clique-product certificates on complete-layer graphs."""

from collections import Counter
from itertools import accumulate, product
from random import Random

from fiber_checks import compositions
from layer_capacity_checks import forward_moves, rooted_number


def bound(v, p, n):
    """v vertices, rooted number p, n copies including the target copy."""
    if not (1 <= v <= p and n >= 2):
        raise ValueError("expected 1 <= v <= p and n >= 2")
    return max(n*v, 2*p - 1 + (n-1)*(v-1))


def certificate(sizes, board):
    """Return a strategy and moves on (copy, vertex) coordinates.

    Rows run from source to singleton target. Copy zero is distinguished.
    The board must meet the bound. The caller retains the original board.
    """
    offsets = list(accumulate(sizes, initial=0))
    v = offsets[-1]
    target = (0, v-1)
    if board[0][-1]:
        return "initial", []
    pair = next((i, j) for i, row in enumerate(board)
                for j, x in enumerate(row) if x >= 2)
    moves = []
    for donor in range(1, len(board)):
        if all(board[donor]):
            i, j = pair
            if i != donor:
                moves.append((pair, (donor, j)))
            for k in offsets[1:-1]:
                if k > j:
                    moves.append(((donor, j), (donor, k)))
                    j = k
            moves.append(((donor, v-1), target))
            return "relay", moves

    merged = list(board[0])
    for i, row in enumerate(board[1:], 1):
        for j, x in enumerate(row):
            moves.extend([((i, j), (0, j))] * (x//2))
            merged[j] += x//2
    rows = [merged[a:b] for a, b in zip(offsets, offsets[1:])]
    for (r, j), (s, k) in forward_moves(rows):
        moves.append(((0, offsets[r]+j), (0, offsets[s]+k)))
        if s == len(rows)-1:
            break
    return "sweep", moves


def quota_certificate(sizes, board, q):
    """Try independent double deliveries before committing to the sweep."""
    offsets = list(accumulate(sizes, initial=0))
    p = rooted_number(sizes[1:-1], q, sizes[0])
    assert sum(map(sum, board)) >= len(board)*p

    def collect(i, row, goal):
        rows = [list(row[a:b]) for a, b in zip(offsets, offsets[1:])]
        path = []
        if rows[-1][0] < goal:
            for (r, j), (s, k) in forward_moves(rows):
                path.append(((i, offsets[r]+j), (i, offsets[s]+k)))
                if rows[-1][0] >= goal:
                    break
        return rows[-1][0], path

    merged = list(board[0])
    sweep = []
    for i, row in enumerate(board[1:], 1):
        delivered, path = collect(i, row, 2*q)
        if delivered >= 2*q:
            t = offsets[-1]-1
            return "double", path + [((i, t), (0, t))]*q
        assert sum((x+1)//2 for x in row) <= p
        for j, x in enumerate(row):
            merged[j] += x//2
            sweep.extend([((i, j), (0, j))]*(x//2))
    assert sum(merged) >= p
    delivered, path = collect(0, merged, q)
    assert delivered >= q
    return "gather", sweep + path


def replay(sizes, board, quota=None):
    kind, moves = (certificate(sizes, board) if quota is None
                   else quota_certificate(sizes, board, quota))
    levels = [i for i, w in enumerate(sizes) for _ in range(w)]
    state = [list(row) for row in board]
    for (a, x), (b, y) in moves:
        assert (a != b and x == y) or (a == b and abs(levels[x]-levels[y]) == 1)
        if quota is not None and a != b:
            assert b == 0  # Only inward matching edges are available.
        assert state[a][x] >= 2
        state[a][x] -= 2
        state[b][y] += 1
    assert state[0][-1] >= (1 if quota is None else quota)
    return kind


def check_narrow():
    # Integer potential scaled so that the far corner has weight one.
    count = 0
    for depth in range(6):
        for widths in product((1, 2), repeat=depth):
            sizes = (1, *widths, 1)
            v = sum(sizes)
            levels = [i for i, w in enumerate(sizes) for _ in range(w)]
            weights = [[2**(i+1-copy) for i in levels] for copy in range(2)]
            for a, row in enumerate(weights):
                for x, weight in enumerate(row):
                    assert weights[1-a][x] <= 2*weight
                    for y in range(v):
                        if abs(levels[x]-levels[y]) == 1:
                            assert row[y] <= 2*weight
            for q in (1, 2, 5):
                total = 2*rooted_number(widths, q, 1)
                assert (total-1)*weights[1][0] < q*weights[0][-1] == total
                board = [[0]*v, [total] + [0]*(v-1)]
                assert replay(sizes, board, q) == "double"
                count += 1
    print("Sharp two-copy narrow cases:", count)


def check():
    check_narrow()
    counts = Counter()
    for sizes, n in [((1, 1), 2), ((1, 1), 3), ((1, 1, 1), 2),
                     ((1, 1, 1), 3), ((2, 1), 3), ((1, 2, 1), 2)]:
        v = sum(sizes)
        p = rooted_number(sizes[1:-1], 1, sizes[0])
        total = bound(v, p, n)
        assert (total <= n*p) == (n + (n-2)*(p-v) >= v)
        # A positive target is already solved.
        for rest in compositions(total, n*v-1):
            flat = rest[:v-1] + (0,) + rest[v-1:]
            counts[replay(sizes, [flat[i:i+v] for i in range(0, n*v, v)])] += 1
    assert counts["relay"] and counts["sweep"]
    print("Exhaustive empty-target boards:", dict(counts))

    rng = Random(2026)
    for _ in range(1000):
        sizes = [rng.randrange(1, 5) for _ in range(rng.randrange(1, 8))] + [1]
        v, n = sum(sizes), rng.randrange(2, 10)
        p = rooted_number(sizes[1:-1], 1, sizes[0])
        board = [[0]*v for _ in range(n)]
        for _ in range(bound(v, p, n)):
            board[rng.randrange(n)][rng.randrange(v)] += 1
        board[0][0] += board[0][-1]
        board[0][-1] = 0
        replay(sizes, board)
    # The only pair lies in another donor, requiring a non-root clique edge.
    assert replay([1]*5, [[0]*5, [1]*5, [34, 0, 0, 0, 0]]) == "relay"
    print("1000 sampled boards and donor-to-donor relay passed")

    counts = Counter()
    for sizes, n, q in [((1, 1, 1), 2, 1), ((1, 2, 1), 2, 1),
                        ((2, 1), 3, 1), ((1, 1, 1), 2, 2), ((2, 1), 2, 3)]:
        v = sum(sizes)
        p = rooted_number(sizes[1:-1], q, sizes[0])
        for flat in compositions(n*p, n*v):
            board = [flat[i:i+v] for i in range(0, n*v, v)]
            if board[0][-1] < q:
                counts[replay(sizes, board, q)] += 1
    assert counts["double"] and counts["gather"]
    print("Exhaustive quota boards:", dict(counts))


if __name__ == "__main__":
    check()
