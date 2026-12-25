"""Minimum exit degree bounds, including arbitrary legal reverse moves."""

from functools import cache
from itertools import combinations, combinations_with_replacement

from pooled_star_checks import boards


def route(mid, far, exits):
    """Return two legal schedules, with one destination per far pair."""
    masks = [set(edge) for x, edge in zip(far, exits, strict=True)
             for _ in range(x // 2)]
    piles = list(mid)
    greedy = []
    for mask in masks:
        v = max(mask, key=lambda i: piles[i] % 2)
        greedy.append(v)
        piles[v] += 1
    packed = [None] * len(masks)
    unmatched = []
    for i, mask in enumerate(masks):
        for j in unmatched:
            common = mask & masks[j]
            if common:
                packed[i] = packed[j] = min(common)
                unmatched.remove(j)
                break
        else:
            unmatched.append(i)
    for i in unmatched:
        packed[i] = max(masks[i], key=lambda v: mid[v] % 2)
    return greedy, packed


def replay(mid, far, exits, schedule):
    piles = list(mid)
    moves = iter(schedule)
    for x, edge in zip(far, exits, strict=True):
        for _ in range(x // 2):
            v = next(moves)
            assert v in edge
            piles[v] += 1
    assert next(moves, None) is None
    return sum(x // 2 for x in piles)


def check(h, exits, limit):
    n = 1 + h + len(exits)
    d = min(map(len, exits))
    edges = [(0, i+1) for i in range(h)]
    edges.extend((h+1+j, i+1) for j, edge in enumerate(exits) for i in edge)
    arcs = edges + [(b, a) for a, b in edges]

    @cache
    def best(board):
        result = board[0]
        for a, b in arcs:
            if board[a] >= 2:
                child = list(board)
                child[a] -= 2
                child[b] += 1
                result = max(result, best(tuple(child)))
        return result

    count = 0
    for k in range(limit):
        threshold = n + max(2*k, 4*k+2-d)
        trap = [0] + [1]*(n-1)
        if 2*k >= 4*k+2-d:
            trap[1] += 2*k
        else:
            j = min(range(len(exits)), key=lambda i: len(exits[i]))
            trap[h+1+j] = 4*k+3
            for i in exits[j]:
                trap[i+1] = 0
        assert sum(trap) == threshold-1 and best(tuple(trap)) == k
        for board in boards(n, threshold):
            mid, far = board[1:h+1], board[h+1:]
            u = max(replay(mid, far, exits, path) for path in route(mid, far, exits))
            assert k+1 <= board[0]+u <= best(tuple(board))
            count += 1
    best.cache_clear()
    return count


if __name__ == "__main__":
    total = 0
    for h in (2, 3):
        masks = [e for d in range(2, h+1) for e in combinations(range(h), d)]
        for edges in combinations_with_replacement(masks, 2):
            total += check(h, edges, 2)
    total += check(4, ((0, 1, 2, 3),), 3)
    total += check(5, ((0, 1, 2, 3, 4),), 2)
    total += check(4, ((0, 1), (2, 3)), 2)
    print(total, "threshold boards checked against unrestricted play")
