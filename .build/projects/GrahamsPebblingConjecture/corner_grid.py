"""OpenAI Codex. Exact occupancy obstructions for two three-edge paths."""
from itertools import combinations

from corner_frontier import frontier, path_need


def shortest_paths():
    """Enumerate the 20 monotone paths, retaining the intermediate sites."""
    for down in combinations(range(6), 3):
        i = j = 0
        sites = []
        for step in range(6):
            i += step in down
            j += step not in down
            if step < 5:
                sites.append((i, j))
        assert (i, j) == (3, 3)
        yield sites


def minimum_empty_sets(fuel):
    paths = list(shortest_paths())
    assert len(paths) == 20
    cells = sorted({site for path in paths for site in path})
    assert len(cells) == 14
    for size in range(len(cells) + 1):
        blocking = []
        for empty in combinations(cells, size):
            if all(path_need([int(site not in empty) for site in path] + [0]) > fuel
                   for path in paths):
                blocking.append(frozenset(empty))
        if blocking:
            return blocking
    raise AssertionError(fuel)


def rotated_frontier():
    # The premises of CrossRotate.cycle_rotated_budget cover these
    # cases when the retained core is chosen as in CROSS_EIGHT.md.
    return [(k, e, z) for k, e, z in frontier(18, 8, 8)
            if not (k <= 4 or (k == 5 and e <= 10) or (k >= 6 and e <= 13))]


def matched_frontier():
    # Six disjoint right pairs, each with eight disjoint stock triples.
    # The two fiber masses sum to at most 2*n+2, so eight holes
    # bound their combined ceiling mass by 2*n-3.
    n = 18
    pair_saving = 2*n - (4*n + 2 - 8)//2
    assert pair_saving == 3
    return [(k, e, z) for k, e, z in rotated_frontier()
            if z < 36 or e > 6*pair_saving]


def replay_square():
    stock = {(0, 0): 28, (1, 1): 1, (1, 2): 1, (2, 2): 1, (2, 1): 1}
    moves = [
        ((0, 0), (1, 0), 14),
        ((1, 0), (1, 1), 1),
        ((1, 1), (1, 2), 1),
        ((1, 2), (2, 2), 1),
        ((2, 2), (3, 2), 1),
        ((1, 0), (2, 0), 6),
        ((2, 0), (2, 1), 1),
        ((2, 1), (3, 1), 1),
        ((2, 0), (3, 0), 2),
        ((3, 0), (3, 1), 1),
        ((3, 1), (3, 2), 1),
        ((3, 2), (3, 3), 1),
    ]
    for source, target, count in moves:
        assert all(0 <= i < 4 for i in (*source, *target))
        assert tuple(v-u for u, v in zip(source, target)) in {(1, 0), (0, 1)}
        assert count > 0 and stock.get(source, 0) >= 2*count
        stock[source] -= 2*count
        stock[target] = stock.get(target, 0) + count
    assert stock[(3, 3)] == 1 and sum(stock.values()) == 1


def replay_two_triplets():
    left_paths = [(0, 1, 2, 5), (0, 3, 4, 5)]
    left_edges = {edge for path in left_paths for edge in zip(path, path[1:])}
    stock = {(0, 0): 8}
    for u, y, x, r in left_paths:
        for site in [(y, 1), (y, 2), (x, 2)]:
            assert site not in stock
            stock[site] = 1

    def move(source, target, count):
        l, r = source
        m, s = target
        assert (r == s and (l, m) in left_edges) or (l == m and s == r+1)
        assert count > 0 and stock.get(source, 0) >= 2*count
        stock[source] -= 2*count
        stock[target] = stock.get(target, 0) + count

    for u, y, x, r in left_paths:
        move((u, 0), (y, 0), 2)
        move((y, 0), (y, 1), 1)
        move((y, 1), (y, 2), 1)
        move((y, 2), (x, 2), 1)
        move((x, 2), (r, 2), 1)
    move((5, 2), (5, 3), 1)
    assert stock[(5, 3)] == 1 and sum(stock.values()) == 1


def check_eighteen_budget():
    checked = 0
    for k in range(2, 8):
        for excess in range(1, 23):
            for mass in range(18 + 2*excess, max(17 + 4*k, 7 + 8*k) + 1):
                fuel = max(0, 2*mass - 7 - 8*k) if mass > 17 + 4*k else 0
                assert (k <= 4 or (k == 5 and excess <= 10)
                        or (k >= 6 and excess <= 13)
                        or (k >= 5 and excess <= 18 and fuel >= 28)
                        or (k >= 6 and fuel >= 48))
                checked += 1
    assert checked > 1000
    print(checked, "mass profiles")


def check():
    assert rotated_frontier() == [
        (5, 11, 33), (5, 12, 37), (6, 14, 37),
        (7, 14, 29), (7, 15, 33), (7, 16, 37),
    ]
    assert matched_frontier() == [(5, 11, 33), (7, 14, 29), (7, 15, 33)]
    replay_square()
    replay_two_triplets()
    assert (4*18 + 2 - 7)//2 == 2*18 - 3
    assert all(z >= 28 and e <= 6*3 for _, e, z in matched_frontier())
    check_eighteen_budget()
    near = {(2, 3), (3, 2)}
    second = {(0, 2), (1, 1), (2, 0)}
    fourth = {(1, 3), (2, 2), (3, 1)}
    expected = {
        29: [near],
        33: [near],
        34: [near | {(1, 0), (0, 1)}],
        37: [near | second, near | fourth],
        40: [near | fourth],
    }
    for fuel, want in expected.items():
        actual = minimum_empty_sets(fuel)
        assert set(actual) == set(map(frozenset, want)), (fuel, actual)
        print(fuel, len(actual[0]), len(actual))


if __name__ == "__main__":
    check()
