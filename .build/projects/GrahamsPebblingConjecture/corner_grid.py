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


def check():
    assert rotated_frontier() == [
        (5, 11, 33), (5, 12, 37), (6, 14, 37),
        (7, 14, 29), (7, 15, 33), (7, 16, 37),
    ]
    assert matched_frontier() == [(5, 11, 33), (7, 14, 29), (7, 15, 33)]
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
