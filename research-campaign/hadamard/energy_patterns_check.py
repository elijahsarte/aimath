"""OpenAI Codex. Independently check two-center pruning and the Gram solve."""

from itertools import islice, product

from conditioned_gram import conditioned
from residual_four import patterns
from two_four import candidates, conditioned_low_rank, loss, precondition, profiles, states, vectors


def check():
    profiles = windows = 0
    for count in range(1, 5):
        for sizes in product((1, 2), repeat=count):
            for degrees in product(range(min(3, sum(sizes))), repeat=count):
                stubs = sum(size * degree for size, degree in zip(sizes, degrees))
                if stubs % 2:
                    continue
                kinds = list(zip(sizes, degrees, (3, -2, -5, 7), (0, 1, 0, 1)))
                unfiltered = list(patterns(kinds))
                profiles += 1
                for mean in (-8, -1, 3, 9):
                    energies = [
                        (edges, 4 * sum(n * (kinds[i][2] + kinds[j][2] - mean)**2
                                        for i, j, n in edges))
                        for edges in unfiltered
                    ]
                    levels = sorted({0, *(energy for _, energy in energies)})
                    for lower, upper in zip(levels, levels[1:]):
                        for low, high in ((lower, lower), (lower + 1, upper - 1), (lower, upper)):
                            if low > high:
                                continue
                            expected = [edges for edges, cost in energies if low <= cost <= high]
                            assert list(patterns(kinds, energy_window=(mean, low, high))) == expected
                            windows += 1
                    highest = levels[-1]
                    assert list(patterns(kinds, energy_window=(mean, 0, highest))) == unfiltered
                    assert list(patterns(kinds, energy_window=(mean, highest + 1, highest + 2))) == []
                    windows += 2
    return profiles, windows


def full_star_instances():
    for profile in profiles(2):
        for m, _, compressed in states(profile):
            if m not in (17, 18, 19):
                continue
            label_sets = [vectors(size, count, total, (degree + m) % 2)
                          for degree, (size, (count, total)) in enumerate(zip(profile, compressed))]
            for groups in product(*label_sets):
                rows = [(degree, label) for degree, labels in enumerate(groups) for label in labels]
                surplus, minimum, q, _ = loss(m, rows)
                if 5 * surplus < minimum:
                    continue
                degrees = [degree for degree, _ in rows]
                rhs = [4 * label - 1 for _, label in rows]
                inverse = precondition(rows, m)
                cache = {}
                for known in candidates(rows, fixed_per_center=4):
                    yield degrees, known, m, q, surplus, inverse, cache, rhs


def check_full_stars():
    count = 0
    for degrees, known, m, q, surplus, inverse, cache, rhs in islice(full_star_instances(), 128):
        assert conditioned_low_rank(degrees, known, m, q, surplus, inverse, cache) == conditioned(degrees, known, rhs)
        count += 1
    assert count == 128
    return count


if __name__ == "__main__":
    print(check())
    print(check_full_stars(), "full-star direct rational comparisons")
