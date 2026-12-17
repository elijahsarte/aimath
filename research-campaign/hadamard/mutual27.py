"""OpenAI Codex. Impose both signed subset projections at 27 edges."""

from collections import Counter, defaultdict
from itertools import product
from math import lcm

from dual_pair27 import key, label, lists, matrices, profiles, solve
from isolate27 import isolates
from join27 import joined
from pair25 import cliques, supports
from walk_four import graphic


def weighted_choices(profile, incidences):
    """Produce each degree-list refinement satisfying the diagonal bounds."""
    gram = [
        [
            4 * incidences[i][j] - ni * nj + (24 * ni + (not ni)) * (i == j)
            for j, nj in enumerate(profile)
        ]
        for i, ni in enumerate(profile)
    ]
    rhs = [size * (4 * label(i) - 1) for i, size in enumerate(profile)]
    numerator, determinant = solve(gram, rhs)
    scale = lcm(*(24 + sign * i * 4 for i, size in enumerate(profile)
                  if size for sign in (-1, 1)))
    deficit = scale * determinant * (23 * determinant - sum(
        a * b for a, b in zip(rhs, numerator)
    ))
    options = []
    all_values = sum(a * b for a, b in zip(profile, numerator))
    for i, size in enumerate(profile):
        if not size:
            continue
        constant = 24 * numerator[i] - all_values - determinant * (4 * label(i) - 1)
        group = []
        for rows in lists(profile, i, tuple(incidences[i])):
            residual = [
                constant + 4 * sum(numerator[j] for j in row) for row in rows
            ]
            assert sum(residual) == 0
            norm = sum(value ** 2 for value in residual)
            lower = norm * (scale // (24 + 4 * i))
            upper = norm * (scale // (24 - 4 * i))
            if lower <= deficit:
                group.append((lower, upper, tuple((i, tuple(sorted(row)), 0) for row in rows)))
        options.append(group)
    for groups in product(*options):
        if sum(lo for lo, _, _ in groups) <= deficit <= sum(hi for _, hi, _ in groups):
            yield tuple(vertex for _, _, vertices in groups for vertex in vertices)


def vectors(types, refinement):
    result = []
    for i, neighbors, _ in refinement:
        parity_label, degree = types[i][3:]
        image = 23 * parity_label + 9 - degree + 4 * sum(types[j][3] for j in neighbors)
        gram_degree = 24 * degree - 54 + 4 * sum(types[j][4] for j in neighbors)
        result.append((parity_label, degree, image, gram_degree))
    return tuple(result)


def required(data):
    return {(4 * u - 1, d + u, image, gd) for u, d, image, gd in data}


def attainable(data):
    return supports(tuple(sorted((u, d, image) for u, d, image, _ in data)))


def transpose_key(signature, data):
    return (
        signature,
        sum(image * image for _, _, image, _ in data),
        sum(image * gd for _, _, image, gd in data),
    )


def mutual(counters):
    """Yield exact matches in the two subset projections."""
    rows = defaultdict(list)
    maximum_five = tuple(profile for profile in profiles if profile[5] == 1 and not profile[4])
    for types, refinement, transposed_profiles in joined(Counter()):
        moment_key = key(types, refinement)
        data = vectors(types, refinement)
        for degrees in transposed_profiles:
            counts = Counter(d for d, _ in degrees)
            profile = tuple(counts[i] for i in range(6))
            if profile in maximum_five:
                rows[profile, moment_key].append((data, refinement))

    for profile in maximum_five:
        stats = counters.setdefault(profile, Counter())
        types = [(size, i, 0, label(i), i) for i, size in enumerate(profile)]
        isolate_count = (20 + sum(i * label(i) * n for i, n in enumerate(profile))) // 2
        for signature, incidences in matrices(profile):
            for refinement in weighted_choices(profile, incidences):
                stats["weighted"] += 1
                data = vectors(types, refinement)
                compatible = rows.get((profile, transpose_key(signature, data)))
                if not compatible:
                    continue
                stats["keys"] += 1
                if not graphic(types, refinement):
                    continue
                stats["graphic"] += 1
                sizes, options = isolates(types, refinement, "match")
                if not cliques(sizes, options, isolate_count):
                    continue
                stats["isolate"] += 1
                demand = required(data)
                good = [(other, ref) for other, ref in compatible if demand <= attainable(other)]
                if not good:
                    continue
                stats["forward"] += 1
                supplied = attainable(data)
                good = [(other, ref) for other, ref in good if required(other) <= supplied]
                if not good:
                    continue
                stats["mutual"] += 1
                stats["pairs"] += len(good)
                yield profile, refinement, good
        print(profile, dict(stats), flush=True)
        supports.cache_clear()


if __name__ == "__main__":
    results = list(mutual({}))
    print("refinements", len(results), flush=True)
