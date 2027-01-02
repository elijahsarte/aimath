"""OpenAI Codex. Fourth Gram moment and exact neighbor-list interval."""

from collections import Counter, defaultdict


def edge_sum_interval(refinement, weights):
    stubs = defaultdict(list)
    for (i, neighbors, _), weight in zip(refinement, weights, strict=True):
        for j in neighbors:
            stubs[i, j].append(weight)
    for group in stubs.values():
        group.sort()
    lower = upper = 0
    for pair, group in stubs.items():
        other = stubs[pair[::-1]]
        lower += sum(a * b for a, b in zip(group, reversed(other), strict=True))
        upper += sum(a * b for a, b in zip(group, other, strict=True))
    by_type = defaultdict(list)
    for k, (i, neighbors, _) in enumerate(refinement):
        by_type[i].append((k, Counter(neighbors)))
    smallest = largest = 0
    for k, (i, neighbors, _) in enumerate(refinement):
        for j, count in Counter(neighbors).items():
            eligible = sorted(weights[k] * weights[l] for l, demand in by_type[j]
                              if k != l and demand[i])
            if len(eligible) < count:
                return 1, 0
            smallest += sum(eligible[:count])
            largest += sum(eligible[-count:])
    return max(lower, smallest), min(upper, largest)


def row_moment(data):
    # R applied to its row-sum vector 1+4d.
    return sum((1 + 4 * d + 4 * gram_degree) ** 2 for _, d, _, gram_degree in data)


def opposite_interval(data, refinement):
    # C applied to the sign-matrix column sum 4v-1.
    weights = [4 * image + 4 * parity_label - 1 for parity_label, _, image, _ in data]
    lower, upper = edge_sum_interval(refinement, weights)
    constant = 24 * sum(x * x for x in weights) - sum(weights) ** 2
    return constant + 4 * lower, constant + 4 * upper, constant % 8


def agrees(moment, interval):
    lower, upper, residue = interval
    return lower <= moment <= upper and moment % 8 == residue


def check_transfer():
    from random import Random

    rng = Random(2723)
    n = 23
    for _ in range(32):
        matrix = [[rng.choice((-1, 1)) for _ in range(n)] for _ in range(n)]
        matrix = [[-v for v in row] if row.count(-1) % 2 else row for row in matrix]
        column_flips = [-1 if col.count(-1) % 2 else 1 for col in map(list, zip(*matrix))]
        matrix = [[sign * v for sign, v in zip(column_flips, row)] for row in matrix]
        transpose = list(zip(*matrix))

        def inner(xs, ys):
            return sum(a * b for a, b in zip(xs, ys, strict=True))

        def gram(rows):
            return [[inner(x, y) for y in rows] for x in rows]

        row_gram = gram(matrix)
        col_gram = gram(transpose)
        row_degree = [(sum(row) - 1) // 4 for row in row_gram]
        col_sums = list(map(sum, transpose))
        col_image = [inner(row, row_degree) for row in transpose]
        degree_image = [inner(row, row_degree) for row in row_gram]
        value = row_moment([(0, d, 0, rd) for d, rd in zip(row_degree, degree_image)])
        weights = [4 * image + r for image, r in zip(col_image, col_sums)]
        assert weights == [inner(row, col_sums) for row in col_gram]
        assert value == inner(weights, [inner(row, weights) for row in col_gram])
        edge_sum = 0
        for i in range(n):
            for j in range(n):
                if i != j:
                    assert (col_gram[i][j] + 1) % 4 == 0
                    edge_sum += weights[i] * weights[j] * ((col_gram[i][j] + 1) // 4)
        assert value == 24 * inner(weights, weights) - sum(weights) ** 2 + 4 * edge_sum
        assert (value - 24 * inner(weights, weights) + sum(weights) ** 2) % 8 == 0
    return 32


def check():
    from itertools import combinations

    n = 6
    edges = list(combinations(range(n), 2))
    weights = [5, -3, 2, 2, -1, 7]
    checked = 0
    sharpened = 0
    for chosen in range(1 << len(edges)):
        adjacent = [[] for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            if chosen >> k & 1:
                adjacent[i].append(j)
                adjacent[j].append(i)
        exact = sum(weights[i] * weights[j] for i in range(n) for j in adjacent[i])
        for types in ([0] * n, [i % 2 for i in range(n)], list(map(len, adjacent))):
            refinement = [(types[i], tuple(types[j] for j in a), 0)
                          for i, a in enumerate(adjacent)]
            lower, upper = edge_sum_interval(refinement, weights)
            assert lower <= exact <= upper and exact % 2 == 0
            all_stubs = defaultdict(list)
            for i, a in enumerate(adjacent):
                for j in a:
                    all_stubs[types[i], types[j]].append(weights[i])
            for group in all_stubs.values():
                group.sort()
            relaxed = sum(a * b for pair, group in all_stubs.items()
                          for a, b in zip(group, all_stubs[pair[::-1]], strict=True))
            assert upper <= relaxed
            sharpened += upper < relaxed
            checked += 1
    assert (checked, sharpened) == (98_304, 91_297)
    return checked, sharpened


if __name__ == "__main__":
    print(check_transfer(), check())
