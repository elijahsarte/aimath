"""OpenAI Codex. Cubic and quartic trace constraints for binary Gram pairs."""

from collections import Counter
from itertools import combinations, islice
from math import comb

from dual_four import dual_profiles
from pair import RECORD
from shape_five import known_degree_case, label_edge_test
from shape_four import solve
from two_four_low import full_stars, shapes
from walk_four import graphic, refine as walks


def determinant_bound(sizes, incidence, neighbor_profiles=()):
    """Return an exact Fischer upper bound as integer numerator and denominator."""
    gram = [[4*incidence[i][j] - a*b + 24*a*(i == j)
             for j,b in enumerate(sizes)] for i,a in enumerate(sizes)]
    _, numerator = solve(gram, [0]*len(sizes))
    compressed_det = numerator
    denominator = 1
    costs = {}
    for i, size in enumerate(sizes):
        denominator *= size
        if size > 1:
            pairs = size*(size - 1)
            top = 24*pairs - 4*incidence[i][i]
            bottom = pairs
            if neighbor_profiles:
                loss = 0
                for kind, neighbors, _ in neighbor_profiles:
                    if kind != i:
                        continue
                    degrees = Counter(neighbors)
                    vector = tuple(4*(size*degrees[j] - amount) for j, amount in enumerate(incidence[i]))
                    if vector not in costs:
                        solution, _ = solve(gram, vector)
                        costs[vector] = sum(a*b for a,b in zip(vector, solution))
                    loss += costs[vector]
                scale = compressed_det * size
                top = top * scale - loss
                bottom *= scale
                if top <= 0:
                    return 0, 1
            numerator *= top**(size - 1)
            denominator *= bottom**(size - 1)
    return numerator, denominator


def degree_bounds(degrees):
    wedges = sum(comb(d, 2) for d in degrees)
    return wedges // 3, max(0, max(degrees) - 1) * wedges // 4


def spectral_match(types, incidence, dual):
    row_degrees = [d for count, _, _, _, d in types for _ in range(count)]
    column_degrees = sorted(d for _, d in dual)
    square_difference = sum(d*d for d in row_degrees) - sum(d*d for d in column_degrees)
    if square_difference % 8:
        return False
    row_triangles, row_squares = degree_bounds(row_degrees)
    column_triangles, column_squares = degree_bounds(column_degrees)
    if not -column_triangles <= square_difference // 8 <= row_triangles:
        return False
    row_product = sum(types[i][4] * types[j][4] * edges
                      for i, row in enumerate(incidence) for j, edges in enumerate(row))
    base = row_product - (len(row_degrees) + 8) * square_difference // 4
    stubs = [d for d in column_degrees for _ in range(d)]
    assert len(stubs) % 2 == 0
    lower = 2 * sum(a*b for a,b in zip(stubs[:len(stubs)//2], reversed(stubs)))
    upper = 2 * sum(a*b for a,b in zip(stubs[::2], stubs[1::2]))
    lower = max(lower, base - 8*row_squares)
    upper = min(upper, base + 8*column_squares)
    return lower + (base - lower) % 8 <= upper


def check_moments():
    checked = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = [[0]*n for _ in range(n)]
            for bit, (a,b) in enumerate(pairs):
                if (mask >> bit) & 1:
                    adj[a][b] = adj[b][a] = 1
            degrees = [sum(row) for row in adj]
            edges = mask.bit_count()
            power_one = [[4*x - 1 for x in row] for row in adj]
            power_two = [[sum(x*y for x,y in zip(a,b)) for b in power_one] for a in power_one]
            observed_cube = sum(x*y for a,b in zip(power_one,power_two) for x,y in zip(a,b))
            observed_fourth = sum(x*x for row in power_two for x in row)
            triangles = sum(adj[a][b] * adj[b][c] * adj[a][c] for a,b,c in combinations(range(n), 3))
            codegrees = [sum(x*y for x,y in zip(adj[a],adj[b])) for a,b in pairs]
            squares = sum(comb(d, 2) for d in codegrees) // 2
            degree_norm = sum(d*d for d in degrees)
            product = 2 * sum(degrees[a]*degrees[b]*adj[a][b] for a,b in pairs)
            assert observed_cube == 384*triangles - 48*degree_norm + 24*n*edges - n**3
            predicted_fourth = (256*(2*degree_norm - 2*edges + 8*squares) - 256*product
                                + 64*n*degree_norm + 32*(2*edges)**2 - 32*n*n*edges + n**4)
            assert observed_fourth == predicted_fourth
            triangle_bound, square_bound = degree_bounds(degrees)
            assert triangles <= triangle_bound and squares <= square_bound
            types = [(1, 0, 0, 0, d) for d in degrees]
            assert spectral_match(types, adj, [(0,d) for d in degrees])
            exact_gram = [[24*(i == j) + power_one[i][j] for j in range(n)] for i in range(n)]
            _, actual = solve(exact_gram, [0]*n)
            for partition in ([list(range(n))], [[0], list(range(1, n))], [[i] for i in range(n)]):
                sizes = [len(group) for group in partition]
                counts = [[sum(adj[a][b] for a in group for b in other) for other in partition]
                          for group in partition]
                numerator, denominator = determinant_bound(sizes, counts)
                assert actual*denominator <= numerator
                profiles = [(i, tuple(j for j, others in enumerate(partition) for b in others if adj[a][b]), 0)
                            for i, group in enumerate(partition) for a in group]
                improved_num, improved_den = determinant_bound(sizes, counts, profiles)
                assert actual*improved_den <= improved_num
                assert improved_num*denominator <= numerator*improved_den
                if len(partition) == n:
                    assert actual*denominator == numerator
            checked += 1
    return checked


def screen(m, start, stop, *, walk_check=False):
    stars = profiles = matched = determinant_profiles = 0
    graphical_walks = accepted_walks = 0
    for rows, known, q, residual, surplus, labels in islice(full_stars(m), start, stop):
        stars += 1
        for types, incidence in shapes(m, rows, known, q, residual, surplus):
            weighted = sum(types[i][3] * types[j][3] * edges
                           for i, row in enumerate(incidence) for j, edges in enumerate(row))
            compatible = []
            for v in labels:
                for profile in dual_profiles(m, tuple(rows), v, weighted):
                    if label_edge_test(rows, profile) and not known_degree_case(profile):
                        compatible.append(profile)
            if not compatible:
                continue
            profiles += len(compatible)
            matched += sum(spectral_match(types, incidence, profile) for profile in compatible)
            sizes = [kind[0] for kind in types]
            numerator, denominator = determinant_bound(sizes, incidence)
            if numerator >= RECORD**2 * denominator:
                determinant_profiles += len(compatible)
                if walk_check:
                    for neighbors in walks(types, incidence):
                        if graphic(types, neighbors):
                            graphical_walks += 1
                            top, bottom = determinant_bound(sizes, incidence, neighbors)
                            accepted_walks += top >= RECORD**2 * bottom
    assert stars == stop - start
    if walk_check:
        return stars, profiles, matched, determinant_profiles, graphical_walks, accepted_walks
    return stars, profiles, matched, determinant_profiles


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("range", type=int, nargs="*", metavar="N",
                        help="optional edge count and zero-based start and stop indices")
    parser.add_argument("--walk", action="store_true", help="also run the refined determinant test")
    args = parser.parse_args()
    if args.range:
        if len(args.range) != 3 or not 0 <= args.range[1] < args.range[2]:
            parser.error("expected M START STOP with 0 <= START < STOP")
        print(screen(*args.range, walk_check=args.walk))
    else:
        print(check_moments())
