"""OpenAI Codex. Test dual star profiles and coupled sign-block margins."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from dual_cut import witness
from dual_four import dual_profiles
from isolate_nullity import isolate_nullity_lower
from shape_five import known_degree_case, label_edge_test
from two_four_low import full_stars, shapes


def bipartite(row_sums, column_sums):
    if sum(row_sums) != sum(column_sums) or min(*row_sums, *column_sums) < 0:
        return False
    chosen = 0
    for k, degree in enumerate(sorted(row_sums, reverse=True), 1):
        chosen += degree
        if chosen > sum(min(k, d) for d in column_sums):
            return False
    return True


def subset_sums(profile, low, high):
    """Return the signed sums into the low- and high-label blocks."""
    sums = []
    for degree, label in profile:
        total = 4*label - 1
        weighted = degree + label
        high_sum, residue = divmod(weighted - low*total, high - low)
        if residue:
            return None
        sums.append((total - high_sum, high_sum))
    return sums


def compatible_margins(rows, columns):
    row_labels = sorted({u for _, u in rows})
    column_labels = sorted({v for _, v in columns})
    if len(row_labels) != 2 or len(column_labels) != 2:
        return None
    row_sums = subset_sums(rows, *column_labels)
    column_sums = subset_sums(columns, *row_labels)
    if row_sums is None or column_sums is None:
        return False

    for i, u in enumerate(row_labels):
        for j, v in enumerate(column_labels):
            signed_rows = [sums[j] for (_, label), sums in zip(rows, row_sums) if label == u]
            signed_columns = [sums[i] for (_, label), sums in zip(columns, column_sums) if label == v]
            row_totals = [s + len(signed_columns) for s in signed_rows]
            column_totals = [s + len(signed_rows) for s in signed_columns]
            if any(x % 2 for x in row_totals + column_totals):
                return False
            if not bipartite([x//2 for x in row_totals], [x//2 for x in column_totals]):
                return False
    return True


@lru_cache(maxsize=4096)
def local_positive_counts(degree, label, capacities):
    length = sum(count for _, count in capacities)
    total = (length + 4*label - 1) // 2
    weighted = degree + label + sum(v*count for v, count in capacities)
    if weighted % 2:
        return ()
    return tuple(counts for counts in product(*(range(count + 1) for _, count in capacities))
                 if sum(counts) == total
                 and sum(v*x for (v, _), x in zip(capacities, counts)) == weighted // 2)


def block_totals(profiles, capacities):
    totals = {(0,)*len(capacities)}
    for degree, label in profiles:
        choices = local_positive_counts(degree, label, capacities)
        totals = {tuple(a+b for a,b in zip(old, new)) for old in totals for new in choices}
        if not totals:
            break
    return totals


def consistent_totals(rows, columns):
    if not all(rows) or not all(columns):
        return False
    order = sorted(range(len(rows)), key=lambda i: len(rows[i]))

    def visit(depth, candidates):
        if depth == len(rows):
            return True
        i = order[depth]
        for row in rows[i]:
            filtered = [tuple(option for option in previous if option[i] == entry)
                        for entry, previous in zip(row, candidates)]
            if all(filtered) and visit(depth + 1, filtered):
                return True
        return False

    return visit(0, columns)


@lru_cache(maxsize=16384)
def aggregate_margins(rows, columns):
    row_types = tuple(sorted(Counter(u for _,u in rows).items()))
    column_types = tuple(sorted(Counter(v for _,v in columns).items()))
    from_rows = [block_totals([item for item in rows if item[1] == u], column_types)
                 for u, _ in row_types]
    from_columns = [block_totals([item for item in columns if item[1] == v], row_types)
                    for v, _ in column_types]
    return consistent_totals(from_rows, from_columns)


def check_bipartite():
    checked = 0
    for n,m in product(range(1, 4), repeat=2):
        possible = set()
        for entries in product((0, 1), repeat=n*m):
            rows = tuple(sum(entries[i*m:(i + 1)*m]) for i in range(n))
            columns = tuple(sum(entries[j::m]) for j in range(m))
            possible.add((rows, columns))
        for rows, columns in product(product(range(m + 1), repeat=n), product(range(n + 1), repeat=m)):
            assert bipartite(rows, columns) == ((rows, columns) in possible)
            checked += 1
    return checked


def check_sign_margins():
    def check_matrix(matrix):
        transpose = list(zip(*matrix))
        u = [(sum(row) + 1)//4 for row in matrix]
        v = [(sum(column) + 1)//4 for column in transpose]
        rows = [(sum(a*b for a,b in zip(row, v)) - label, label) for row,label in zip(matrix,u)]
        columns = [(sum(a*b for a,b in zip(column, u)) - label, label)
                   for column,label in zip(transpose,v)]
        assert compatible_margins(rows, columns) is not False
        assert aggregate_margins(tuple(sorted(rows)), tuple(sorted(columns)))

    check_matrix(witness())
    rng = Random(327)
    checked = 1
    for n in (3, 5, 7, 9):
        parity = ((n - 3) // 2) % 2
        for _ in range(32):
            bits = [[rng.randrange(2) for _ in range(n - 1)] for _ in range(n - 1)]
            for row in bits:
                row.append((parity - sum(row)) % 2)
            bits.append([(parity - sum(row[j] for row in bits)) % 2 for j in range(n)])
            matrix = [[1 - 2*bit for bit in row] for row in bits]
            check_matrix(matrix)
            checked += 1
    return checked


def screen(m, start, stop):
    stars = list(full_stars(m, dual_edge_sum=m))
    allowed = {tuple(sorted(rows)) for rows, *_ in stars}
    if m == 27:
        assert len(stars) == 44 and len(allowed) == 5
    if m == 25:
        assert len(stars) == 37
    if not 0 <= start < stop <= len(stars):
        raise ValueError("expected a nonempty subrange of the indexed stars")
    totals = Counter()
    for index, (rows, known, q, residual, surplus, labels) in enumerate(stars[start:stop], start):
        counts = Counter()
        row_isolates = sum(d == 0 for d,_ in rows)
        for types, incidence in shapes(m, rows, known, q, residual, surplus):
            counts["shapes"] += 1
            survivor_bounds = []
            weighted = sum(types[i][3] * types[j][3] * edges
                           for i, row in enumerate(incidence) for j, edges in enumerate(row))
            for v in labels:
                for profile in dual_profiles(m, tuple(rows), v, weighted):
                    if not label_edge_test(rows, profile) or known_degree_case(profile):
                        continue
                    counts["duals"] += 1
                    reverse = tuple(sorted((d,u) for u,d in profile))
                    margins = compatible_margins(rows, reverse)
                    if margins is not None:
                        counts["two_labels"] += 1
                        if not margins:
                            counts["margin_rejected"] += 1
                    aggregate = aggregate_margins(tuple(sorted(rows)), reverse)
                    if not aggregate:
                        counts["aggregate_rejected"] += 1
                    degrees = [d for d, _ in reverse]
                    reverse_pass = True
                    if max(degrees) == 4 and degrees.count(4) == 2:
                        counts["two_centers"] += 1
                        if reverse not in allowed:
                            counts["reverse_rejected"] += 1
                            reverse_pass = False
                    if reverse_pass and margins is not False and aggregate:
                        bound = isolate_nullity_lower(row_isolates, degrees.count(0)) if row_isolates else 0
                        survivor_bounds.append(bound)
            if survivor_bounds:
                counts["surviving_shapes"] += 1
                if min(survivor_bounds):
                    counts["positive_kernel_bound"] += 1
        print(index, dict(counts), flush=True)
        totals.update(counts)
    return totals


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("range", type=int, nargs="*", metavar="N",
                        help="optional edge count and zero-based start and stop indices")
    args = parser.parse_args()
    if args.range:
        if len(args.range) != 3:
            parser.error("expected M START STOP")
        print(dict(screen(*args.range)))
    else:
        print(check_bipartite(), check_sign_margins())
