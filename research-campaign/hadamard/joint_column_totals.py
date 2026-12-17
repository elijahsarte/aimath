"""Exact two-sided block-total CSP for paired 28-edge refinements.

`lift28.check(a,b)` gives every currently admissible aggregate row-block sum
for one column in each block. `check(b,a)` gives the transposed row choices.
For each column class we sum its admissible vectors over its multiplicity;
the row class totals must then match entrywise. This is necessary for one
underlying sign matrix. It is not sufficient: block totals need not realize
the chosen individual margins, and no determinant proof is claimed.
"""

from argparse import ArgumentParser

from collision import cross
from lift28 import check

MAX_SUMS_PER_DOMAIN = 50_000
MAX_TRANSITIONS_PER_DOMAIN = 2_000_000


class DomainBudgetExceeded(RuntimeError):
    pass


def sum_domain(options, multiplicity):
    """All vector sums of `multiplicity` independently allowed choices."""
    if not options:
        return set()
    dimension = len(options[0])
    current = {(0,) * dimension}
    for _ in range(multiplicity):
        transitions = len(current) * len(options)
        if transitions > MAX_TRANSITIONS_PER_DOMAIN:
            raise DomainBudgetExceeded(("transitions", transitions, len(current), len(options)))
        current = {
            tuple(x + y for x, y in zip(total, choice))
            for total in current for choice in options
        }
        if len(current) > MAX_SUMS_PER_DOMAIN:
            raise DomainBudgetExceeded(("states", len(current), len(options)))
    return current


def joint_totals(a, b):
    column_options = check(a, b)
    row_options = check(b, a)
    if not column_options or not row_options:
        return False, 0, (), (), 0
    assert len(column_options) == len(b[1])
    assert len(row_options) == len(a[1])

    # A matrix Y of block totals has column j in C[j] and row i in R[i].
    columns = [sum_domain(opts, size) for opts, size in zip(column_options, b[1])]
    rows = [sum_domain(opts, size) for opts, size in zip(row_options, a[1])]
    assert all(len(v) > 0 for v in columns + rows)
    order = sorted(range(len(columns)), key=lambda j: (len(columns[j]), j))
    filtered_rows = [tuple(sorted(v)) for v in rows]
    nodes = 0
    witness = [None] * len(columns)

    def visit(depth, active_rows):
        nonlocal nodes
        nodes += 1
        if depth == len(order):
            return True
        j = order[depth]
        for column in sorted(columns[j]):
            next_rows = []
            for i, options in enumerate(active_rows):
                compatible = tuple(row for row in options if row[j] == column[i])
                if not compatible:
                    break
                next_rows.append(compatible)
            else:
                witness[j] = column
                if visit(depth + 1, next_rows):
                    return True
        return False

    found = visit(0, filtered_rows)
    if found:
        assert all(witness[j] in columns[j] for j in range(len(columns)))
        assert all(tuple(witness[j][i] for j in range(len(columns))) in rows[i]
                   for i in range(len(rows)))
    return found, nodes, tuple(map(len, columns)), tuple(map(len, rows)), tuple(witness) if found else ()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-pairs", type=int, default=54,
                        help="maximum prefix of transpose-compatible pairs to process")
    args = parser.parse_args()
    if args.max_pairs < 1:
        raise ValueError("--max-pairs must be positive")
    pairs = 0
    witnesses = 0
    exhausted_failures = []
    budget_skips = []
    total_nodes = 0
    largest_domain = 0
    for index, (a, b) in enumerate(cross()):
        if index >= args.max_pairs:
            break
        pairs += 1
        try:
            found, nodes, csizes, rsizes, witness = joint_totals(a, b)
        except DomainBudgetExceeded as exc:
            budget_skips.append((index, exc.args[0]))
            print({"pair": index, "status": "domain budget exceeded",
                   "budget": exc.args[0]}, flush=True)
            continue
        total_nodes += nodes
        largest_domain = max(largest_domain, *(csizes + rsizes))
        if found:
            witnesses += 1
        else:
            exhausted_failures.append(index)
        print({"pair": index, "status": "witness" if found else "exhaustively infeasible",
               "nodes": nodes,
               "column_domain_sizes": csizes, "row_domain_sizes": rsizes}, flush=True)
        if index == 0 and witness:
            print({"pair_zero_block_total_matrix": tuple(
                tuple(witness[j][i] for j in range(len(witness)))
                for i in range(len(witness[0])))}, flush=True)
    if args.max_pairs >= 54:
        assert pairs == 54
    print({"pairs_processed": pairs, "block_total_witnesses": witnesses,
           "exhausted_infeasible_pairs": tuple(exhausted_failures),
           "budget_skipped_pairs": tuple(budget_skips),
           "total_csp_nodes": total_nodes, "largest_domain": largest_domain,
           "scope": "necessary exact aggregate-total screen only"}, flush=True)


if __name__ == "__main__":
    main()
