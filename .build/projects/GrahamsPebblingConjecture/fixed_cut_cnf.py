"""Export exact necessary conditions for a specified deleted set and target."""

import argparse
from pathlib import Path

from fiber_projection_cnf import Formula, forbid_fiber_solutions, forbid_relay_paths
from fiber_requirements import original_factor_requirements
from path_constraints import append_layered_arrivals
from relay_capacity_cnf import append_relay_capacity_caps
from square_cut_search import square_geometry
from square_paths import MASS, ORDER, distances_from, square_action


def fixed_cut_formula(root, deleted):
    if not 0 <= root < ORDER or not 0 <= deleted < 1 << ORDER:
        raise ValueError("The root and cut must lie inside the original square")
    graph, _, action = square_action()
    factor, _ = square_geometry()
    height = distances_from(graph, root)
    occupied = {v for v in range(ORDER) if not deleted >> v & 1 and v != root}
    if not occupied:
        raise ValueError("The fixed support is empty")
    excess = MASS - len(occupied)
    formula = Formula()
    stock = tuple((0, *(formula.new() for _ in range(min(1 + excess, (1 << d) - 1)))) for d in height)
    for v, row in enumerate(stock):
        if v == root:
            continue
        formula.add(row[1] if v in occupied else -row[1])
        for lower, upper in zip(row[1:], row[2:]):
            formula.add(lower, -upper)
    formula.count(tuple(lit for row in stock for lit in row[2:]), excess)

    stabilizer = tuple(p for p in action if p[root] == root and {p[v] for v in occupied} == occupied)
    for v in range(ORDER):
        for u in sorted({p[v] for p in stabilizer} - {v}):
            for q, lit in enumerate(stock[u][1:], 1):
                formula.add(-lit, stock[v][q])
        stabilizer = tuple(p for p in stabilizer if p[v] == v)

    forbid_fiber_solutions(formula, stock, root, factor, original_factor_requirements())
    forbid_relay_paths(formula, stock, graph, root)
    append_layered_arrivals(formula, stock, graph, root, side_supply=True)
    append_relay_capacity_caps(formula, stock, graph, root)
    return formula


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=int)
    parser.add_argument("deleted", type=lambda value: int(value, 0))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    formula = fixed_cut_formula(args.root, args.deleted)
    formula.write(args.output)
    print(f"Wrote {formula.variables} variables and {len(formula.clauses)} clauses to {args.output}.")
