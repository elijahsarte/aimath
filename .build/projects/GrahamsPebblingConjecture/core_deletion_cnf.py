"""Export exact necessary conditions on a retained Lemke subproduct."""

import argparse
from itertools import permutations
from pathlib import Path

from fiber_projection_cnf import Formula, forbid_product_fiber_solutions, forbid_relay_paths
from fiber_requirements import backward_requirements, original_factor_requirements
from path_constraints import append_layered_arrivals
from ranked_purchases import append_ranked_purchases
from relay_capacity_cnf import append_relay_capacity_caps
from square_cut_search import square_geometry
from square_paths import distances_from


def rooted_automorphisms(graph, root):
    return tuple(p for p in permutations(range(len(graph))) if p[root] == root
                 and all({p[u] for u in row} == set(graph[p[v]]) for v, row in enumerate(graph)))


def core_factor(original, kind):
    if kind == "bipartite":
        first, second = (2, 4, 6), (3, 5, 7)
        if any(v not in original[u] for u in first for v in second):
            raise ValueError("The retained sites must contain the specified complete bipartite graph")
        return tuple(tuple(range(3, 6)) if i < 3 else tuple(range(3)) for i in range(6))
    if kind == "theta":
        kept = (0, 1, 2, 5, 6, 7)
        return tuple(tuple(j for j, w in enumerate(kept) if w in original[v]) for v in kept)
    raise ValueError(f"Unknown retained factor {kind!r}")


def build_core_formula(first_root, second_root, kind, *, ranked_purchases=False, both_core=False):
    original, _ = square_geometry()
    core = core_factor(original, kind)
    left = core if both_core else original
    width = len(core)
    if not 0 <= first_root < len(left) or not 0 <= second_root < width:
        raise ValueError("The selected root is outside the retained product")
    root = width * first_root + second_root
    graph = tuple(tuple(width * u + j for u in left[i]) + tuple(width * i + v for v in core[j])
                  for i in range(len(left)) for j in range(width))
    height = distances_from(graph, root)
    formula = Formula()
    stock = tuple((0, *(formula.new() for _ in range((1 << d) - 1))) for d in height)
    for row in stock:
        for lower, upper in zip(row[1:], row[2:]):
            formula.add(lower, -upper)
    formula.count(tuple(lit for row in stock for lit in row[1:]), len(graph))
    symmetries = tuple(tuple(width * a[i] + b[j] for i in range(len(left)) for j in range(width))
                       for a in rooted_automorphisms(left, first_root)
                       for b in rooted_automorphisms(core, second_root))
    for v in range(len(graph)):
        for w in sorted({p[v] for p in symmetries} - {v}):
            for q, lit in enumerate(stock[w][1:], 1):
                formula.add(-lit, stock[v][q])
        symmetries = tuple(p for p in symmetries if p[v] == v)
    requirements = {(v, demand): backward_requirements(core, v, demand, width * demand)
                    for v in range(width) for demand in range(1, 5)}
    left_requirements = requirements if both_core else original_factor_requirements()
    forbid_product_fiber_solutions(formula, stock, root, left, core, left_requirements, requirements)
    forbid_relay_paths(formula, stock, graph, root)
    append_layered_arrivals(formula, stock, graph, root, side_supply=True)
    if ranked_purchases:
        append_relay_capacity_caps(formula, stock, graph, root)
        distance = tuple(distances_from(graph, v) for v in range(len(graph)))
        for source, row in enumerate(stock):
            if len(row) > 16:
                append_ranked_purchases(formula, stock, distance, root, source, 16)
    return formula


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original_root", type=int)
    parser.add_argument("core_root", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", choices=("bipartite", "theta"), default="bipartite")
    parser.add_argument("--ranked-purchases", action="store_true")
    parser.add_argument("--both-core", action="store_true")
    args = parser.parse_args()
    formula = build_core_formula(args.original_root, args.core_root, args.core,
                                 ranked_purchases=args.ranked_purchases, both_core=args.both_core)
    formula.write(args.output)
    print(f"Wrote {formula.variables} variables and {len(formula.clauses)} clauses to {args.output}.")


if __name__ == "__main__":
    main()
