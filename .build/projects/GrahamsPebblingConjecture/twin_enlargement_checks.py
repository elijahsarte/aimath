"""Check the nine-site Lemke enlargement and export its finite certificate inputs."""

import argparse
from pathlib import Path

from fiber_projection_cnf import Formula
from fiber_requirements import backward_requirements
from finite_checks import compositions
from square_cut_search import square_geometry


def enlarged_factor():
    original, _ = square_geometry()
    base, new = 0, len(original)
    closed = tuple(sorted((base, *original[base])))
    enlarged = tuple((*row, new) if v in closed else row for v, row in enumerate(original)) + (closed,)
    projection = (*range(new), base)
    if not all(projection[u] == projection[v] or projection[u] in original[projection[v]]
               for v, row in enumerate(enlarged) for u in row):
        raise ValueError("The enlargement does not retract onto the original factor")
    if not all(v in enlarged[u] for v, row in enumerate(enlarged) for u in row):
        raise ValueError("The enlargement is not undirected")
    return enlarged


def check_profiles(graph, root, odd, output):
    """Cover every placement of size 9, or every ceiling profile of size 10.

    In the odd-two check, the minimal pile with positive ceiling score s is
    2s - 1. A requirement q > 0 is met when s is at least (q + 2) // 2.
    A ceiling profile of size 10 needs at most 19 pebbles in its minimal piles.
    """
    total = 10 if odd else 9
    requirements = backward_requirements(graph, root, 2 if odd else 1, 19 if odd else 9)
    if odd:
        requirements = tuple(sorted({tuple((q + 2) // 2 if q else 0 for q in row)
                                     for row in requirements}))

    threshold_masks = [[0] * (total + 1) for _ in graph]
    for i, row in enumerate(requirements):
        for v, required in enumerate(row):
            for amount in range(required, total + 1):
                threshold_masks[v][amount] |= 1 << i
    all_requirements = (1 << len(requirements)) - 1
    count = 0
    for profile in compositions(total, len(graph)):
        available = all_requirements
        for v, amount in enumerate(profile):
            available &= threshold_masks[v][amount]
        if not available:
            raise ValueError(("Uncovered factor profile", root, odd, profile))
        count += 1

    if output is not None:
        formula = Formula()
        stock = tuple((0, *(formula.new() for _ in range(total))) for _ in graph)
        for row in stock:
            for low, high in zip(row[1:], row[2:]):
                formula.add(low, -high)
        formula.count(tuple(lit for row in stock for lit in row[1:]), total)
        for row in requirements:
            if sum(row) <= total:
                formula.add(*(-stock[v][q] for v, q in enumerate(row) if q))
        formula.write(output / f"twin-root{root}-{'odd' if odd else 'one'}.cnf")
    return count


def verify_twin_enlargement(output=None):
    graph = enlarged_factor()
    counts = tuple(sum(check_profiles(graph, root, odd, output) for root in range(len(graph)))
                   for odd in (False, True))
    print(f"Verified {counts[0]:,} factor placements and {counts[1]:,} odd-two ceiling profiles.", flush=True)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Directory for the 18 factor certificate inputs")
    args = parser.parse_args()
    if args.output is not None:
        args.output.mkdir(parents=True, exist_ok=True)
    verify_twin_enlargement(args.output)
