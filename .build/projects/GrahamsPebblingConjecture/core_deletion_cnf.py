"""Export exact necessary conditions on a retained Lemke subproduct."""

import argparse
from itertools import combinations, permutations, product
from pathlib import Path

from fiber_projection_cnf import Formula, forbid_product_fiber_solutions, forbid_relay_paths
from fiber_requirements import backward_requirements, original_factor_requirements
from path_constraints import append_layered_arrivals
from ranked_purchases import append_ranked_purchases
from relay_capacity_cnf import append_relay_capacity_caps
from square_cut_search import square_geometry
from square_paths import distances_from
from tree_route_constraints import TreeCuts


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


def theta_layer_projections(original):
    """Give the retained sites and their incoming neighbors for each theta copy."""
    theta = tuple(map(set, core_factor(original, "theta")))
    twins = (3, 5, 7)
    for omitted in twins:
        first, second = (v for v in twins if v != omitted)
        kept = (0, 1, 2, first, 6, second)
        relabel = {v: i for i, v in enumerate(kept)}
        induced = tuple({relabel[w] for w in original[v] if w in relabel} for v in kept)
        incoming = {6: 4, 2: omitted}
        if induced != theta or any(v not in original[u] for v, u in incoming.items()):
            raise ValueError("The specified transfers require the original Lemke factor")
        yield kept, incoming


def theta_square_bound(root):
    """Return the checked rooted upper bound for the retained target."""
    coordinates = divmod(root, 8)
    long_path = (0, 1)
    other_sites = (2, 3, 5, 6, 7)
    if all(coordinate in long_path for coordinate in coordinates):
        return 38
    if any(coordinate in long_path for coordinate in coordinates) and any(
        coordinate in other_sites for coordinate in coordinates
    ):
        return 36
    raise ValueError("No certified theta-square bound covers these target coordinates")


def append_theta_square_caps(formula, stock, graph, root):
    """Apply checked rooted bounds after retaining both theta factors."""
    coordinates = divmod(root, 8)
    cap = theta_square_bound(root) - 1
    original, _ = square_geometry()
    projections = tuple(theta_layer_projections(original))
    cuts = TreeCuts(formula, stock, graph, root, distances_from(graph, root))
    for (kept_x, from_x), (kept_y, _) in product(projections, repeat=2):
        for transposed in (False, True):
            target_x, target_y = coordinates[::-1] if transposed else coordinates
            if target_x not in kept_x or target_y not in kept_y:
                continue

            def row(x, y):
                return stock[8 * y + x if transposed else 8 * x + y]

            projected = []
            for x in kept_x:
                for y in range(8):
                    own = row(x, y)[1:]
                    arrivals = row(from_x[x], y)[2::2] if x in from_x else ()
                    combined = cuts.merge(own, arrivals, len(own) + len(arrivals))
                    projected.extend(combined if y in kept_y else combined[1::2])
            formula.at_most(projected, cap)


def append_k33_retained_caps(formula, stock, graph, root):
    """Apply certified rooted bounds after deleting layers 0 and 1."""
    coordinates = divmod(root, 8)
    axes = tuple(axis for axis in range(2) if coordinates[axis] >= 2 and coordinates[1 - axis] != 1)
    if not axes:
        raise ValueError("No certified retained K3,3 product contains the original target")
    original, _ = square_geometry()
    core_factor(original, "bipartite")
    incoming = {2: 1, 6: 0}
    if any(receiver not in original[donor] for receiver, donor in incoming.items()):
        raise ValueError("The omitted layers must have adjacent gateways")
    for axis in axes:
        retained = []
        for v, row in enumerate(stock):
            retained.extend(row[2::2] if divmod(v, 8)[axis] < 2 else row[1:])
        formula.at_most(retained, 47)
    if len(axes) == 1:
        return
    cuts = TreeCuts(formula, stock, graph, root, distances_from(graph, root))
    for transposed in (False, True):
        def row(x, y):
            return stock[8 * y + x if transposed else 8 * x + y]

        retained = []
        for x in range(2, 8):
            for y in range(8):
                own = row(x, y)[1:]
                arrivals = row(incoming[x], y)[2::2] if x in incoming else ()
                combined = cuts.merge(own, arrivals, len(own) + len(arrivals))
                retained.extend(combined[1::2] if y < 2 else combined)
        formula.at_most(retained, 35)


def cycle_layer_projections(factor):
    """Find retained five-cycles and a gateway for every omitted layer."""
    for kept in combinations(range(len(factor)), 5):
        first, *tail = kept
        if not any(all(v in factor[u] for u, v in zip((first, *order), (*order, first)))
                   for order in permutations(tail)):
            continue
        incoming = {}
        for donor, neighbors in enumerate(factor):
            if donor in kept:
                continue
            gateway = next((v for v in neighbors if v in kept), None)
            if gateway is None:
                break
            incoming.setdefault(gateway, []).append(donor)
        else:
            yield kept, incoming


def append_cycle_retained_caps(formula, stock, graph, root):
    """Use the 45-pebble bound and the two-factor bounds 25 and 30.

    The second projection counts pairs after the first projection, including
    pairs formed from pebbles that arrived from different omitted layers.
    """
    factor, _ = square_geometry()
    cycles = tuple(cycle_layer_projections(factor))
    sixes = tuple((kept, {v: [u] for v, u in incoming.items()})
                  for kept, incoming in theta_layer_projections(factor))
    core_factor(factor, "bipartite")
    sixes += ((tuple(range(2, 8)), {2: [1], 6: [0]}),)
    cuts = TreeCuts(formula, stock, graph, root, distances_from(graph, root))
    coordinates = divmod(root, 8)
    for transposed in (False, True):
        first, second = coordinates[::-1] if transposed else coordinates

        def row(x, y):
            return stock[8 * y + x if transposed else 8 * x + y]

        for projections, is_cycle in ((cycles, True), (sixes, False)):
            second_cores = tuple((sites, 24 if is_cycle else 29) for sites, _ in cycles
                                 if second in sites)
            if is_cycle:
                second_cores += tuple((sites, 29) for sites, _ in sixes if second in sites)
            for kept, incoming in projections:
                if first not in kept:
                    continue
                if is_cycle:
                    formula.at_most([lit for x in range(8) for y in range(8)
                                     for lit in (row(x, y)[1:] if x in kept else row(x, y)[2::2])], 44)
                projected = []
                for x in kept:
                    for y in range(8):
                        combined = row(x, y)[1:]
                        for donor in incoming.get(x, ()):
                            pairs = row(donor, y)[2::2]
                            combined = cuts.merge(combined, pairs, len(combined) + len(pairs))
                        projected.append((y, combined))
                for other, cap in second_cores:
                    formula.at_most([lit for y, values in projected
                                     for lit in (values if y in other else values[1::2])], cap)


def inward_projections(factor, cores):
    """Choose a shortest path to the retained set and drain the farthest sites first."""
    distance = tuple(distances_from(factor, v) for v in range(len(factor)))
    for kept in cores:
        height = tuple(min(distance[v][u] for u in kept) for v in range(len(factor)))
        outside = sorted((v for v in range(len(factor)) if v not in kept),
                         key=lambda v: (-height[v], v))
        transfers = tuple((v, min(u for u in factor[v] if height[u] + 1 == height[v]))
                          for v in outside)
        yield kept, transfers


def four_cycle_projections(factor):
    """Retain four-cycles from the complete bipartite core."""
    core_factor(factor, "bipartite")
    cores = (left + right for left, right in product(combinations((2, 4, 6), 2),
                                                   combinations((3, 5, 7), 2)))
    return inward_projections(factor, cores)


def send_inward(cuts, available, transfers):
    for source, destination in transfers:
        pairs = available[source][1::2]
        own = available[destination]
        available[destination] = cuts.merge(own, pairs, len(own) + len(pairs))
        available[source] = ()


def append_inward_caps(formula, stock, graph, root, projections, cap):
    projections = tuple(projections)
    cuts = TreeCuts(formula, stock, graph, root, distances_from(graph, root))
    for axis, target in enumerate(divmod(root, 8)):
        def row(site, fiber):
            return stock[8 * fiber + site if axis else 8 * site + fiber][1:]

        for kept, transfers in projections:
            if target not in kept:
                continue
            retained = []
            for fiber in range(8):
                available = [row(site, fiber) for site in range(8)]
                send_inward(cuts, available, transfers)
                for site in kept:
                    retained.extend(available[site])
            formula.at_most(retained, cap)


def append_four_cycle_caps(formula, stock, graph, root):
    """Use the 36-pebble bound on L0 times C4 from the twin enlargement."""
    factor, _ = square_geometry()
    append_inward_caps(formula, stock, graph, root, four_cycle_projections(factor), 35)


def append_edge_retained_caps(formula, stock, graph, root):
    """Use the 16-pebble bound on the original factor times a two-site clique."""
    factor, _ = square_geometry()
    edges = ((v, u) for v, neighbors in enumerate(factor) for u in neighbors if v < u)
    append_inward_caps(formula, stock, graph, root, inward_projections(factor, edges), 15)


def append_centered_grid_caps(formula, stock, graph, root):
    """Retain a 3 by 3 grid whose center is the target in each coordinate."""
    factor, _ = square_geometry()
    cuts = TreeCuts(formula, stock, graph, root, distances_from(graph, root))
    coordinates = divmod(root, 8)
    for flipped in (False, True):
        first, second = coordinates[::-1] if flipped else coordinates
        first_cores = ((first, *leaves) for leaves in combinations(factor[first], 2))
        second_cores = ((second, *leaves) for leaves in combinations(factor[second], 2))
        second_steps = tuple(inward_projections(factor, second_cores))
        for kept_x, steps_x in inward_projections(factor, first_cores):
            columns = []
            for y in range(8):
                column = [stock[8*y+x if flipped else 8*x+y][1:] for x in range(8)]
                send_inward(cuts, column, steps_x)
                columns.append(column)
            for kept_y, steps_y in second_steps:
                retained = []
                for x in kept_x:
                    row = [column[x] for column in columns]
                    send_inward(cuts, row, steps_y)
                    for y in kept_y:
                        retained.extend(row[y])
                formula.at_most(retained, 8)


def build_core_formula(first_root, second_root, kind, *, ranked_purchases=False, both_core=False,
                       mass=None):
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
    formula.count(tuple(lit for row in stock for lit in row[1:]), len(graph) if mass is None else mass)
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
    parser.add_argument("--mass", type=int, help="Total pebble count, defaulting to the product order")
    args = parser.parse_args()
    if args.mass is not None and args.mass < 0:
        parser.error("the pebble count must be nonnegative")
    formula = build_core_formula(args.original_root, args.core_root, args.core,
                                 ranked_purchases=args.ranked_purchases, both_core=args.both_core,
                                 mass=args.mass)
    formula.write(args.output)
    print(f"Wrote {formula.variables} variables and {len(formula.clauses)} clauses to {args.output}.")


if __name__ == "__main__":
    main()
