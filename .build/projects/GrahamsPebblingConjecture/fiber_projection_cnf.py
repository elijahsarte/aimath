"""Export necessary conditions for an unsolved placement on the original square."""

import argparse
import json
from pathlib import Path

from fiber_requirements import original_factor_requirements
from occupied_upgrade_cnf import append_pair_separators, append_upgrade_separators
from path_constraints import append_layered_arrivals, append_path_arrivals, append_path_constraints
from ranked_purchases import append_ranked_purchases
from relay_capacity_cnf import append_relay_capacity_caps
from square_cut_search import square_geometry
from square_paths import MASS, ORDER, distances_from, square_action
from tree_route_constraints import TreeCuts, routing_program


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        self.clauses.append(literals)

    def at_most(self, literals, bound):
        """Track the lower bounds reached by each prefix of the count."""
        if bound < 0:
            self.add()
            return
        if bound >= len(literals):
            return
        if not bound:
            for literal in literals:
                self.add(-literal)
            return
        previous = ()
        for i, literal in enumerate(literals):
            if len(previous) == bound:
                self.add(-literal, -previous[-1])
            if i + 1 == len(literals):
                break
            current = tuple(self.new() for _ in range(min(bound, i + 1)))
            self.add(-literal, current[0])
            for j, found in enumerate(previous):
                self.add(-found, current[j])
                if j + 1 < len(current):
                    self.add(-literal, -found, current[j + 1])
            previous = current

    def count(self, literals, count):
        self.at_most(literals, count)
        self.at_most(tuple(-p for p in literals), len(literals) - count)

    def count_thresholds(self, literals, cap):
        """Return literals equivalent to reaching each count from one to cap."""
        previous = ()
        for literal in literals:
            current = tuple(self.new() for _ in range(min(cap, len(previous) + 1)))
            for i, reached in enumerate(current):
                if i < len(previous):
                    same = previous[i]
                    self.add(-same, reached)
                    self.add(-reached, same, literal)
                    if i:
                        self.add(-reached, same, previous[i - 1])
                else:
                    self.add(-reached, literal)
                    if i:
                        self.add(-reached, previous[i - 1])
                if i:
                    self.add(-literal, -previous[i - 1], reached)
                else:
                    self.add(-literal, reached)
            previous = current
        return previous

    def write(self, path):
        with path.open("w", encoding="ascii") as output:
            print(f"p cnf {self.variables} {len(self.clauses)}", file=output)
            for clause in self.clauses:
                print(*clause, 0, file=output)


def stock_variables(formula, graph, action, root, support, maximum, support_upper=None,
                    count_excess=False, antipodal_cap=None):
    distance = distances_from(graph, root)
    caps = {max(distance): antipodal_cap} if antipodal_cap is not None else {}
    stock = tuple((0, *(formula.new() for _ in range(min(caps.get(d, maximum), (1 << d) - 1))))
                  for d in distance)
    for row in stock:
        for low, high in zip(row[1:], row[2:]):
            formula.add(low, -high)
    occupied = tuple(row[1] for row in stock if len(row) > 1)
    if count_excess:
        # At mass 64 each hole accounts for one excess pebble.
        excess = tuple(p for row in stock for p in row[2:])
        fixed_holes = ORDER - len(occupied)
        upper = MASS - support
        lower = max(fixed_holes, MASS - (support if support_upper is None else support_upper))
        if len(excess) < lower or upper < lower:
            formula.add()
            return stock
        extras = formula.count_thresholds(excess, upper + 1)
        missing = formula.count_thresholds(tuple(-p for p in occupied), upper)
        formula.add(extras[lower - 1])
        if upper < len(extras):
            formula.add(-extras[upper])
        for i, hole in enumerate(missing):
            threshold = i + fixed_holes
            if threshold < len(extras):
                formula.add(-hole, extras[threshold])
                formula.add(hole, -extras[threshold])
            else:
                formula.add(-hole)
    else:
        formula.count(tuple(p for row in stock for p in row[1:]), MASS)
        if support_upper is None:
            formula.count(occupied, support)
        else:
            formula.at_most(occupied, support_upper)
            formula.at_most(tuple(-p for p in occupied), len(occupied) - support)

    stabilizer = tuple(p for p in action if p[root] == root)
    order = sorted(range(ORDER), key=lambda v: (len(stock[v]), v))
    for v in order:
        for u in sorted({p[v] for p in stabilizer if p[v] != v}):
            for a, b in zip(stock[v][1:], stock[u][1:], strict=True):
                formula.add(a, -b)
        stabilizer = tuple(p for p in stabilizer if p[v] == v)
    return stock


def forbid_fiber_solutions(formula, stock, root, factor, requirements):
    forbid_product_fiber_solutions(formula, stock, root, factor, factor, requirements, requirements)


def forbid_product_fiber_solutions(formula, stock, root, left, right, left_requirements, right_requirements):
    width = len(right)
    x, y = divmod(root, width)
    directions = (
        (left, x, right, y, left_requirements, right_requirements, lambda i, j: width * i + j),
        (right, y, left, x, right_requirements, left_requirements, lambda i, j: width * j + i),
    )
    for source, axis_root, target, finish, source_requirements, target_requirements, site in directions:
        for meet, distance in enumerate(distances_from(source, axis_root)):
            demand = 1 << distance
            if demand > 4:
                continue
            offers = []
            for j in range(len(target)):
                fiber = tuple(stock[site(i, j)] for i in range(len(source)))
                output = (0, *(formula.new() for _ in range(4)))
                offers.append(output)
                for q in range(1, 5):
                    if q > 1:
                        formula.add(-output[q], output[q - 1])
                    for needed in source_requirements[meet, q]:
                        if all(k < len(row) for row, k in zip(fiber, needed, strict=True)):
                            formula.add(output[q], *(-fiber[i][k] for i, k in enumerate(needed) if k))
            for needed in target_requirements[finish, demand]:
                if max(needed) <= 4:
                    formula.add(*(-offers[j][k] for j, k in enumerate(needed) if k))


def forbid_relay_paths(formula, stock, graph, root):
    """An unsolved empty relay has at most one occupied vertex to bypass.

    Removing that vertex separates the relay from all pairs. A relay with
    one pebble must already have this separation without removing a vertex.
    A vertex holding four pebbles cannot serve as a one-packet separator.
    """
    for relay in graph[root]:
        live = tuple(v for v, row in enumerate(stock) if len(row) > 1 and v != relay)
        reach = {v: formula.new() for v in live}
        removed = {v: formula.new() for v in live}
        formula.at_most(tuple(removed.values()), 1)
        for v in live:
            floor = stock[v]
            formula.add(-reach[v], floor[1])
            formula.add(-reach[v], -removed[v])
            if len(floor) > 2:
                formula.add(-reach[v], -floor[2])
            if len(floor) > 4:
                formula.add(-removed[v], -floor[4])
            formula.add(-removed[v], -stock[relay][1])
            if relay in graph[v]:
                formula.add(-floor[1], removed[v], reach[v])
            for w in graph[v]:
                if w in reach:
                    formula.add(-reach[v], -stock[w][1], removed[w], reach[w])


def build_formula(root, support, maximum, *, support_upper=None, use_paths=False, compact_paths=False,
                  layered_paths=False, require_maximum=False, minimum_largest_pile=None,
                  count_excess=False, side_supply=False, relay_capacity=False,
                  upgrade_separators=False, isolated_target=False, route_trees=(), purchase_source=None,
                  minimum_source_stock=None, theta_square_caps=False, route_programs=(),
                  k33_retained_caps=False, pair_separators=False, cycle_retained_caps=False,
                  antipodal_cap=None, four_cycle_caps=False, edge_retained_caps=False,
                  centered_grid_caps=False):
    if not 0 <= root < ORDER or not 1 <= support < ORDER or not 1 <= maximum < MASS:
        raise ValueError("Root, support or maximum stock is outside the square")
    if support_upper is not None and not support <= support_upper < ORDER:
        raise ValueError("Support interval is outside the square")
    if minimum_largest_pile is not None and not 1 <= minimum_largest_pile <= maximum:
        raise ValueError("Minimum largest pile is outside the stock interval")
    if antipodal_cap is not None and not 0 <= antipodal_cap <= maximum:
        raise ValueError("Antipodal cap is outside the stock interval")
    if sum((use_paths, compact_paths, layered_paths)) > 1:
        raise ValueError("Select one path encoding")
    if side_supply and not layered_paths:
        raise ValueError("Side supply requires layered paths")
    graph, _, action = square_action()
    if purchase_source is not None:
        if not 0 <= purchase_source < ORDER:
            raise ValueError("The purchasing site is outside the square")
        action = tuple(p for p in action if p[purchase_source] == purchase_source)
    factor, _ = square_geometry()
    formula = Formula()
    stock = stock_variables(formula, graph, action, root, support, maximum, support_upper,
                            count_excess, antipodal_cap)
    lower = maximum if require_maximum else minimum_largest_pile
    if lower is not None:
        formula.add(*(row[lower] for row in stock if len(row) > lower))
    forbid_fiber_solutions(formula, stock, root, factor, original_factor_requirements())
    forbid_relay_paths(formula, stock, graph, root)
    if use_paths:
        append_path_constraints(formula, stock, graph, root)
    if compact_paths:
        append_path_arrivals(formula, stock, graph, root)
    if layered_paths:
        append_layered_arrivals(formula, stock, graph, root, side_supply=side_supply)
    if relay_capacity:
        append_relay_capacity_caps(formula, stock, graph, root)
    if upgrade_separators:
        append_upgrade_separators(formula, stock, graph, root)
    if pair_separators:
        append_pair_separators(formula, stock, graph, root)
    if isolated_target:
        for relay in graph[root]:
            formula.add(-stock[relay][1])
    if purchase_source is not None or minimum_source_stock is not None:
        if (purchase_source is None or minimum_source_stock is None
                or not 1 <= minimum_source_stock < len(stock[purchase_source])):
            raise ValueError("Select a purchasing site and a feasible positive minimum stock there")
        formula.add(stock[purchase_source][minimum_source_stock])
        distance = tuple(distances_from(graph, v) for v in range(ORDER))
        apex_height = distance[root][purchase_source]
        gap = (1 << apex_height) - minimum_source_stock - 1
        caps = list(stock)
        for v, row in enumerate(stock):
            if v == purchase_source or distance[root][v] + distance[purchase_source][v] != apex_height:
                continue
            cap = 1 + (gap >> distance[purchase_source][v])
            if cap < len(row):
                formula.add(-row[cap])
                caps[v] = row[:cap]
        append_ranked_purchases(formula, caps, distance, root, purchase_source, minimum_source_stock)
    if route_trees or route_programs:
        cuts = TreeCuts(formula, stock, graph, root, distances_from(graph, root))
        for parent in route_trees:
            cuts.append(parent)
        for moves in route_programs:
            cuts.append_program(routing_program(graph, root, moves), MASS)
    if theta_square_caps:
        from core_deletion_cnf import append_theta_square_caps

        append_theta_square_caps(formula, stock, graph, root)
    if k33_retained_caps:
        from core_deletion_cnf import append_k33_retained_caps

        append_k33_retained_caps(formula, stock, graph, root)
    if cycle_retained_caps:
        from core_deletion_cnf import append_cycle_retained_caps

        append_cycle_retained_caps(formula, stock, graph, root)
    if four_cycle_caps:
        from core_deletion_cnf import append_four_cycle_caps

        append_four_cycle_caps(formula, stock, graph, root)
    if edge_retained_caps:
        from core_deletion_cnf import append_edge_retained_caps

        append_edge_retained_caps(formula, stock, graph, root)
    if centered_grid_caps:
        from core_deletion_cnf import append_centered_grid_caps

        append_centered_grid_caps(formula, stock, graph, root)
    return formula


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=int)
    parser.add_argument("support", type=int)
    parser.add_argument("maximum_stock", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--support-upper", type=int)
    paths = parser.add_mutually_exclusive_group()
    paths.add_argument("--use-paths", action="store_true")
    paths.add_argument("--compact-paths", action="store_true")
    paths.add_argument("--layered-paths", action="store_true")
    parser.add_argument("--require-maximum", action="store_true")
    parser.add_argument("--minimum-largest-pile", type=int)
    parser.add_argument("--antipodal-cap", type=int, help="Limit stocks at maximum distance from the target")
    parser.add_argument("--count-excess", action="store_true")
    parser.add_argument("--side-supply", action="store_true")
    parser.add_argument("--relay-capacity", action="store_true")
    parser.add_argument("--upgrade-separators", action="store_true")
    parser.add_argument("--pair-separators", action="store_true",
                        help="Require separators for occupied routes from distinct initial pairs")
    parser.add_argument("--isolated-target", action="store_true")
    parser.add_argument("--route-trees", type=Path, help="JSON array of rooted tree parent maps")
    parser.add_argument("--route-programs", type=Path, help="JSON array of acyclic move sequences")
    parser.add_argument("--purchase-source", type=int)
    parser.add_argument("--minimum-source-stock", type=int)
    parser.add_argument("--theta-square-caps", action="store_true",
                        help="Apply the checked rooted bounds on retained theta squares")
    parser.add_argument("--k33-retained-caps", action="store_true",
                        help="Apply the checked bounds on retained K3,3 products")
    parser.add_argument("--cycle-retained-caps", action="store_true",
                        help="Apply retained five-cycle and mixed product bounds")
    parser.add_argument("--four-cycle-caps", action="store_true",
                        help="Apply the retained four-cycle product bound")
    parser.add_argument("--edge-retained-caps", action="store_true",
                        help="Apply the retained two-layer product bound")
    parser.add_argument("--centered-grid-caps", action="store_true",
                        help="Apply the rooted nine-pebble bound on centered 3 by 3 grids")
    args = parser.parse_args()
    route_trees = json.loads(args.route_trees.read_text(encoding="utf-8")) if args.route_trees else ()
    route_programs = json.loads(args.route_programs.read_text(encoding="utf-8")) if args.route_programs else ()
    formula = build_formula(args.root, args.support, args.maximum_stock, support_upper=args.support_upper,
                            use_paths=args.use_paths, compact_paths=args.compact_paths,
                            layered_paths=args.layered_paths, require_maximum=args.require_maximum,
                            minimum_largest_pile=args.minimum_largest_pile, count_excess=args.count_excess,
                            side_supply=args.side_supply, relay_capacity=args.relay_capacity,
                            upgrade_separators=args.upgrade_separators, isolated_target=args.isolated_target,
                            route_trees=route_trees, purchase_source=args.purchase_source,
                            minimum_source_stock=args.minimum_source_stock,
                            theta_square_caps=args.theta_square_caps, route_programs=route_programs,
                            k33_retained_caps=args.k33_retained_caps, pair_separators=args.pair_separators,
                            cycle_retained_caps=args.cycle_retained_caps, antipodal_cap=args.antipodal_cap,
                            four_cycle_caps=args.four_cycle_caps, edge_retained_caps=args.edge_retained_caps,
                            centered_grid_caps=args.centered_grid_caps)
    formula.write(args.output)
    print(f"Wrote {formula.variables} variables and {len(formula.clauses)} clauses to {args.output}.", flush=True)
