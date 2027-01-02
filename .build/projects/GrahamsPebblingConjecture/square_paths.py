"""Exact support slices by pooling disjoint supplies onto shortest paths."""

import argparse
from functools import cache
import json
from pathlib import Path
from time import monotonic

from apex_packets import discounted_plan
from finite_checks import LEMKE, solver
from geodesic_demands import geodesic_move_plan, replay_plan
from plan_requirements import PlanPool
from six_cut_checks import sites
from square_cut_search import square_geometry, square_symmetries
from verify_python import Cache, HERE


MASS = 64
ORDER = 64


def square_graph():
    adjacency, representatives, _ = square_action()
    return adjacency, representatives


def square_action():
    factor, neighbors = square_geometry()
    adjacency = tuple(tuple(v.bit_length() - 1 for v in sites(neighbors[1 << i]))
                      for i in range(ORDER))
    symmetries = tuple(tuple(v.bit_length() - 1 for v in permutation)
                       for permutation in square_symmetries(factor))
    representatives = tuple(sorted({min(p[r] for p in symmetries) for r in range(ORDER)}))
    return adjacency, representatives, symmetries


def distances_from(adjacency, root):
    distance = [-1] * len(adjacency)
    distance[root] = 0
    pending = [root]
    for u in pending:
        for v in adjacency[u]:
            if distance[v] == -1:
                distance[v] = distance[u] + 1
                pending.append(v)
    if min(distance) < 0:
        raise ValueError("The original Lemke square is disconnected")
    return tuple(distance)


def paths_to_root(adjacency, height, root):
    @cache
    def geodesics(v):
        if v == root:
            return ((root,),)
        return tuple((v, *tail) for w in adjacency[v] if height[w] + 1 == height[v]
                     for tail in geodesics(w))

    return geodesics


def path_price(count, distances, path, weights):
    # Each source spends only its own stock at one destination on the path.
    return max((count >> distances[z]) * weights[z] for z in path)


def via_two_edges(assigned, adjacency, distance, root):
    """A large pile can pair its exports with the odd stock in common neighbors."""
    stock = dict(assigned)
    for source, count in assigned:
        if count < 2:
            continue
        for merge, relay in two_edge_relays(adjacency, source):
            direct = sum(q >> distance[v][merge] for v, q in assigned if v != source)
            target = 1 << distance[root][merge]
            missing = max(0, target - direct)
            odd = sum(stock.get(u, 0) & 1 for u in relay)
            if 4 * missing - 2 * min(missing, odd) <= count:
                return True
    return False


@cache
def two_edge_relays(adjacency, source):
    relays = {}
    for u in adjacency[source]:
        for v in adjacency[u]:
            if source != v:
                relays.setdefault(v, []).append(u)
    return tuple(relays.items())


def root_path_check(adjacency, root, support, symmetries=(), certificates=None):
    distance = tuple(distances_from(adjacency, v) for v in range(ORDER))
    depth = max(distance[root])
    limit = 1 << depth
    cap = tuple((1 << d) - 1 for d in distance[root])
    if sum(sorted(cap, reverse=True)[:support]) < MASS:
        return {"paths": 0, "nodes": 1, "mean": 1, "paths_solve": 0,
                "shorter_paths": 0, "relay_solves": 0, "discount_solves": 0,
                "demand_solves": 0, "exact_solves": 0}

    geodesics = paths_to_root(adjacency, distance[root], root)
    backbone = tuple(path for v, d in enumerate(distance[root]) if d == depth for path in geodesics(v))
    weights = tuple(1 << (depth - d) for d in distance[root])

    def price(v, count, path):
        return path_price(count, distance[v], path, weights)

    # No path price exceeds MASS*limit, so the marked bit in each digit
    # reports its comparison independently of all the neighboring digits.
    width = (MASS * limit).bit_length() + 1
    mark = 1 << (width - 1)
    markers = sum(mark << (width * i) for i in range(len(backbone)))
    offsets = sum((mark - limit) << (width * i) for i in range(len(backbone)))
    mean_budget = (limit - 1) * len(backbone)
    vertical = []
    packed = []
    for v in range(ORDER):
        scores = tuple(tuple(price(v, c, path) for path in backbone) for c in range(cap[v] + 1))
        vertical.append(tuple(sum(gains) for gains in scores))
        packed.append(tuple(sum(gain << (width * i) for i, gain in enumerate(gains)) for gains in scores))

    vertices = tuple(sorted((v for v in range(ORDER) if cap[v]),
                            key=cap.__getitem__, reverse=True))
    impossible = mean_budget + len(backbone) * MASS * limit + 1
    stats = {"paths": len(backbone), "nodes": 0, "mean": 0, "paths_solve": 0,
             "shorter_paths": 0, "relay_solves": 0, "discount_solves": 0,
             "demand_solves": 0, "exact_solves": 0}
    stabilizer = tuple(p for p in symmetries if p[root] == root)
    followers = []
    for v in vertices:
        followers.append(tuple(sorted({p[v] for p in stabilizer if p[v] != v})))
        stabilizer = tuple(p for p in stabilizer if p[v] == v)
    bounds = list(cap)
    apex = vertices[0]
    on_apex_paths = tuple(v for v in vertices[1:] if distance[apex][v] + distance[root][v] == depth)
    pool = PlanPool(adjacency, root)
    suffix_capacity = None

    def capacity_by_support():
        profile = [0] * (support + 1)
        suffixes = [profile]
        for v in reversed(vertices):
            profile = [0] + [max(profile[s], bounds[v] + profile[s - 1]) for s in range(1, support + 1)]
            suffixes.append(profile)
        return tuple(reversed(suffixes))

    @cache
    def minimum(i, mass, used):
        """Least possible total path price for the exact remaining mass and support."""
        if used == 0:
            return 0 if mass == 0 else impossible
        if len(vertices) - i < used or mass < used:
            return impossible
        v = vertices[i]
        least = minimum(i + 1, mass, used)
        for q in range(1, min(cap[v], mass - used + 1) + 1):
            least = min(least, vertical[v][q] + minimum(i + 1, mass - q, used - 1))
        return least

    @cache
    def other_paths():
        return tuple(path for v in vertices if distance[root][v] < depth for path in geodesics(v))

    @cache
    def exact():
        return solver(adjacency, root, 1)

    def finish(assigned):
        if via_two_edges(assigned, adjacency, distance, root):
            return "relay_solves"
        cfg = dict(assigned)
        stock = tuple(cfg.get(v, 0) for v in range(ORDER))
        moves = certificates.get((root, stock)) if certificates else None
        if moves is None:
            moves = pool.find(stock)
        if moves is not None:
            replay_plan(adjacency, root, stock, moves)
            return "demand_solves"
        moves = discounted_plan(adjacency, distance, root, stock)
        if moves is not None:
            replay_plan(adjacency, root, stock, moves)
            pool.add(moves)
            return "discount_solves"
        moves = geodesic_move_plan(adjacency, distance, root, stock)
        if moves is not None:
            replay_plan(adjacency, root, stock, moves)
            pool.add(moves)
            return "demand_solves"
        if any(sum(price(v, count, path) for v, count in assigned) >= limit
               for path in other_paths()):
            return "shorter_paths"
        if not exact()(stock):
            raise ValueError(("Unsolved placement in the support slice", root, support, assigned))
        return "exact_solves"

    def verify(i, mass, used, mean, vector, assigned):
        nonlocal suffix_capacity
        if suffix_capacity is not None and mass > suffix_capacity[i][used]:
            return
        completion = minimum(i, mass, used)
        if completion == impossible:
            return
        stats["nodes"] += 1
        if (vector + offsets) & markers:
            stats["paths_solve"] += 1
            return
        if mean + completion > mean_budget:
            stats["mean"] += 1
            return
        if used == 0:
            stats[finish(assigned)] += 1
            return
        v = vertices[i]
        # A lexicographically largest image under the root stabilizer has
        # no larger coordinate among vertices interchangeable at this step.
        saved = tuple((j, bounds[j]) for j in followers[i])
        tighten_apex = i == 0 and limit == MASS
        for q in range(min(bounds[v], mass - used + 1) + 1):
            if tighten_apex:
                # If q at the apex and c at an intermediate site buy at
                # least 64 in apex units, the two stocks solve along the path.
                for j, bound in saved:
                    bounds[j] = bound
                for u in on_apex_paths:
                    bounds[u] = min(cap[u], (MASS - q - 1) >> distance[apex][u])
            for j, bound in saved:
                bounds[j] = min(bounds[j] if tighten_apex else bound, q)
            if tighten_apex:
                suffix_capacity = capacity_by_support()
            if q:
                verify(i + 1, mass - q, used - 1, mean + vertical[v][q],
                       vector + packed[v][q], (*assigned, (v, q)))
            else:
                verify(i + 1, mass, used, mean, vector, assigned)
        for j, bound in saved:
            bounds[j] = bound
        if tighten_apex:
            suffix_capacity = None
            for u in on_apex_paths:
                bounds[u] = cap[u]

    verify(0, MASS, support, 0, 0, ())
    return stats


def read_move_certificates(path, adjacency, support):
    certificates = {}
    for root, placement, moves in json.loads(path.read_text(encoding="utf-8")):
        cfg = dict(placement)
        if (not 0 <= root < ORDER or len(placement) != support or len(cfg) != support
                or sum(cfg.values()) != MASS or any(not 0 <= v < ORDER or q < 1 for v, q in cfg.items())):
            raise ValueError(("Invalid stock for a move certificate", root, placement))
        stock = tuple(cfg.get(v, 0) for v in range(ORDER))
        key = root, stock
        if key in certificates:
            raise ValueError(("Duplicate move certificate", root, placement))
        replay_plan(adjacency, root, stock, moves)
        certificates[key] = moves
    return certificates


def verify_square_paths(support, root=None):
    if not 1 <= support <= MASS:
        raise ValueError("Support is outside the square")
    start = monotonic()
    cache_db = Cache()
    adjacency, representatives, symmetries = square_action()
    roots = representatives if root is None else (root,)
    files = {
        "exact support and shortest-path search": Path(__file__).resolve(),
        "square graph and its symmetries": HERE / "square_cut_search.py",
        "factor edges and fallback move enumeration": HERE / "finite_checks.py",
        "distance-decreasing move plans and replay": HERE / "geodesic_demands.py",
        "endpoint discounts and packet plans": HERE / "apex_packets.py",
        "dominance tests for move plans": HERE / "plan_requirements.py",
        "bit masks": HERE / "support_checks.py",
        "set-bit iteration": HERE / "six_cut_checks.py",
    }
    certificates = None
    if support == 6:
        witness_file = HERE / "support6_moves.json"
        files["support-six move certificates"] = witness_file
        certificates = read_move_certificates(witness_file, adjacency, support)

    def valid(row):
        outcomes = ("mean", "paths_solve", "shorter_paths", "relay_solves", "discount_solves",
                    "demand_solves", "exact_solves")
        if row["nodes"] < sum(row[name] for name in outcomes):
            raise ValueError("Incomplete search coverage")
        return row["nodes"] > 0 and all(v >= 0 for v in row.values())

    results = {}
    for r in roots:
        def compute():
            return root_path_check(adjacency, r, support, symmetries, certificates)

        row = cache_db.verify("certificate", f"pebbling/square/support/{support}/root/{r}",
                              {"edges": LEMKE[0], "root": r, "support": support, "mass": MASS},
                              compute, validate=valid, files=files, assumptions=[],
                              complete=True, configuration={"destination choice": "per-source maximum"})
        results[r] = row
        print(f"Support {support}, root {divmod(r, 8)}, {row}, {monotonic() - start:.2f}s elapsed.",
              flush=True)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support", type=int)
    parser.add_argument("--root", type=int, choices=range(ORDER))
    args = parser.parse_args()
    verify_square_paths(args.support, args.root)
