"""Structural certificates for ten deletions in the original Lemke square."""

from collections import Counter
from functools import cache
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE, compositions
from nine_cut_checks import component_representatives, ordered_extensions
from six_cut_checks import sites
from square_cut_search import off_core_components, remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, flood
from verify_python import Cache, HERE


def fragment_sets(boundaries, budget):
    """Enumerate possible collections of detached components with a shared cut."""
    components = tuple(sorted(boundaries))

    def visit(start, parts, vertices, boundary):
        for i in range(start, len(components)):
            part = components[i]
            border = boundaries[part]
            if part & (vertices | boundary) or border & vertices:
                continue
            holes = boundary | border
            if holes.bit_count() > budget:
                continue
            yield (*parts, part), vertices | part, holes
            yield from visit(i + 1, (*parts, part), vertices | part, holes)

    yield from visit(0, (), 0, 0)


def check_ten_fragments():
    _, neighbors = square_geometry()
    boundaries, _ = off_core_components(neighbors, 10)
    shapes = Counter()
    min_blocking_cut = 64
    for parts, region, boundary in fragment_sets(boundaries, 10):
        shapes[tuple(sorted(part.bit_count() for part in parts))] += 1
        if region.bit_count() > 4:
            raise ValueError(("At least five sites can detach", parts, boundary))
        for v in sites(region):
            # If no two-edge escape from v exists, then both the open
            # boundary and every possible exit beyond it must be deleted.
            blocked = boundary
            for relay in sites(neighbors[v] & boundary):
                blocked |= neighbors[relay] & ~region
            required = blocked.bit_count()
            min_blocking_cut = min(min_blocking_cut, required)
            if required <= 10:
                raise ValueError(("A detached site may have no two-edge exit", parts, v, blocked))
    return {"counts": [[list(shape), n] for shape, n in sorted(shapes.items())],
            "components": len(boundaries), "min_blocking_cut": min_blocking_cut}


def verify_square_ten_fragments():
    start = monotonic()
    files = {"fragment verifier": Path(__file__).resolve(),
             "light-fiber coverage": HERE / "square_cut_search.py",
             "factor graph": HERE / "finite_checks.py", "set-bit iteration": HERE / "six_cut_checks.py",
             "square fiber masks": HERE / "support_checks.py"}

    def validate(row):
        return (row["components"] > 0 and 10 < row["min_blocking_cut"] <= 64
                and all(0 < sum(shape) <= 4 and count > 0 for shape, count in row["counts"]))

    result = Cache().verify("checker", "pebbling/square/ten-cut-fragments", {"edges": LEMKE[0]},
                            check_ten_fragments, validate=validate, files=files,
                            assumptions=[], complete=True, configuration={"deletions": 10})
    print(f"Ten-cut fragment certificates {result}. Verification took {monotonic() - start:.2f}s.")
    return result


def biconnected_from(root, allowed, neighbors):
    """Check whether every DFS subtree can bypass its parent vertex."""
    seen = 0

    def visit(v, ancestors):
        nonlocal seen
        seen |= v
        touched = neighbors[v] & ancestors
        while fresh := neighbors[v] & allowed & ~seen:
            reached = visit(fresh & -fresh, ancestors | v)
            if reached < 0 or (ancestors and not reached & ancestors):
                return -1
            if not ancestors and neighbors[v] & allowed & ~seen:
                return -1
            touched |= reached & ancestors
        return touched

    return visit(root, 0) >= 0 and seen == allowed


def largest_relay_block(relay, allowed, neighbors):
    """Use undirected low links to extract the largest block containing the relay."""
    seen = {}
    edges = []
    best = 0

    def visit(u, parent):
        nonlocal best
        seen[u] = low = len(seen)
        for v in sites(neighbors[u] & allowed & ~parent):
            if v in seen:
                if seen[v] < seen[u]:
                    edges.append((u, v))
                    low = min(low, seen[v])
                continue
            edges.append((u, v))
            reached = visit(v, u)
            low = min(low, reached)
            if reached >= seen[u]:
                block = 0
                while True:
                    edge = edges.pop()
                    block |= edge[0] | edge[1]
                    if edge == (u, v):
                        break
                if block & relay and block.bit_count() > best.bit_count():
                    best = block
        return low

    visit(relay, 0)
    if best.bit_count() >= 3 and not biconnected_from(relay, best, neighbors):
        raise ValueError(("Invalid relay block", relay, best))
    return best


def into_core_forest(core, occupied, allowed, neighbors):
    """A breadth-first forest from all sites of the core, preferring occupied parents."""
    parents = {}
    front = seen = core
    while front and occupied & ~seen:
        following = 0
        for u in (*sites(front & occupied), *sites(front & ~occupied)):
            for v in sites(neighbors[u] & allowed & ~seen):
                parents[v] = u
                following |= v
                seen |= v
        front = following
    return parents if not occupied & ~seen else None


def forest_bound(forest, core, occupied):
    """Bound excess on the assumption that the final core excess is at most two."""
    weight = {}
    holes = 0
    for v, parent in reversed(tuple(forest.items())):
        if v & occupied or v in weight:
            value = weight.get(v, 1)
            if not v & occupied:
                holes += value
            weight[parent] = max(weight.get(parent, 0), 2 * value)
    return 2 * max((weight.get(v, 1) for v in sites(core)), default=1) + holes


def terminal_solver(target, allowed, neighbors, demand):
    """Collapse a set of receiving sites into one terminal that may only receive."""
    distance = [target]
    reached = target
    while distance[-1]:
        following = 0
        for v in sites(distance[-1]):
            following |= neighbors[v]
        following &= allowed & ~reached
        reached |= following
        distance.append(following)
    vertices = (target, *(v for layer in distance[1:] for v in sites(layer)))
    power = tuple(1 << (len(distance) - d - 1) for d, layer in enumerate(distance)
                  for _ in range(layer.bit_count() if d else 1))
    arcs = tuple((i, j) for i, u in enumerate(vertices) if i
                 for j, v in enumerate(vertices) if neighbors[u] & v)
    arcs = tuple(sorted(arcs, key=lambda arc: (power[arc[0]] - power[arc[1]], -power[arc[1]])))

    @cache
    def search(stock):
        if stock[0] >= demand:
            return True
        if sum(c * w for c, w in zip(stock, power, strict=True)) < demand * power[0]:
            return False
        for u, v in arcs:
            if stock[u] >= 2:
                following = list(stock)
                following[u] -= 2
                following[v] += 1
                if search(tuple(following)):
                    return True
        return False

    return lambda stock: search(tuple(stock.get(v, 0) for v in vertices))


def check_outside(core, target, occupied, forest, neighbors):
    """Check low-core-excess cases by solving from stocks outside the core."""
    outside = tuple(sites(occupied & ~core))
    by_target = terminal_solver(target, ALL_SITES ^ core, neighbors, 1)
    checked = 0
    for inside in range(3):
        by_core = terminal_solver(core, ALL_SITES ^ target, neighbors, 3 - inside)
        for excess in compositions(11 - inside, len(outside)):
            stock = dict(zip(outside, (n + 1 for n in excess), strict=True))
            incoming = stock.copy()
            surplus = inside
            for v, parent in reversed(tuple(forest.items())):
                sent = incoming.get(v, 0) // 2
                if parent & core:
                    surplus += sent
                elif sent:
                    incoming[parent] = incoming.get(parent, 0) + sent
            if surplus >= 3:
                continue
            checked += 1
            if not (by_target(stock) or by_core(stock)):
                raise ValueError(("Outside excess requires another route", target, core, stock, inside))
    return checked


def verify_detached_target(single, cut, neighbors):
    *other, main = remaining_components(neighbors, cut)
    if single not in other:
        raise ValueError(("Target is not a detached component", single, cut))
    relays = 0
    for u in sites(single):
        relays |= neighbors[u] & cut
    allowed = ALL_SITES ^ single
    occupied = allowed & ~cut
    best = None
    for relay in sites(relays):
        if (neighbors[relay] & main).bit_count() < 2:
            continue
        if biconnected_from(relay, main | relay, neighbors):
            core = main
            if (occupied & ~core).bit_count() <= 1:
                # The only outside donor, if any, has a two-edge exit by
                # the separate ten-cut fragment certificate.
                return 0
        else:
            block = largest_relay_block(relay, main | relay, neighbors)
            if block.bit_count() < 3:
                continue
            core = block ^ relay
        forest = into_core_forest(core, occupied, allowed, neighbors)
        if forest is None:
            continue
        bound = forest_bound(forest, core, occupied)
        if bound < 11:
            return 0
        if best is None or bound < best[0]:
            best = bound, core, forest
    if best is None:
        raise ValueError(("No relay core for a detached target", single, cut))
    _, core, forest = best
    return check_outside(core, single, occupied, forest, neighbors)


def verify_square_ten_targets(minimum_boundary):
    start = monotonic()
    verify_square_ten_fragments()
    cache_db = Cache()
    factor, neighbors = square_geometry()
    boundaries, _ = off_core_components(neighbors, 10)
    reps = tuple((part, boundary) for part, boundary in
                 component_representatives(boundaries, square_symmetries(factor))
                 if boundary.bit_count() >= minimum_boundary)
    files = {"ten-cut proof": Path(__file__).resolve(), "separator geometry": HERE / "square_cut_search.py",
             "symmetry coverage": HERE / "nine_cut_checks.py", "bit masks": HERE / "support_checks.py",
             "factor and compositions": HERE / "finite_checks.py", "bit indices": HERE / "six_cut_checks.py"}

    def valid(row):
        return row["cuts"] > 0 and 0 <= row["exact_cuts"] <= row["cuts"] and row["profiles"] >= row["exact_cuts"]

    results = []
    for i, (part, boundary) in enumerate(reps, 1):
        def compute():
            cuts = profiles = exact_cuts = 0
            for extra in ordered_extensions(factor, part, boundary, 10):
                cases = verify_detached_target(part, boundary | extra, neighbors)
                cuts += 1
                exact_cuts += cases > 0
                profiles += cases
            return {"cuts": cuts, "exact_cuts": exact_cuts, "profiles": profiles}

        result = cache_db.verify("certificate", f"pebbling/square/ten-cut-target/{part:x}",
                                 {"edges": LEMKE[0], "component": part, "boundary": boundary},
                                 compute, validate=valid, files=files, assumptions=[], complete=True,
                                 configuration={"deletions": 10})
        results.append(result)
        print(f"Ten-cut target orbit {i}/{len(reps)}. {result}. {monotonic() - start:.2f}s elapsed.", flush=True)
    return results


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minimum-boundary", type=int, choices=range(4, 11))
    args = parser.parse_args()
    if args.minimum_boundary is None:
        verify_square_ten_fragments()
    else:
        verify_square_ten_targets(args.minimum_boundary)
