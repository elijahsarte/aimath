"""Exhaust cuts that separate light lines using exact integral flows."""

from collections import Counter, deque
from functools import cache
from itertools import combinations
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE
from six_cut_checks import sites
from square_cut_search import image, remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, COLUMNS, ROWS, flood
from ten_cut_checks import forest_bound, into_core_forest, largest_relay_block
from twelve_cut_targets import verify_cut
from verify_python import Cache, HERE
from wide_cut_frontier import exact_escape, relay_cover


ORDER = 64
SOURCE, SINK = 2 * ORDER, 2 * ORDER + 1
DELETIONS = 15


def add_arc(graph, originals, u, v, capacity):
    i, j = len(graph[u]), len(graph[v])
    originals.append((u, i, capacity))
    graph[u].append([v, j, capacity])
    graph[v].append([u, i, 0])


def augment(graph, limit):
    """Find an integral flow, stopping when it rules out cuts within the budget."""
    value = 0
    while value <= limit:
        predecessor = {SOURCE: None}
        pending = deque([SOURCE])
        while pending and SINK not in predecessor:
            u = pending.popleft()
            for i, (v, _, capacity) in enumerate(graph[u]):
                if capacity and v not in predecessor:
                    predecessor[v] = u, i
                    pending.append(v)
        if SINK not in predecessor:
            return value
        path = []
        v = SINK
        while v != SOURCE:
            u, i = predecessor[v]
            path.append((u, i))
            v = u
        sent = min(graph[u][i][2] for u, i in path)
        for u, i in path:
            v, j, _ = graph[u][i]
            graph[u][i][2] -= sent
            graph[v][j][2] += sent
        value += sent
    return value


def verify_flow(graph, originals, value):
    balance = [0] * len(graph)
    for u, i, capacity in originals:
        v, j, residual = graph[u][i]
        sent = capacity - residual
        if not 0 <= sent <= capacity or graph[v][j] != [u, i, sent]:
            raise ValueError("An arc has inconsistent flow or residual capacity")
        balance[u] += sent
        balance[v] -= sent
    expected = [0] * len(graph)
    expected[SOURCE], expected[SINK] = value, -value
    if balance != expected:
        raise ValueError("The flow does not conserve stock at intermediate vertices")


def residual_sides(graph, alive):
    """Enumerate every source side with no outgoing residual arc."""
    forward = {1 << u: sum(1 << v for v in {v for v, _, c in graph[u] if c}) for u in alive}
    backward = {1 << u: sum(1 << v for v in alive if forward[1 << v] & (1 << u)) for u in alive}
    universe = sum(forward)
    after = {u: flood(u, universe, forward) for u in forward}
    before = {u: flood(u, universe, backward) for u in backward}

    def visit(inside, outside):
        remaining = universe & ~(inside | outside)
        if not remaining:
            yield inside
            return
        u = remaining & -remaining
        if not after[u] & outside:
            yield from visit(inside | after[u], outside)
        if not before[u] & inside:
            yield from visit(inside, outside | before[u])

    mandatory, forbidden = after[1 << SOURCE], before[1 << SINK]
    if mandatory & forbidden:
        raise ValueError("An augmenting path remains")
    return visit(mandatory, forbidden)


def separating_cuts(a, b, fixed, protected, neighbors, size):
    """Enumerate cuts of exactly the given size with fixed included and excluded sites."""
    surviving = ALL_SITES ^ fixed
    active = tuple(site.bit_length() - 1 for site in sites(surviving))
    alive = (SOURCE, SINK, *active, *(u + ORDER for u in active))
    graph = [[] for _ in range(2 * ORDER + 2)]
    originals = []
    for u in active:
        bit = 1 << u
        add_arc(graph, originals, u, u + ORDER, ORDER if bit & protected else 1)
        if bit & a:
            add_arc(graph, originals, SOURCE, u, ORDER)
        if bit & b:
            add_arc(graph, originals, u + ORDER, SINK, ORDER)
        for v in sites(neighbors[bit] & surviving):
            add_arc(graph, originals, u + ORDER, v.bit_length() - 1, ORDER)
    budget = size - fixed.bit_count()
    value = augment(graph, budget)
    verify_flow(graph, originals, value)
    if value > budget:
        return
    sides = residual_sides(graph, alive)
    if value == budget:
        for side in sides:
            yield fixed | (side & ~(side >> ORDER) & ALL_SITES)
        return
    side = next(sides)
    minimum = side & ~(side >> ORDER) & ALL_SITES
    if minimum.bit_count() != value or minimum & (fixed | protected):
        raise ValueError("Invalid minimum separator in the residual network")
    free = tuple(sites(surviving & ~(protected | minimum)))
    for extra in combinations(free, budget - value):
        yield fixed | minimum | sum(extra)
    # Every other cut omits a first vertex of this minimum separator.
    for v in sites(minimum):
        yield from separating_cuts(a, b, fixed, protected | v, neighbors, size)
        fixed |= v


def separator_extensions(a, b, x, y, neighbors, size):
    fixed = x | y
    if fixed & a != x or fixed & b != y or (a & b & ~fixed):
        return
    left, right = a & ~fixed, b & ~fixed
    for cut in separating_cuts(left, right, fixed, left | right, neighbors, size):
        reaches = flood(left & -left, ALL_SITES ^ cut, neighbors)
        if cut.bit_count() != size or cut & a != x or cut & b != y or reaches & right:
            raise ValueError(("Invalid light-line separator extracted from the flow", cut))
        yield cut


def separated_light_lines(neighbors, action, size=DELETIONS):
    pairs = {tuple(sorted((a, b))) for a, b in combinations(ROWS + COLUMNS, 2)}
    cuts = set()
    while pairs:
        a, b = min(pairs)
        pairs.difference_update(tuple(sorted((image(a, p), image(b, p)))) for p in action)
        for x in (0, *sites(a)):
            for y in (0, *sites(b)):
                cuts.update(separator_extensions(a, b, x, y, neighbors, size))
    return {image(cut, p) for cut in cuts for p in action}


def check_fifteen_exceptions():
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    cuts = separated_light_lines(neighbors, action)
    total = len(cuts)
    shapes = Counter()
    outside = detached = 0
    while cuts:
        cut = min(cuts)
        orbit = {image(cut, p) for p in action}
        if not orbit <= cuts:
            raise ValueError("The exception census is missing a symmetric cut")
        cuts.difference_update(orbit)
        *targets, main = remaining_components(neighbors, cut)
        shapes[tuple(part.bit_count() for part in (*targets, main))] += 1
        region = sum(targets)
        boundary = 0
        for v in sites(region):
            boundary |= neighbors[v] & cut
        cost = relay_cover(region, boundary, cut, neighbors)
        if cost is None or 2 * cost >= DELETIONS + 1:
            outside += exact_escape(region, cut, neighbors, DELETIONS + 1)
        for target in targets:
            # The thirteen-excess check applies after reserving three excess pebbles.
            detached += verify_cut(target, cut, neighbors)
    return {"cuts": total, "orbits": sum(shapes.values()), "shapes": sorted([list(p), n] for p, n in shapes.items()),
            "large_target_profiles": outside, "detached_target_profiles": detached}


def fringe_relay_budget(part, cut, main, neighbors):
    """Bound the excess in one occupied component that cannot send into the main one."""
    boundary = 0
    for v in sites(part):
        boundary |= neighbors[v] & cut
    best = None
    for relay in sites(boundary):
        if not neighbors[relay] & main:
            continue
        block = largest_relay_block(relay, part | relay, neighbors)
        if block.bit_count() < 3:
            continue
        core = block ^ relay
        forest = into_core_forest(core, part, part | cut, neighbors)
        if forest is not None:
            bound = forest_bound(forest, core, part)
            best = bound if best is None else min(best, bound)
    return best


def paired_fringe(region, cut, main, neighbors):
    if any(not any(neighbors[z] & main for z in sites(neighbors[v] & cut)) for v in sites(region)):
        return False

    @cache
    def match(remaining):
        if not remaining:
            return True
        u = remaining & -remaining
        return any(match(remaining ^ u ^ v) for v in sites(neighbors[u] & remaining))

    return match(region)


def check_sixteen_large_exceptions():
    size = 16
    factor, neighbors = square_geometry()
    action = square_symmetries(factor)
    cuts = separated_light_lines(neighbors, action, size)
    total = len(cuts)
    routes = Counter()
    profiles = 0
    while cuts:
        cut = min(cuts)
        orbit = {image(cut, p) for p in action}
        if not orbit <= cuts:
            raise ValueError("The exception census is missing a symmetric cut")
        cuts.difference_update(orbit)
        *targets, main = remaining_components(neighbors, cut)
        region = sum(targets)
        boundary = 0
        for v in sites(region):
            boundary |= neighbors[v] & cut
        cost = relay_cover(region, boundary, cut, neighbors)
        if cost is not None and 2 * cost <= size:
            routes["direct relays"] += 1
            continue
        caps = tuple(fringe_relay_budget(part, cut, main, neighbors) for part in targets)
        if None not in caps and sum(caps) <= size:
            routes["relay blocks"] += 1
        elif region.bit_count() <= size and paired_fringe(region, cut, main, neighbors):
            routes["adjacent pairs"] += 1
        else:
            routes["exact profiles"] += 1
            profiles += exact_escape(region, cut, neighbors, size + 1)
    return {"cuts": total, "orbits": sum(routes.values()), "routes": dict(routes), "profiles": profiles}


def verify_fifteen_exceptions():
    start = monotonic()
    names = ("finite_checks.py", "square_cut_search.py", "six_cut_checks.py", "support_checks.py",
             "ten_cut_checks.py", "wide_cut_frontier.py", "twelve_cut_targets.py")
    files = {name: HERE / name for name in names}
    files["light-line separator checker"] = Path(__file__).resolve()
    result = Cache().verify(
        "checker", "pebbling/square/separated-light-lines/15", {"edges": LEMKE[0]}, check_fifteen_exceptions,
        validate=lambda row: row["cuts"] >= row["orbits"] > 0, files=files,
        configuration={"deletions": DELETIONS}, assumptions=[], complete=True,
    )
    print(f"Separated light lines with fifteen deletions verified {result} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return result


def verify_sixteen_large_exceptions():
    start = monotonic()
    names = ("finite_checks.py", "square_cut_search.py", "six_cut_checks.py", "support_checks.py",
             "ten_cut_checks.py", "wide_cut_frontier.py", "twelve_cut_targets.py")
    files = {name: HERE / name for name in names}
    files["light-line separator checker"] = Path(__file__).resolve()
    result = Cache().verify(
        "checker", "pebbling/square/separated-light-lines/16/large", {"edges": LEMKE[0]},
        check_sixteen_large_exceptions, validate=lambda row: row["cuts"] >= row["orbits"] > 0,
        files=files, configuration={"deletions": 16}, assumptions=[], complete=True,
    )
    print(f"Large-component targets when sixteen deletions separate light lines verified {result} "
          f"in {monotonic() - start:.2f}s.", flush=True)
    return result


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(15, 16), nargs="?", default=15)
    if parser.parse_args().size == 15:
        verify_fifteen_exceptions()
    else:
        verify_sixteen_large_exceptions()
