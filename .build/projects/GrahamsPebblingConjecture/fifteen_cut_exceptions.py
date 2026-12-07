"""Exhaust and solve fifteen-deletion cuts that separate two light lines."""

from collections import Counter, deque
from itertools import combinations
from pathlib import Path
from time import monotonic

from finite_checks import LEMKE
from six_cut_checks import sites
from square_cut_search import image, remaining_components, square_geometry, square_symmetries
from support_checks import ALL_SITES, COLUMNS, ROWS, flood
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


def separator_extensions(a, b, x, y, neighbors):
    fixed = x | y
    if fixed & a != x or fixed & b != y or (a & b & ~fixed):
        return
    surviving = ALL_SITES ^ fixed
    active = tuple(site.bit_length() - 1 for site in sites(surviving))
    alive = (SOURCE, SINK, *active, *(u + ORDER for u in active))
    graph = [[] for _ in range(2 * ORDER + 2)]
    originals = []
    for u in active:
        bit = 1 << u
        add_arc(graph, originals, u, u + ORDER, ORDER if bit & (a | b) else 1)
        if bit & a:
            add_arc(graph, originals, SOURCE, u, ORDER)
        if bit & b:
            add_arc(graph, originals, u + ORDER, SINK, ORDER)
        for v in sites(neighbors[bit] & surviving):
            add_arc(graph, originals, u + ORDER, v.bit_length() - 1, ORDER)
    budget = DELETIONS - fixed.bit_count()
    value = augment(graph, budget)
    verify_flow(graph, originals, value)
    if value < budget:
        raise ValueError(("A cut may separate light lines with fewer than fifteen deletions", a, b, fixed, value))
    if value > budget:
        return
    for side in residual_sides(graph, alive):
        cut = fixed | (side & ~(side >> ORDER) & ALL_SITES)
        first = a & ~cut
        reaches = flood(first & -first, ALL_SITES ^ cut, neighbors)
        if cut.bit_count() != DELETIONS or cut & a != x or cut & b != y or reaches & b & ~cut:
            raise ValueError(("Invalid light-line separator extracted from the flow", cut))
        yield cut


def separated_light_lines(neighbors, action):
    pairs = {tuple(sorted((a, b))) for a, b in combinations(ROWS + COLUMNS, 2)}
    cuts = set()
    while pairs:
        a, b = min(pairs)
        pairs.difference_update(tuple(sorted((image(a, p), image(b, p)))) for p in action)
        for x in (0, *sites(a)):
            for y in (0, *sites(b)):
                cuts.update(separator_extensions(a, b, x, y, neighbors))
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


if __name__ == "__main__":
    verify_fifteen_exceptions()
