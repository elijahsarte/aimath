"""Replay integer weighted inequalities at fixed mass and support."""

from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path

from finite_checks import LEMKE, compositions, prism, rooted_check, solver
from square_cut_search import square_geometry
from square_paths import MASS, ORDER, distances_from, path_price, paths_to_root, square_graph
from verify_python import Cache, HERE


def clique(factor, vertices):
    return all(v in factor[u] for u, v in combinations(vertices, 2))


def small_cycle(factor, vertices):
    if len(vertices) not in (3, 4, 5):
        return False
    first, *remaining = vertices
    return any(all(b in factor[a] for a, b in zip((first, *path), (*path, first), strict=True))
               for path in permutations(remaining))


@cache
def verify_small_core(size, doubled):
    if size == 2:
        factor = ((1,), (0,))
    else:
        factor = tuple(((v - 1) % size, (v + 1) % size) for v in range(size))
    adjacency = prism(factor) if doubled else factor
    # These graphs are vertex transitive by rotations and layer interchange.
    rooted = solver(adjacency, 0, 1)
    if not all(rooted(stock) for stock in compositions(len(adjacency), len(adjacency))):
        raise ValueError(("Small spanning core bound failed", size, doubled))


@cache
def verify_donor_factor(factor, vertices, root):
    edges = tuple((i + 1, j + 1) for i, u in enumerate(vertices)
                  for j, v in enumerate(vertices) if i < j and v in factor[u])
    result = rooted_check(edges, vertices.index(root), len(vertices))
    if result["exceptional"]:
        raise ValueError(("Factor admits an exceptional donor at its root", vertices, root))


def core_order(factor, root, first, second):
    x, y = divmod(root, 8)
    if (x not in first or y not in second or tuple(sorted(set(first))) != first
            or tuple(sorted(set(second))) != second or any(v not in range(8) for v in (*first, *second))):
        raise ValueError(("Invalid core containing the root", root, first, second))
    for a, b in ((first, second), (second, first)):
        if len(a) == 8 and clique(factor, b):
            # The original Lemke graph times a clique is certified elsewhere
            # in the project, including each root of each factor.
            return len(a) * len(b)
        if len(a) == 1 and (len(b) == 2 and clique(factor, b) or small_cycle(factor, b)):
            verify_small_core(len(b), False)
            return len(b)
        if len(a) == 2 and clique(factor, a) and small_cycle(factor, b):
            verify_small_core(len(b), True)
            return 2 * len(b)
    if small_cycle(factor, first) and small_cycle(factor, second):
        # Herscovici, Graham’s pebbling conjecture on products of cycles.
        verify_small_core(len(first), False)
        verify_small_core(len(second), False)
        return len(first) * len(second)
    for a, b, base_root, center in ((first, second, x, y), (second, first, y, x)):
        if all(v == center or v in factor[center] for v in b):
            verify_donor_factor(factor, a, base_root)
            return len(a) * len(b)
    raise ValueError(("Uncertified rooted core", first, second))


@cache
def verify_fringe_core(adjacency, factor, root, points):
    first = tuple(sorted({v // 8 for v in points}))
    second = tuple(sorted({v % 8 for v in points}))
    if len(points) == len(first) * len(second):
        core_order(factor, root, first, second)
        return
    if len(points) > 5:
        raise ValueError(("Uncertified nonrectangular core", root, points))
    induced = tuple(tuple(i for i, u in enumerate(points) if u in adjacency[v]) for v in points)
    rooted = solver(induced, points.index(root), 1)
    if not all(rooted(stock) for stock in compositions(len(points), len(points))):
        raise ValueError(("Rooted nonrectangular core bound failed", root, points))


def feature(adjacency, factor, distance, root, spec):
    kind, *args = spec
    if kind == "core":
        first, second = map(tuple, args)
        order = core_order(factor, root, first, second)
        points = tuple(8 * x + y for x in first for y in second)
        distance_to_core = tuple(min(row[v] for v in points) for row in distance)
        return order - 1, lambda v, q: q >> distance_to_core[v]
    if kind == "meeting":
        meet, = args
        if meet not in range(ORDER):
            raise ValueError(("Invalid meeting vertex", meet))
        return (1 << distance[meet][root]) - 1, lambda v, q: q >> distance[v][meet]
    if kind == "path-average":
        depth = max(distance[root])
        paths = paths_to_root(adjacency, distance[root], root)
        backbone = tuple(p for v, d in enumerate(distance[root]) if d == depth for p in paths(v))
        weights = tuple(1 << (depth - d) for d in distance[root])
        return ((1 << depth) - 1) * len(backbone), lambda v, q: sum(
            path_price(q, distance[v], p, weights) for p in backbone)
    if kind in ("fringe", "pooled-fringe"):
        weight, = args
        if len(weight) != ORDER or weight[root] != 0 or any(type(x) is not int or x < 0 for x in weight):
            raise ValueError("Invalid integral weight row")
        peak = max(weight)
        if not peak:
            raise ValueError("The weight row has no positive coefficient")
        core = tuple(v for v, w in enumerate(weight) if w == peak or v == root)
        verify_fringe_core(adjacency, factor, root, core)
        if any(0 < w < peak and not any(weight[u] >= 2 * w for u in adjacency[v])
               for v, w in enumerate(weight)):
            raise ValueError("A positive fringe weight cannot send toward the core")
        if kind == "pooled-fringe":
            positive = tuple((u, w) for u, w in enumerate(weight) if w)
            return sum(weight), lambda v, q: max(w * (q >> distance[v][u]) for u, w in positive)
        return sum(weight), lambda v, q: weight[v] * q
    raise ValueError(("Unknown inequality", kind))


def verify_cover(adjacency, factor, distance, root, terms, supports):
    scorers = []
    budget = 0
    for multiplier, spec in terms:
        if type(multiplier) is not int or multiplier <= 0:
            raise ValueError("A weighted proof needs positive integer multipliers")
        bound, score = feature(adjacency, factor, distance, root, spec)
        budget += multiplier * bound
        scorers.append((multiplier, score))
    maximum_support = max(supports)
    possible = {(0, 0): 0}
    for v, d in sorted(enumerate(distance[root]), key=lambda item: item[1], reverse=True):
        price = [sum(k * score(v, q) for k, score in scorers) for q in range(1 << d)]
        following = possible.copy()
        for (mass, support), cost in possible.items():
            if support == maximum_support:
                continue
            for q in range(1, min(MASS - mass, len(price) - 1) + 1):
                cell = mass + q, support + 1
                candidate = cost + price[q]
                if candidate < following.get(cell, budget + 1):
                    following[cell] = candidate
        possible = following
    if any((MASS, support) in possible for support in supports):
        raise ValueError(("Unverified weighted cover", root, supports))
    return supports


def verify_floor_covers():
    path = HERE / "floor_covers.json"
    certificates = json.loads(path.read_text(encoding="utf-8"))
    adjacency, _ = square_graph()
    factor, _ = square_geometry()
    distance = tuple(distances_from(adjacency, v) for v in range(ORDER))
    names = ("square_paths.py", "square_cut_search.py", "finite_checks.py", "support_checks.py", "six_cut_checks.py")
    files = {name: HERE / name for name in names}
    files["cover checker"] = Path(__file__).resolve()
    files["weighted certificates"] = path
    results = {}
    cache_db = Cache()
    for i, (root, supports, terms) in enumerate(certificates):
        def compute():
            return verify_cover(adjacency, factor, distance, root, terms, supports)

        answer = cache_db.verify("certificate", f"pebbling/square/floor-cover/{root}/{i}",
                                 {"edges": LEMKE[0], "root": root, "terms": terms, "supports": supports},
                                 compute, validate=lambda row: row == supports and bool(row), files=files,
                                 assumptions=["Herscovici, Graham’s inequality for products of cycles"],
                                 complete=True, configuration={"mass": MASS})
        results.setdefault(root, set()).update(answer)
    print(f"Weighted floors certify { {r: sorted(s) for r, s in results.items()} }.", flush=True)
    return results


if __name__ == "__main__":
    verify_floor_covers()
