"""Check weighted rooted covers at specified supports and pile caps."""

import json
from functools import cache
from itertools import product

from core_deletion_cnf import cycle_layer_projections, theta_layer_projections, theta_square_bound
from floor_covers import feature
from square_cut_search import square_geometry
from square_paths import MASS, ORDER, distances_from, square_action
from verify_python import HERE


def retained_k33_price(factor, root, axis):
    """Use the checked 48-pebble bound after deleting the first two layers."""
    coordinates = divmod(root, 8)
    if (axis not in (0, 1) or coordinates[axis] < 2 or coordinates[1 - axis] == 1
            or any(not {3, 5, 7} <= set(factor[v]) for v in (2, 4, 6))):
        raise ValueError("The retained rooted product must be the certified Lemke–K33 product")
    if 2 not in factor[1] or 6 not in factor[0]:
        raise ValueError("The omitted layers must have their specified gateways")
    return 47, lambda v, q: q >> (divmod(v, 8)[axis] < 2)


def retained_theta_price(factor, root, first, second):
    """Lower bound the retained mass by sending each site's pairs separately."""
    x, y = divmod(root, 8)
    choices = {kept for kept, _ in theta_layer_projections(factor)}
    if x not in first or y not in second or tuple(first) not in choices or tuple(second) not in choices:
        raise ValueError("The retained theta factors must be induced and contain the target")
    return theta_square_bound(root) - 1, lambda v, q: q >> ((v // 8 not in first) + (v % 8 not in second))


def minimum_score(prices, support, minimum_largest):
    """Track exact mass, support and the existence of a qualifying large pile."""
    possible = {(0, 0, False): 0}
    for row in prices:
        following = {}
        for (mass, occupied, large), cost in possible.items():
            for q, price in enumerate(row):
                occupied_next = occupied + (q > 0)
                if occupied_next > support or mass + q > MASS:
                    break
                key = mass + q, occupied_next, large or q >= minimum_largest
                score = cost + price
                if score < following.get(key, score + 1):
                    following[key] = score
        possible = following
    return possible[MASS, support, True]


def verify_capped_covers(root, supports, minimum_largest, maximum_stock):
    path = HERE / f"root{root}_capped_covers.json"
    certificates = json.loads(path.read_text(encoding="utf-8"))
    if tuple(support for support, _ in certificates) != supports:
        raise ValueError(("The certificates must cover the expected support interval", root, supports))
    graph, _, automorphisms = square_action()
    factor, _ = square_geometry()
    distance = tuple(distances_from(graph, v) for v in range(ORDER))
    stabilizer = tuple(p for p in automorphisms if p[root] == root)
    if not stabilizer or any({p[w] for w in graph[v]} != set(graph[p[v]])
                            for p in stabilizer for v in range(ORDER)):
        raise ValueError("A certificate symmetry must preserve the rooted square")
    caps = tuple(min(maximum_stock, (1 << d) - 1) for d in distance[root])
    row, column = divmod(root, 8)
    for support, terms in certificates:
        scorers = []
        budget = 0
        for multiplier, spec in terms:
            if type(multiplier) is not int or multiplier <= 0:
                raise ValueError("Every multiplier must be a positive integer")
            if spec[0] == "retained-k33":
                bound, score = retained_k33_price(factor, root, *spec[1:])
            elif spec[0] == "retained-theta":
                bound, score = retained_theta_price(factor, root, *spec[1:])
            else:
                bound, score = feature(graph, factor, distance, root, spec)
            budget += len(stabilizer) * multiplier * bound
            scorers.append((multiplier, score))
        prices = tuple(tuple(sum(k * score(p[v], q) for k, score in scorers for p in stabilizer)
                             for q in range(cap + 1)) for v, cap in enumerate(caps))
        minimum = minimum_score(prices, support, minimum_largest)
        if minimum <= budget:
            raise ValueError(("Weighted cover failed", root, support, minimum, budget))
        print(f"Root ({row + 1},{column + 1}), support {support}: minimum {minimum} exceeds {budget}.", flush=True)
    return supports


@cache
def pair_reachable(a, b, cap_a, cap_b):
    """Reachable states using only the edge within one pair."""
    reachable = {(a, b)}
    if a >= 2 and b < cap_b:
        reachable.update(pair_reachable(a - 2, b + 1, cap_a, cap_b))
    if b >= 2 and a < cap_a:
        reachable.update(pair_reachable(a + 1, b - 2, cap_a, cap_b))
    return frozenset(reachable)


def pair_prices(left, right, caps, terms, minimum_largest):
    cap_a, cap_b = caps[left], caps[right]
    local = {}
    for a, b in product(range(cap_a + 1), range(cap_b + 1)):
        reachable = pair_reachable(a, b, cap_a, cap_b)
        score = sum(weight * max(table[left][u] + table[right][v] for u, v in reachable)
                    for weight, table in terms)
        cell = a + b, (a > 0) + (b > 0), max(a, b) >= minimum_largest
        local[cell] = min(score, local.get(cell, score))
    return local


def minimum_partition_score(tables, support):
    possible = {(0, 0, False): 0}
    for local in tables:
        following = {}
        for (mass, occupied, large), cost in possible.items():
            for (size, count, qualifies), addition in local.items():
                if mass + size > MASS or occupied + count > support:
                    continue
                key = mass + size, occupied + count, large or qualifies
                score = cost + addition
                following[key] = min(score, following.get(key, score))
        possible = following
    return possible[MASS, support, True]


def pair_minima(pairs, caps, terms, support, minimum_largest):
    return minimum_partition_score(
        (pair_prices(a, b, caps, terms, minimum_largest) for a, b in pairs), support)


def square_prices(group, graph, caps, terms):
    local_caps = tuple(caps[v] for v in group)
    arcs = tuple((i, j) for i, v in enumerate(group) for j, w in enumerate(group) if w in graph[v])
    weights = tuple(weight for weight, _ in terms)
    tables = tuple(tuple(table[v] for v in group) for _, table in terms)

    @cache
    def best(stock):
        if any(n > cap for n, cap in zip(stock, local_caps)):
            # The local moves already put a full shortest-walk price at one site.
            return None
        total = tuple(sum(row[n] for row, n in zip(term, stock)) for term in tables)
        for origin, destination in arcs:
            if stock[origin] >= 2:
                after = list(stock)
                after[origin] -= 2
                after[destination] += 1
                candidate = best(tuple(after))
                if candidate is None:
                    return None
                total = tuple(map(max, zip(total, candidate)))
        return total

    local = {}
    for stock in product(*(range(cap + 1) for cap in local_caps)):
        maxima = best(stock)
        if maxima is not None:
            score = sum(weight * value for weight, value in zip(weights, maxima))
            cell = sum(stock), sum(n > 0 for n in stock), max(stock) >= 4
            local[cell] = min(score, local.get(cell, score))
    best.cache_clear()
    return local


def rooted_score_tables(graph, factor, distance, root, caps, stabilizer, specs):
    budget = 0
    terms = []
    for weight, spec in specs:
        if type(weight) is not int or weight <= 0:
            raise ValueError("Every multiplier must be a positive integer")
        if spec[0] == "retained-theta":
            bound, score = retained_theta_price(factor, root, *spec[1:])
        elif spec[0] == "cycle-six":
            first, second = map(tuple, spec[1:])
            x, y = divmod(root, 8)
            if (x not in first or y not in second
                    or first not in {kept for kept, _ in cycle_layer_projections(factor)}
                    or second not in {kept for kept, _ in theta_layer_projections(factor)}):
                raise ValueError("The root must lie in a retained five-cycle by theta product")
            retained = tuple(8 * a + b for a, b in product(first, second))
            height = tuple(min(row[u] for u in retained) for row in distance)
            bound, score = 29, lambda v, q: q >> height[v]
        else:
            bound, score = feature(graph, factor, distance, root, spec)
        budget += len(stabilizer) * weight * bound
        table = tuple(tuple(sum(score(p[v], q) for p in stabilizer) for q in range(cap + 1))
                      for v, cap in enumerate(caps))
        terms.append((weight, table))
    return budget, terms


def verify_root3_partition_covers():
    root = 3
    matches = ((0, 1), (2, 3), (4, 5), (6, 7))
    graph, _, automorphisms = square_action()
    factor, _ = square_geometry()
    distance = tuple(distances_from(graph, v) for v in range(ORDER))
    caps = tuple((1 << d) - 1 for d in distance[root])
    stabilizer = tuple(p for p in automorphisms if p[root] == root)
    if not stabilizer or any({p[w] for w in graph[v]} != set(graph[p[v]])
                            for p in stabilizer for v in range(ORDER)):
        raise ValueError("A certificate symmetry must preserve the rooted square")
    certificates = json.loads((HERE / "root3_pair_covers.json").read_text(encoding="utf-8"))
    supports = tuple(support for support, _, _, _ in certificates)
    if supports != tuple(range(25, 31)):
        raise ValueError("The edge partition certificates must cover supports 25–30")
    for support, axis, expected_gap, specs in certificates:
        if axis not in (0, 1):
            raise ValueError("An edge partition must specify a product axis")
        pairs = tuple((8 * j + a, 8 * j + b) if axis else (8 * a + j, 8 * b + j)
                      for j in range(8) for a, b in matches)
        if sorted(v for pair in pairs for v in pair) != list(range(ORDER)) or any(
                b not in graph[a] for a, b in pairs):
            raise ValueError("The chosen pairs must form a partition into edges")
        budget, terms = rooted_score_tables(graph, factor, distance, root, caps, stabilizer, specs)
        margin = pair_minima(pairs, caps, terms, support, 4) - budget
        if margin <= 0 or margin != expected_gap:
            raise ValueError(("Edge partition certificate failed", support, margin, expected_gap))
        print(f"Root (1,4), support {support}: exact paired gap {margin}.", flush=True)

    certificates = json.loads((HERE / "root3_square_covers.json").read_text(encoding="utf-8"))
    square_supports = tuple(support for support, _, _ in certificates)
    if square_supports != tuple(range(31, 34)):
        raise ValueError("The square partition certificates must cover supports 31–33")
    groups = tuple(tuple(8 * x + y for x, y in product(a, b)) for a, b in product(matches, repeat=2))
    if sorted(v for group in groups for v in group) != list(range(ORDER)) or any(
            sum(w in graph[v] for w in group) < 2 for group in groups for v in group):
        raise ValueError("The chosen squares must form a partition into four-cycles")
    for support, expected_gap, specs in certificates:
        budget, terms = rooted_score_tables(graph, factor, distance, root, caps, stabilizer, specs)
        tables = (square_prices(group, graph, caps, terms) for group in groups)
        margin = minimum_partition_score(tables, support) - budget
        if margin <= 0 or margin != expected_gap:
            raise ValueError(("Square partition certificate failed", support, margin, expected_gap))
        print(f"Root (1,4), support {support}: exact square partition gap {margin}.", flush=True)
    return supports + square_supports


def verify_rooted_capped_covers():
    return {
        3: verify_capped_covers(3, tuple(range(15, 25)), 4, 15) + verify_root3_partition_covers(),
        38: verify_capped_covers(38, tuple(range(32, 38)), 5, 8),
    }


if __name__ == "__main__":
    verify_rooted_capped_covers()
