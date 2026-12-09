"""Check weighted rooted covers at specified supports and pile caps."""

import json

from core_deletion_cnf import theta_layer_projections, theta_square_bound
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


def verify_rooted_capped_covers():
    return {
        3: verify_capped_covers(3, tuple(range(15, 25)), 4, 15),
        38: verify_capped_covers(38, tuple(range(32, 38)), 5, 8),
    }


if __name__ == "__main__":
    verify_rooted_capped_covers()
