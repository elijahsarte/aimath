"""Replay six weighted covers at the original root (5,7)."""

import json

from floor_covers import feature
from square_cut_search import square_geometry
from square_paths import MASS, ORDER, distances_from, square_action
from verify_python import HERE


ROOT = 38
MINIMUM_LARGEST = 5
MAXIMUM_STOCK = 8


def retained_k33_price(factor, axis):
    """Use the checked 48-pebble bound after deleting the first two layers."""
    if axis != 1 or any(not {3, 5, 7} <= set(factor[v]) for v in (2, 4, 6)):
        raise ValueError("The retained rooted product must be the certified Lemke–K33 product")
    if 2 not in factor[1] or 6 not in factor[0]:
        raise ValueError("The omitted layers must have their specified gateways")
    return 47, lambda v, q: q >> (v % 8 < 2)


def minimum_score(prices, support):
    """Track exact mass, support and the existence of a qualifying large pile."""
    possible = {(0, 0, False): 0}
    for row in prices:
        following = {}
        for (mass, occupied, large), cost in possible.items():
            for q, price in enumerate(row):
                occupied_next = occupied + (q > 0)
                if occupied_next > support or mass + q > MASS:
                    break
                key = mass + q, occupied_next, large or q >= MINIMUM_LARGEST
                score = cost + price
                if score < following.get(key, score + 1):
                    following[key] = score
        possible = following
    return possible[MASS, support, True]


def verify_root38_capped_covers():
    certificates = json.loads((HERE / "root38_capped_covers.json").read_text(encoding="utf-8"))
    if [support for support, _ in certificates] != list(range(32, 38)):
        raise ValueError("The certificates must cover supports 32 through 37")
    graph, _, automorphisms = square_action()
    factor, _ = square_geometry()
    distance = tuple(distances_from(graph, v) for v in range(ORDER))
    stabilizer = tuple(p for p in automorphisms if p[ROOT] == ROOT)
    if not stabilizer or any({p[w] for w in graph[v]} != set(graph[p[v]])
                            for p in stabilizer for v in range(ORDER)):
        raise ValueError("A certificate symmetry must preserve the rooted square")
    caps = tuple(min(MAXIMUM_STOCK, (1 << d) - 1) for d in distance[ROOT])
    for support, terms in certificates:
        scorers = []
        budget = 0
        for multiplier, spec in terms:
            if type(multiplier) is not int or multiplier <= 0:
                raise ValueError("Every multiplier must be a positive integer")
            if spec[0] == "retained-k33":
                bound, score = retained_k33_price(factor, *spec[1:])
            else:
                bound, score = feature(graph, factor, distance, ROOT, spec)
            budget += len(stabilizer) * multiplier * bound
            scorers.append((multiplier, score))
        prices = tuple(tuple(sum(k * score(p[v], q) for k, score in scorers for p in stabilizer)
                             for q in range(cap + 1)) for v, cap in enumerate(caps))
        minimum = minimum_score(prices, support)
        if minimum <= budget:
            raise ValueError(("Weighted cover failed", support, minimum, budget))
        print(f"Root (5,7), support {support}: minimum {minimum} exceeds {budget}.", flush=True)
    return tuple(range(32, 38))


if __name__ == "__main__":
    verify_root38_capped_covers()
