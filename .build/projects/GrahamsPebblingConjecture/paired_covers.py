"""Check weighted covers after independent moves within a vertex partition."""

from functools import cache
from itertools import product
import json
from pathlib import Path

from finite_checks import LEMKE
from floor_covers import feature
from square_cut_search import square_geometry
from square_paths import MASS, ORDER, distances_from, square_graph
from verify_python import Cache, HERE


def group_prices(group, adjacency, caps, scorers, budget, fixed):
    """Return the minimum combined score at each initial mass and support."""
    edges = tuple((i, j) for i, u in enumerate(group) for j, v in enumerate(group) if v in adjacency[u])
    scores = tuple((weight, bound, tuple(tuple(score(v, q) for q in range(caps[v] + 1)) for v in group))
                   for weight, bound, score in scorers)
    purchased = tuple(bound + 1 for _, bound, _ in scores)

    @cache
    def best(stock):
        if any(q > caps[v] for v, q in zip(group, stock, strict=True)):
            # A single pile can already pay for a walk to the root.
            return purchased
        prices = tuple(sum(row[q] for row, q in zip(rows, stock, strict=True)) for _, _, rows in scores)
        for i, j in edges:
            if stock[i] >= 2:
                state = list(stock)
                state[i] -= 2
                state[j] += 1
                prices = tuple(map(max, zip(prices, best(tuple(state)), strict=True)))
        return prices

    costs = {}
    allowed = tuple((fixed[v],) if v in fixed else range(caps[v] + 1) for v in group)
    for stock in product(*allowed):
        mass = sum(stock)
        if mass > MASS:
            continue
        support = sum(q > 0 for q in stock)
        cost = sum(weight * score for (weight, _, _), score in zip(scores, best(stock), strict=True))
        cell = mass, support
        costs[cell] = min(cost, costs.get(cell, budget + 1))
    return tuple((mass, support, cost) for (mass, support), cost in costs.items() if cost <= budget)


def verify_partition_cover(adjacency, factor, distance, root, groups, terms, supports, fixed):
    if sorted(v for group in groups for v in group) != list(range(ORDER)):
        raise ValueError("The local groups must partition the square")
    if any(not 1 <= len(group) <= 4 for group in groups):
        raise ValueError("The verifier supports groups of up to four vertices")
    if not supports or any(type(h) is not int or h not in range(1, ORDER + 1) for h in supports):
        raise ValueError("Invalid support range")
    scorers = []
    for multiplier, spec in terms:
        if type(multiplier) is not int or multiplier <= 0:
            raise ValueError("A weighted proof needs positive integer multipliers")
        bound, score = feature(adjacency, factor, distance, root, spec)
        scorers.append((multiplier, bound, score))
    budget = sum(weight * bound for weight, bound, _ in scorers)
    caps = tuple((1 << d) - 1 for d in distance[root])
    maximum_support = max(supports)
    possible = {(0, 0): 0}
    for group in groups:
        prices = group_prices(group, adjacency, caps, scorers, budget, fixed)
        following = {}
        for (mass, support), spent in possible.items():
            for size, count, cost in prices:
                cell = mass + size, support + count
                if cell[0] <= MASS and cell[1] <= maximum_support and spent + cost < following.get(cell, budget + 1):
                    following[cell] = spent + cost
        possible = following
    if any((MASS, h) in possible for h in supports):
        raise ValueError(("Unverified weighted partition cover", root, supports))
    return supports


def verify_partition_covers():
    path = HERE / "paired_covers.json"
    rows = json.loads(path.read_text(encoding="utf-8"))
    adjacency, _ = square_graph()
    factor, _ = square_geometry()
    distance = tuple(distances_from(adjacency, v) for v in range(ORDER))
    names = ("floor_covers.py", "square_paths.py", "square_cut_search.py", "finite_checks.py",
             "support_checks.py", "six_cut_checks.py")
    files = {name: HERE / name for name in names}
    files["partition checker"] = Path(__file__).resolve()
    files["certificate data"] = path
    verified = {}
    branches = {}
    cache_db = Cache()
    for i, (root, groups, terms, supports, *conditions) in enumerate(rows):
        fixed = {}
        if conditions:
            (site, count), = conditions
            if (type(site) is not int or site not in range(ORDER) or type(count) is not int
                    or count not in range(1 << distance[root][site])):
                raise ValueError(("Invalid stock condition", root, conditions))
            fixed[site] = count
        result = cache_db.verify(
            "certificate", f"pebbling/square/partition-cover/{root}/{i}",
            {"edges": LEMKE[0], "root": root, "groups": groups, "terms": terms, "supports": supports,
             "condition": conditions},
            lambda: verify_partition_cover(adjacency, factor, distance, root, groups, terms, supports, fixed),
            validate=lambda row: row == supports and bool(row), files=files, complete=True,
            assumptions=["Herscovici, Graham’s inequality for products of cycles"],
            configuration={"mass": MASS},
        )
        if fixed:
            for h in result:
                branches.setdefault((root, h, site), set()).add(count)
        else:
            verified.setdefault(root, set()).update(result)
    for (root, h, site), counts in branches.items():
        if counts != set(range(1 << distance[root][site])):
            raise ValueError(("Incomplete stock split", root, h, site, counts))
        verified.setdefault(root, set()).add(h)
    print(f"Weighted partition covers certify { {r: sorted(s) for r, s in verified.items()} }.", flush=True)
    return verified


if __name__ == "__main__":
    verify_partition_covers()
