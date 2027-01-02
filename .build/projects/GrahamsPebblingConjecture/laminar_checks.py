"""Construct worst-parity routings for laminar forced groups."""
from itertools import combinations, product

from pooling_checks import component_bound


def witness(stock, groups):
    """Return final piles and sparse deliveries in original group order."""
    piles = list(stock)
    deliveries = [{} for _ in groups]
    seen = []
    for i, (mask, count) in sorted(enumerate(groups), key=lambda item: len(item[1][0])):
        if not mask or count < 0 or not mask <= set(range(len(stock))):
            raise ValueError("invalid batch")
        if any(old & mask and not old <= mask for old in seen):
            raise ValueError("crossing masks")
        seen.append(mask)
        route = deliveries[i]
        for v in sorted(mask):
            if count and piles[v] % 2 == 0:
                piles[v] += 1
                route[v] = 1
                count -= 1
        if count:
            piles[v] += count
            route[v] = route.get(v, 0) + count
    return piles, deliveries


def check(stock, groups):
    piles, routes = witness(stock, groups)
    replay = list(stock)
    reachable = {tuple(stock)}
    for (mask, count), route in zip(groups, routes):
        assert route.keys() <= mask and sum(route.values()) == count
        for v, k in route.items():
            replay[v] += k
        for _ in range(count):
            reachable = {state[:v] + (1 - state[v],) + state[v+1:]
                         for state in reachable for v in mask}
    assert replay == piles
    optimum = max(map(sum, reachable))
    assert sum(x % 2 for x in piles) == optimum
    assert component_bound(set(range(len(stock))), stock, groups) == optimum


if __name__ == "__main__":
    masks = [frozenset(m) for n in range(1, 5) for m in combinations(range(4), n)]
    tested = 0
    for family in combinations(masks, 3):
        if any(a & b and not a <= b for a, b in combinations(family, 2)):
            continue
        for counts in product(range(1, 4), repeat=3):
            groups = list(zip(reversed(family), counts))
            for stock in product(range(2), repeat=4):
                check(stock, groups)
                tested += 1
    check((1, 0), [({0, 1}, 0), ({0}, 3), ({0}, 2)])
    assert witness([2, 4], [({0, 1}, 10**100)])[0] == [3, 10**100 + 3]
    try:
        witness([0]*3, [({0, 1}, 1), ({1, 2}, 1)])
    except ValueError as exc:
        assert str(exc) == "crossing masks"
    else:
        raise AssertionError("accepted crossing masks")
    print(tested, "laminar comparisons plus repeated, empty-budget and large batches")
