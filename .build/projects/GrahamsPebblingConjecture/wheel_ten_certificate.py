"""OpenAI Codex. Exact replay for the cyclic two-wheel order-ten factor."""
from itertools import combinations, product

from corner_frontier import path_need
import corner_ten_local as local
import corner_ten_active as active
import corner_ten_frontier as frontier
import corner_ten_pair as pair
import corner_ten_outside as outside


FLIP = (9, 5, 6, 7, 8, 2, 3, 4, 1, 0)
DELETED = ((1, 3), (2, 4), (5, 7), (6, 8))


def install_wheel_factor():
    for u, v in DELETED:
        local.ADJ[u].remove(v)
        local.ADJ[v].remove(u)
    local.solves.cache_clear()
    local.nonroot_pair.cache_clear()


def check_outside_routes():
    sites = set(range(10)) - {local.CORNER}
    paths = [(y, x, local.ROOT) for y in local.FAR
             for x in local.NEAR if x in local.ADJ[y]]
    # Any off-corner singleton lies on a five-edge corner-to-root route,
    # reducing its exact fuel from 32 to at most 30.
    for origin in sites:
        path = next(p for p in paths if origin in p)
        assert path_need([int(v == origin) for v in path] + [0, 0]) <= 30

    # If outside stock contains a pair, choose the near root after seeing
    # its location. The pair can stay on, or move once to, the four-edge
    # corner-to-root route. Eight nonroot origins are nontrivial; root stock
    # already supplies an arrival.
    pair_origins = 0
    far = set(local.FAR)
    for origin in sites - {local.ROOT}:
        feasible = False
        for x in local.NEAR:
            gateway = far & local.ADJ[x]
            usable = gateway | {x}
            for v in usable & ({origin} | local.ADJ[origin]):
                y = v if v in gateway else min(gateway)
                if path_need([int(v == y), int(v == x), 0, 0]) <= 14:
                    feasible = True
        assert feasible, origin
        pair_origins += 1

    # With eight outside singletons, choose the near root and occupied
    # gateway from the support. There are exactly nine supports.
    support_checks = 0
    for support in combinations(sites, 8):
        feasible = False
        for x in local.NEAR:
            gateway = far & local.ADJ[x]
            usable = gateway | {x}
            for v in usable & set(support):
                y = v if v in gateway else min(gateway)
                if path_need([int(v == y), int(v == x), 0, 0]) <= 14:
                    feasible = True
        assert feasible, support
        support_checks += 1
    assert (pair_origins, support_checks) == (8, 9)

    # The scalar outside-mass bound is unchanged because the deleted edges
    # are inside the layers; all corner/far/near/root paths remain present.
    cross_paths = [(y, x, local.ROOT) for y in local.FAR
                   for x in local.NEAR if x in local.ADJ[y]]
    for saving in range(9):
        brute = [-1] * 10
        for root in range(saving // 8 + 1):
            for near in product(range(saving // 4 + 1), repeat=4):
                for far_counts in product(range(saving // 2 + 1), repeat=4):
                    if max(8 * root + 4 * near[x - 1] +
                           2 * far_counts[y - 5]
                           for y, x, _ in cross_paths) > saving:
                        continue
                    stock = (root, *near, *far_counts)
                    odd = sum(v % 2 for v in stock)
                    brute[odd] = max(brute[odd], sum(stock))
        assert brute == [outside.max_mass_below(saving, odd)
                         for odd in range(10)]
    print("Adaptive outside routes:", pair_origins, "pair origins,",
          support_checks, "eight-site supports; exact mass bounds passed")


def check():
    install_wheel_factor()
    assert all({FLIP[v] for v in local.ADJ[u]} == local.ADJ[FLIP[u]]
               for u in range(10))
    local.check()
    active.check()
    check_outside_routes()
    frontier.check()
    print("No remaining order-ten profiles for the two-wheel factor")


if __name__ == "__main__":
    check()
