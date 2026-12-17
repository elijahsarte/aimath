"""OpenAI Codex. Exact replay for two 26-edge order-ten factors."""
from itertools import combinations, product

from corner_frontier import path_need
import corner_ten_local as local
import corner_ten_active as active
import corner_ten_frontier as frontier
import corner_ten_outside as outside

# Involution swapping the two end hubs and reversing the interface cycle.
FLIP = (9, 5, 8, 7, 6, 1, 4, 3, 2, 0)
DELETED = ((1, 3), (5, 7))
BASE_ADJ = tuple(frozenset(row) for row in local.ADJ)
WITNESSES = (
    (0, 9, (2, 3, 4, 1), (6, 7, 8, 5)),
    (9, 0, (5, 6, 7, 8), (2, 3, 4, 1)),
)
ADJACENT_WITNESSES = (
    (0, 9, (2, 3, 4, 1), (6, 7, 8, 5)),
    (9, 0, (6, 7, 8, 5), (3, 4, 1, 2)),
)
VARIANTS = (
    ("diagonal", ((1, 3), (5, 7)), WITNESSES),
    ("adjacent", ((1, 2), (5, 8)), ADJACENT_WITNESSES),
)


def check_factor_hypotheses(deleted, flip, witnesses):
    local.ADJ[:] = [set(row) for row in BASE_ADJ]
    for u, v in deleted:
        local.ADJ[u].remove(v)
        local.ADJ[v].remove(u)
    local.solves.cache_clear()
    local.nonroot_pair.cache_clear()
    assert all({flip[v] for v in local.ADJ[u]} == local.ADJ[flip[u]]
               for u in range(10))
    for root in (*local.NEAR, *local.FAR):
        for x in range(10):
            if x != root and x not in local.ADJ[root]:
                assert len(local.ADJ[root] & local.ADJ[x]) >= 2, (root, x)

    # The endpoint CrossLayers witnesses. Entries are cyclically ordered so
    # B_i meets A_i and A_(i+1); B_0 is universal within the B layer.
    for t, z, A, B in witnesses:
        assert len(set(A)) == len(set(B)) == 4
        assert set(A).isdisjoint(B) and t not in A+B and z not in A+B
        assert set(A) | set(B) | {t, z} == set(range(10))
        assert all(a in local.ADJ[t] for a in A)
        assert all(b in local.ADJ[z] for b in B)
        assert all(A[i] in local.ADJ[B[i]] and
                   A[(i+1) % 4] in local.ADJ[B[i]] for i in range(4))
        assert all(b in local.ADJ[B[0]] for b in B[1:])

    # Reuse the full exact local-fiber enumeration with this factor's
    # verified end-swapping involution.
    local.check(flip)


def check_outside_routes():
    sites = set(range(10)) - {local.CORNER}
    paths = [(y, x, local.ROOT) for y in local.FAR
             for x in local.NEAR if x in local.ADJ[y]]
    assert len(paths) == 8
    # Every off-corner singleton lies on a five-edge route and lowers its
    # corner fuel from 32 to at most 30.
    for origin in sites:
        path = next(p for p in paths if origin in p)
        assert path_need([int(v == origin) for v in path] + [0, 0]) <= 30

    # Select a near root adaptively after seeing where an outside pair sits.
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

    # If the outside stock has eight singleton sites, choose the near root
    # and occupied route site from that support. There are nine supports.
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

    # The outside-mass enumeration depends only on the surviving cyclic
    # corner-to-far-to-near-to-root paths.
    for saving in range(9):
        brute = [-1] * 10
        for root in range(saving // 8 + 1):
            for near in product(range(saving // 4 + 1), repeat=4):
                for far_counts in product(range(saving // 2 + 1), repeat=4):
                    if max(8 * root + 4 * near[x - 1] +
                           2 * far_counts[y - 5]
                           for y, x, _ in paths) > saving:
                        continue
                    stock = (root, *near, *far_counts)
                    odd = sum(v % 2 for v in stock)
                    brute[odd] = max(brute[odd], sum(stock))
        assert brute == [outside.max_mass_below(saving, odd)
                         for odd in range(10)]
    print("Outside routes:", len(sites), "singleton sites,", pair_origins,
          "pair origins,", support_checks, "eight-site supports")


def check_variant(name, deleted, witnesses):
    check_factor_hypotheses(deleted, FLIP, witnesses)
    active.check()
    check_outside_routes()
    frontier.check()
    print("No remaining order-ten profiles for the", name, "hole variant")


def check():
    for name, deleted, witnesses in VARIANTS:
        check_variant(name, deleted, witnesses)


if __name__ == "__main__":
    check()
