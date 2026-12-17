"""OpenAI Codex. External-stock threshold for four-hole fiber exceptions."""

from functools import lru_cache

import corner_ten_local as local
from two_hole_ten_certificate import BASE_ADJ, FLIP


# Each tuple is (deleted internal edges, uncovered target, near stock,
# far stock). These are the four singleton-site exceptions from the exact
# screen, together with the known singleton-{9} exception in each variant.
CASES = (
    (((2, 3), (2, 4)), 2,
     (0, 1, 0, 1, 1, 1, 1, 1, 1, 1),
     (0, 0, 1, 1, 1, 0, 0, 1, 1, 1)),
    (((2, 3), (2, 4)), 8,
     (0, 1, 1, 1, 1, 1, 1, 1, 0, 1),
     (0, 0, 1, 1, 0, 0, 1, 1, 3, 0)),
    (((2, 3), (3, 4)), 3,
     (0, 1, 1, 0, 1, 1, 1, 1, 1, 1),
     (0, 0, 1, 1, 1, 1, 0, 0, 1, 1)),
    (((2, 3), (3, 4)), 7,
     (0, 1, 1, 1, 1, 1, 1, 0, 1, 1),
     (0, 1, 1, 1, 1, 0, 0, 0, 3, 1)),
    (((2, 3), (2, 4)), 9,
     (0, 1, 1, 1, 1, 1, 1, 1, 1, 0),
     (0, 1, 1, 1, 1, 0, 0, 0, 0, 3)),
    (((2, 3), (3, 4)), 9,
     (0, 1, 1, 1, 1, 1, 1, 1, 1, 0),
     (0, 1, 1, 1, 1, 0, 0, 0, 0, 3)),
)

EXPECTED = (
    (3, (2, 2, 2)),
    (1, (8,)),
    (3, (3, 3, 3)),
    (3, (1, 2, 7)),
    (1, (9,)),
    (1, (9,)),
)


def install(removed):
    local.ADJ[:] = [set(row) for row in BASE_ADJ]
    deleted = (*removed, *(tuple(sorted((FLIP[u], FLIP[v])))
                            for u, v in removed))
    for u, v in deleted:
        local.ADJ[u].remove(v)
        local.ADJ[v].remove(u)
    local.solves.cache_clear()


def run():
    observed = []
    for (removed, target, near, far), expected in zip(CASES, EXPECTED):
        install(removed)
        assert not local.solves(near)
        assert not local.solves(tuple(near[i] + int(i == target)
                                      for i in range(10)))
        assert local.solves(tuple(near[i] + 2 * int(i == target)
                                  for i in range(10)))

        @lru_cache(maxsize=None)
        def reaches_four(stock):
            """Can fiber-local legal moves make four at `target`?"""
            if stock[target] >= 4:
                return True
            for u, amount in enumerate(stock):
                if amount < 2:
                    continue
                moved = list(stock)
                moved[u] -= 2
                for v in local.ADJ[u]:
                    moved[v] += 1
                    if reaches_four(tuple(moved)):
                        return True
                    moved[v] -= 1
            return False

        threshold_mass = None
        support_choices = []
        for extra_mass in range(4):
            for extra in local.allocations(extra_mass, 10):
                augmented = tuple(far[i] + extra[i] for i in range(10))
                if reaches_four(augmented):
                    support = tuple(i for i, count in enumerate(extra)
                                    for _ in range(count))
                    support_choices.append(support)
            if support_choices:
                threshold_mass = extra_mass
                break
        support_choices = tuple(sorted(set(support_choices)))
        assert threshold_mass == expected[0] and expected[1] in support_choices, (
            removed, target, threshold_mass, support_choices, expected)
        observed.append((removed, target, near, far, threshold_mass,
                         support_choices, reaches_four.cache_info()))

    print("Exact single-site thresholds for two cross-fiber arrivals:")
    for removed, target, _near, _far, mass, supports, cache in observed:
        print(removed, "target", target, "external mass", mass,
              "minimal source multisets", len(supports),
              "lexicographically first", supports[0],
              "searched states", cache.currsize)
    print("Each near stock needs exactly two additions at its uncovered site;")
    print("these thresholds concern only fiber-local buildup to four pebbles.")
    check_third_fiber_route()
    check_three_fiber_rescues(observed)
    check_factor_pebbling_number()


def check_third_fiber_route():
    # The new {8} exception has three pebbles at site 8 in the far fiber.
    # A third consecutive fiber with a pair at the matching site can supply
    # the one external pebble found by the threshold search.
    removed, target, near, far = CASES[1]
    assert target == 8 and far[target] == 3
    install(removed)
    # The fiber indices 0--1--2 form a path in this factor variant.
    assert 1 in local.ADJ[0] and 0 in local.ADJ[1] and 2 in local.ADJ[1]
    third = [0] * 10
    third[target] = 2
    middle = list(far)
    remote = list(near)

    # One legal Cartesian-product move C_8 -> B_8, then two B_8 -> A_8.
    assert third[target] >= 2
    third[target] -= 2
    middle[target] += 1
    assert middle[target] == 4
    for _ in range(2):
        assert middle[target] >= 2
        middle[target] -= 2
        remote[target] += 1
    assert middle[target] == 0 and remote[target] == near[target] + 2
    assert local.solves(tuple(remote))
    route = exact_route(tuple(remote))
    assert route == ((8, 1), (1, 0))
    replay = list(remote)
    for source, destination in route:
        assert destination in local.ADJ[source] and replay[source] >= 2
        replay[source] -= 2
        replay[destination] += 1
    assert replay[0] > 0
    print("Conditional three-fiber route: C[8]=2, then", route,
          "inside A, solves the missing-site-8 profile.")


def exact_route(stock):
    """Return a legal within-fiber path to the root, if one exists."""
    @lru_cache(maxsize=None)
    def search(state):
        if state[local.ROOT]:
            return ()
        for u, amount in enumerate(state):
            if amount < 2:
                continue
            for v in sorted(local.ADJ[u]):
                moved = list(state)
                moved[u] -= 2
                moved[v] += 1
                suffix = search(tuple(moved))
                if suffix is not None:
                    return ((u, v),) + suffix
        return None
    route = search(stock)
    assert route is not None
    return route


def route_to_four(stock, target):
    """Return a legal within-fiber path that builds four at target."""
    @lru_cache(maxsize=None)
    def search(state):
        if state[target] >= 4:
            return ()
        for u, amount in enumerate(state):
            if amount < 2:
                continue
            for v in sorted(local.ADJ[u]):
                moved = list(state)
                moved[u] -= 2
                moved[v] += 1
                suffix = search(tuple(moved))
                if suffix is not None:
                    return ((u, v),) + suffix
        return None
    return search(stock)


def apply_moves(stock, moves):
    state = list(stock)
    for source, destination in moves:
        assert destination in local.ADJ[source] and state[source] >= 2
        state[source] -= 2
        state[destination] += 1
    return state


def check_three_fiber_rescues(observed):
    # A triple of consecutive fibers exists along coordinate path 0-1-2.
    for removed, target, near, far, external_mass, supports, _cache in observed:
        install(removed)
        assert 1 in local.ADJ[0] and 0 in local.ADJ[1] and 2 in local.ADJ[1]
        sources = supports[0]
        remote = [0] * 10
        middle = list(far)
        for site in sources:
            remote[site] += 2
            # One pebble moves from outer fiber C to middle fiber B.
            assert remote[site] >= 2
            remote[site] -= 2
            middle[site] += 1
        assert sum(remote) == 0 and sum(middle) == sum(far) + external_mass

        buildup = route_to_four(tuple(middle), target)
        assert buildup is not None, (removed, target, sources)
        middle = apply_moves(middle, buildup)
        assert middle[target] >= 4

        near_state = list(near)
        for _ in range(2):
            assert middle[target] >= 2
            middle[target] -= 2
            near_state[target] += 1
        finishing = exact_route(tuple(near_state))
        assert apply_moves(near_state, finishing)[local.ROOT] > 0
        print("Three-fiber conditional rescue", removed, "site", target,
              "outer pairs", sources, "middle buildup", buildup,
              "near finishing path", finishing)


def check_factor_pebbling_number():
    """Exhaustively verify Peb(H)=10 for both four-hole factors."""
    for removed in (((2, 3), (2, 4)), ((2, 3), (3, 4))):
        install(removed)
        for target in range(10):
            @lru_cache(maxsize=None)
            def reaches_target(stock):
                if stock[target] > 0:
                    return True
                for u, amount in enumerate(stock):
                    if amount < 2:
                        continue
                    moved = list(stock)
                    moved[u] -= 2
                    for v in local.ADJ[u]:
                        moved[v] += 1
                        if reaches_target(tuple(moved)):
                            return True
                        moved[v] -= 1
                return False

            checked = 0
            for stock in local.allocations(10, 10):
                checked += 1
                assert reaches_target(stock), (removed, target, stock)
            assert checked == 92378
            blocked = tuple(int(i != target) for i in range(10))
            assert not reaches_target(blocked)
            print("Exact factor pebbling number:", removed, "target", target,
                  "mass-10 stocks", checked,
                  "states", reaches_target.cache_info().currsize)


if __name__ == "__main__":
    run()
