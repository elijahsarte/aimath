"""Independent unrestricted search for the center of a product of stars."""

from functools import cache
from itertools import product

from pooled_star_checks import boards, budget


def check_case(m, n, q):
    # Center first, then the distinguished leaf, then the remaining leaves.
    vertices = list(product(range(m+1), range(n+1)))
    arcs = [(i, j) for i, (a, b) in enumerate(vertices)
            for j, (c, d) in enumerate(vertices)
            if (a == c and (b == 0) != (d == 0))
            or (b == d and (a == 0) != (c == 0))]

    @cache
    def possible(state):
        if state[0] >= q:
            return True
        # Each successor has strictly less mass. No potential-based pruning.
        for i, j in arcs:
            if state[i] >= 2:
                child = list(state)
                child[i] -= 2
                child[j] += 1
                if possible(tuple(child)):
                    return True
        return False

    total = budget((), m, n, q)
    trap = tuple(4*q-1 if v == (1, 1) else int(max(v) > 1)
                 for v in vertices)
    assert sum(trap) == total-1
    assert not possible(trap)
    count = 0
    for state in boards(len(vertices), total):
        assert possible(state), (m, n, q, state)
        count += 1
    possible.cache_clear()
    return count


if __name__ == "__main__":
    cases = [(1, 1, 3), (1, 2, 2), (2, 1, 2), (2, 2, 1), (1, 3, 1)]
    print(sum(check_case(*case) for case in cases),
          "threshold boards and", len(cases), "unrestricted traps passed")
