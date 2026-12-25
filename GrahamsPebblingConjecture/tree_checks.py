"""Exact two-phase thresholds on rooted trees with identical chain fibers."""

from functools import cache
from itertools import product

from fiber_checks import clique_threshold
from layer_capacity_checks import quota_certificate, rooted_number


def tree_certificate(widths, source_width, parents, quota):
    """Return threshold and sharp output caps. Vertex i+1 has parent parents[i]."""
    if quota < 1:
        raise ValueError("positive quota required")
    n = len(parents) + 1
    height = [0] * n
    heavy = [None] * n
    for i in range(n - 1, 0, -1):
        p = parents[i - 1]
        if not 0 <= p < i:
            raise ValueError("parents must precede children")
        if height[i] + 1 > height[p]:
            height[p], heavy[p] = height[i] + 1, i

    @cache
    def cost(x):
        return rooted_number(widths, x + 1, source_width) - 1

    def gain(h, k):
        return cost(((k + 1) << h) - 1) - cost((1 << h) - 1)

    failure = n * cost(0) + sum(gain(h, 1) for h in height[1:])
    failure += gain(height[0], quota - 1)

    # Each side branch can retain one unpaired unit at its subtree root.
    caps = [quota - 1] + [1] * (n - 1)
    for i, child in enumerate(heavy):
        if child is not None:
            caps[child] += 2 * caps[i]
            caps[i] = 0
    return failure + 1, tuple(caps)


def unrestricted(parents):
    edges = [(i, p) for i, p in enumerate(parents, 1)]
    edges += [(p, i) for i, p in edges]

    @cache
    def best(state):
        result = state[0]
        for i, j in edges:
            if state[i] >= 2:
                nxt = list(state)
                nxt[i] -= 2
                nxt[j] += 1
                result = max(result, best(tuple(nxt)))
        return result

    return best


def check():
    checks = states = 0
    for n in range(1, 5):
        for parents in product(*(range(i) for i in range(1, n))):
            depth = [0]
            for p in parents:
                depth.append(depth[p] + 1)
            best = unrestricted(parents)
            for q in range(1, 4):
                # A single pile outside this box already wins by direct play.
                box = product(*(range(q << d) for d in depth))
                losing = [x for x in box if best(x) < q]
                for widths, m in [((), 2), ((5,), 1), ((1, 9), 3), ((9, 1), 2)]:
                    threshold, caps = tree_certificate(widths, m, parents, q)
                    costs = [rooted_number(widths, i+1, m)-1
                             for i in range(q << max(depth))]
                    assert threshold == 1 + max(sum(costs[i] for i in x) for x in losing)
                    assert best(caps) == q - 1
                    rows = [quota_certificate(widths, i+1, m)[1] for i in caps]
                    assert sum(sum(row) for fiber in rows for row in fiber) == threshold-1
                    if not any(parents):
                        assert threshold == clique_threshold(widths, m, n, q)
                    checks += 1
            states += best.cache_info().currsize
            best.cache_clear()
    print(f"{checks} tree thresholds and witnesses passed across {states} move states")


if __name__ == "__main__":
    check()
