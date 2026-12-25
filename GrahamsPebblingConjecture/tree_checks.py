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


def mixed_certificate(fibers, parents, quota):
    """Optimize arbitrary (widths, source_width) fibers without iterating to quota."""
    n = len(fibers)
    if quota < 1 or n != len(parents) + 1:
        raise ValueError("need positive quota and one fiber per vertex")
    children = [[] for _ in fibers]
    for i, p in enumerate(parents, 1):
        if not 0 <= p < i:
            raise ValueError("parents must precede children")
        children[p].append(i)

    # Each line (slope, intercept, recipient) bounds a strategy's cost from below.
    # The recipient is the local vertex or the child taking all surplus.
    lines = [[] for _ in fibers]

    def optimum(i, k):
        return max((a*k + b, r) for a, b, r in lines[i])

    for i in reversed(range(n)):
        widths, m = fibers[i]
        local = rooted_number(widths, 1, m) - 1
        side = {c: optimum(c, 1)[0] for c in children[i]}
        baseline = local + sum(side.values())
        slope = 1 << (len(widths) + 1)
        intercept = baseline - local + m - 2
        candidates = [(slope, intercept + slope, i)]
        for w in sorted(widths, reverse=True):
            slope //= 2
            intercept += w
            candidates.append((slope, intercept + slope, i))
        for c, value in side.items():
            candidates.extend((2*a, baseline - value + a + b, c)
                              for a, b, _ in lines[c])
        # Equal slopes never cross. Keep only the highest intercept.
        best = {}
        for a, b, r in candidates:
            best[a] = max(best.get(a, (b, r)), (b, r))
        lines[i] = [(a, b, r) for a, (b, r) in best.items()]

    caps = [quota - 1] + [1] * (n - 1)
    for i in range(n):
        _, recipient = optimum(i, caps[i])
        if recipient != i:
            caps[recipient] += 2 * caps[i]
            caps[i] = 0
    return optimum(0, quota - 1)[0] + 1, tuple(caps)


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
    switch = [((10, 10), 1), ((), 1)]
    assert mixed_certificate(switch, (0,), 4) == (37, (0, 7))
    assert mixed_certificate(switch, (0,), 5) == (43, (4, 1))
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
                types = [((), 2), ((5,), 1), ((1, 9), 3), ((9, 1), 2)]
                tables = {f: [rooted_number(f[0], i+1, f[1])-1
                              for i in range(q << max(depth))] for f in types}
                for fibers in product(types[:3], repeat=n):
                    threshold, caps = mixed_certificate(fibers, parents, q)
                    costs = [tables[f] for f in fibers]
                    assert threshold == 1 + max(
                        sum(row[i] for row, i in zip(costs, x)) for x in losing)
                    assert best(caps) == q - 1
                    assert sum(row[i] for row, i in zip(costs, caps)) == threshold - 1
                    checks += 1
                for widths, m in types:
                    threshold, caps = tree_certificate(widths, m, parents, q)
                    assert mixed_certificate([(widths, m)]*n, parents, q)[0] == threshold
                    costs = tables[widths, m]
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
