"""Minimum-cost integral flow for failure-tolerant stable menus."""
from weighted_menu_checks import intervals
from backup_checks import backup
from random import Random


def robust(weights, e, t, losses, *, certificate=False):
    if losses < 0:
        raise ValueError("negative deletion count")
    rows = list(intervals(weights, e, t))
    stop = e+t+1
    if stop <= 0:
        return (0, (), {}) if certificate else (0, ())
    k = losses+1
    if k > len(rows):
        return None
    nodes = sorted({0, stop} | {x for l, r, _, _ in rows for x in (l, r)})
    arcs = [(l, r, 1, c) for l, r, _, c in rows]
    arcs.extend((r, l, len(rows), 0) for l, r in zip(nodes, nodes[1:]))
    flow = [0]*len(arcs)
    for _ in range(k):
        # Bellman-Ford on the residual network, including paid reversals.
        dist, parent = {0: 0}, {}
        for _ in range(len(nodes)-1):
            changed = False
            for i, (l, r, cap, cost) in enumerate(arcs):
                for a, b, sign, room in ((l, r, 1, cap-flow[i]), (r, l, -1, flow[i])):
                    if room and a in dist:
                        price = dist[a]+sign*cost
                        if b not in dist or price < dist[b]:
                            dist[b] = price
                            parent[b] = a, i, sign
                            changed = True
            if not changed:
                break
        if stop not in dist:
            return None
        x = stop
        while x:
            x, i, sign = parent[x]
            flow[i] += sign
    menu = tuple(p for f, (_, _, p, _) in zip(flow, rows) if f)
    answer = sum(weights[p] for p in menu), menu
    return (*answer, dist) if certificate else answer


def verify(weights, e, t, losses, result):
    """Check a feasible menu and matching LP dual without running flow."""
    cost, menu, potential = result
    if losses < 0 or len(set(menu)) != len(menu) or any(p not in weights for p in menu):
        return False
    if sum(weights[p] for p in menu) != cost:
        return False
    stop = e+t+1
    if stop <= 0:
        return cost == 0
    rows = list(intervals(weights, e, t))
    nodes = sorted({0, stop} | {x for l, r, _, _ in rows for x in (l, r)})
    if any(x not in potential for x in nodes):
        return False
    if any(potential[a] > potential[b] for a, b in zip(nodes, nodes[1:])):
        return False
    if any(sum(e-y <= i <= x+t for x, y in menu) <= losses for i in nodes[:-1]):
        return False
    rebates = sum(max(0, potential[r]-potential[l]-c) for l, r, _, c in rows)
    return cost == (losses+1)*(potential[stop]-potential[0])-rebates


if __name__ == "__main__":
    rng = Random(42)
    for _ in range(500):
        weights = {(rng.randrange(10), rng.randrange(10)): rng.randrange(11)
                   for _ in range(12)}
        e, t = rng.randrange(9), rng.randrange(4)
        for losses in range(5):
            a = robust(weights, e, t, losses, certificate=True)
            b = backup(weights, e, t, losses)
            assert (a is None) == (b is None)
            if a:
                assert verify(weights, e, t, losses, a)
                cost, xs, _ = a
                assert cost == b[0] and len(xs) == len(set(xs))
                assert all(sum(e-y <= i <= x+t for x, y in xs) > losses
                           for i in range(e+t+1))
    m = 10**100
    assert robust({(m+i, m): i for i in range(200)}, m, 0, 99)[0] == 4950
    print("2500 comparisons and 99 deletions passed")
