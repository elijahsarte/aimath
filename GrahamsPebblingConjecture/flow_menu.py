"""Minimum-cost integral flow for failure-tolerant stable menus."""
from weighted_menu_checks import intervals
from backup_checks import backup
from random import Random


def robust(weights, e, t, losses):
    if losses < 0:
        raise ValueError("negative deletion count")
    rows = list(intervals(weights, e, t))
    stop = e+t+1
    if stop <= 0:
        return 0, ()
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
    return sum(weights[p] for p in menu), menu


if __name__ == "__main__":
    rng = Random(42)
    for _ in range(500):
        weights = {(rng.randrange(10), rng.randrange(10)): rng.randrange(11)
                   for _ in range(12)}
        e, t = rng.randrange(9), rng.randrange(4)
        for losses in range(5):
            a = robust(weights, e, t, losses)
            b = backup(weights, e, t, losses)
            assert (a is None) == (b is None)
            if a:
                cost, xs = a
                assert cost == b[0] and len(xs) == len(set(xs))
                assert all(sum(e-y <= i <= x+t for x, y in xs) > losses
                           for i in range(e+t+1))
    m = 10**100
    assert robust({(m+i, m): i for i in range(200)}, m, 0, 99)[0] == 4950
    print("2500 comparisons and 99 deletions passed")
