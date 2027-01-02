"""Minimum price for a stable menu tolerating arbitrary deletion counts."""
from heapq import heappop, heappush
from itertools import combinations, product
from random import Random

from weighted_menu_checks import intervals


def backup(weights, e, t, losses=1):
    """Return (cost, distinct points) or None if no robust menu exists."""
    if losses < 0:
        raise ValueError("negative deletion count")
    stop = e + t + 1
    rows = sorted(intervals(weights, e, t))
    if stop <= 0:
        return 0, ()
    # Group by longer end. Heap records store immutable predecessor links.
    groups = {(0,)*losses: [(0, 0, 0)]}
    links = [None]
    for left, end, point, price in rows:
        pending = []
        for high, heap in groups.items():
            while heap and heap[0][1] < left:
                heappop(heap)
            if not heap:
                continue
            cost, low, parent = heap[0]
            if low >= end:
                continue  # The cheapest skip dominates every take in this group.
            links.append((point, parent))
            ends = sorted((*high, end))
            pending.append((tuple(ends[1:]), (cost + price, ends[0], len(links)-1)))
        # Delay insertion so one choice cannot supply both copies.
        for high, record in pending:
            heappush(groups.setdefault(high, []), record)
    best = min((record for record in groups.get((stop,)*losses, []) if record[1] == stop),
               default=None)
    if best is None:
        return None
    cost, _, node = best
    menu = []
    while node:
        point, node = links[node]
        menu.append(point)
    return cost, tuple(reversed(menu))


def survives(menu, e, t):
    return all(any(p != lost and i <= p[0]+t and e <= p[1]+i for p in menu)
               for lost in (None, *menu) for i in range(e+t+1))


def check(weights, e, t):
    expected = min((sum(weights[p] for p in xs)
                    for k in range(len(weights)+1)
                    for xs in combinations(weights, k) if survives(xs, e, t)),
                   default=None)
    answer = backup(weights, e, t)
    if answer is None:
        assert expected is None
    else:
        cost, xs = answer
        assert cost == expected == sum(weights[p] for p in xs)
        assert len(set(xs)) == len(xs) and survives(xs, e, t)


if __name__ == "__main__":
    points = [(r, 2-l) for l in range(3) for r in range(l, 3)] + [(3, 3)]
    for costs in product((None, 0, 3), repeat=len(points)):
        check({p: c for p, c in zip(points, costs) if c is not None}, 2, 0)
    rng = Random(71)
    for _ in range(1000):
        check({(rng.randrange(-3, 9), rng.randrange(-3, 9)): rng.randrange(10)
               for _ in range(9)}, rng.randrange(-2, 8), rng.randrange(5))
    for losses in (0, 2, 3):
        for _ in range(100):
            weights = {p: rng.randrange(7) for p in points}
            expected = min((sum(weights[p] for p in xs)
                            for k in range(len(points)+1)
                            for xs in combinations(points, k)
                            if all(sum(2-y <= i <= x for x, y in xs) > losses
                                   for i in range(3))), default=None)
            answer = backup(weights, 2, 0, losses)
            assert (answer[0] if answer else None) == expected
    big = 10**100
    assert backup({(big, big): 1, (big+1, big): 4}, big, 0)[0] == 5
    print("3187 deletion-oracle checks and large-coordinate case passed")
