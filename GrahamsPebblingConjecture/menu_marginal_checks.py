"""Check single-purchase sensitivity against independent fresh allocations."""
from random import Random

from menu_priority_checks import _peak_rows, priority_pack, purchase_gains


def check(points, e, t, requests, candidates):
    def score(stock):
        menus = priority_pack(stock, e, t, requests)
        return sum(w for (_, w), job in zip(requests, menus, strict=True)
                   if job is not None)

    baseline = score(points)
    gains = purchase_gains(points, e, t, requests, candidates)
    assert gains == [score(points + [a]) - baseline for a in candidates]

    # Inspect every integer split on small instances, including non-event ties.
    _, rows = _peak_rows(points, e, t, requests)
    starts = []
    previous = None
    ordered = sorted(requests, key=lambda pair: -pair[1])
    for (start, _), (left, right, loss, _) in zip(ordered, rows, strict=True):
        starts.append(start)
        deficits = {i: sum(s <= i for s in starts) -
                    sum(e-y <= i <= x+t for x, y in points)
                    for i in range(min(starts), e+t+1)}
        assert loss == max([0, *deficits.values()])
        if loss:
            peaks = [i for i, d in deficits.items() if d == loss]
            assert (left, right) == (min(peaks), max(peaks))
            if previous:
                assert previous[0] <= left and previous[1] <= right
            previous = left, right


if __name__ == "__main__":
    rng = Random(7651)
    for _ in range(1500):
        e, t = rng.randint(-4, 4), rng.randint(-3, 3)
        points = [(rng.randint(-6, 6), rng.randint(-6, 6))
                  for _ in range(rng.randrange(12))]
        jobs = [(rng.randint(-8, 8), rng.randrange(10))
                for _ in range(rng.randrange(12))]
        candidates = [(rng.randint(-9, 9), rng.randint(-9, 9)) for _ in range(12)]
        check(points, e, t, jobs, candidates)

    big = 10**100
    assert purchase_gains([], big, 0, [(0, big), (big, 3)],
                          [(big-1, big), (big, 0), (big, big)]) == [0, 3, big]
    print("18000 purchase comparisons and large-coordinate test passed")
