"""Compile the pooled frontier once and find its exact translation onset."""
from collections import defaultdict
from itertools import product

from pooled_trade_checks import exhaustive, pooled, prune


def compile_rays(donors):
    """Group undominated intercepts by common increment in both coordinates."""
    groups = {0: ((0, 0),)}
    for widths, m in donors:
        widths = sorted(widths)
        if m < 1 or (widths and widths[0] < 1):
            raise ValueError("positive widths and source size required")
        candidates = defaultdict(list)
        padding = m + sum(widths)
        for j in range(len(widths) + 1):
            if j:
                padding -= widths[j - 1]
            step = 2 << j
            sent = step - 1
            for d, points in groups.items():
                candidates[max(d, step)].extend(
                    (p + sent, l + sent + padding) for p, l in points)
        groups = {d: tuple(prune(points)) for d, points in candidates.items()}
    return groups


def evaluate(groups, k):
    if k < 0:
        raise ValueError("negative budget")
    return tuple(prune((p + d*k, l + d*k)
                       for d, points in groups.items() for p, l in points))


def crossings(points, fastest):
    """Adjacent candidates for the minimum signed diagonal shift."""
    i = 0
    for p, loss in points:
        # p-q increases along fastest, loss-v decreases. The crossing
        # moves only to the right as p-loss decreases along points.
        while i < len(fastest):
            q, v = fastest[i]
            if p - q >= loss - v:
                break
            i += 1
        yield [(p - q, loss - v) for q, v in fastest[max(0, i-1):i+1]]


def deficits(points, fastest):
    """Minimum diagonal shifts for two frontiers in prune order."""
    for candidates in crossings(points, fastest):
        yield min(max(0, x, y) for x, y in candidates)


def lifetimes(groups):
    """Map (step, sent, loss) to nonempty [start, stop), None for infinity."""
    result = {}
    for d, points in groups.items():
        starts = [0] * len(points)
        stops = [None] * len(points)
        for e, rivals in groups.items():
            if e > d:
                for i, need in enumerate(deficits(points, rivals)):
                    end = (need + e - d - 1) // (e - d)
                    if stops[i] is None or end < stops[i]:
                        stops[i] = end
            elif e < d:
                for i, candidates in enumerate(crossings(points, rivals)):
                    # Strict domination excludes an exact tie in both coordinates.
                    margin = max(min(-x, -y) - (x == y) for x, y in candidates)
                    starts[i] = max(starts[i], margin // (d - e) + 1)
        for (p, loss), lo, hi in zip(points, starts, stops):
            if hi is None or lo < hi:
                result[d, p, loss] = lo, hi
    return result


def failure_runs(groups):
    """Yield maximal [lo, hi) runs with the same positive failure count.

    Count distinct Pareto points failing any fixed positive peak-speed jump.
    """
    events = defaultdict(int)
    for lo, hi in lifetimes(groups).values():
        if hi is not None:
            events[lo] += 1
            events[hi] -= 1
    start = active = 0
    for k, change in sorted(events.items()):
        if change:
            if active:
                yield start, k, active
            start = k
            active += change


def obstruction(groups, k):
    """A feasible threshold that fails every positive top-speed jump, or None."""
    if k < 0:
        raise ValueError("negative budget")
    top = max(groups)
    # Maximize sent, then loss, among endpoints outside fastest coverage.
    # Any slower witness to a jump would strictly improve both coordinates.
    return max(((p + d*k, loss + d*k)
                for d, points in groups.items() if d < top
                for (p, loss), need in zip(points, deficits(points, groups[top]))
                if need > (top - d)*k), default=None)


def stabilization(groups):
    """Return (least stable budget, increment, stable frontier at onset)."""
    top = max(groups)
    onset = 0
    for d, points in groups.items():
        if d == top:
            continue
        gap = top - d
        worst = max(deficits(points, groups[top]))
        onset = max(onset, (worst + gap - 1) // gap)
    return onset, top, shift(groups[top], top * onset)


def shift(points, delta):
    return tuple((p + delta, l + delta) for p, l in points)


if __name__ == "__main__":
    from itertools import combinations

    def check_owners(groups, spans, k):
        owners = {}
        for d in sorted(groups):
            for p, loss in groups[d]:
                owners[p+d*k, loss+d*k] = (d, p, loss)
        expected = {owners[point] for point in prune(owners)}
        actual = {ray for ray, (lo, hi) in spans.items()
                  if lo <= k and (hi is None or k < hi)}
        assert actual == expected, (groups, k, spans, expected)

    ties = {2: ((6, 6),), 4: ((4, 4),), 6: ((0, 0),)}
    assert list(failure_runs(ties)) == [(0, 2, 1)]
    assert lifetimes(ties) == {
        (2, 6, 6): (0, 1), (4, 4, 4): (1, 2), (6, 0, 0): (2, None)}

    chains = [tuple(zip(reversed(xs), ys))
              for n in range(1, 6)
              for xs in combinations(range(5), n)
              for ys in combinations(range(5), n)]
    for points, fastest in product(chains, repeat=2):
        assert list(deficits(points, fastest)) == [
            min(max(0, p-q, loss-v) for q, v in fastest)
            for p, loss in points]
        groups = {2: points, 4: fastest}
        spans = lifetimes(groups)
        for k in range(4):
            check_owners(groups, spans, k)

    profiles = [((), 1), ((5,), 2), ((1, 9), 1), ((13, 2), 3)]
    count = 0
    for size in range(5):
        for donors in product(profiles, repeat=size):
            groups = compile_rays(donors)
            spans = lifetimes(groups)
            start, step, stable = stabilization(groups)
            runs = list(failure_runs(groups))
            counts = []
            for lo, hi, n in runs:
                assert lo == len(counts) and hi > lo and n > 0
                assert not counts or counts[-1] != n
                counts.extend([n] * (hi - lo))
            assert len(counts) == start
            assert max((hi for _, hi in spans.values() if hi is not None),
                       default=0) == start
            for k in range(start + 3):
                check_owners(groups, spans, k)
                expected = tuple(prune(exhaustive(donors, k).items()))
                assert evaluate(groups, k) == expected, (donors, k)
                for jump in (1, 3):
                    later = exhaustive(donors, k + jump).items()
                    failed = sum(not any(q >= p and v >= l for q, v in later)
                                 for p, l in shift(expected, step * jump))
                    assert failed == (counts[k] if k < start else 0)
                witness = obstruction(groups, k)
                assert (witness is None) == (k >= start)
                if witness is not None:
                    assert witness in expected
                    for jump in (1, 3):
                        p, loss = shift([witness], step * jump)[0]
                        assert all(q < p or v < loss for q, v in
                                   exhaustive(donors, k + jump).items())
                if k >= start:
                    assert expected == shift(stable, step * (k - start))
                elif k == start - 1:
                    assert shift(expected, step) != stable
                count += 1
    huge = 10**100
    donors = [((2 * huge + 3,), 1)]
    start, step, stable = stabilization(compile_rays(donors))
    assert (start, step) == (huge + 1, 4)
    assert list(failure_runs(compile_rays(donors))) == [(0, start, 1)]
    assert lifetimes(compile_rays(donors)) == {
        (2, 1, 2*huge+5): (0, start), (4, 3, 4): (0, None)}
    assert obstruction(compile_rays(donors), huge) == (2*huge+1, 4*huge+5)
    assert shift(pooled(donors, start - 1), step) != stable
    assert pooled(donors, start + huge) == shift(stable, step * huge)
    print(f"{count} exhaustive frontiers verified, plus a 101-digit cutoff")
