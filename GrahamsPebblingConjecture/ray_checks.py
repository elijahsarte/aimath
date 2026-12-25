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


def deficits(points, fastest):
    """Minimum diagonal shifts for two frontiers in prune order."""
    i = 0
    for p, loss in points:
        # p-q increases along fastest, loss-v decreases. The crossing
        # moves only to the right as p-loss decreases along points.
        while i < len(fastest):
            q, v = fastest[i]
            if p - q >= loss - v:
                break
            i += 1
        yield min(max(0, p - q, loss - v)
                  for q, v in fastest[max(0, i-1):i+1])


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

    chains = [tuple(zip(reversed(xs), ys))
              for n in range(1, 6)
              for xs in combinations(range(5), n)
              for ys in combinations(range(5), n)]
    for points, fastest in product(chains, repeat=2):
        assert list(deficits(points, fastest)) == [
            min(max(0, p-q, loss-v) for q, v in fastest)
            for p, loss in points]

    profiles = [((), 1), ((5,), 2), ((1, 9), 1), ((13, 2), 3)]
    count = 0
    for size in range(5):
        for donors in product(profiles, repeat=size):
            groups = compile_rays(donors)
            start, step, stable = stabilization(groups)
            for k in range(start + 3):
                expected = tuple(prune(exhaustive(donors, k).items()))
                assert evaluate(groups, k) == expected, (donors, k)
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
    assert obstruction(compile_rays(donors), huge) == (2*huge+1, 4*huge+5)
    assert shift(pooled(donors, start - 1), step) != stable
    assert pooled(donors, start + huge) == shift(stable, step * huge)
    print(f"{count} exhaustive frontiers verified, plus a 101-digit cutoff")
