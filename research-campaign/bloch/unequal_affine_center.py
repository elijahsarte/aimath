"""Exact grid separation for the unequal-endpoint affine interpolation gate."""
from fractions import Fraction as Q

from affine_center_exact import valid
from mirrored_shift import comparisons, geometry, rows_from_reflection
from sample_center import THRESHOLD, samples


WITNESS = Q(".448602291402"), Q(".05361929585")
SPLIT = Q(".05361929635")
OBSTRUCTIONS = ((112, 1), (269, -1))


def reflected_arcs(rows, bounds):
    points = [geometry(*point)[0] for point, _ in rows]
    indices = {point: i for i, point in enumerate(points)}
    n = len(rows)
    assert len(indices) == n
    for i, (x, y) in enumerate(points):
        j = indices[-x, y]
        assert set(rows[i][1]) == set(rows[j][1])
        assert bounds[i][2] == bounds[j][2] == y
        mirror_start = indices[-points[(i + 1) % n][0], points[(i + 1) % n][1]]
        assert (mirror_start + 1) % n == j
        assert bounds[i][:2] == bounds[mirror_start][:2]


def interval_passes(rows, bounds, i, target, vertical):
    c, width, _ = bounds[i]
    margins = []
    for j in (i, (i + 1) % len(rows)):
        lower = max(v - m * (target - THRESHOLD) for v, m in rows[j][1])
        adjusted = lower + vertical * bounds[j][2]
        margins.append(2 * (adjusted - target) / (c - target))
    if min(margins) < 0:
        return False
    a, b = (min(margin, 2) for margin in margins)
    aa, bb = (s * (1 + s / 24 + 3 * s * s / 640) ** 2 for s in (a, b))
    return max(0, width * width - aa - bb) ** 2 <= 4 * aa * bb


def run():
    assert __debug__
    rows = rows_from_reflection(samples())
    bounds = comparisons(rows)
    assert len(rows) == 508
    reflected_arcs(rows, bounds)
    ceiling = Q(".449")
    assert all(m >= 0 for _, row in rows for _, m in row)
    assert all(c > ceiling and 0 < width < 1 for c, width, _ in bounds)

    # On [0, 2], the second derivative of the endpoint function has
    # the sign of -1/4 + s/32 + 9*s**2/512, which is increasing.
    assert -Q(1, 4) + Q(2, 32) + Q(9 * 4, 512) < 0

    # Values are fixed rational witnesses. The proof of global
    # exclusion from two opposite arcs is in unequal_affine_center.md.
    low, vertical = WITNESS
    high = low + Q(1, 10**12)
    assert Q(".448602128870") < low < high <= ceiling
    assert -1 <= vertical <= 1 and -1 <= SPLIT <= 1
    assert valid(rows, bounds, low, (vertical, Q(0)))
    assert all(interval_passes(rows, bounds, i, low, vertical)
               for i in range(len(rows)))
    for i, sign in OBSTRUCTIONS:
        assert all(sign * bounds[j % len(rows)][2] > 0 for j in (i, i + 1))
        assert not interval_passes(rows, bounds, i, high, SPLIT)
    print(len(rows), low, vertical, high, SPLIT, OBSTRUCTIONS, flush=True)


if __name__ == "__main__":
    run()
