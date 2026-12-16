"""Bounded exact angular diagnostic at the unequal-endpoint shifted threshold."""
from bisect import bisect_left

from bridge_cover import (Q, R, RAISED, bridge, cell_lower, corners, moving,
                          point_lower52, records, reprice, strips, tiles)
from unequal_affine_center import WITNESS


STRIP_START = Q('.974995')
FRONTIER = ((Q('.001'), Q('.05')), (Q(33, 80), Q('.99999')))


def neighborhood(nodes, focus):
    out = set(focus)
    for k in focus:
        for axis in (0, 1):
            line = [q for q in nodes if q[1 - axis] == k[1 - axis]]
            i = bisect_left(line, k)
            out.update(line[max(0, i - 3):i + 4])
    return sorted(out)


def scores(rest, values):
    return sorted((max(cell_lower(c, values), moving(c, values)), c) for c in rest)


def run():
    assert __debug__
    threshold, _ = WITNESS
    stripe = strips(STRIP_START, threshold=threshold)
    assert len(stripe) == 73 and stripe[0][0] >= threshold
    intervals = sorted((a, b) for _, a, b in stripe)
    assert intervals[0][0] == Q('.05') and intervals[-1][1] == Q('.4')
    assert all(a < b for a, b in intervals)
    assert all(a[1] == b[0] for a, b in zip(intervals, intervals[1:]))
    print("Strip intervals at the new threshold", len(stripe), flush=True)

    interior = [c for c in tiles()
                if not (Q('.05') <= c[0] and c[1] <= Q('.4') and STRIP_START <= c[2])]
    rest = [c for c in interior if any(c[0] <= t <= c[1] and c[2] <= v <= c[3]
                                      for t, v in FRONTIER)]
    focus = sorted({k for c in rest for k in corners(c)})
    nodes = sorted({k for c in interior for k in corners(c)})
    local = neighborhood(nodes, focus)
    assert len(rest) == 8
    plain, conditional = records()
    base = {k: point_lower52(plain[k], R) if k in plain else Q(-1) for k in local}

    def replay(at):
        values = {
            k: reprice(k, base[k], conditional.get(k), at, STRIP_START) for k in local
        }
        for _ in range(2):
            for k in focus:
                values[k] = max(bridge(k, values, axis) for axis in (0, 1))
        return scores(rest, values)

    previous = dict((c, score) for score, c in replay(RAISED))
    current = replay(threshold)
    assert all(score >= max(previous[c], threshold) for score, c in current)
    print("Interior cells", len(rest), "priced nodes", len(local), flush=True)
    print("Exact minimum over these cells", current[0][0], flush=True)
    print("Weakest prices", [(float(score), tuple(map(str, c)))
                             for score, c in current[:3]], flush=True)


if __name__ == '__main__':
    run()
