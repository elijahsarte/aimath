"""Exact, independently replayable sections of the raised angular cover."""
import argparse

from angular_threshold import STRIP_START, WITNESS, neighborhood
from bridge_cover import (Q, R, bridge, cell_lower, corners, moving, point_lower52,
                          records, reprice, tiles)
from radius_cover47 import check_record


SECTION_ZERO_FRONTIER = {
    (Q(1, 2000), Q(1, 1000), Q('.8'), Q('.9')),
    (Q(0), Q(1, 4000), Q(0), Q('.05')),
}


def in_strip(cell):
    left, right, bottom, _ = cell
    return Q('.05') <= left and right <= Q('.4') and STRIP_START <= bottom


def antipodal_bridge(key, nodes, values, initialize, target):
    t, v = key
    if not 0 < t <= Q('.025') or v == 1:
        return values[key]
    options = [q for q in nodes if q[1] == v and t < q[0] <= Q('.1')]
    if not options:
        return values[key]
    endpoints = {min(options, key=lambda q: abs(q[0] - x))
                 for x in (2*t, 3*t, max(4*t, Q('.025')))}
    initialize(endpoints)
    edge = Q(0), v
    return max(bridge(key, {edge: target, key: values[key], q: values[q]}, 0)
               for q in endpoints)


def section(index, count, *, audit_complement=False, refine_frontier=False):
    assert __debug__ and 0 <= index < count <= 1162
    assert not (audit_complement and refine_frontier)
    target, _ = WITNESS
    interior = sorted(c for c in tiles() if not in_strip(c))
    assert len(interior) == len(set(interior)) == 1162
    cells = interior[index::count]
    if audit_complement or refine_frontier:
        assert (index, count) == (0, 32) and SECTION_ZERO_FRONTIER <= set(cells)
    if refine_frontier:
        cells = sorted(SECTION_ZERO_FRONTIER)
    nodes = sorted({key for cell in interior for key in corners(cell)})
    assert len(nodes) == 1428
    plain, conditional = records()
    values = {}

    def initialize(keys):
        for key in keys:
            if key in values:
                continue
            t, v = key
            if t == 0 or v == 1:
                values[key] = target
            elif key in plain:
                values[key] = check_record(plain[key])
            else:
                values[key] = Q(-1)

    def score(cell):
        initial = cell_lower(cell, values)
        return max(initial, moving(cell, values)) if initial < target else initial

    def weak_keys():
        weak = [cell for cell in cells if score(cell) < target]
        keys = sorted({key for cell in weak for key in corners(cell)})
        print('Weak cells and their corners', len(weak), len(keys), flush=True)
        return keys

    def stronger_endpoints(keys):
        initialize(keys)
        for key in keys:
            values[key] = reprice(key, values[key], conditional.get(key), target, STRIP_START)
            if key in plain:
                values[key] = max(values[key], point_lower52(plain[key], R))

    initialize({key for cell in cells for key in corners(cell)})
    for key in weak_keys():
        values[key] = reprice(key, values[key], conditional.get(key), target, STRIP_START)
    for key in weak_keys():
        if key in plain:
            values[key] = max(values[key], point_lower52(plain[key], R))
    for _ in range(2):
        weak = weak_keys()
        if not weak:
            break
        initialize(neighborhood(nodes, weak))
        for key in weak:
            values[key] = max(bridge(key, values, axis) for axis in (0, 1))

    initialize_endpoints = stronger_endpoints if refine_frontier else initialize
    for key in weak_keys():
        values[key] = antipodal_bridge(key, nodes, values, initialize_endpoints, target)
    ranked = sorted((score(cell), cell) for cell in cells)
    print('Section and retained cells', index, count, len(cells), flush=True)
    print('Cells meeting the exact target', sum(price >= target for price, _ in ranked), flush=True)
    print('Weakest prices', [(float(score), tuple(map(str, cell)))
                             for score, cell in ranked[:4]], flush=True)
    unresolved = {cell for price, cell in ranked if price < target}
    assert unresolved <= (SECTION_ZERO_FRONTIER if audit_complement else set())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index', type=int)
    parser.add_argument('count', type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--audit-complement', action='store_true')
    mode.add_argument('--refine-frontier', action='store_true')
    args = parser.parse_args()
    section(args.index, args.count, audit_complement=args.audit_complement,
            refine_frontier=args.refine_frontier)
