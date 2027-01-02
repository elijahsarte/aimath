"""Try third-order zero-slope bridges on weak cells in angular section 1."""
from angular_sections import antipodal_bridge, in_strip
from angular_threshold import STRIP_START, WITNESS, neighborhood
from bridge_cover import (Q, R, bridge, cell_lower, corners, moving, point_lower52,
                          records, reprice, tiles)
from quadratic_bridge import anchor_points, third_cap
from radius_cover47 import check_record, interval_lower


def section_values():
    target, _ = WITNESS
    cells = sorted(c for c in tiles() if not in_strip(c))[1::32]
    interior = sorted(c for c in tiles() if not in_strip(c))
    nodes = sorted({key for cell in interior for key in corners(cell)})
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
        value = cell_lower(cell, values)
        return max(value, moving(cell, values)) if value < target else value

    initialize({key for cell in cells for key in corners(cell)})
    keys = sorted({key for c in cells if score(c) < target for key in corners(c)})
    for key in keys:
        values[key] = reprice(key, values[key], conditional.get(key), target,
                              STRIP_START)
    keys = sorted({key for c in cells if score(c) < target for key in corners(c)})
    for key in keys:
        if key in plain:
            values[key] = max(values[key], point_lower52(plain[key], R))
    for _ in range(2):
        weak = [c for c in cells if score(c) < target]
        focus = sorted({key for c in weak for key in corners(c)})
        endpoints = neighborhood(nodes, focus)
        initialize(endpoints)
        for key in focus:
            values[key] = max(bridge(key, values, axis) for axis in (0, 1))

    weak = [c for c in cells if score(c) < target]
    endpoints = sorted({key for c in weak for key in corners(c)})
    for key in endpoints:
        values[key] = antipodal_bridge(key, nodes, values, initialize, target)
    return target, cells, nodes, plain, conditional, values, score


def run():
    target, cells, _, plain, conditional, values, score = section_values()
    weak = sorted(c for c in cells if score(c) < target)
    assert len(weak) == 4, weak
    print('Residual section-1 cells', [tuple(map(str, c)) for c in weak], flush=True)
    for cell in weak:
        left, right, bottom, top = cell
        if left == 0:
            coordinates = set(plain) | set(conditional)
            options = [a for a, v in coordinates if v == bottom and right < a <= Q('.1')
                       and (a, top) in coordinates]
            for a in anchor_points(options):
                b0 = reprice((a, bottom), point_lower52(plain[a, bottom], R)
                             if (a, bottom) in plain else Q(-1),
                             conditional.get((a, bottom)), target, STRIP_START)
                b1 = reprice((a, top), point_lower52(plain[a, top], R)
                             if (a, top) in plain else Q(-1),
                             conditional.get((a, top)), target, STRIP_START)
                from moving import envelope
                anchor = interval_lower(b0, b1, envelope((a, a, bottom, top), 1),
                                        top-bottom)
                margin = anchor - target - third_cap(a, bottom, top)*a**3/6
                print('Uniform anchor', a, bottom, top, float(margin), flush=True)
            continue
        improved = dict(values)
        for t, v in corners(cell):
            if t == 0:
                continue
            coordinates = set(plain) | set(conditional)
            options = [a for a, y in coordinates if y == v and t < a <= Q('.1')]
            candidates = [values[t, v]]
            for a in options:
                b = reprice((a,v), point_lower52(plain[a,v], R)
                            if (a,v) in plain else Q(-1),
                            conditional.get((a,v)), target, STRIP_START)
                estimate = target + (b-target)*(t/a)**2 - third_cap(a, v)*t*t*(a-t)/6
                candidates.append(estimate)
            improved[t, v] = max(candidates)
            print('Corner improvement', t, v, float(values[t, v]),
                  float(improved[t, v]), flush=True)
        before, after = score(cell), max(cell_lower(cell, improved), moving(cell, improved))
        print('Cell floors', tuple(map(str, cell)), float(before), float(after), flush=True)


if __name__ == '__main__':
    run()
