"""Bound the third angular derivative in a phase fixing the third ray."""
from functools import lru_cache

from angular_sections import SECTION_ZERO_FRONTIER, in_strip
from angular_threshold import FRONTIER, STRIP_START, WITNESS
from bridge_cover import Q, R, corners, point_lower52, records, reprice, tiles
from moving import envelope, moving
from radius_cover47 import I, P0, P1, P2, constants, interval_lower, upper_sqrt


@lru_cache(maxsize=1)
def third_projection_cap():
    n = 48
    bounds = []
    for radius in (Q('.78'), Q('.82'), Q('.86'), Q('.9')):
        x = (R/radius)**2
        ratio = x*Q(n + 1, n)**4
        assert 0 < ratio < 1
        moment = sum(Q(k**6, (k + 1)**2)*x**k for k in range(2, n))
        moment += n**4*x**n/(1 - ratio)
        bounds.append(upper_sqrt(R**2*((1 - radius**2)**-2 - 1)*moment))
    return min(bounds)


def phase(c, t, square):
    cc = c*c
    cubed = c*cc
    den = 1 + cc*square
    return (2*c/den, -4*cubed*t/(den*den),
            -4*cubed/(den*den) + 16*cubed*cc*square/(den*den*den))


def third_cap(a, bottom, top=None):
    top = bottom if top is None else top
    assert 0 < a <= Q('.1') and 0 <= bottom <= top <= 1
    t = I(0, a)
    v = I(bottom, top)
    square = t*t
    scale = (1 - v*v)/4
    third_weights = I(0)
    out = Q(0)
    for sign in (1, -1):
        den = 1 + sign*v*square
        first = scale/(den*den)
        second = -2*sign*v*first/den
        third = 6*v*v*first/(den*den)
        w = (I(Q(1, 2)) - (1 - v)*(1 - square)/(4*den) if sign == 1
             else (1 + square)*(1 - v)/(4*den))
        w1 = 2*t*first
        w2 = 2*first + 4*square*second
        w3 = 12*t*second + 8*t*square*third
        third_weights -= w3
        g, g1, g2 = (left - right for left, right in
                     zip(phase(sign, t, square), phase(v, t, square)))
        out += P0*w3.mag() + P1*(3*w2*g + 3*w1*g1 + w*g2).mag()
        out += P2*(3*w1*g*g + 3*w*g*g1).mag()
        out += third_projection_cap()*(w*g*g*g).mag()
    return out + P0*third_weights.mag()


def anchor_points(options):
    return sorted({min(options, key=lambda a: (abs(a - x), a))
                   for x in map(Q, ('.006', '.012', '.018', '.025'))})


def uniform_bridge(cell, target, plain):
    start, right, bottom, top = cell
    assert start == 0
    options = [a for a, v in plain if v == bottom and right < a <= Q('.04')
               and (a, top) in plain]
    for a in anchor_points(options):
        bottom_price = point_lower52(plain[a, bottom], R)
        top_price = point_lower52(plain[a, top], R)
        anchor_floor = interval_lower(bottom_price, top_price,
                                      envelope((a, a, bottom, top), 1), top - bottom)
        margin = anchor_floor - target - third_cap(a, bottom, top)*a**3/6
        print('Uniform bridge anchor and margin', a, float(margin), flush=True)
        if margin >= 0:
            return a
    return None


def audit_band(anchor, bottom, top):
    cells = sorted(c for c in tiles() if not in_strip(c))
    covered = [(i, cell) for i, cell in enumerate(cells)
               if cell[1] <= anchor and bottom <= cell[2] and cell[3] <= top]
    extra = [i for i, (left, right, lo, hi) in covered
             if i % 32 and not any(left <= t <= right and lo <= v <= hi for t, v in FRONTIER)]
    assert len(covered) >= 7 and len(extra) >= 4
    print('Cells in the uniform band and new indices', len(covered), extra, flush=True)


def run():
    assert __debug__
    constants()
    target, _ = WITNESS
    plain, conditional = records()
    keys = sorted({k for cell in SECTION_ZERO_FRONTIER for k in corners(cell)})
    base = {}
    improved = {}
    for t, v in keys:
        key = t, v
        if t == 0:
            base[key] = improved[key] = target
            continue
        original = point_lower52(plain[key], R) if key in plain else Q(-1)
        base[key] = reprice(key, original, conditional.get(key), target, STRIP_START)
        options = [a for a, y in plain if y == v and t < a <= Q('.04')]
        candidates = [base[key]]
        for a in anchor_points(options):
            value = point_lower52(plain[a, v], R)
            candidates.append(target + (value - target)*(t/a)**2
                              - third_cap(a, v)*t*t*(a - t)/6)
        improved[key] = max(candidates)
        print('Corner', tuple(map(str, key)), float(base[key]), float(improved[key]), flush=True)
    for cell in sorted(SECTION_ZERO_FRONTIER):
        before, after = moving(cell, base), moving(cell, improved)
        print('Cell', tuple(map(str, cell)), float(before), float(after),
              after >= target, flush=True)
        assert before < after
        if after < target:
            assert cell[0] == 0
            anchor = uniform_bridge(cell, target, plain)
            assert anchor is not None
            audit_band(anchor, cell[2], cell[3])


if __name__ == '__main__':
    run()
