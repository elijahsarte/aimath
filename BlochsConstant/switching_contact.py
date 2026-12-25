"""Exact rational minimax certificates allowing changes of slope witness."""
from fractions import Fraction as Q

from joint_distance import (GRID, _extreme_slopes, check_curvature, envelope,
                            offsets, optimizer_hull)


def _peak(l, r, rate, depth):
    """Bound max displacement * rate on one quadratic-rate piece."""
    w = r-l
    x, y, z = rate(l), rate((l+r)/2), rate(r)
    # In j=(displacement-l)/w the rate is x+B*j+C*j**2.
    C = 2*(x+z-2*y)
    B = z-x-C
    a, b, c, d = l*x, w*x+l*B, w*B+l*C, w*C

    def value(j):
        return a+j*(b+j*(c+j*d))

    def slope(j):
        return b+j*(2*c+3*d*j)

    # The second derivative is affine. Split at its only possible zero.
    cuts = [Q(0), Q(1)]
    if d and 0 < -c/(3*d) < 1:
        cuts.insert(1, -c/(3*d))
    lower = upper = max(map(value, cuts))
    for u, v in zip(cuts, cuts[1:]):
        if slope(u) > 0 > slope(v):
            for _ in range(depth):
                j = (u+v)/2
                if slope(j) >= 0:
                    u = j
                else:
                    v = j
            lower = max(lower, value(u), value(v))
            upper = max(upper, value(u)+(v-u)*slope(u))
    return lower, upper


def switching_contact(i, low=0, high=1, price=0, scale=1, bits=64):
    """Return a feasible contact and lower/upper bounds on minimax regret."""
    a, k = Q(price), Q(scale)
    (L, _), (_, R) = optimizer_hull(i, low, high, a, k, bits)
    check_curvature(i)
    if L == R:
        return L, Q(0), Q(0)
    h = Q(GRID[i+1][0]-GRID[i][0], 10**6)
    d = k*envelope(i, False)[3]
    switches = set()
    for node in (i, i+1):
        x, y = offsets(node)
        for z in (x, (x+y)/2, y):
            switches.add((1+z/h)/2)

    def directional(s, side):
        def rate(delta):
            g = _extreme_slopes(i, s+delta/2)[side][0]
            return a+k*g+d*delta**2/4

        l, r = (s, R) if side else (L, s)
        cuts = sorted({l, r} | {2*u-s for u in switches if l < 2*u-s < r})
        lo = hi = Q(0)
        for x, y in zip(cuts, cuts[1:]):
            f, g = _peak(x-s, y-s, rate, bits//2+4)
            lo, hi = max(lo, f), max(hi, g)
        return lo, hi

    l, r = L, R
    for _ in range(bits+1):
        s = (l+r)/2
        f, F = directional(s, 0)
        g, G = directional(s, 1)
        if F < g:
            l = s
        elif G < f:
            r = s
        else:
            break
    return s, min(f, g), max(F, G)


if __name__ == "__main__":
    from common_contact import contact_certificate

    for i, (angle, _) in enumerate(GRID[:-1]):
        _, lo, hi = switching_contact(i)
        _, lower, upper, _ = contact_certificate(i)
        assert 0 < lo <= lower <= upper <= hi
        assert hi-lo < hi/10**17
        # Center the optimizer hull on a farthest-endpoint tie.
        h = Q(GRID[i+1][0]-angle, 10**6)
        t = (1+sum(offsets(i))/(2*h))/2
        a = -sum(row[0] for row in _extreme_slopes(i, t))/2
        try:
            contact_certificate(i, price=a)
        except ValueError as exc:
            assert 'witnesses change' in str(exc)
        else:
            raise AssertionError('expected a switch')
        s, lo, hi = switching_contact(i, price=a)
        _, fine_lo, fine_hi = switching_contact(i, price=a, bits=88)
        assert 0 < lo <= fine_lo <= fine_hi <= hi
        assert hi-lo < hi/10**17
        assert switching_contact(i, price=3*a, scale=3) == (s, 3*lo, 3*hi)
        assert switching_contact(i, price=10) == (1, 0, 0)
        print(angle, float(lo), float((hi-lo)/hi))
