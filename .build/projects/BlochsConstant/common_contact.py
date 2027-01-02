"""Two-sided minimax regret for a single contact shared by all offsets."""
from fractions import Fraction as Q

from joint_distance import (GRID, _extreme_slopes, _gain_cap, check_curvature,
                            contact_regret, envelope, error, optimizer_hull)


def common_contact(i, low=0, high=1, price=0, scale=1, bits=96):
    """Return contact, lower bound on minimax loss, upper bound at contact."""
    l, r, a, k = map(Q, (low, high, price, scale))
    (L, _), (_, R) = optimizer_hull(i, l, r, a, k, bits)
    if L == R:
        return L, Q(0), Q(0)

    # Only comparisons inside the optimizer hull are needed for the upper bound.
    _, _, c, d = envelope(i, False)
    C = -k*max(c+3*d*L, c+3*d*R)
    assert C >= k*check_curvature(i)

    def caps(s):
        (g, _, _), (G, _, _) = _extreme_slopes(i, s)
        left, right = -a-k*g, a+k*G
        return (_gain_cap(L, s, s, C, left, 0),
                _gain_cap(s, R, s, C, 0, right))

    lo, hi = L, R
    for _ in range(bits):
        mid = (lo+hi)/2
        left, right = caps(mid)
        if left < right:
            lo = mid
        else:
            hi = mid
    s = (lo+hi)/2
    upper = max(caps(s))

    # Evaluate feasible challengers on the original cubics, independently
    # of the power coefficients used for the curvature bound.
    (p, m), (q, n) = GRID[i:i+2]
    h = Q(q-p, 10**6)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2

    def challenge(g, x, y):
        def value(t):
            return a*t+k*((1-t)*m*(h*t-x)**2+t*n*(h*(1-t)+y)**2)/D
        t = min(R, max(L, s+(a+k*g)/(2*C)))
        return max(Q(0), value(t)-value(s))

    F, G = _extreme_slopes(i, s)
    lower = min(challenge(*F), challenge(*G))
    assert 0 <= lower <= upper
    return s, lower, upper


def two_peak_contact(i, low=0, high=1, price=0, scale=1, bits=128):
    """Certify minimax loss when the two slope witnesses persist on the hull."""
    return contact_certificate(i, low, high, price, scale, bits)[:3]


def contact_certificate(i, low=0, high=1, price=0, scale=1, bits=128):
    """Append an interval containing every contact with loss <= upper."""
    a, k = Q(price), Q(scale)
    (L, U), (V, R) = optimizer_hull(i, low, high, a, k, bits)
    if L == R:
        return L, Q(0), Q(0), (L, L)
    left, right = _extreme_slopes(i, L), _extreme_slopes(i, R)
    if any(x[1:] != y[1:] for x, y in zip(left, right)):
        raise ValueError("slope witnesses change; use common_contact")
    (p, m), (q, n) = GRID[i:i+2]
    h = Q(q-p, 10**6)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2
    check_curvature(i)

    def losses(side, u, v):
        _, x, y = left[side]

        def value(t):
            return a*t+k*((1-t)*m*(h*t-x)**2+t*n*(h*(1-t)+y)**2)/D

        # The tangent at u caps the unseen gain up to the true peak.
        peak = value(u)
        slack = max(0, a+k*_extreme_slopes(i, u)[side][0])*(v-u)
        return lambda s: peak-value(s), slack

    f, df = losses(0, L, U)
    g, dg = losses(1, V, R)
    lo, hi = L, R
    for _ in range(bits):
        mid = (lo+hi)/2
        if f(mid) < g(mid):
            lo = mid
        else:
            hi = mid
    # Interpolate only when the sampled difference brackets zero.
    dl, dr = f(lo)-g(lo), f(hi)-g(hi)
    if dl <= 0 <= dr and dl < dr:
        s = (lo*dr-hi*dl)/(dr-dl)
    else:
        s = (lo+hi)/2
    F, G = f(s), g(s)
    upper = max(F+df, G+dg)
    lower = Q(0)
    l, r = Q(low), Q(high)
    p, q = (a+k*row[0] for row in _extreme_slopes(i, s))
    if p < 0 < q:
        # Both supporting lines apply globally, even beyond the hull.
        lower = max(lower, (q*F-p*G)/(q-p))
        l = max(l, s-(upper-G)/q)
        r = min(r, s+(upper-F)/(-p))
    assert l <= s <= r and 0 <= lower <= upper
    return s, lower, upper, (l, r)


if __name__ == "__main__":
    for i, (angle, _) in enumerate(GRID[:-1]):
        s, lo, hi = common_contact(i)
        print(angle, float(s), float(lo), float(hi), float((hi-lo)/hi))
        assert 0 < lo <= hi < contact_regret(i)
        assert (hi-lo)*10**10 < 6*hi
        z, lower, upper, (l, r) = contact_certificate(i)
        fine, flo, fhi = two_peak_contact(i, bits=192)
        assert lower <= flo <= fhi <= upper and l <= fine <= r
        assert r-l < Q(1, 10**60)
        assert (upper-lower)*10**48 < 4*upper
        assert lo <= lower <= upper <= hi
        print("  two peaks", float(z), float(lower), float((upper-lower)/upper))
        if i == 2:
            assert Q(25583642107, 10**40) < lo <= hi < Q(25583642110, 10**40)
            n = 25583642108121718804609656
            assert Q(n, 10**55) < lower <= upper < Q(n+1, 10**55)
        # Move the left boundary into the optimizer hull and tilt the objective.
        a = -sum(row[0] for row in _extreme_slopes(i, Q(1, 3)))/2
        z, lower, upper = common_contact(i, Q(1, 3), 1, a)
        assert Q(1, 3) < z < 1 and 0 < lower <= upper
        assert upper-lower < upper/10**7
        _, tight_lo, tight_hi = two_peak_contact(i, Q(1, 3), 1, a)
        assert lower <= tight_lo <= tight_hi <= upper
        for a, endpoint in [(-10, Q(1, 5)), (10, Q(4, 5))]:
            assert common_contact(i, Q(1, 5), Q(4, 5), a) == (endpoint, 0, 0)
            assert two_peak_contact(i, Q(1, 5), Q(4, 5), a) == (endpoint, 0, 0)
        assert common_contact(i, s, s) == (s, 0, 0)
        k = Q(7, 3)
        assert common_contact(i, scale=k) == (s, k*lo, k*hi)
