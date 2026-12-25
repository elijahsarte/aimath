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


if __name__ == "__main__":
    for i, (angle, _) in enumerate(GRID[:-1]):
        s, lo, hi = common_contact(i)
        print(angle, float(s), float(lo), float(hi), float((hi-lo)/hi))
        assert 0 < lo <= hi < contact_regret(i)
        assert (hi-lo)*10**10 < 6*hi
        if i == 2:
            assert Q(25583642107, 10**40) < lo <= hi < Q(25583642110, 10**40)
        # Move the left boundary into the optimizer hull and tilt the objective.
        a = -sum(row[0] for row in _extreme_slopes(i, Q(1, 3)))/2
        z, lower, upper = common_contact(i, Q(1, 3), 1, a)
        assert Q(1, 3) < z < 1 and 0 < lower <= upper
        assert upper-lower < upper/10**7
        for a, endpoint in [(-10, Q(1, 5)), (10, Q(4, 5))]:
            assert common_contact(i, Q(1, 5), Q(4, 5), a) == (endpoint, 0, 0)
        assert common_contact(i, s, s) == (s, 0, 0)
        k = Q(7, 3)
        assert common_contact(i, scale=k) == (s, k*lo, k*hi)
