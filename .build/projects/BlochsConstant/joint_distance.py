"""Rational Bernstein certificates for the shifted eastern grid."""
from fractions import Fraction as Q
from math import isqrt

# Nominal microradians and mu numerators from inverse_contact_shifted.DATA.
GRID = [(76962, 423779577360), (80956, 423391108000),
        (84949, 444012757850), (88941, 443924257690),
        (92933, 456447275140), (96924, 439165358000),
        (100914, 438222439920), (104904, 433309570740)]


def offsets(i):
    r = Q(77 + 4*i, 2000)
    low = 2*(r - r**3/3 + r**5/5 - r**7/7)
    high = low + 2*r**9/9
    t = Q(GRID[i][0], 10**6)
    return low-t, high-t


def error(i):
    return max(map(abs, offsets(i)))


def split(p):
    a, b, c, d = p
    mid = (a+3*b+3*c+d)/8
    return ((a, (a+b)/2, (a+2*b+c)/4, mid),
            (mid, (b+2*c+d)/4, (c+d)/2, d))


def evaluate(p, t):
    a, b, c, d = p
    s = 1-t
    return a*s**3 + 3*b*s*s*t + 3*c*s*t*t + d*t**3


def enclose(p, tol):
    if tol <= 0:
        raise ValueError("positive tolerance required")
    best = max(p[0], p[3])
    pending = [p]
    leaves = 0
    while pending:
        q = pending.pop()
        best = max(best, q[0], q[3])
        if max(q) <= best + tol:
            leaves += 1
            continue
        pending.extend(split(q))
    return best, best + tol, leaves


def restricted(p, low, high, left_price=0, right_price=0):
    """Add an affine price and reparameterize [low, high] onto [0, 1]."""
    low, high = Q(low), Q(high)
    if not 0 <= low <= high <= 1:
        raise ValueError("extrapolation")
    row = tuple(v + Q((3-i)*left_price + i*right_price, 3)
                for i, v in enumerate(p))

    def blend(params):
        values = row
        for t in params:
            values = tuple((1-t)*a + t*b for a, b in zip(values, values[1:]))
        return values[0]

    return tuple(blend([low]*(3-i) + [high]*i) for i in range(4))


def segment(i):
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    e, f = error(i), error(i+1)
    # Divide out the old full-segment maximum, including its angle error.
    scale = max(m, n)*(h+max(e, f))**2
    m, n = m/scale, n/scale
    p = (m*e**2, (2*m*e*(h+e)+n*(h+f)**2)/3,
         (m*(h+e)**2+2*n*f*(h+f))/3, n*f**2)
    for j in range(9):
        t = Q(j, 8)
        assert evaluate(p, t) == (1-t)*m*(h*t+e)**2 + t*n*(h*(1-t)+f)**2
        left, right = split(p)
        assert evaluate(left, t) == evaluate(p, t/2)
        assert evaluate(right, t) == evaluate(p, (1+t)/2)
    for low, high in [(0, 1), (Q(1, 5), Q(2, 3)), (Q(1, 2), Q(1, 2))]:
        q = restricted(p, low, high, -2, 3)
        for j in range(5):
            u = Q(j, 4)
            t = low + (high-low)*u
            assert evaluate(q, u) == evaluate(p, t) - 2 + 5*t
    return enclose(p, Q(1, 10**10))


def envelope(i, upper):
    """Power coefficients bounding the actual penalty divided by D."""
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    scale = max(m, n)*(h+max(error(i), error(i+1)))**2
    a, b = offsets(i)
    c, d = offsets(i+1)
    # Displacements ht - delta_L and h(1-t) + delta_R.
    e, f = (-a, d) if upper else (-b, c)

    def square(lo, hi):
        if upper:
            return max(lo**2, hi**2)
        return 0 if lo <= 0 <= hi else min(lo**2, hi**2)

    u, v = square(a, b), square(c, d)
    return (m*u/scale, (m*(2*h*e-u)+n*(h*h+2*h*f+v))/scale,
            (m*(h*h-2*h*e)-2*n*(h*h+h*f))/scale, (n-m)*h*h/scale)


def power(p, t):
    a, b, c, d = p
    return a+t*(b+t*(c+t*d))


CURVATURE = Q(9, 10)


def check_curvature(i):
    """Minimum of -P''/2 over the full parameter and offset box."""
    # c increases with x and decreases with y. The lower envelope
    # uses precisely these extremal offsets, and d is independent of both.
    _, _, c, d = envelope(i, False)
    minimum = -max(c, c+3*d)
    assert minimum >= CURVATURE
    return minimum


def tangent(p, s):
    _, b, c, d = p
    slope = b+2*c*s+3*d*s*s
    assert max(c+2*d*s, c+d*(1+2*s)) <= -CURVATURE
    value = power(p, s)
    return value-s*slope, value+(1-s)*slope


def signed(i):
    check_curvature(i)
    p = envelope(i, True)
    _, b, c, d = p
    lo, hi = Q(0), Q(1)
    for _ in range(48):
        s = (lo+hi)/2
        if b+2*c*s+3*d*s*s > 0:
            lo = s
        else:
            hi = s
    lower = power(envelope(i, False), s)
    upper = max(tangent(p, s))
    assert 0 < lower <= upper and upper-lower < Q(1, 10**9)
    return lower, upper, s


WIDTH_LIMIT = Q(143, 10**12)
CONTACT_RADIUS = Q(636, 10**12)
REGRET_LIMIT = CURVATURE*(CONTACT_RADIUS/2)**2
assert REGRET_LIMIT == Q(910116, 10**25)


def gap_bound(i):
    """Uniform vertical error from sideGap in Cubic.lean."""
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    scale = max(m, n)*(h+max(error(i), error(i+1)))**2
    total = Q(0)
    for j, weight in ((i, m), (i+1, n)):
        a, b = offsets(j)
        total += weight*(b-a)*(2*error(j)+h/2)
    return total/scale


def priced_box(i, low, high, left_price=0, right_price=0, scale=1):
    """Return a uniform lower bound, upper bound and contact for the box maximum.

    Prices are at the original nodes. Scale multiplies the normalized penalty.
    """
    l, r, a, b, k = map(Q, (low, high, left_price, right_price, scale))
    if not 0 <= l <= r <= 1 or k < 0:
        raise ValueError("need a subinterval of [0,1] and nonnegative scale")
    p = envelope(i, True)
    _, linear, c, d = p
    assert max(c, c+3*d) <= -CURVATURE
    assert min(c, c+3*d) >= -2

    def gradient(t):
        return b-a+k*(linear+2*c*t+3*d*t*t)

    if gradient(l) <= 0:
        s = l
    elif gradient(r) >= 0:
        s = r
    else:
        u, v = l, r
        for step in range(48):
            s = (u+v)/2
            if gradient(s) > 0:
                u = s
            else:
                v = s
            assert gradient(u) > 0 >= gradient(v)
            assert (v-u)*2**(step+1) == r-l
        s = (u+v)/2
        assert abs(gradient(s)) <= k*(r-l)/2**47
    price = a+(b-a)*s
    g = gradient(s)
    surcharge = max(g*(l-s), g*(r-s))
    assert 0 <= surcharge <= k/2**47
    gap = gap_bound(i)
    assert gap+Q(1, 2**47) <= WIDTH_LIMIT
    assert 4*gap+Q(1, 2**47) < CURVATURE*CONTACT_RADIUS
    value = price+k*power(p, s)
    # Both floors hold at the same feasible contact.
    lower = max(price+k*power(envelope(i, False), s), value-k*gap)
    upper = value+surcharge
    assert 0 <= upper-lower <= k*WIDTH_LIMIT
    return lower, upper, s


def contact_regret(i, scale=1):
    """Maximum possible gain over the contact for any fixed admissible offsets."""
    k = Q(scale)
    if k < 0:
        raise ValueError("need nonnegative scale")
    error_slope = 4*gap_bound(i)+Q(1, 2**47)
    return k*error_slope**2/(4*CURVATURE)


NEAR_RADIUS = Q(319, 10**12)
NEAR_TOL = Q(1, 10**25)  # per unit of positive scale


def reprice_regret(i, low, high, contact, scale, delta_low, delta_high):
    """Uniform regret at the original priced_box contact after changing B-A.

    Keep the segment, box and scale fixed. Deltas are additive slope changes.
    """
    l, r, s, k, lo, hi = map(Q, (low, high, contact, scale, delta_low, delta_high))
    if not 0 <= l <= s <= r <= 1 or k < 0 or lo > hi:
        raise ValueError("invalid contact, box, scale or slope interval")
    error = k*(4*gap_bound(i)+Q(1, 2**47))
    curvature = k*CURVATURE

    return _gain_cap(l, r, s, curvature, error-lo, error+hi)


def _gain_cap(l, r, s, curvature, left, right):
    """Maximum of the two one-sided quadratic bounds."""
    def gain(a, width):
        if a <= 0:
            return Q(0)
        z = width if a >= 2*curvature*width else a/(2*curvature)
        return z*(a-curvature*z)

    return max(gain(left, s-l), gain(right, r-s))


def price_interval(i, low, high, start, stop, scale=1):
    """Cache two searches. Query by slope to get (feasible contact, regret cap)."""
    l, r, a, b, k = map(Q, (low, high, start, stop, scale))
    if a > b:
        raise ValueError("reversed slope interval")
    s = priced_box(i, l, r, 0, a, k)[2]
    u = priced_box(i, l, r, 0, b, k)[2]
    budget = contact_regret(i, k)
    d = u-s
    _, linear, c, cubic = envelope(i, True)
    error = 4*k*gap_bound(i)
    correction = d*(b-a-k*CURVATURE*d)

    def query(slope):
        price = Q(slope)
        if not a <= price <= b:
            raise ValueError("slope outside cached interval")
        if not k:
            return (l if price <= 0 else r), Q(0)
        j = (price-a)/(b-a) if a != b else Q(0)
        mixed = (s+j*d, budget+j*(1-j)*correction)
        left = (s, reprice_regret(i, l, r, s, k, price-a, price-a))
        right = (u, reprice_regret(i, l, r, u, k, price-b, price-b))
        candidates = [mixed, left, right]
        # One Newton step for the upper cubic. Certify the actual
        # residual even when the step crosses a box boundary.
        t = mixed[0]
        g = price+k*(linear+t*(2*c+3*cubic*t))
        z = min(r-t, max(l-t, -g/(k*(2*c+6*cubic*t))))
        v = t+z
        residual = g+k*z*(2*c+6*cubic*t+3*cubic*z)
        cap = _gain_cap(l, r, v, k*CURVATURE, error-residual, error+residual)
        candidates.append((v, cap))
        return min(candidates, key=lambda pair: pair[1])

    return query


def check_price_interval(i):
    (left, m), (right, n) = GRID[i:i+2]
    h = Q(right-left, 10**6)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2
    tiny = Q(1, 10**6)
    for l, r, a, b, k in [(0, 1, -tiny, tiny, 1), (0, 1, -2, 3, 0),
                          (Q(1, 3), Q(3, 4), -2, 1, 2), (0, 1, 0, 0, 1),
                          (Q(1, 2), Q(1, 2), -1, 1, 3)]:
        query = price_interval(i, l, r, a, b, k)
        anchors = [(p, *query(p)) for p in (a, (a+b)/2, b)]
        for step in range(9):
            price = a+(b-a)*Q(step, 8)
            v, cap = query(price)
            assert l <= v <= r and cap >= 0
            if (l, r, a, b, k, step) == (0, 1, -tiny, tiny, 1, 4):
                assert cap < Q(1, 10**18)
            if k == 0:
                assert cap == 0
            else:
                quotes = [(s, price-p, loss) for p, s, loss in anchors]
                lo, hi = motion_window(l, r, k, cap, quotes)
                assert lo <= v <= hi
                lo, hi = motion_window(l, r, k, contact_regret(i, k), quotes)
                assert lo <= priced_box(i, l, r, 0, price, k)[2] <= hi
            for x in offsets(i):
                for y in offsets(i+1):
                    def value(t):
                        return price*t+k*((1-t)*m*(h*t-x)**2+t*n*(h*(1-t)+y)**2)/D

                    # The derivative of the original cubic via centered differences.
                    def slope(t):
                        return (8*(value(t+1)-value(t-1))-value(t+2)+value(t-2))/12

                    lo, hi = Q(l), Q(r)
                    if slope(lo) <= 0:
                        optimum = value(lo)
                    elif slope(hi) >= 0:
                        optimum = value(hi)
                    else:
                        for _ in range(40):
                            mid = (lo+hi)/2
                            if slope(mid) > 0:
                                lo = mid
                            else:
                                hi = mid
                        optimum = value(lo)+slope(lo)*(hi-lo)
                    assert optimum <= value(v)+cap


def near_radius_squared(i, tolerance=NEAR_TOL):
    """Best dyadic squared radius for objective shortfall <= scale*tolerance."""
    eps = Q(tolerance)
    if eps < 0:
        raise ValueError("negative shortfall")
    budget = contact_regret(i)
    if not eps:
        return budget/CURVATURE  # infimum over all finite depths
    # For m = 2**n, consecutive bounds differ in sign according to
    # eps*m*(2*m-3) - budget, increasing for m >= 2.
    m = 2
    while eps*m*(2*m-3) < budget:
        m *= 2
    return (budget+m*eps)*m/(CURVATURE*(m-1))


def weighted_radius(i, tolerance=NEAR_TOL):
    """Return a rational distance bound and the weight on the contact."""
    eps = Q(tolerance)
    if eps < 0:
        raise ValueError("negative shortfall")
    a = (4*gap_bound(i)+Q(1, 2**47))/(2*CURVATURE)
    if not eps:
        return a, Q(0)  # limiting weight
    b = _sqrt_upper(eps/CURVATURE)
    return a+b, b/(a+b)


def _sqrt_upper(x):
    """Round a nonnegative rational square root up with 80 relative bits."""
    if x < 0:
        raise ValueError("negative squared radius")
    if not x:
        return Q(0)
    num, den = isqrt(x.numerator), isqrt(x.denominator)
    if num*num == x.numerator and den*den == x.denominator:
        return Q(num, den)
    bits = 81+max(0, x.denominator.bit_length()-x.numerator.bit_length())//2
    scale = 1 << bits
    n = isqrt(x.numerator*scale**2 // x.denominator)
    return Q(n+(n*n < x*scale**2), scale)


def optimizer_window(i, low, high, scale, quotes):
    """Enclose the exact optimizer using (contact, target minus old price) pairs."""
    regret = contact_regret(i, scale)
    return motion_window(low, high, scale, 0,
                         ((s, delta, regret) for s, delta in quotes))


def motion_window(low, high, scale, target_regret, quotes):
    """Enclose any target contact with the given absolute regret.

    Each quote is (contact, target slope minus old slope, old absolute
    regret). All objectives must share the same box, penalty and scale.
    """
    low, high, k = map(Q, (low, high, scale))
    if k <= 0 or low > high:
        raise ValueError("expected positive scale and ordered interval")
    K = k*CURVATURE
    target_radius = _sqrt_upper(Q(target_regret)/K)
    lo, hi = low, high
    for quote in quotes:
        contact, delta, regret = map(Q, quote)
        if not low <= contact <= high:
            raise ValueError("contact outside box")
        radius = target_radius + _sqrt_upper(regret/K)
        shift = delta/(2*K)
        lo = max(lo, contact-radius+min(0, shift))
        hi = min(hi, contact+radius+max(0, shift))
        if lo > hi:
            raise ValueError("inconsistent contact windows")
    return lo, hi


def offset_window(i, low, high, scale, target, target_regret, quotes):
    """Transport contacts between known offset pairs on one segment.

    Quotes are (contact, slope change, absolute regret, old offset pair).
    Target is the new offset pair. All slopes and regrets are in priced units.
    """
    low, high, k = map(Q, (low, high, scale))
    if not 0 <= low <= high <= 1 or k <= 0 or not 0 <= i < len(GRID)-1:
        raise ValueError("expected a grid segment, unit box and positive scale")

    def checked(pair):
        x, y = map(Q, pair)
        for j, z in ((i, x), (i+1, y)):
            a, b = offsets(j)
            if not a <= z <= b:
                raise ValueError("offset outside certified interval")
        return x, y

    X, Y = checked(target)
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    factor = k/(max(m, n)*(h+max(error(i), error(i+1)))**2)
    K = k*CURVATURE
    v = _sqrt_upper(Q(target_regret)/K)
    lo, hi = low, high
    for s, delta, regret, pair in quotes:
        s, delta, regret = map(Q, (s, delta, regret))
        if not low <= s <= high:
            raise ValueError("contact outside box")
        x, y = checked(pair)
        A = delta+factor*(n*(Y**2-y**2)-m*(X**2-x**2))
        B = 2*h*factor*(n*(Y-y)-m*(X-x))
        radius = v+_sqrt_upper(regret/K)
        force = A+B*(1-2*s)
        assert 2*K+B > 0
        lo = max(lo, s+min(-radius, (force-2*K*radius)/(2*K+B)))
        hi = min(hi, s+max(radius, (force+2*K*radius)/(2*K+B)))
        if lo > hi:
            raise ValueError("inconsistent contact windows")
    return lo, hi


def offset_radius(i, contact):
    """Fixed-price exact optimizer drift for any two admissible offset pairs."""
    s = Q(contact)
    if not 0 <= s <= 1 or not 0 <= i < len(GRID)-1:
        raise ValueError("expected a grid segment and unit contact")
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2
    A = B = Q(0)
    for j, weight in ((i, m), (i+1, n)):
        a, b = offsets(j)
        A += weight*(error(j)**2-(0 if a <= 0 <= b else min(a*a, b*b)))
        B += 2*h*weight*(b-a)
    assert B < 2*CURVATURE*D
    return (A+B*abs(1-2*s))/(2*CURVATURE*D-B)


def _extreme_slopes(i, t):
    """Return (slope, x, y) for both attained extrema over the offset box."""
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2
    w = h*(1-2*t)

    def witnesses(j):
        a, b = offsets(j)
        return min(b, max(a, -w)), (a if a+b+2*w <= 0 else b)

    def sample(x, y):
        g = m*((h*(1-t))**2-(x+w)**2) + n*((y+w)**2-(h*t)**2)
        return g/D, x, y

    xn, xf = witnesses(i)
    yn, yf = witnesses(i+1)
    return sample(xf, yn), sample(xn, yf)


def optimizer_hull(i, low=0, high=1, price=0, scale=1, bits=80):
    """Bracket the smallest and largest true optimizer separately.

    Price is right minus left. Each bracket has width at most box width / 2**bits.
    """
    l, r, a, k = map(Q, (low, high, price, scale))
    if not (0 <= i < len(GRID)-1 and 0 <= l <= r <= 1 and k > 0
            and isinstance(bits, int) and bits >= 0):
        raise ValueError("expected segment, unit box, positive scale and nonnegative depth")

    def bracket(side):
        def derivative(t):
            return a+k*_extreme_slopes(i, t)[side][0]

        if derivative(l) <= 0:
            return l, l
        if derivative(r) >= 0:
            return r, r
        u, v = l, r
        for _ in range(bits):
            mid = (u+v)/2
            g = derivative(mid)
            if g == 0:
                return mid, mid
            if g > 0:
                u = mid
            else:
                v = mid
        return u, v

    return bracket(0), bracket(1)


def check_optimizer_hull(i):
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2

    def derivative(t, x, y):
        def value(z):
            return ((1-z)*m*(h*z-x)**2+z*n*(h*(1-z)+y)**2)/D
        return (value(t-2)-8*value(t-1)+8*value(t+1)-value(t+2))/12

    # Force the extremizing offset strictly inside its interval.
    for side, j in enumerate((i+1, i)):
        center = sum(offsets(j))/2
        t = (1+center/h)/2
        g, x, y = _extreme_slopes(i, t)[side]
        assert (y if side == 0 else x) == center
        assert g == derivative(t, x, y)
        corners = [derivative(t, u, v) for u in offsets(i) for v in offsets(i+1)]
        assert (g < min(corners) if side == 0 else g > max(corners))
        k = Q(7, 3)
        u, v = optimizer_hull(i, price=-k*g, scale=k)[side]
        assert u <= t <= v and v-u <= Q(1, 2**80)

    for a in (-3, 3):
        end = int(a > 0)
        assert optimizer_hull(i, price=a) == ((end, end),)*2
    assert optimizer_hull(i, Q(1, 3), Q(1, 3)) == ((Q(1, 3),)*2,)*2
    (a, b), (c, d) = optimizer_hull(i)
    assert a <= b < c <= d and d-a < Q(1336, 10**15)
    if i == 2:
        assert Q(500024914605045752, 10**18) < a
        assert d < Q(500024914605048952, 10**18)
    for side, pair in enumerate(((a, b), (c, d))):
        for t, sign in zip(pair, (1, -1)):
            g, x, y = _extreme_slopes(i, t)[side]
            assert sign*g >= 0 and derivative(t, x, y) == g
            for u in offsets(i):
                for v in offsets(i+1):
                    corner = derivative(t, u, v)
                    assert (g <= corner if side == 0 else g >= corner)


def check_offset_motion(i):
    """Construct exact stationary and boundary optima from the original squares."""
    (l, m), (r, n) = GRID[i:i+2]
    h, k = Q(r-l, 10**6), Q(7, 3)
    D = max(m, n)*(h+max(error(i), error(i+1)))**2
    cases = []
    assert offset_radius(i, Q(1, 2)) < Q(24, 10**15)
    for x in offsets(i):
        for y in offsets(i+1):
            def f(t):
                return k*((1-t)*m*(h*t-x)**2+t*n*(h*(1-t)+y)**2)/D

            for p, tilt in [(0, -1), (Q(1, 3), 0), (Q(1, 2), 0), (1, 1)]:
                # Four-point central derivative, exact on cubics.
                price = tilt+(f(p+2)-8*f(p+1)+8*f(p-1)-f(p-2))/12
                for s in (p, p+Q(1 if p < 1 else -1, 10**11)):
                    cases.append((s, price, f(p)-f(s)+price*(p-s), (x, y)))
    for t, b, loss, target in cases:
        quotes = [(s, b-a, cost, pair) for s, a, cost, pair in cases]
        lo, hi = offset_window(i, 0, 1, k, target, loss, quotes)
        assert lo <= t <= hi
        if loss == 0:
            radius = offset_radius(i, t)
            for pair in {q[3] for q in quotes}:
                a, bnd = offset_window(i, 0, 1, k, pair, 0, [(t, 0, 0, target)])
                assert t-radius <= a <= bnd <= t+radius
        fixed = [q for q in quotes if q[3] == target]
        assert offset_window(i, 0, 1, k, target, loss, fixed) == motion_window(
            0, 1, k, loss, [q[:3] for q in fixed])


def check_motion():
    # For -K*tÂ² the unconstrained optimizers differ by delta/(2K).
    K = CURVATURE
    u, v, shift = Q(1, 13), Q(1, 17), Q(1, 5)
    s = Q(1, 4)
    t = s+u+shift+v
    delta = 2*K*shift
    assert motion_window(0, 1, 1, K*v*v, [(s, delta, K*u*u)])[1] == t
    assert motion_window(0, 1, 1, K*u*u, [(t, -delta, K*v*v)])[0] == s
    assert motion_window(0, 1, 1, 0, [(s, delta, 0), (s+shift, 0, 0)]) == (s+shift,)*2


def check_contact(i, l, r, A, B, k, s):
    """Bracket the true optimum by differentiating the squared distances."""
    budget = contact_regret(i, k)
    assert 0 <= budget <= k*REGRET_LIMIT
    uniform = (REGRET_LIMIT+256*NEAR_TOL)*256/(255*CURVATURE)
    assert near_radius_squared(i) <= uniform < NEAR_RADIUS**2
    radius, weight = weighted_radius(i)
    assert radius <= Q(955, 3*10**12) < NEAR_RADIUS
    assert reprice_regret(i, l, r, s, k, 0, 0) <= budget
    changes = {}
    for lo, hi in [(-3, -1), (-NEAR_RADIUS, 2*NEAR_RADIUS), (0, 0), (1, 4)]:
        cap = reprice_regret(i, l, r, s, k, lo, hi)
        assert 0 <= cap <= budget+max(lo*(l-s), hi*(r-s))
        for delta in (lo, (lo+hi)/2, hi):
            changes[delta] = cap
            if not k:
                assert max((B-A+delta)*(t-s) for t in (l, r)) <= cap
    if not k:
        assert A+(B-A)*s == max(A+(B-A)*l, A+(B-A)*r)
        return
    (left, m), (right, n) = GRID[i:i+2]
    h = Q(right-left, 10**6)
    scale = max(m, n)*(h+max(error(i), error(i+1)))**2
    _, b, c, d = envelope(i, True)
    for x in offsets(i):
        for y in offsets(i+1):
            def derivative(t):
                u, v = h*t-x, h*(1-t)+y
                return (m*u*(2*h*(1-t)-u)+n*v*(v-2*h*t))/scale

            # Half the second derivative is affine. Bound it directly
            # from the original squares, independently of the envelope.
            for t in (0, 1):
                u, v = h*t-x, h*(1-t)+y
                half = (m*h*(h*(1-t)-2*u)+n*h*(h*t-2*v))/scale
                assert half <= -CURVATURE
            g = B-A+k*derivative(s)
            step = min(r-s, max(l-s, g/(2*k*CURVATURE)))
            gain = g*step-k*CURVATURE*step**2
            assert 0 <= gain <= budget

            for delta, cap in changes.items():
                lo, hi = optimizer_window(i, l, r, k, [(s, delta)])
                assert lo == l or B-A+delta+k*derivative(lo) >= 0
                assert hi == r or B-A+delta+k*derivative(hi) <= 0
                slope = g+delta
                move = min(r-s, max(l-s, slope/(2*k*CURVATURE)))
                assert move*(slope-k*CURVATURE*move) <= cap

            # The derivative discrepancy is affine, so endpoints suffice.
            for t in (0, 1):
                assert abs(b+2*c*t+3*d*t*t-derivative(t)) <= 4*gap_bound(i)
            # At either feasible boundary, exhibit an improving move
            # toward s and verify that the outer tail only gets worse.
            def objective(t):
                cost = m*(1-t)*(h*t-x)**2+n*t*(h*(1-t)+y)**2
                return A+(B-A)*t+k*cost/scale

            for direction in (-1, 1):
                t = s+direction*radius
                if l <= t <= r:
                    assert direction*(B-A+k*derivative(t)) < 0
                    assert objective(t+weight*(s-t)) > objective(t)+k*NEAR_TOL
            if l <= s-CONTACT_RADIUS:
                assert B-A+k*derivative(s-CONTACT_RADIUS) > 0
            if s+CONTACT_RADIUS <= r:
                assert B-A+k*derivative(s+CONTACT_RADIUS) < 0


def check_boxes(i):
    # Convert power to Bernstein independently of the tangent calculation.
    a, b, c, d = envelope(i, True)
    row = (a, a+b/3, a+(2*b+c)/3, a+b+c+d)
    tol = Q(1, 10**13)
    for l, r in [(0, 1), (Q(1, 5), Q(2, 3)), (Q(3, 4), Q(3, 4))]:
        for A, B, k in [(1, -2, 1), (-2, 1, 1), (0, 1, 5), (2, 2, 0),
                        (0, 0, 1), (-3, -2, 0), (Q(1, 7), Q(1, 6), Q(3, 11))]:
            lo, hi, s = priced_box(i, l, r, A, B, k)
            check_contact(i, l, r, A, B, k, s)
            coeff = restricted(tuple(k*x for x in row), l, r, A, B)
            best, cap, _ = enclose(coeff, tol)
            assert l <= s <= r and lo <= hi and best <= hi <= cap+tol
            assert lo <= cap and hi-lo <= k*WIDTH_LIMIT
            if k:
                assert hi-lo < k*CURVATURE*Q(1261, 10**8)**2  # value-only bound
            if not k:
                assert lo == hi == max(A+(B-A)*l, A+(B-A)*r)


def check_offsets(i):
    """Compare both envelopes with direct distances, including node crossings."""
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    scale = max(m, n)*(h+max(error(i), error(i+1)))**2
    lower, upper = envelope(i, False), envelope(i, True)
    for a in offsets(i):
        for b in offsets(i+1):
            def value(t):
                return (m*(1-t)*(h*t-a)**2+n*t*(h*(1-t)+b)**2)/scale

            for t in (Q(0), Q(1), Q(1, 2), a/h, 1+b/h):
                if 0 <= t <= 1:
                    actual = value(t)
                    u = Q(2, 3)
                    surplus = 4*value((t+u)/2)-2*(actual+value(u))
                    assert surplus >= check_curvature(i)*(t-u)**2
                    assert power(lower, t) <= actual <= power(upper, t)
                    assert power(upper, t)-actual <= gap_bound(i)


if __name__ == "__main__":
    check_motion()
    print("left_urad floor_lower ceil_upper leaves (scale 10^10)")
    for i in range(len(GRID)-1):
        lo, hi, leaves = segment(i)
        assert 0 < lo <= hi < Q(1, 4)
        print(GRID[i][0], int(lo*10**10), -int(-hi*10**10 // 1), leaves)
    print("signed bounds at scale 10^10")
    bounds = []
    for i in range(len(GRID)-1):
        check_offsets(i)
        check_offset_motion(i)
        check_optimizer_hull(i)
        check_boxes(i)
        check_price_interval(i)
        for eps in (NEAR_TOL, Q(1, 10**32), Q(1)):
            candidates = [(contact_regret(i)+m*eps)*m/(CURVATURE*(m-1))
                          for m in (2**n for n in range(1, 32))]
            assert near_radius_squared(i, eps) == min(candidates)
            assert near_radius_squared(i, 0) < min(candidates)
        assert weighted_radius(i, 0)[1] == 0
        assert weighted_radius(i, 0)[0]**2 == near_radius_squared(i, 0)
        for eps in (NEAR_TOL, Q(1, 10**150), Q(7, 11), Q(10**60)):
            radius, j = weighted_radius(i, eps)
            assert 0 < j < 1
            assert eps/j+contact_regret(i)/(1-j) <= CURVATURE*radius**2
            assert radius**2 < near_radius_squared(i, eps)
        lo, hi, _ = signed(i)
        bounds.append((lo, hi))
        print(GRID[i][0], int(lo*10**10), -(-hi*10**10 // 1))
    assert all(hi < bounds[2][0] for i, (_, hi) in enumerate(bounds) if i != 2)
    assert bounds[2][1] < Q(1, 4)
