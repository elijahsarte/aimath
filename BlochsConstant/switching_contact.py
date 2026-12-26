"""Exact rational minimax certificates allowing changes of slope witness."""
from fractions import Fraction as Q
from math import isqrt

from joint_distance import (GRID, error, _extreme_slopes, check_curvature, envelope,
                            offsets, optimizer_hull)


def _stationary(b, c, d, l, r, depth):
    """Enclose the descending zero of b+2cj+3djÂ² on [l,r]."""
    if not d:
        j = -b/(2*c)
        return j, j
    # Normalize before rounding to preserve positive scale invariance.
    D = (c*c-3*d*b)/(3*d)**2
    # A rational root need not lie on any dyadic grid.
    p, q = isqrt(D.numerator), isqrt(D.denominator)
    if p*p == D.numerator and q*q == D.denominator:
        j = -c/(3*d) + Q(-p if d > 0 else p, q)
        assert l <= j <= r
        return j, j
    scale = 2**depth
    n = isqrt((D*scale**2) // 1)
    step = Q(-1 if d > 0 else 1, scale)
    x = -c/(3*d)+n*step
    y = x+step
    u, v = max(l, min(x, y)), min(r, max(x, y))
    assert 0 <= v-u <= Q(1, 2**depth)
    return u, v


def _endpoint_probe(b, c, d):
    """Return endpoint e and a point beating e iff any point beats e."""
    e = Q(1 if d > 0 else 0)
    h = 1-2*e
    # P(e+h*x)-P(e) = x*(A+B*x-C*x*x), C positive.
    A, B, C = h*(b+2*c*e+3*d*e*e), c+3*d*e, abs(d)
    if B > 0:
        x = min(Q(1), B/(2*C))
    elif A > 0:
        x = A/(A-B+C)
    else:
        x = Q(0)
    return e, e+h*x


def _relative_trial(v, e, bits):
    """Underestimate the stationary offset with relative slope <= 2^(-3*bits)."""
    D = v*v+3*e
    exponent = (D.numerator.bit_length()-D.denominator.bit_length())//2
    unit = Q(2)**(exponent-bits-2)
    n = isqrt((D/unit**2) // 1)
    U = (n+1)*unit
    # Halley preserves the upper bracket even for a vanishing radical.
    W = U*(U*U+3*D)/(3*U*U+D)
    t = e/(v+W)
    r = e-2*v*t-3*t*t
    assert 0 <= (U*U-D)*2**bits <= U*U
    assert 0 <= r*2**(3*bits) <= e
    return t, r


def _rounded(m, exponent, up):
    """Outward dyadic rounding, with at most 64 significant bits."""
    drop = max(0, m.bit_length()-64)
    q, r = divmod(m, 1 << drop)
    q += int(up and r != 0)
    if q == 1 << 64:
        return q >> 1, exponent+drop+1
    return q, exponent+drop


def _repeated_depth(bits, up):
    """Binary lifting for the first crossing by 81**n."""
    powers = [(81, 0)]
    while powers[-1][0].bit_length()-1+powers[-1][1] < bits:
        m, e = powers[-1]
        powers.append(_rounded(m*m, 2*e, up))
    n, f, fe = 0, 1, 0
    for i in reversed(range(len(powers))):
        m, e = powers[i]
        q, qe = _rounded(f*m, fe+e, up)
        if q.bit_length()-1+qe < bits:
            n += 1 << i
            f, fe = q, qe
    return n+1


def _crossing(delta, bits, up):
    if not delta:
        return _repeated_depth(bits, up)
    shift = delta.numerator.bit_length()-delta.denominator.bit_length()-64
    scaled = delta / Q(2)**shift
    d, de = _rounded(-(-scaled // 1) if up else scaled // 1, shift, up)
    f, fe = 1, 0
    n = 0
    while (f*f).bit_length()-1+2*fe < bits:
        # Align 3 and delta*f without shifting by an unbounded exponent.
        m, me = _rounded(d*f, de+fe, up)
        if me < -64:
            drop = -64-me
            q = m >> drop
            m, me = q+int(up and (q << drop) != m), -64
        if me <= 0:
            m += 3 << -me
        elif up:
            m += 2 if me == 1 else 1
        else:
            m += int(me == 1)
        f, fe = _rounded(f*m*m, fe+2*me, up)
        n += 1
    return n


def vertex_round_bounds(M, bits):
    """Enclose the minimum depth for A_n**2 >= 2**bits * A_0**2 (A_0 > 0)."""
    if M < 3 or bits < 0:
        raise ValueError("expected M >= 3 and nonnegative precision")
    if not bits:
        return 0, 0
    delta = Q(M)-3
    return _crossing(delta, bits, True), _crossing(delta, bits, False)


def vertex_rounds(M, bits):
    """Sufficient corrections, using the lower multiplier bound."""
    return vertex_round_bounds(M, bits)[1]



def _vertex_path(v, e, t, r, p, M, A, rounds):
    """Yield the initial vertexReady witness and every corrected witness."""
    if rounds < 0:
        raise ValueError("negative correction count")
    assert v > 0 and 0 <= t <= p and r == e-2*v*t-3*t*t >= 0
    z = 2*v*p+3*p*p-e
    k = v+3*p
    K = 4*k*k-3*z
    initial_M, initial_A = M, A
    for i in range(rounds+1):
        assert (M-3)*initial_A == (initial_M-3)*A
        assert M >= 3 and A >= 0 and 0 <= z and A*z <= r
        assert K >= 3*M*z and K > 0
        yield p, z, A
        if i == rounds:
            break
        q = p-2*k*z/K
        w = 2*v*q+3*q*q-e
        assert t <= q <= p and K*K*w == 9*z**3 and M*M*w <= z
        h = v+3*q
        L = 4*h*h-3*w
        N = 3+(M-3)*M*M
        assert L-3*N*w == K-3*M*z+3*(M-3)*(z-M*M*w)
        p, z, k, K, A, M = q, w, h, L, A*M*M, N


def _bracket_cap(v, e, t, p, *, chord=True):
    """Return paired Halley/Newton samples and a height allowance."""
    z = 2*v*p+3*p*p-e
    assert v > 0 and 0 <= t <= p and e >= 2*v*t+3*t*t and z >= 0
    u = p-z/(2*v+3*(p+t))
    residual = 3*(p-u)*(u-t)
    assert t <= u <= p and e-2*v*u-3*u*u == residual
    denominator = 2*v+3*(p+u)
    w = u+residual/denominator
    final = 3*(p-w)*(w-u)
    assert u <= w <= p and e-2*v*w-3*w*w == final
    assert denominator*final == 3*(p-w)*residual
    # Halley from below has a positive denominator even on wide brackets.
    k = v+3*w
    K = 4*k*k+3*final
    y = w+2*k*final/K
    tail = 9*final**3/K**2
    assert w <= y <= p and e-2*v*y-3*y*y == tail
    # vertexPairedCap: Newton crosses the root by at most a quadratic defect.
    d = tail/(2*(v+3*y))
    q = min(p, y+d)
    defect = 2*v*q+3*q*q-e
    assert y <= q <= p and 0 <= defect <= 3*d*d
    # vertexReturnCap also covers q=p and exact stationary endpoints.
    h = defect/(2*(v+3*q))
    r = q-h
    assert y <= r <= q and 2*v*r+3*r*r-e == 3*h*h
    assert 12*h*h <= defect
    allowance = 9*h**4/(4*(v+y+2*r))
    assert 8*allowance <= defect**2/(4*(v+y+2*q))
    if not chord:
        return y, r, min(tail**2/(4*(v+3*y)), allowance)
    # Intersect the chord of D on [y,r] with zero.
    lower = y+tail/(2*v+3*(y+r))
    gap = 3*(lower-y)*(r-lower)
    assert y <= lower <= r and e-2*v*lower-3*lower**2 == gap
    return lower, r, min(gap**2/(4*(v+3*lower)), 9*h**4/(4*(v+lower+2*r)))


def _sample_peak(l, r, rate, depth):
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
    best = max(cuts, key=value)
    vertex_cap = None
    if d:
        endpoint, probe = _endpoint_probe(b, c, d)
        if value(probe) <= value(endpoint):
            return value(endpoint), value(endpoint), l+w*endpoint
        best = max(best, probe, key=value)
        h = 1-2*endpoint
        v = h*(probe-endpoint)
        C = abs(d)
        if c+3*d*endpoint == 2*C*v and v > 0:
            # Inward gain at v+y is (v+y)*(E-C*yÂ²).
            E = (value(probe)-value(endpoint))/v
            u = E/(2*C*v)
            t = E/(2*C*v+3*C*u)
            assert 0 < t < u and 2*C*v*(u-t) == 3*C*u*t
            if E >= C*(1-v)*(3-v):
                # vertexClip at displacement 1-v.
                return value(1-endpoint), value(1-endpoint), l+w*(1-endpoint)
            trial = probe+h*t
            residual = 3*C*t*(u-t)
            assert h*slope(trial) == residual and value(trial) > value(probe)
            vertex_cap = value(trial)+residual**2/(4*C*v)
            best = max(best, trial, key=value)
            # Newton overshoots the stationary point. If it overshoots
            # the interval too, clipping only reduces the slope defect.
            step = residual/(2*C*(v+3*t))
            p = min(t+step, 1-v)
            corrected = probe+h*p
            defect = -h*slope(corrected)
            assert t < p and 0 < defect <= 3*C*step**2
            best = max(best, corrected, key=value)
            vertex_cap = min(vertex_cap, max(value(probe), value(corrected))
                             + defect**2/(4*C*(v+2*p)))
            # Halley from the right, including when p was clipped.
            # Normalize the slope by C to preserve scale invariance.
            z = defect/C
            k = v+3*p
            K = 4*k*k-3*z
            assert K > 3*k*k
            q = p-2*k*z/K
            assert 0 < q < p
            point = probe+h*q
            tail = -h*slope(point)
            assert K**2*tail == 9*C*z**3
            best = max(best, point, key=value)
            vertex_cap = min(vertex_cap, max(value(probe), value(point))
                             + tail**2/(4*C*(v+2*q)))
            # Avoid loss of relative precision as v tends to zero.
            bits = max(64, depth)
            offset, rnorm = _relative_trial(v, E/C, bits)
            candidate = probe+h*offset
            assert 0 < offset < 1-v
            gain = value(candidate)-value(probe)
            precision = 1 << (3*bits)
            # vertexRefinedCap: the clipped Newton sample loses at most
            # 1/(16*(precision-1)^2) of the old error allowance.
            delta = rnorm/(2*(v+3*offset))
            refined = min(offset+delta, 1-v)
            point = probe+h*refined
            defect = -h*slope(point)/C
            assert 0 <= defect <= 3*delta**2
            error = C*defect**2/(4*(v+2*refined))
            assert 16*precision*(precision-1)**3*error <= gain
            # vertexBudget and vertexContraction at the clipped sample.
            D = precision-1
            M = (4*D+2)**2-1
            travel = refined-offset
            assert 0 <= defect <= 3*travel**2
            assert (6*D+3)*travel <= v+3*refined
            best = max(best, candidate, point, key=value)
            for refined, defect, factor in _vertex_path(
                    v, E/C, offset, rnorm, refined, M, 4*D, 2):
                corrected = probe+h*refined
                assert C*defect == -h*slope(corrected)
                best = max(best, corrected, key=value)
            left_sample, right_sample, allowance = _bracket_cap(v, E/C, offset, refined)
            best = max(best, probe+h*left_sample,
                       probe+h*right_sample, key=value)
            error = C*allowance
            assert precision*D*factor**2*error <= gain
            vertex_cap = min(vertex_cap, value(best)+error)
    upper = value(best)
    for left, right in zip(cuts, cuts[1:]):
        if slope(left) > 0 > slope(right):
            # discriminantCap certifies the whole concave piece at once.
            if d:
                D = c*c-3*d*b
                H = 27*d*d*(value(best)-a)-2*c**3+9*d*b*c
                if H >= 0 and H*H >= 4*D**3:
                    continue
            u, v = _stationary(b, c, d, left, right, depth)
            p, q = slope(u), slope(v)
            assert p >= 0 >= q
            f, g = value(u), value(v)
            # Height at the intersection of the two supporting tangents.
            cap = f if p == q else (p*g-q*(f+(v-u)*p))/(p-q)
            assert max(f, g) <= cap <= f+(v-u)*p
            assert 4*(cap-max(f, g)) <= (p-q)*(v-u)
            if p > 0 > q:
                s = (p*v-q*u)/(p-q)
                residual = slope(s)
                assert u < s < v and residual == 3*d*(s-u)*(s-v)
                # Bound the Taylor remainder on the entire concave piece.
                K = -max(c+d*(t+2*s) for t in (left, right))
                assert K > 0
                sample = value(s)
                error = residual**2/(4*K)
                assert 64*K*error <= 9*d*d*(v-u)**4
                assert sample <= cap
                best = max(best, s, key=value)
                cap = min(cap, sample+error)
                # A Newton step from the secant zero squares its residual.
                # Endpoint curvatures keep it strictly inside the bracket.
                A = -(c+3*d*s)
                assert A > 0
                n = s+residual/(2*A)
                assert u < n < v
                K_new = -max(c+d*(t+2*n) for t in (left, right))
                assert K_new > 0 and slope(n) == 3*d*(n-s)**2
                error_new = slope(n)**2/(4*K_new)
                assert (16384*K_new*A**4*error_new
                        <= 729*d**6*(v-u)**8)
                best = max(best, n, key=value)
                cap = min(cap, value(n)+error_new)
                # The residual now has the sign of d (repeatInterior).
                Bn = -(c+3*d*n)
                assert Bn > 0 and d*slope(n) >= 0
                m = n+slope(n)/(2*Bn)
                assert u < m < v and slope(m) == 3*d*(m-n)**2
                Km = -max(c+d*(t+2*m) for t in (left, right))
                assert Km > 0
                tail = slope(m)**2/(4*Km)
                assert (2**30*Km*Bn**4*A**8*tail
                        <= 3**14*d**14*(v-u)**16)
                best = max(best, m, key=value)
                cap = min(cap, value(m)+tail)
                assert value(best) <= max(upper, cap)
            best = max(best, u, v, key=value)
            upper = max(upper, cap)
    if vertex_cap is not None:
        upper = min(upper, vertex_cap)
        assert value(best) <= upper
    return value(best), upper, l+w*best


def _peak(l, r, rate, depth):
    return _sample_peak(l, r, rate, depth)[:2]


def _model(f, g, p, q, K):
    """Minimize K*xÂ² + max(f+p*x, g-q*x) over the entire line."""
    crossing = (g-f)/(p+q)
    x = max(-p/(2*K), min(crossing, q/(2*K)))
    w = (q-2*K*x)/(p+q)
    left, right = f+p*x, g-q*x
    assert 0 <= w <= 1 and w*p-(1-w)*q+2*K*x == 0
    assert w*left+(1-w)*right == max(left, right)
    return x, max(left, right)+K*x*x


def contact_interval(i, low=0, high=1, price=0, scale=1, bits=64, *, refine=True):
    """Return feasible contact, regret bounds and a bracket for the minimizer."""
    a, k = Q(price), Q(scale)
    (L, _), (_, R) = optimizer_hull(i, low, high, a, k, bits)
    check_curvature(i)
    if L == R:
        return L, Q(0), Q(0), (L, R)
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
        lo = hi = move = Q(0)
        for x, y in zip(cuts, cuts[1:]):
            f, g, delta = _sample_peak(x-s, y-s, rate, bits//2+4)
            if f > lo:
                lo, move = f, delta
            hi = max(hi, g)
        return lo, hi, move

    def support(s, side, move):
        # Freeze the midpoint witness before differentiating at s.
        _, x, y = _extreme_slopes(i, s+move/2)[side]
        m, n = GRID[i][1], GRID[i+1][1]
        D = max(m, n)*(h+max(error(i), error(i+1)))**2
        w = h*(1-2*s)
        slope = m*((h*(1-s))**2-(x+w)**2)+n*((y+w)**2-(h*s)**2)
        return -(a+k*slope/D)

    l, r = L, R
    for _ in range(bits+1):
        s = (l+r)/2
        f, F, u = directional(s, 0)
        g, G, v = directional(s, 1)
        if F < g:
            l = s
        elif G < f:
            r = s
        else:
            break
    lower, upper = min(f, g), max(F, G)
    if refine and f > 0 and g > 0:
        p, q = support(s, 0, u), -support(s, 1, v)
        assert p > 0 and q > 0
        K = 9*k/10
        step, height = _model(f, g, p, q, K)
        assert lower <= (q*f+p*g)/(p+q) <= height <= upper
        lower = height
        z = s+step
        if L <= z <= R and z != s:
            cap = max(directional(z, side)[1] for side in (0, 1))
            assert height <= cap
            if cap < upper:
                s, upper = z, cap
        # Round the quadratic radius outward relative to the hull width.
        unit = (R-L)/2**(2*bits+8)
        excess = upper-height
        square = excess/(K*unit**2)
        radius = unit*isqrt(square // 1)
        if K*radius**2 < excess:
            radius += unit
        assert K*radius**2 >= excess
        l, r = max(l, z-radius), min(r, z+radius)
        if f+p*step == g-q*step:
            if q > 2*K*step:
                l = max(l, z-excess/(q-2*K*step))
            if p > -2*K*step:
                r = min(r, z+excess/(p+2*K*step))
        assert l <= r
    return s, lower, upper, (l, r)


def switching_contact(*args, **kwargs):
    """Return a feasible contact and lower/upper bounds on minimax regret."""
    return contact_interval(*args, **kwargs)[:3]


def _check_vertex_rounds():
    # Independent oracle from vertexTrace. Probe both sides of every
    # integer bit threshold, including the repeated root and tiny excess.
    for x in (Q(1), Q(3, 2), Q(2), 1+Q(1, 2**40), Q(2**100+1, 7)):
        M = 1+x+1/x
        thresholds = []
        for n in range(6):
            z = x**(3**n)
            factor = (z+1/z-2)/(M-3) if x != 1 else Q(9**n)
            thresholds.append((factor**2 // 1).bit_length()-1)
        for limit in thresholds[:-1]:
            for bits in (limit, limit+1):
                lo, hi = vertex_round_bounds(M, bits)
                exact = next(i for i, value in enumerate(thresholds) if value >= bits)
                assert lo <= exact <= hi <= exact+1
    # M**4 is just below 256, but upward rounding can reach it.
    assert vertex_round_bounds(4-Q(1, 2**100), 8) == (1, 2)
    assert vertex_round_bounds(4, 8) == (1, 1)
    assert vertex_round_bounds(3, 10**6) == (157733, 157733)
    assert vertex_round_bounds(Q(7, 2), 10**6) == (12, 12)
    assert vertex_rounds(Q(7, 2), 100) == 4
    assert vertex_rounds(Q(7, 2), 10**6) == 12


if __name__ == "__main__":
    _check_vertex_rounds()
    # Prescribe the stationary point so the exact maximum is independent
    # of both the secant and the right-hand residual calculation.
    for v in (Q(1, 2**32), Q(1, 4), Q(5)):
        root = Q(1, 3)
        e = 2*v*root+3*root**2
        def peak_at(y):
            return (v+y)*(e-y*y)
        for t in (Q(0), root/2, root-Q(1, 2**20), root):
            for p in (root, root+Q(1, 2**80), 2*root, 10*root):
                u, q, allowance = _bracket_cap(v, e, t, p)
                assert t <= u <= root <= q <= p
                assert peak_at(root) <= max(peak_at(u), peak_at(q))+allowance
                assert allowance == 0 if t == root else allowance >= 0
                old = (2*v*p+3*p*p-e)**2/(4*(v+2*p))
                assert allowance < old or p == root and allowance == old == 0
                z = 2*v*p+3*p*p-e
                first = p-z/(2*v+3*(p+t))
                previous = min(z*z/(4*(v+first+2*p)),
                               (e-2*v*first-3*first**2)**2/(4*(v+3*first)))
                second = p-z/(2*v+3*(p+first))
                double = min(z*z/(4*(v+second+2*p)),
                             (e-2*v*second-3*second**2)**2/(4*(v+3*second)))
                assert first <= second <= u and allowance <= double <= previous
                if t < root < p:
                    assert allowance < double
                    if v == Q(1, 4) and t == root-Q(1, 2**20) and p == root+Q(1, 2**80):
                        assert previous > 10**47*double
                        u, _, previous_cap = _bracket_cap(v, e, t, p, chord=False)
                        assert previous_cap > 10**100*allowance > 0
                        halley = min(z*z/(4*(v+u+2*p)),
                                     (e-2*v*u-3*u*u)**2/(4*(v+3*u)))
                        assert double > 10**200*halley
                        d = (e-2*v*u-3*u*u)/(2*(v+3*u))
                        paired = 9*d**4/(4*(v+u+2*min(p, u+d)))
                        assert halley > 10**300*paired > 0
                        assert paired > 10**600*previous_cap > 0
    from common_contact import contact_certificate

    for sign in (-1, 1):
        for gap in (0, 1, 4, 7):
            f, g = Q(10), Q(10+sign*gap)
            x, height = _model(f, g, Q(2), Q(2), Q(1))
            assert x == sign*min(Q(gap, 4), 1)
            for j in range(-12, 13):
                y = Q(j, 4)
                assert height+(y-x)**2 <= max(f+2*y, g-2*y)+y*y

    # Known peak at 1/3, with either sign of the cubic coefficient.
    for d in (Q(0), Q(1), Q(-1), Q(1, 10**80), Q(-1, 10**80)):
        b = 2-d/3
        exact = (b-1+d/9)/3
        for depth in (0, 8, 48):
            lo, hi = _peak(Q(0), Q(1), lambda j: b-3*j+d*j*j, depth)
            assert lo == exact == hi
    # Irrational peak at 1/sqrt(3), K >= 1 for depth >= 2.
    for depth in (2, 8, 24, 48):
        lo, hi = _peak(Q(0), Q(1), lambda j: 1-j*j, depth)
        assert lo**2 < Q(4, 27) < hi**2
        assert hi-lo <= Q(3**14, 2**(30+16*depth))
    # Two stationary points, with a convex piece after the local peak.
    assert _peak(Q(0), Q(1), lambda j: 9-24*j+16*j*j, 8) == (1, 1)
    # Break the tie by less than the coarse stationary enclosure can resolve.
    eps = Q(1, 10**80)
    for tilt in (eps, -eps):
        lo, hi, witness = _sample_peak(
            Q(0), Q(1), lambda j: 9+tilt-24*j+16*j*j, 0)
        if tilt > 0:
            assert lo == hi == 1+tilt and witness == 1
        else:
            assert hi >= 1+tilt/4 > 1+tilt

    # The endpoint ties a non-dyadic peak at 2/7 before tilting.
    # Reflect the displacement interval to exercise both signs of d.
    for sign in (-1, 1):
        l, r = sorted((Q(0), Q(sign)))
        for tilt in (-eps, Q(0), eps):
            lo, hi, move = _sample_peak(
                l, r, lambda j: sign*(32+tilt-77*sign*j+49*j*j), 0)
            if tilt < 0:
                assert hi >= lo >= 4+2*tilt/7 > 4+tilt
                assert 0 < Q(2, 7)-sign*move < eps/70
                assert hi-lo < eps**36
                j = sign*move
                assert lo == j*(32+tilt-77*j+49*j*j)
            else:
                assert lo == hi == 4+tilt and move == sign

    # Even at depth zero resolve the gain above a nearly collapsed vertex.
    for v in (Q(1, 10**40), Q(1, 10**100)):
        for E in (v, 7*v*v, v**3):
            for sign in (-1, 1):
                l, r = sorted((Q(0), Q(sign)))
                lo, hi, move = _sample_peak(
                    l, r, lambda x: sign*(E-(sign*x-v)**2), 0)
                j = sign*move
                assert v < j < 1 and lo == j*(E-(j-v)**2)
                D = 2**192-1
                M = (4*D+2)**2-1
                N = 3+(M-3)*M**2
                assert (hi-lo)*16*2**192*D**3*(M*N)**4 <= lo-v*E
                H = 27*hi-16*v**3-18*v*(E-v*v)
                assert H > 0 and H**2 >= 4*(v*v+3*E)**3

    # Known stationary offset 1/4. Include exact and clipped starts,
    # and test the sharp budget (zero slack) through four renewals.
    v, e, t = Q(1, 4), Q(5, 16), Q(1, 8)
    r = e-2*v*t-3*t*t
    for p in (Q(1, 4), Q(17, 64), t+r/(2*(v+3*t))):
        z = 2*v*p+3*p*p-e
        M = (4*(v+3*p)**2-3*z)/(3*z) if z else Q(3)
        path = list(_vertex_path(v, e, t, r, p, M, Q(1), 4))
        assert len(path) == 5 and path[0][0] == p
        for q, w, A in path:
            gap = Q(1, 8)-(v+q)*(e-q*q)
            assert Q(1, 4) <= q <= p and 0 <= 4*(v+2*q)*gap <= w*w
            assert A*A*4*(v+2*t)*gap <= r*r

        for n, (_, _, factor) in enumerate(path):
            assert factor >= max(9**n, (M-2)**(3**n-1))
        for bits in (0, 1, 6, 7, 18, 24):
            n = vertex_rounds(M, bits)
            assert path[n][2]**2 >= 1 << bits

    # Check the predicted depth against actual deficits, including a
    # nonstationary trajectory with the weakest admissible M.
    for budget in (Q(3), Q(7, 2), Q(4), Q(10)):
        n = vertex_rounds(budget, 24)
        p = Q(17, 64)
        path = list(_vertex_path(v, e, t, r, p, budget, Q(2), n))
        assert path[-1][1]**2 * (1 << 24) <= path[0][1]**2
        assert path[-1][2]**2 >= 4 << 24

    # An exact stationary point and a Newton overshoot only visible
    # within a few hundred decimal places of the clipping threshold.
    v, E = Q(1, 4), Q(5, 16)
    assert _sample_peak(Q(0), Q(1), lambda j: E-(j-v)**2, 0) == (
        Q(1, 8), Q(1, 8), Q(1, 2))
    v = Q(1, 3)
    E = (1-v)*(3-v)-Q(1, 10**300)
    t, r = _relative_trial(v, E, 64)
    assert t < 1-v < t+r/(2*(v+3*t))
    lo, hi, move = _sample_peak(Q(0), Q(1), lambda j: E-(j-v)**2, 0)
    assert lo == move*(E-(move-v)**2) and 0 < hi-lo < Q(1, 10**1800)

    # Check the cap independently against the depressed cubic height.
    for v in (Q(1, 9), Q(2, 3), Q(99, 100)):
        threshold = (1-v)*(3-v)
        # Just below the threshold the Newton trial crosses the far end.
        for E in (Q(1, 10**20), Q(1, 10), Q(1), Q(100),
                  threshold-eps, threshold, threshold+eps):
            for sign in (-1, 1):
                l, r = sorted((Q(0), Q(sign)))
                lo, hi, move = _sample_peak(
                    l, r, lambda x: sign*(E-(sign*x-v)**2), 0)
                j = sign*move
                assert 0 <= j <= 1 and lo == j*(E-(j-v)**2)
                if E >= threshold:
                    assert lo == hi == E-(1-v)**2
                else:
                    D = v*v+3*E
                    H = 27*hi-16*v**3-18*v*(E-v*v)
                    assert H > 0 and H**2 >= 4*D**3

    for i, (angle, _) in enumerate(GRID[:-1]):
        _, lo, hi = switching_contact(i, refine=False)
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
        _, base_lo, base_hi = switching_contact(i, price=a, refine=False)
        s, lo, hi, (l, r) = contact_interval(i, price=a)
        _, fine_lo, fine_hi, (u, v) = contact_interval(i, price=a, bits=88)
        assert l <= u <= v <= r and r-l < Q(1, 10**50)
        assert 0 < base_lo <= lo <= fine_lo <= fine_hi <= hi <= base_hi
        assert hi-lo < hi/10**37
        assert (hi-lo)*10**16 < base_hi-base_lo
        assert switching_contact(i, price=3*a, scale=3) == (s, 3*lo, 3*hi)
        assert switching_contact(i, price=10) == (1, 0, 0)
        print(angle, float(lo), float((hi-lo)/hi))
