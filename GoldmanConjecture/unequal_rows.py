"""Exact anisotropic reciprocal-root tests using a common integer scale."""
from itertools import combinations_with_replacement
from two_pole import bound


def symmetric(xs, n):
    e, h = ([1]+[0]*n for _ in range(2))
    for x in xs:
        for j in range(n, 0, -1):
            e[j] += x*e[j-1]
        for j in range(1, n+1):
            h[j] += x*h[j-1]
    return e, h


def cutoffs(xs, scale, p, width=None):
    if width is None:
        width = p
    gap = 2*p*scale-sum(xs)
    drift = scale-max(xs, default=0)
    stops = [1]*width
    if p >= 2 and gap > 0:
        # The first successful ratio stays successful. The next
        # column can only move that boundary to the left.
        hi = max(1, ((2*p-1)*scale+gap-1)//gap)
        for r in range(1, width):
            correction = r*(2*p+1-2*r)*scale
            lo = 1
            while lo < hi:
                a = (lo+hi)//2
                loss = (2*p-1)*scale-(a+r+1)*(gap+(a-1)*drift)
                if loss*(2*p+a+1-r) > correction:
                    lo = a+1
                else:
                    hi = a
            stops[r] = hi
            if hi == 1:
                break
    return stops


def first_violation(xs, scale, p):
    xs = tuple(xs)
    if p < 1 or scale <= 0 or any(x < 0 or x > scale for x in xs):
        raise ValueError("expected p >= 1 and radii in [0, scale]")
    xs = [x for x in xs if x]
    width = min(p, len(xs))
    e, _ = symmetric(xs, width)
    for r in range(width):
        rhs = scale**(r+1)*bound(p, p-r, p+1)
        if e[r+1] > rhs:
            return p-r, p+1, e[r+1], rhs
    stops = cutoffs(xs, scale, p, width)
    active = [r for r in range(1, width) if stops[r] > 1]
    if not active:
        return None
    # A cell (a,r) needs the preceding column only through a+1.
    ends = stops.copy()
    for r in reversed(active):
        ends[r-1] = max(ends[r-1], ends[r]+1)
    _, h = symmetric(xs, ends[0])
    column = h
    for r in active:
        column = [0]+[e[r]*h[a]-column[a+1] for a in range(1, ends[r]+1)]
        for a in range(2, stops[r]+1):
            rhs = scale**(a+r)*bound(p, p-r, p+a)
            if column[a] > rhs:
                return p-r, p+a, column[a], rhs
    return None


def admissible(xs, scale, p):
    return first_violation(xs, scale, p) is None


def radial_exact(xs, scale, p):
    """Return (numerator, denominator, degree, k, n) for the limiting root."""
    xs = tuple(xs)
    if p < 1 or scale <= 0 or any(x < 0 or x > scale for x in xs):
        raise ValueError("expected p >= 1 and radii in [0, scale]")
    return _radial(scale, p, sum(x > 0 for x in xs), sum(xs), max(xs, default=0), lambda n: symmetric(xs, n))


def grouped_endpoint(groups, scale, p):
    """Exact radial endpoint from (radius, multiplicity) pairs via logarithmic derivatives."""
    groups = list(groups)
    if scale <= 0 or p < 1 or any(not 0 <= x <= scale or d < 0 or not isinstance(d, int)
                                  for x, d in groups):
        raise ValueError("invalid radius or multiplicity")
    counts = {}
    for x, d in groups:
        if x and d:
            counts[x] = counts.get(x, 0)+d
    # Homogeneity lets us remove the common integer scale before
    # constructing the logarithmic derivative polynomials.
    from math import gcd
    common = gcd(scale, *counts)
    if common > 1 and counts:
        reduced = [(x//common, d) for x, d in counts.items()]
        result = grouped_endpoint(reduced, scale//common, p)
        a, b, degree, k, n = result
        if k is None:
            return result
        factor = common**degree
        return a*factor, b*factor, degree, k, n
    groups = list(counts.items())
    if len(groups) == 1:
        x, d = groups[0]
        return uniform_endpoint(d, p, x, scale)

    # D(z) H'(z) = N(z) H(z), with N/D = sum d*x/(1-x*z).
    # E(z) obeys the analogous equation with D(-z), N(-z).
    denominator, numerator = [1], []
    for x, d in groups:
        numerator = [a-x*b+d*x*c for a, b, c in
                     zip(numerator+[0], [0]+numerator, denominator)]
        denominator = [a-x*b for a, b in zip(denominator+[0], [0]+denominator)]

    e, h = [1], [1]

    def coefficients(n):
        for j in range(len(h), n+1):
            a = b = 0
            for i in range(min(j, len(numerator))):
                k = j-1-i
                weight = numerator[i]+k*denominator[i+1]
                a += (-weight if i % 2 else weight)*e[k]
                b += (numerator[i]-k*denominator[i+1])*h[k]
            assert a % j == b % j == 0
            e.append(a//j)
            h.append(b//j)
        return e, h

    return _radial(scale, p, sum(d for _, d in groups), sum(x*d for x, d in groups),
                   max((x for x, d in groups), default=0), coefficients)


def _radial(scale, p, support, total, peak, coefficients):
    best = (1, 1, 1, None, None)

    def restrict(k, n, hook):
        nonlocal best
        degree = n-k
        rhs = scale**degree*bound(p, k, n)
        num, den, power, _, _ = best
        if rhs**power*den**degree < hook**power*num**degree:
            best = rhs, hook, degree, k, n

    # A hook of leg length r needs r+1 distinct positive indices.
    width = min(p, support)
    if not width:
        return best
    e, h = coefficients(width)
    for r in range(width):
        restrict(p-r, p+1, e[r+1])
    for r in range(1, width):
        k, a = p-r, 1
        while True:
            n = p+a
            num, den, power, _, _ = best
            left = (total+(a-1)*peak)*bound(p, k, n)
            right = a*scale*bound(p, k, n+1)
            if left**power*num <= right**power*den:
                break
            a += 1
            if a+r >= len(h):
                _, h = coefficients(2*(a+r))
            hook = sum((-1)**(r-j)*e[j]*h[a+r-j] for j in range(r+1))
            restrict(k, p+a, hook)
    return best


def equal_endpoint(d, p):
    """Exact radius from the k=1, n=p+1 row alone."""
    from math import comb
    if d < 0 or p < 1:
        raise ValueError("expected d >= 0, p >= 1")
    hook = comb(d, p)
    rhs = bound(p, 1, p+1)
    return (rhs, hook, p, 1, p+1) if hook > rhs else (1, 1, 1, None, None)


def uniform_endpoint(d, p, value, scale):
    """Equal nonzero inputs with arbitrary common scale and implicit zeros."""
    if not 0 <= value <= scale or scale <= 0:
        raise ValueError("invalid common radius")
    rhs, hook, _, k, n = equal_endpoint(d, p)
    if k is None or value == 0:
        return 1, 1, 1, None, None
    a, b = rhs*scale**p, hook*value**p
    return (a, b, p, k, n) if a < b else (1, 1, 1, None, None)


def equal_by_growth(d, p):
    """Exact common radius with d unit inputs, without expanding the list."""
    from math import comb
    if d < 0 or p < 1:
        raise ValueError("expected d >= 0, p >= 1")
    best = (1, 1, 1, None, None)
    for r in range(min(d, p)):
        a = 1
        while True:
            k, n = p-r, p+a
            degree = a+r
            hook = comb(degree-1, r)*comb(d+a-1, degree)
            rhs = bound(p, k, n)
            num, den, power, _, _ = best
            if rhs**power*den**degree < hook**power*num**degree:
                best = rhs, hook, degree, k, n
                num, den, power = best[:3]
            divisor = 2*p+a+1-r
            if ((d+a)*divisor)**power*num <= ((2*p+a)*divisor-r)**power*den:
                break
            a += 1
    return best


def hook_weights(xs, r):
    """Compute x_i e_r(x_{i+1},...) in a single backward pass."""
    elementary = [1]+[0]*r
    weights = [0]*len(xs)
    for i in reversed(range(len(xs))):
        weights[i] = xs[i]*elementary[r]
        for j in range(min(r, len(xs)-i), 0, -1):
            elementary[j] += xs[i]*elementary[j-1]
    return weights


def verify_endpoint(xs, scale, p, result):
    """Check the fixed candidate using positive suffix sums and ratio tests."""
    num, den, power, col, row = result
    xs = tuple(xs)
    if p < 1 or scale <= 0 or any(x < 0 or x > scale for x in xs):
        return False
    if not (0 < num <= den and power > 0):
        return False
    active = num == den and col is None and row is None
    total, peak = sum(xs), max(xs, default=0)
    # First check S <= 2p, with strict gap when p >= 2.
    mass = total**power*num
    limit = (2*p*scale)**power*den
    if mass > limit or (p >= 2 and mass == limit):
        return False
    # A nonzero first-column product needs r+1 positive variables.
    # Zero hooks cannot witness equality against the positive bound.
    xs = [x for x in xs if x]
    for k in range(max(1, p-len(xs)+1), p+1):
        r, a = p-k, 1
        weights = hook_weights(xs, r)
        suffix = [1]*len(xs)
        while True:
            n = p+a
            hook = sum(w*h for w, h in zip(weights, suffix))
            lhs = hook**power*num**(n-k)
            rhs = (scale**(n-k)*bound(p, k, n))**power*den**(n-k)
            if lhs > rhs:
                return False
            if (k, n) == (col, row) and lhs == rhs:
                active = True
            growth = (total+(a-1)*peak)*bound(p, k, n)
            target = a*scale*bound(p, k, n+1)
            if not r or growth**power*num <= target**power*den:
                break
            running = 0
            for i in reversed(range(len(xs))):
                running += xs[i]*suffix[i]
                suffix[i] = running
            a += 1
    return active


def grouped_interval(groups, scale, p, bits):
    """Return the bracket and limiting row."""
    lo, hi, witness = grouped_witness(groups, scale, p, bits)
    return lo, hi, None if witness is None else witness[:2]


def grouped_witness(groups, scale, p, bits):
    """Dyadic endpoints and the limiting row, without expanding multiplicities."""
    if bits < 0:
        raise ValueError("negative precision")
    return _endpoint_witness(grouped_endpoint(groups, scale, p), bits)


def grouped_refinements(groups, scale, p, precisions):
    """One exact endpoint and one root extraction for all requested precisions."""
    precisions = list(precisions)
    if any(i < 0 for i in precisions):
        raise ValueError("negative precision")
    endpoint = grouped_endpoint(groups, scale, p)
    top = max(precisions, default=0)
    lo, _, witness = _endpoint_witness(endpoint, top)
    row = None if witness is None else witness[:2]
    brackets = []
    for bits in precisions:
        # floor(floor(x)/2^j) = floor(x/2^j), including exact dyadic roots.
        left = lo >> (top-bits)
        brackets.append((bits, (left, left+int(row is not None), row)))
    return endpoint, brackets


def mixed_grids(endpoint, units):
    """One root extraction for any finite collection of integer grids."""
    units = list(units)
    if any(not isinstance(u, int) or u < 1 for u in units):
        raise ValueError("positive integer denominators required")
    if not units:
        return []
    a, b, degree, k, n = endpoint
    if k is None:
        return [(u, u, None) for u in units]
    top = max(units)
    floor, _, _ = grid_witness(endpoint, top)
    results = []
    for u in units:
        # Scaling [floor, floor+1) by u/top crosses at most one integer.
        lo = floor*u//top
        rhs = a*u**degree
        lhs = b*(lo+1)**degree
        if lhs <= rhs:
            lo += 1
            lhs = b*(lo+1)**degree
        assert b*lo**degree <= rhs < lhs
        results.append((lo, lo+1, (k, n, lhs, rhs)))
    return results


def grid_floors(endpoint, units):
    """Compute just the lower indices, testing powers only at ambiguous boundaries."""
    units = list(units)
    if any(not isinstance(u, int) or u < 1 for u in units):
        raise ValueError("positive integer denominators required")
    if not units:
        return []
    a, b, degree, k, _ = endpoint
    if k is None:
        return units
    if degree == 1:
        return [a*u//b for u in units]
    from math import gcd
    top = max(units)
    floor, _, _ = grid_witness(endpoint, top)
    result = []
    decisions = {}
    for u in units:
        lo, rem = divmod(floor*u, top)
        # Different grids can cross the same rational boundary.
        if rem+u > top:
            g = gcd(lo+1, u)
            key = num, den = (lo+1)//g, u//g
            if key not in decisions:
                decisions[key] = b*num**degree <= a*den**degree
            lo += int(decisions[key])
        result.append(lo)
    return result


def separation_scale(units):
    """Reciprocal of the smallest positive gap in the union of the grids."""
    return separation_pair(units)[0]


def separation_pair(units):
    """Return the maximum pairwise lcm together with attaining denominators."""
    from math import gcd, lcm
    values = sorted(set(units), reverse=True)
    if not values or any(not isinstance(u, int) or u < 1 for u in values):
        raise ValueError("expected nonempty positive integer denominators")
    best = values[0]
    pair = (best, best)
    # Every remaining pair shares the suffix gcd. For a fixed u the
    # stronger bound gcd(u, suffix[j]) divides gcd(u, values[k]) for k >= j.
    suffix = values.copy()
    for i in range(len(values)-2, -1, -1):
        suffix[i] = gcd(values[i], suffix[i+1])
    for i, u in enumerate(values):
        if i+1 == len(values) or u*values[i+1] <= best*suffix[i]:
            break
        for j in range(i+1, len(values)):
            v = values[j]
            if u*v <= best*gcd(u, suffix[j]):
                break
            candidate = lcm(u, v)
            if candidate > best:
                best, pair = candidate, (u, v)
    return best, pair


def closest_grid_pair(units):
    """Return two grid points attaining the minimum positive distance."""
    from math import gcd
    scale, (u, v) = separation_pair(units)
    g = gcd(u, v)
    # i*v - j*u = g. Choose the positive representative for i.
    i = pow(v//g, -1, u//g) or u//g
    j = (i*v-g)//u
    assert 0 < i <= u and 0 <= j < v and (i*v-j*u)*scale == u*v
    return (j, v), (i, u)


def separated_floors(endpoint, units):
    """One root extraction and at most one additional exact power comparison."""
    units = list(units)
    if any(not isinstance(u, int) or u < 1 for u in units):
        raise ValueError("positive integer denominators required")
    if not units or endpoint[3] is None:
        return units
    a, b, degree, _, _ = endpoint
    # A rational endpoint requires no pairwise separation search.
    if degree == 1:
        return [a*u//b for u in units]
    scale = separation_scale(units)
    floor, _, _ = grid_witness(endpoint, scale)
    crossing = None
    result = []
    for u in units:
        lo, rem = divmod(floor*u, scale)
        if rem+u > scale:
            if crossing is None:
                from math import gcd
                common = gcd(lo+1, u)
                num, den = (lo+1)//common, u//common
                crossing = (num, den, b*num**degree <= a*den**degree)
            num, den, take = crossing
            assert num*u == den*(lo+1)
            lo += int(take)
        result.append(lo)
    return result


def _endpoint_witness(endpoint, bits):
    return grid_witness(endpoint, 1 << bits)


def _legendre_tilts(n, degree_limit=9):
    """Return exact moment ratios for density (2n+1)L_n² on uniform [-1,1]."""
    from fractions import Fraction as Q
    from math import factorial

    # Apply x L_n = ((n+1)L_(n+1) + n L_(n-1))/(2n+1) twice.
    # Orthogonality gives the second and fourth moments as squared norms.
    up, down = Q(n+1, 2*n+1), Q(n, 2*n+1)
    mean = up*Q(n+1, 2*n+3) + down*Q(n, 2*n-1)
    upper = up*Q(n+2, 2*n+3)
    lower = down*Q(n-1, 2*n-1)
    fourth = (mean**2 + upper**2*Q(2*n+1, 2*n+5)
              + lower**2*Q(2*n+1, 2*n-3))
    # Multiply x² L_n by x once more and square the orthogonal norm.
    cube = {}
    for k, c in ((n+2, upper), (n, mean), (n-2, lower)):
        for j, weight in ((k+1, k+1), (k-1, k)):
            if weight:
                cube[j] = cube.get(j, 0) + c*Q(weight, 2*k+1)
    sixth = sum(c*c*Q(2*n+1, 2*j+1) for j, c in cube.items())
    variance = sixth/mean - (fourth/mean)**2
    complement = (fourth-sixth)/(1-mean) - ((mean-fourth)/(1-mean))**2
    # The fourth multiplication supplies the third moment of each tilt.
    quartic = {}
    for k, c in cube.items():
        for j, weight in ((k+1, k+1), (k-1, k)):
            quartic[j] = quartic.get(j, 0) + c*Q(weight, 2*k+1)
    eighth = sum(c*c*Q(2*n+1, 2*j+1) for j, c in quartic.items())

    def residual_mean(m, second, third):
        return (third - 2*m*second + m**3)/(second-m*m)

    low_center = residual_mean(fourth/mean, sixth/mean, eighth/mean)
    high_center = residual_mean((mean-fourth)/(1-mean), (fourth-sixth)/(1-mean),
                                (sixth-eighth)/(1-mean))
    moments = [Q(1), mean, fourth, sixth, eighth]
    row = quartic
    # The tilted norm of q^d needs original moments through q^(2d+1).
    # Multiplication by q for the diagonal requires one more moment.
    if degree_limit < 2:
        raise ValueError("compression degree must be at least two")
    for _ in range(2*degree_limit-2):
        nxt = {}
        for k, c in row.items():
            for j, weight in ((k+1, k+1), (k-1, k)):
                if weight:
                    nxt[j] = nxt.get(j, 0) + c*Q(weight, 2*k+1)
        row = nxt
        moments.append(sum(c*c*Q(2*n+1, 2*j+1) for j, c in row.items()))

    def jacobi_tail(mu, center, var):
        # Monic orthogonal polynomials for the tilted law. The ratio
        # of consecutive squared norms is the squared coupling.
        prev = [-mu[1], Q(1)]
        poly = [center*mu[1]-var, -center-mu[1], Q(1)]
        result = []
        for degree in range(2, degree_limit+1):
            def norm(k):
                return sum(a*b*mu[i+j+k] for i, a in enumerate(poly)
                           for j, b in enumerate(poly))
            size = norm(0)
            coupling, diagonal = size/var, norm(1)/size
            result.append((coupling.as_integer_ratio(), diagonal.as_integer_ratio()))
            if degree < degree_limit:
                prev, poly = poly, [a-diagonal*b-coupling*c for a,b,c in
                        zip([0]+poly, poly+[0], prev+[0,0])]
                var = size
        return tuple(result)

    lower = jacobi_tail([x/mean for x in moments[1:]], low_center, variance)
    upper = jacobi_tail([(a-b)/(1-mean) for a,b in zip(moments,moments[1:])],
                        high_center, complement)
    return (factorial(n), *mean.as_integer_ratio(),
            *(fourth/mean).as_integer_ratio(),
            *((mean-fourth)/(1-mean)).as_integer_ratio(),
            *variance.as_integer_ratio(), *complement.as_integer_ratio(),
            *low_center.as_integer_ratio(), *high_center.as_integer_ratio(),
            lower, upper)


_TILTS = {n: _legendre_tilts(n) for n in range(2, 25, 2)}


def _log_polynomials(n, *, lower=False):
    """Integer coefficients for the degree n atanh bounds."""
    from fractions import Fraction
    from math import lcm

    if n < 1:
        raise ValueError("positive approximation order required")
    # Orthogonal for q^(-1/2)*(1-q) on [0,1]. Integrating the
    # Rodrigues derivative of q^(n-1/2)*(1-q)^(n+1) by parts
    # gives orthogonality. The shifted Jacobi equation gives
    # q(1-q)P''+(1/2-5q/2)P'+n(n+3/2)P=0.
    # For the lower bound omit (1-q) from the weight. The
    # Rodrigues exponent n+1 becomes n and 3/2 becomes 1/2.
    shift = 1 if lower else 3
    poly = [Fraction(1)]
    for k in range(n):
        poly.append(-poly[-1]*(n-k)*(2*n+2*k+shift)/((k+1)*(2*k+1)))
    den = poly[::-1]
    coeff = den if lower else [a-b for a, b in zip(den+[0], [0]+den)]
    num = [sum(c/(2*(i-j)+1) for j, c in enumerate(coeff[:i+1]))
           for i in range(n+1)]
    unit = lcm(*(x.denominator for x in den+num))
    if den[0] < 0:
        unit = -unit
    return tuple(int(x*unit) for x in den), tuple(int(x*unit) for x in num)


def _log_pair(n):
    """Certify the exact gap C*y^(2n)/((1-y)*D_hi*D_lo)."""
    hi, top = _log_polynomials(n)
    lo, bottom = _log_polynomials(n, lower=True)
    # Both ratios match the series through degree 2n-1. After
    # clearing denominators, bottom[n]=0 leaves degree at most 2n.
    # Check cancellation in integers, including the sign of the gap.
    assert bottom[-1] == 0
    gap = [0]*(2*n+2)
    for i, (a, b) in enumerate(zip(hi, top, strict=True)):
        for j, (c, d) in enumerate(zip(lo, bottom, strict=True)):
            gap[i+j] += b*c-a*d
            gap[i+j+1] += a*d
    assert not any(gap[:2*n]) and gap[2*n] > 0 and gap[-1] == 0
    # Directly compare d/dx of x*N(y)/D(y) with 1/(1-y), y=x^2.
    # Clear by (1-y)*lo^2 below and (1-y)^2*hi^2 above.
    # Each signed error is a monomial, so integration from zero
    # proves the bounds on [0,1) without a quadrature assumption.
    for lower, den, num in ((True, lo, bottom), (False, hi, top)):
        error = [0]*(2*n+2)
        for i, a in enumerate(num):
            for j, b in enumerate(den):
                term = ((1+2*(i-j))*a-den[i])*b
                error[i+j] += term
                error[i+j+1] -= term
                if lower:
                    error[i+j+1] -= den[i]*b
                else:
                    error[i+j+1] += 2*a*b
        if lower:
            assert error[2*n] < 0
        else:
            assert error[2*n+1] > 0
        assert sum(x != 0 for x in error) == 1

    # Compare adjacent orders by cross multiplication. The lower
    # increment has numerator C*y^(2n-2). The upper decrement has
    # numerator C*y^(2n-1) after cancelling the common 1-y factor
    # from the two denominators. Positive C gives strict nesting
    # for every 0 < y < 1, independently of the evaluation grid.
    if n > 1:
        for lower, den, num in ((True, lo, bottom), (False, hi, top)):
            prev_den, prev_num = _log_polynomials(n-1, lower=lower)
            delta = [0]*(2*n)
            for i, (a, b) in enumerate(zip(den, num, strict=True)):
                for j, (c, d) in enumerate(zip(prev_den, prev_num, strict=True)):
                    delta[i+j] += b*c-a*d
            degree = 2*n-2 if lower else 2*n-1
            assert (delta[degree] > 0 if lower else delta[degree] < 0)
            assert sum(x != 0 for x in delta) == 1

    # Certify positivity throughout 0 <= y <= 1 by expanding at
    # the opposite endpoint. In particular the exact gap increases
    # with y, since both denominators decrease as y increases.
    from math import comb

    def complement(poly):
        result = tuple((-1)**k*sum(comb(j,k)*poly[j] for j in range(k,n+1))
                       for k in range(n+1))
        assert result[0] > 0 and min(result) >= 0
        return result

    return tuple(map(complement, (hi, top, lo, bottom))) + (gap[2*n],)


_LOG_DEN, _LOG_NUM, _LOG_LOW_DEN, _LOG_LOW_NUM, _LOG_GAP = _log_pair(8)


def grid_witness(endpoint, unit):
    """Bracket an exact endpoint on the grid of spacing 1/unit."""
    if not isinstance(unit, int) or unit < 1:
        raise ValueError("positive integer denominator required")
    a, b, degree, k, n = endpoint
    if k is None:
        return unit, unit, None
    if not isinstance(degree, int) or degree < 1:
        raise ValueError("positive integer root degree required")
    power = unit**degree
    rhs = a*power

    def bracket(lo):
        lhs = b*(lo+1)**degree
        assert b*lo**degree <= rhs < lhs
        return lo, lo+1, (k, n, lhs, rhs)

    # For x=(a/b)^(1/d), (1-x^d)/(1+x^d) <= d*(1-x)/(1+x)
    # by iterating (1-uv)/(1+uv) = (s+t)/(1+st), where
    # s=(1-u)/(1+u), t=(1-v)/(1+v). Solve for an upper bound on x.
    # Bernoulli applied to 1/x supplies the lower bound.
    if 0 < a < b:
        total = degree*(a+b)
        gap = b-a
        upper = unit*(total-gap)//(total+gap)
        if degree == 1:
            return bracket(upper)
        # AM-GM gives sqrt(b/a) <= (a+b)/(4a) + b/(a+b).
        # Bernoulli with exponent d/2 >= 1 gives
        # sqrt(b/a) >= 1 + (d/2)*(1/x - 1).
        # One further arithmetic-harmonic mean step improves the
        # upper estimate on sqrt(b/a) from p/q to (a*p²+b*q²)/(2apq).
        p, q = (a+b)**2 + 4*a*b, 4*a*(a+b)
        scale = degree*a*p*q
        lower = unit*scale//(scale + a*(p-q)**2 + gap*q*q)
        if upper-lower > 1:
            # Round sqrt(b/a) upward on a finer grid. Bernoulli
            # then gives a second lower bound, useful when a/b is small.
            from math import gcd, isqrt
            # Keep a second grid digit through the nested radicals.
            precision = unit*unit
            ceil_root = 1 + isqrt((b*precision*precision-1)//a)
            # For each dyadic h <= degree, ceil_root/precision majorizes
            # (b/a)^(1/h). Bernoulli with exponent degree/h bounds 1/x.
            # Also round x^(degree/h) upward. Its tangent at 1
            # gives 1 + (degree/h)*(x-1) <= direct/precision.
            direct = 1 + isqrt((a*precision*precision-1)//b)
            direct_floor = isqrt(a*precision**2//b)
            inverse_floor = isqrt(b*precision**2//a)
            h = 2
            while True:
                # Intersect the two radical enclosures before taking
                # another square root. Their scaled product is exactly
                # precision², so each endpoint also bounds its reciprocal.
                square = precision**2
                direct_floor = max(direct_floor, square//ceil_root)
                inverse_floor = max(inverse_floor, square//direct)
                direct = min(direct, 1 + (square-1)//inverse_floor)
                if direct_floor:
                    ceil_root = min(ceil_root, 1 + (square-1)//direct_floor)
                # tanh(t)/t decreases for t > 0. Taking t=-log(x)/2
                # gives (1-x)/(1+x) >= h/degree * (1-direct/precision)/(1+direct/precision).
                scale = degree*(precision+direct)
                delta = h*(precision-direct)
                upper = min(upper, unit*(scale-delta)//(scale+delta))
                # Reduce degree/h = e/f. Raising the rounded radicals
                # to f bounds x^e and its reciprocal even when h does
                # not divide the degree. Here f <= e.
                common = gcd(degree, h)
                e, f = degree//common, h//common
                if e <= 8:
                    scale = precision**f
                    power_grid = unit**e
                    # Nested ceilings can overestimate by more than one unit.
                    # m² >= P ceil(P y) need not follow from m² >= P² y.
                    # Track the lower radicals independently.
                    if ((lower+1)**e * ceil_root**f <= power_grid * scale
                            or (lower+1)**e * scale <= power_grid * direct_floor**f):
                        lower += 1
                    if (upper**e * scale > power_grid * direct**f
                            or upper**e * inverse_floor**f > power_grid * scale):
                        upper -= 1
                if upper-lower <= 1:
                    break
                # Bound -log(x) by evaluating the certified order-eight
                # pair at the two outward-rounded radicals. Evaluate at
                # 1-t² to keep every Horner coefficient nonnegative.
                # Compare the two radical intervals before rounding
                # reciprocals. Keep the tighter endpoint as a fraction.
                def log_ratio(a, b, numerator, denominator):
                    common = gcd(a, b)
                    a, b = a//common, b//common
                    delta = b-a
                    total = a+b
                    gap = 4*a*b
                    square = total**2

                    def evaluate(poly):
                        acc, scale = poly[-1], 1
                        for coefficient in reversed(poly[:-1]):
                            scale *= square
                            acc = acc*gap + coefficient*scale
                        return acc

                    num = h*delta*evaluate(numerator)
                    den = degree*total*evaluate(denominator)
                    return num, den, square, gap

                # min(direct/P, P/inverse_floor) bounds x^(degree/h)
                # above and hence yields a lower bound on -log(x)/2.
                high = ((direct, precision) if direct*inverse_floor <= precision**2
                        else (precision, inverse_floor))
                num, den, _, _ = log_ratio(*high, _LOG_LOW_NUM, _LOG_LOW_DEN)
                base = 6*den**3
                cubic = base+num*(6*den**2+num*(3*den+num))
                upper = min(upper, unit*base**2//cubic**2)
                lower = max(lower, unit*precision*degree//(precision*degree+h*(ceil_root-precision)))
                if upper-lower <= 1:
                    break
                # 2*(1-x)/(1+x) <= -log(x) by tanh(t) <= t.
                # max(direct_floor/P, P/ceil_root) bounds the radical
                # below. Restore the extra 1-t² in the upper denominator.
                low = ((direct_floor, precision) if direct_floor*ceil_root >= precision**2
                       else (precision, ceil_root))
                loss, denom, square, gap = log_ratio(*low, _LOG_NUM, _LOG_DEN)
                loss *= 2*square
                denom *= gap
                lower = max(lower, unit*(2*denom-loss)//(2*denom+loss))
                if upper-lower <= 1:
                    break
                # With U=loss/denom >= -log(x), Taylor at zero gives
                # exp(-U/2) >= 1-U/2+U^2/8-U^3/48. Clip before squaring.
                half_den = 2*denom
                common = 6*half_den**3
                value = common-loss*(6*half_den**2-loss*(3*half_den-loss))
                lower = max(lower, unit*max(0, value)**2//common**2)
                # P(-t)/P(t) <= exp(-t) for t >= 0, where
                # P(t)=120+60t+12t^2+t^3. The derivative of
                # exp(t)*P(-t)/P(t) is -exp(t)*t^6/P(t)^2.
                even = 120*denom**3 + 12*denom*loss**2
                odd = 60*denom**2*loss + loss**3
                lower = max(lower, unit*(even-odd)//(even+odd))
                # Halving U improves the odd lower estimate after
                # squaring. Clip negative values before squaring.
                even_half = 960*denom**3 + 24*denom*loss**2
                odd_half = 240*denom**2*loss + loss**3
                lower = max(lower, unit*max(0, even_half-odd_half)**2//(even_half+odd_half)**2)
                if upper-lower <= 1:
                    break
                # The even diagonal approximant bounds exp(-L)
                # above: for P(t)=1680+840t+180t²+20t³+t⁴,
                # (exp(t)*P(-t)/P(t))' = exp(t)*t^8/P(t)^2.
                # num/den represents the half-step.
                t = 2*num
                even = 1680*den**4 + 180*den**2*t**2 + t**4
                odd = 840*den**3*t + 20*den*t**3
                upper = min(upper, unit*(even-odd)//(even+odd))
                # Apply the same positive upper bound at L/2 and
                # square before rounding back to the integer grid.
                even = 1680*den**4 + 180*den**2*num**2 + num**4
                odd = 840*den**3*num + 20*den*num**3
                upper = min(upper, unit*(even-odd)**2//(even+odd)**2)
                if upper-lower > 1:
                    # Reduce both exponents by 2^steps. The cubic
                    # error after squaring decays as 2^(-6*steps).
                    # Round outward at each square to limit integer size.
                    steps = (unit.bit_length()+5)//6 + max(
                        0, loss.bit_length()-denom.bit_length()+1)
                    grid = precision << (steps+2)
                    d = denom << steps
                    even = 120*d**3 + 12*d*loss**2
                    odd = 60*d**2*loss + loss**3
                    lo = grid*max(0, even-odd)//(even+odd)
                    d = den << (steps-1)
                    even = 1680*d**4 + 180*d**2*num**2 + num**4
                    odd = 840*d**3*num + 20*d*num**3
                    hi = (grid*(even-odd)+even+odd-1)//(even+odd)
                    for _ in range(steps):
                        lo = lo*lo//grid
                        hi = (hi*hi+grid-1)//grid
                    lower = max(lower, unit*lo//grid)
                    upper = min(upper, unit*hi//grid)
                if upper-lower <= 1 or 2*h > degree:
                    break
                direct = 1 + isqrt(precision*direct-1)
                ceil_root = 1 + isqrt(precision*ceil_root-1)
                direct_floor = isqrt(precision*direct_floor)
                inverse_floor = isqrt(precision*inverse_floor)
                h *= 2
        if upper == lower:
            return bracket(lower)
        # Even for wider bounds, retain the terminal-cell shortcut.
        if upper == lower+1 or upper >= unit-2:
            edge = b*upper**degree
            if edge <= rhs:
                ceiling = b*power if upper+1 == unit else b*(upper+1)**degree
                return upper, upper+1, (k, n, ceiling, rhs)
            if upper == lower+1 or b*(upper-1)**degree <= rhs:
                return upper-1, upper, (k, n, edge, rhs)
            # Both tested edges are strict upper bounds. Retain this
            # information across the subsequent square-root reductions.
            upper -= 2
            if lower == upper:
                return bracket(lower)
    target = rhs//b
    if degree == 1 or target == 0:
        return bracket(target)
    # Floor roots compose: m^d <= floor(sqrt(t)) iff m^(2d) <= t.
    # Keep the original exponent for the final independent bracket.
    from math import isqrt
    root_degree = degree
    while root_degree % 2 == 0:
        target = isqrt(target)
        root_degree //= 2
    if root_degree == 1:
        return bracket(target)
    # Every positive target below 2^root_degree has integer root one.
    if target.bit_length() <= root_degree:
        return bracket(1)
    # Integer Halley iteration from a strict upper bound. The ratio bound
    # keeps each iterate at least the floor of the real root.
    bits = (target.bit_length()+root_degree-1)//root_degree
    hi = 1 << bits
    # Bisect until the relative uncertainty is at most 1/root_degree.
    # This skips the slow initial Halley phase for high root_degrees.
    lo = hi >> 1
    # Exact square-root reductions preserve the final floor. Intersect
    # the bit-length bracket with the original rational bounds.
    if 0 < a < b:
        lo = max(lo, lower)
        hi = min(hi, upper+1)
    while hi-lo > 1 and root_degree*(hi-lo) > lo:
        mid = (lo+hi)//2
        if mid**root_degree <= target:
            lo = mid
        else:
            hi = mid
    if hi-lo == 1:
        return bracket(lo)
    # Halley upper bound. For x = T^(1/d)/hi <= 1, addition
    # of hyperbolic tangents gives (1-x^d)/(1+x^d) <=
    # d*(1-x)/(1+x). Solve for x and round down on the grid.
    high_power = hi**root_degree
    gap = high_power-target
    if gap <= 0:
        return bracket(hi)
    scale = root_degree*(high_power+target)
    nxt = hi*(scale-gap)//(scale+gap)
    # The harmonic mean of d-1 copies of hi and T/hi^(d-1)
    # bounds the same root from below.
    harmonic = root_degree*hi*target//((root_degree-1)*target + high_power)
    # For z = gap/(P+T), write root/hi = (1-y)/(1+y),
    # y = tanh(atanh(z)/d). Bound tanh(t) <= t and majorize
    # atanh(z) by integrating z/(1-z²x²) on [0,1]. Write
    # (1-z²)/(1-z²x²) = 1-z²*(1-x²)/(1-z²x²).
    # Set y=z², q=x² and B(y)=y^n*P(1/y). The polynomial
    # p=(1-P(q)/P(1/y))/(1-yq) of degree n-1 has residual
    # orthogonal to every trial direction. Completing the square
    # bounds integral (1-q)/(1-yq) below by integral (1-q)*p.
    # Thus atanh(z)/z <= N(y)/((1-y)B(y)). N has degree at most n
    # and is determined by series matching since the squared
    # residual is O(y^(2n)).
    total = high_power + target
    square = total*total
    complement = 4*high_power*target
    def homogeneous(coeffs):
        value = coeffs[-1]
        power = square
        for c in reversed(coeffs[:-1]):
            value = value*complement + c*power
            power *= square
        return value

    num = gap*total*homogeneous(_LOG_NUM)
    den = root_degree*complement*homogeneous(_LOG_DEN)
    assert den > 0
    # At the upper argument t=num/den use the third convergent
    # t*(15+t²)/(15+6t²). It is increasing since the derivative
    # numerator is 225-45t²+6t⁴ > 0. It dominates tanh by the
    # coefficient identity below, and is strictly smaller than t.
    # Write P(t)=t*(15+t²), Q(t)=15+6t². The identity
    # (Q²+P²)P(2t)-2PQ Q(2t) = t⁷(270+8t²) shows that
    # doubling the half-argument approximation reduces the upper
    # bound on tanh. The clipped Cayley transform therefore gives
    # a stronger exponential lower bound after each halving.
    # If P >= Q the doubled argument also has P >= Q by monotonicity.
    w = 4*den
    square_num, square_w = num*num, w*w
    p3 = num*(15*square_w + square_num)
    q3 = w*(15*square_w + 6*square_num)
    log_lower = hi*max(0, q3-p3)**4//(q3+p3)**4
    lo = max(lo, harmonic, log_lower)
    # Use the same residual construction with unweighted dx.
    # Completing the square now minorizes atanh(z)/z directly.
    # The degree n numerator coefficient vanishes by orthogonality,
    # and retaining its zero pads both homogeneous forms equally.
    u = gap*homogeneous(_LOG_LOW_NUM)
    v = root_degree*total*homogeneous(_LOG_LOW_DEN)
    assert v > 0
    # For P(t)=105t+10t³ and Q(t)=105+45t²+t⁴, expansion gives
    # 2PQ Q(2t) - (Q²+P²)P(2t) = t⁹(5950+240t²).
    # Thus 2(P/Q)/(1+(P/Q)²) >= P(2t)/Q(2t). Applying the
    # decreasing Cayley transform shows each halving followed by
    # squaring improves the upper bound. Only evaluate the finest.
    w = 4*v
    u2, w2 = u*u, w*w
    p4 = u*w*(105*w2+10*u2)
    q4 = w2*(105*w2+45*u2)+u2*u2
    assert q4 > p4
    nxt = min(nxt, hi*(q4-p4)**4//(q4+p4)**4)
    assert lo <= nxt
    if nxt == lo:
        return bracket(lo)
    low_power = lo**root_degree
    # Apply the same ratio inequality to lo/T^(1/d).
    # The lower Halley step reuses the low endpoint power.
    excess = target-low_power
    total = root_degree*(target+low_power)
    halley = lo*(total+excess)//(total-excess)
    # Write (lo+t)^d = lo^d + L*t + t²*C(t). All
    # coefficients of C are nonnegative. At span = nxt-lo
    # its value gives a quadratic majorant on the bracket.
    # Invert it for a lower bound using the two known powers.
    # The Halley estimate bounds the integer floor, so
    # floor(root) <= nxt. Use nxt itself for the quadratic
    # majorant when it remains above the real root. A test
    # below the root instead certifies the final cell.
    if nxt < hi:
        high_power = nxt**root_degree
        if high_power <= target:
            return bracket(nxt)
    span = nxt-lo
    linear = root_degree*low_power//lo
    # Every term left after removing the constant and
    # linear terms contains span². Divide it out before
    # forming the discriminant to keep the square root small.
    curvature = (high_power-low_power-linear*span)//(span*span)
    disc = linear*linear + 4*curvature*excess
    lower_step = (isqrt(disc)-linear)//(2*curvature)
    certified = max(halley, lo + lower_step)
    # high_power = nxt^d > target, so nxt-1 is already
    # an upper bound. No additional power test is needed.
    if nxt == certified + 1:
        return bracket(certified)
    # Recenter the lower quadratic at the certified
    # floor bound. For t >= 0, omitted terms in
    # (certified+t)^d are nonnegative. This dominates
    # freezing C at certified-lo in the old coordinates.
    base_power = certified**root_degree if certified > lo else low_power
    linear = root_degree*base_power//certified
    curvature = (root_degree-1)*linear//(2*certified)
    disc = linear*linear + 4*curvature*(target-base_power)
    limit = (isqrt(disc)-linear)//(2*curvature)
    # Repeat the upper Halley inequality at the tighter endpoint.
    # For P = x^d > T, the real decrement is
    # 2x(P-T)/(d(P+T)+(P-T)). It exceeds the tangent decrement
    # x(P-T)/(dP) since (d-1)(P-T) > 0. Rounding up removes
    # at least one integer while preserving the floor.
    candidate = min(nxt-1, certified + limit)
    while candidate > certified:
        power_at = candidate**root_degree
        if power_at <= target:
            return bracket(candidate)
        gap = power_at-target
        # Write d=2m+1, y=(x-root)/(x+root), z=(P-T)/(P+T).
        # Then z=tanh(d atanh y). The bound tanh(m atanh y)
        # <= m*y, followed by doubling and adding one angle, gives
        # z/y <= (d+m^2*y^2)/(1+(m^2+2m)*y^2) for m*y <= 1.
        # This ratio decreases, so substitute y0=z/d <= y.
        # If m*y > 1 the same substituted bound holds because
        # z/y < m and the ratio at 1/m equals m.
        total = power_at+target
        # All following bounds depend only on z = gap/total.
        # Remove shared grid factors before the degree-n recurrence
        # raises them to the nth power in both coordinates.
        from math import gcd
        common = gcd(gap, total)
        gap, total = gap//common, total//common
        m = root_degree//2
        square = (root_degree*total)**2
        correction = (m*gap)**2
        numerator = gap*(square+correction+2*m*gap**2)
        denominator = total*(root_degree*square+correction)
        # Bound atanh(z) using the uniform measure on [-1,1].
        # For s=1/z>1 and Legendre polynomial L_n, set
        # B_n(s)=E[(L_n(s)-L_n(X))/(s-X)]. Orthogonality gives
        # atanh(z)-B_n(s)/L_n(s)=E[L_n(X)^2/(s-X)]/L_n(s)^2 > 0.
        # Indeed the divided difference has degree n-1 in X.
        # B_0=0, B_1=1 and B follows the Legendre recurrence from
        # n=2 since E[L_(n-1)]=0. Scale both by n! gap^n.
        # Consecutive determinants are positive by the recurrence,
        # so depth 24 improves every shallower Legendre bound.
        # Intersect all enclosures with the established integer bracket.
        # Test up to four cells directly, starting at degree two.
        cell_lo, cell_hi = certified, candidate-1
        prev_u, prev_v, u, v = 0, 1, gap, total
        gap2 = gap*gap
        for degree_index in range(2, 25):
            linear_term = (2*degree_index-1)*total
            correction_term = (degree_index-1)**2*gap2
            prev_u, u = u, linear_term*u - correction_term*prev_u
            prev_v, v = v, linear_term*v - correction_term*prev_v
            # Pair X and -X. Under density (2n+1)L_n² write q=X²,
            # y=(gap/total)² and H=1/(1-yq).
            # Use Jensen under the q and (1-q) tilts with means
            # E[q²]/E[q] and E[q-q²]/E[1-q] respectively.
            # H=1+yqH gives the lower bound and (1-y)H=1-y(1-q)H
            # gives the upper bound. Retry only for unresolved cells.
            if degree_index in _TILTS:
                (fact, mn, md, ln, ld, hn, hd, vn, vd, cn, cd,
                 rn, rd, sn, sd, lower_tail, upper_tail) = _TILTS[degree_index]
                mass = (fact*gap**degree_index)**2*gap
                norm = (2*degree_index+1)*md
                diff = total**2-gap2
                # Completing the square bounds E[H] below by the maximum
                # of E[2p-(1-yq)p²] over the polynomial span. Eliminate the last rows
                # of the tridiagonal system with integer arithmetic.
                def trailing(rn, rd, rows):
                    tail, scale = 1, 0
                    for (wn, wd), (zn, zd) in reversed(rows):
                        tail, scale = ((zd*total**2-zn*gap2)*tail - zd*gap2**2*scale,
                                       tail*wn)
                        tail *= wd
                        scale *= zd
                    return (tail*(rd*total**2-rn*gap2)-rd*gap2**2*scale, tail)

                tail, scale = trailing(sn, sd, upper_tail)
                high = cd*(hd*total**2 - hn*gap2)*tail - hd*sd*cn*gap2**2*scale
                assert high > 0
                rem_num = mass*total*(md*high - (md-mn)*hd*cd*gap2*tail)
                rem_den = norm*high*diff*v
                top = u*rem_den + rem_num
                bottom = root_degree*v*rem_den
                # Cancel common moment factors before taking homogeneous
                # powers. At high Legendre degrees use the ninth and
                # eighth convergents to keep the tanh error decreasing.
                divisor = gcd(top, bottom)
                top //= divisor
                bottom //= divisor
                extra = 2 if degree_index >= 18 else 0
                # The fifth convergent is an upper bound. Subtracting
                # it from the third gives 9t^7 over the product of
                # their positive denominators.
                t2, b2 = top**2, bottom**2
                a5 = top*(945*b2*b2 + 105*b2*t2 + t2*t2)
                b5 = bottom*(945*b2*b2 + 420*b2*t2 + 15*t2*t2)
                # Once the fifth convergent is available, the fourth
                # and fifth enclose tanh. At later degrees refine the
                # odd bound two or four times by the same homogeneous recurrence.
                if degree_index >= 10:
                    a4h = top*bottom*(105*b2 + 10*t2)
                    b4h = b2*(105*b2 + 45*t2) + t2*t2
                    for level in range(6, 8 + extra):
                        mult = (2*level-1)*bottom
                        a4h, a5 = a5, mult*a5 + t2*a4h
                        b4h, b5 = b5, mult*b5 + t2*b4h
                lower_cell = candidate*(b5-a5)//(b5+a5)
                # For the q tilt use H = 1+yqH.
                tail, scale = trailing(rn, rd, lower_tail)
                low = vd*(ld*total**2 - ln*gap2)*tail - ld*rd*vn*gap2**2*scale
                assert low > 0
                low_den = norm*total*low*v
                low_num = u*low_den + mass*(md*low + mn*ld*vd*gap2*tail)
                scaled = root_degree*v*low_den
                # At the lower input the fourth convergent improves
                # on the second by  t^5 / ((3+t²)(105+45t²+t⁴))
                # times 7, by cross multiplication.
                divisor = gcd(low_num, scaled)
                low_num //= divisor
                scaled //= divisor
                z2, s2 = low_num**2, scaled**2
                a4 = low_num*scaled*(105*s2 + 10*z2)
                b4 = s2*(105*s2 + 45*z2) + z2*z2
                if degree_index >= 10:
                    a3l = low_num*(15*s2 + z2)
                    b3l = scaled*(15*s2 + 6*z2)
                    for level in range(5, 7 + extra):
                        mult = (2*level-1)*scaled
                        a3l, a4 = a4, mult*a4 + z2*a3l
                        b3l, b4 = b4, mult*b4 + z2*b3l
                upper_cell = candidate*(b4-a4)//(b4+a4)
                cell_lo = max(cell_lo, lower_cell)
                cell_hi = min(cell_hi, upper_cell)
                assert cell_lo <= cell_hi
                # At most two exact powers settle four consecutive cells.
                if cell_hi - cell_lo <= 3:
                    while cell_lo < cell_hi:
                        mid = (cell_lo + cell_hi + 1) // 2
                        if mid**root_degree <= target:
                            cell_lo = mid
                        else:
                            cell_hi = mid - 1
                    return bracket(cell_lo)
        # The lower cell from the upper atanh enclosure is a certified
        # floor bound too. Carry it into subsequent Halley iterations.
        certified = cell_lo
        assert 0 < u and 0 < v
        v *= root_degree
        # For t=u/v use the even convergents P_n/Q_n of tanh.
        # Both polynomials satisfy A_n=(2n-1)A_(n-1)+t²A_(n-2)
        # starting with (P_0,Q_0)=(0,1), (P_1,Q_1)=(t,1).
        # For Q_n sinh - P_n cosh the coefficient of t^(2k+1)
        # times (2k+1)! is (-1)^n times product(2k-2j, 0<=j<n).
        # Indeed the shifted term multiplies the n-2 product at k-1
        # by (2k+1)2k, leaving the factor 2k+1-(2n-1).
        # Thus every even depth gives a lower bound. Consecutive
        # determinants P_n Q_(n-1)-P_(n-1) Q_n are (-1)^(n-1)t^(2n-1),
        # so the even bounds increase strictly for positive t.
        # Store v^n times each polynomial to avoid rational arithmetic.
        prev_num, prev_den, num, den = 0, 1, u, v
        u2 = u*u
        for depth in range(2, 21):
            factor = (2*depth-1)*v
            prev_num, num = num, factor*num + u2*prev_num
            prev_den, den = den, factor*den + u2*prev_den
            # At even depth the preceding odd convergent bounds tanh(t)
            # from above by the same coefficient identity. Every later
            # convergent is a positive weighted average of the last two.
            # The update x*(1-y)/(1+y) decreases in y. Once both floors
            # agree, further refinement at this fixed t cannot affect the
            # integer update, even after taking max with the other bound.
            if depth % 2 == 0:
                upper = candidate*(den-num)//(den+num)
                lower = candidate*(prev_den-prev_num)//(prev_den+prev_num)
                # The previous Legendre enclosure may already dominate
                # the entire interval of future integer updates. In that
                # case the final min with cell_hi is independent of depth.
                if lower >= cell_hi or upper == lower:
                    break
        if num*denominator > numerator*den:
            numerator, denominator = num, den
        candidate = min(cell_hi, candidate*(denominator-numerator)//(denominator+numerator))
    return bracket(certified)



def grouped_hook(groups, a, r):
    """Positive hook coefficient via the multiplicity of the smallest entry."""
    from math import comb
    # Split into a corner group and the larger groups. In the corner
    # group use the equal-input hook formula, then fill the remaining
    # horizontal and vertical strips independently.
    e, h = [1]+[0]*r, [1]+[0]*(a-1)
    total = 0
    for x, d in reversed(groups):
        if not x or not d:
            continue
        for i in range(1, a+1):
            for j in range(min(r+1, d)):
                hook = comb(i+j-1, j)*comb(d+i-1, i+j)*x**(i+j)
                total += hook*e[r-j]*h[a-i]
        for seq, top in ((e, r), (h, a-1)):
            weights = [comb(d if seq is e else d+k-1, k)*x**k for k in range(top+1)]
            for i in range(top, 0, -1):
                seq[i] += sum(weights[k]*seq[i-k] for k in range(1, i+1))
    return total


def verify_grouped_crossing(groups, scale, p, bits, result):
    """Verify a single row crosses its bound between consecutive dyadic points.

    This checks the upper obstruction independently of the endpoint search.
    Other rows may still obstruct the lower point.
    """
    lo, hi, witness = result
    if bits < 0 or scale <= 0 or p < 1 or witness is None:
        return False
    if not (0 <= lo < hi <= 1 << bits and hi == lo+1):
        return False
    groups = list(groups)
    if any(not 0 <= x <= scale or not isinstance(d, int) or d < 0 for x, d in groups):
        return False
    k, n, lhs, rhs = witness
    if not 1 <= k <= p < n:
        return False
    degree = n-k
    if rhs != (scale << bits)**degree*bound(p, k, n):
        return False
    hook = grouped_hook(groups, n-p, p-k)
    return hook*lo**degree <= rhs < lhs == hook*hi**degree


def verify_grouped_interval(groups, scale, p, bits, result):
    """Verify both sides of a dyadic bracket using only positive hook sums."""
    groups = list(groups)
    lo, hi, witness = result
    if bits < 0 or scale <= 0 or p < 1 or any(
            not 0 <= x <= scale or not isinstance(d, int) or d < 0 for x, d in groups):
        return False
    if witness is None:
        if not lo == hi == 1 << bits:
            return False
    elif not verify_grouped_crossing(groups, scale, p, bits, result):
        return False

    base = scale << bits
    total = sum(x*d for x, d in groups)
    peak = max((x for x, d in groups if d), default=0)
    support = sum(d for x, d in groups if x)
    if total*lo > 2*p*base or (p >= 2 and total*lo == 2*p*base):
        return False
    for r in range(min(p, support)):
        k, a = p-r, 1
        while True:
            n = p+a
            cap = bound(p, k, n)
            if grouped_hook(groups, a, r)*lo**(a+r) > cap*base**(a+r):
                return False
            if not r or (total+(a-1)*peak)*lo*cap <= a*base*bound(p, k, n+1):
                break
            a += 1
    return True


def verify_grouped_endpoint(groups, scale, p, result):
    """Check the exact algebraic radius by positive hooks, without expansion."""
    groups = list(groups)
    num, den, power, col, row = result
    if not (0 < num <= den and power > 0 and scale > 0 and p > 0):
        return False
    if any(not 0 <= x <= scale or not isinstance(d, int) or d < 0 for x, d in groups):
        return False
    total = sum(x*d for x, d in groups)
    peak = max((x for x, d in groups if d), default=0)
    support = sum(d for x, d in groups if x)
    mass = total**power*num
    limit = (2*p*scale)**power*den
    if mass > limit or (p >= 2 and mass == limit):
        return False
    tight = num == den and col is None and row is None
    for r in range(min(p, support)):
        k, a = p-r, 1
        while True:
            n = p+a
            cap = bound(p, k, n)
            lhs = grouped_hook(groups, a, r)**power*num**(a+r)
            rhs = (scale**(a+r)*cap)**power*den**(a+r)
            if lhs > rhs:
                return False
            if (col, row) == (k, n) and lhs == rhs:
                tight = True
            growth = (total+(a-1)*peak)*cap
            target = a*scale*bound(p, k, n+1)
            if not r or growth**power*num <= target**power*den:
                break
            a += 1
    return tight


def verify_refinement(groups, scale, p, endpoint, brackets):
    """Certify several precisions from one exact positive-hook verification."""
    groups = list(groups)
    if not verify_grouped_endpoint(groups, scale, p, endpoint):
        return False
    a, b, power, k, n = endpoint
    for bits, (lo, hi, row) in brackets:
        if bits < 0:
            return False
        unit = 1 << bits
        if a == b:
            if (lo, hi, row) != (unit, unit, None):
                return False
        elif not (0 <= lo < hi <= unit and hi == lo+1 and row == (k, n)
                  and b*lo**power <= a*unit**power < b*hi**power):
            return False
    return True


def radial_interval(xs, scale, p, bits):
    """Bracket the admissible multiplier on [0,1] in units of 2^-bits."""
    if bits < 0:
        raise ValueError("negative precision")
    unit = 1 << bits
    xs = tuple(xs)
    lo, hi = 0, unit
    witness = first_violation(xs, scale, p)
    if witness is None:
        return unit, unit, None
    while hi-lo > 1:
        mid = (hi+lo)//2
        fail = first_violation([mid*x for x in xs], scale*unit, p)
        if fail is None:
            lo = mid
        else:
            hi = mid
    witness = first_violation([hi*x for x in xs], scale*unit, p)
    assert witness is not None
    return lo, hi, witness


def check(xs, scale, p):
    gap = 2*p*scale-sum(xs)
    drift = scale-max(xs, default=0)
    stops = cutoffs(xs, scale, p)
    assert all(stops[r] >= stops[r+1] for r in range(1, p-1))
    nmax = p+max(max(stops)+3, 2*p+4)
    e, h = symmetric(xs, nmax)
    first = all(e[p-k+1] <= scale**(p-k+1)*bound(p, k, p+1)
                for k in range(1, p+1))
    suffix = [symmetric(xs[i:], nmax) for i in range(len(xs)+1)]
    valid = finite = True
    for k in range(1, p+1):
        r = p-k
        if r and gap > 0 and stops[r] > 1:
            a = stops[r]-1
            assert (sum(xs)+(a-1)*(scale-drift))*bound(p, k, p+a) > (
                a*scale*bound(p, k, p+a+1))
        assert hook_weights(xs, r) == [x*suffix[i+1][0][r] for i, x in enumerate(xs)]
        previous = None
        for n in range(p+1, nmax+1):
            a = n-p
            row = sum(x*suffix[i+1][0][r]*suffix[i][1][a-1]
                      for i, x in enumerate(xs))
            direct = sum((-1)**(r-j)*e[j]*h[n-k-j] for j in range(r+1))
            assert row == direct
            if previous is not None:
                assert (a-1)*row <= (sum(xs)+(a-2)*(scale-drift))*previous
            valid &= row <= scale**(n-k)*bound(p, k, n)
            if a <= stops[r]:
                finite &= row <= scale**(n-k)*bound(p, k, n)
            if gap > 0 and a >= stops[r] and r:
                assert (sum(xs)+(a-1)*(scale-drift))*bound(p, k, n) <= (
                    a*scale*bound(p, k, n+1))
            previous = row
    witness = first_violation(xs, scale, p)
    assert (first and finite) == valid == (witness is None)
    if witness is not None:
        k, n, lhs, rhs = witness
        r = p-k
        assert lhs == sum((-1)**(r-j)*e[j]*h[n-k-j] for j in range(r+1))
        assert lhs > rhs == scale**(n-k)*bound(p, k, n)


if __name__ == "__main__":
    from fractions import Fraction

    for order in range(1, 9):
        den, num = _log_polynomials(order)
        mu = [Fraction(2, (2*i+1)*(2*i+3)) for i in range(2*order)]
        assert all(sum(a*b for a, b in zip(reversed(den), mu[i:])) == 0
                   for i in range(order))
        coeff = [a-b for a, b in zip(den+(0,), (0,)+den)]
        for i in range(2*order+1):
            term = sum(Fraction(c, 2*(i-j)+1) for j, c in enumerate(coeff[:i+1]))
            assert term == (num[i] if i <= order else 0)

    count = 0
    for d in range(1, 10):
        for xs in combinations_with_replacement(range(4), d):
            for p in range(1, 7):
                check(xs, 3, p)
                count += 1
    # The largest dependency diagonal can occur after column one.
    assert cutoffs([84]*6, 100, 3) == [1, 2, 2]
    assert admissible([84]*6, 100, 3)
    for p in range(2, 11):
        for x in (75, 80, 84, 86, 88, 90, 92):
            for xs in ([x]*(2*p), [x-5, x+5]*p):
                check(xs, 100, p)
                count += 1
    for p in range(1, 9):
        for xs in ([10]*(2*p), [10, 9, 8]*p, [1, 3, 5]*p):
            lo, hi, witness = radial_interval(xs, 10, p, 20)
            assert radial_interval(iter(xs), 10, p, 20) == (lo, hi, witness)
            assert first_violation(iter(xs), 10, p) == first_violation(xs, 10, p)
            result = radial_exact(xs, 10, p)
            assert radial_exact(iter(xs), 10, p) == result
            assert verify_endpoint(iter(xs), 10, p, result)
            assert verify_endpoint(xs, 10, p, result)
            num, den, power, col, row_index = result
            assert lo**power*den <= num*(1 << 20)**power <= hi**power*den
            if col is not None:
                assert power == row_index-col
                assert num == 10**power*bound(p, col, row_index)
                assert num*(1 << 20)**power < hi**power*den
            assert admissible([lo*x for x in xs], 10 << 20, p)
            if witness is None:
                assert lo == hi == 1 << 20
            else:
                k, n, lhs, rhs = witness
                assert hi == lo+1 and lhs > rhs
                e, h = symmetric(xs, n)
                r = p-k
                row = sum((-1)**(r-j)*e[j]*h[n-k-j] for j in range(r+1))
                assert lhs == hi**(n-k)*row
                assert rhs == (10 << 20)**(n-k)*bound(p, k, n)
    sample = [10, 9, 8]*7
    num, den, power, k, n = radial_exact(sample, 10, 7)
    assert verify_endpoint(sample, 10, 7, (num, den, power, k, n))
    for bad in (num-1, num+1):
        assert not verify_endpoint(sample, 10, 7, (bad, den, power, k, n))
    # At 4096 equal radii the first row can be checked using binomials.
    from math import comb
    for p in (2, 4, 8):
        xs = [1]*4096
        result = radial_exact(xs, 1, p)
        assert verify_endpoint(xs, 1, p, result)
        num, den, power, k, n = result
        assert den == comb(n-k-1, p-k)*comb(len(xs)+n-p-1, n-k)
    print(count, "unequal radius checks and 24 radial intervals passed")

    for p in range(1, 13):
        for d in range(3*p+1):
            result = equal_endpoint(d, p)
            assert result == equal_by_growth(d, p)
            num, den, power = result[:3]
            a, b, m = radial_exact([1]*d, 1, p)[:3]
            assert num**m*b**power == den**m*a**power
            assert verify_endpoint([1]*d, 1, p, result)
            for value in (0, 2, 4):
                xs = [0]+[value]*d+[0]
                scaled = uniform_endpoint(d, p, value, 5)
                assert verify_endpoint(xs, 5, p, scaled)
                assert scaled == radial_exact(xs, 5, p)
    assert equal_endpoint(10**12, 1) == (2, 10**12, 1, 1, 2)
    print("equal-radius binomial checks passed")

    for p in range(1, 41):
        for d in (2*p-1, 2*p, 2*p+1, 10**12):
            assert equal_endpoint(d, p) == equal_by_growth(d, p)

    for p in range(1, 10):
        for d in range(3*p+1):
            groups = [(1, d), (4, p), (5, d//2)]
            xs = [x for x, m in groups for _ in range(m)]
            assert grouped_endpoint(groups, 5, p) == radial_exact(xs, 5, p)
        assert grouped_endpoint([(3, 10**12)], 5, p) == uniform_endpoint(10**12, p, 3, 5)

    for p in range(1, 13):
        split = [(2, 10**10)]*100 + [(0, 10**16)]
        assert grouped_endpoint(split, 3, p) == uniform_endpoint(10**12, p, 2, 3)
        assert grouped_endpoint(split+[(3, 5)], 3, p) == grouped_endpoint(
            [(2, 10**12), (3, 5)], 3, p)

        unit = 10**30
        groups = [(2*unit, p+1), (3*unit, 2*p)]
        expanded = [x for x, d in groups for _ in range(d)]
        assert grouped_endpoint(groups, 3*unit, p) == radial_exact(expanded, 3*unit, p)

    for p in (3, 16, 64, 128):
        sparse = [0]*2000 + [1, 3]
        assert verify_endpoint(sparse, 3, p, radial_exact([1, 3], 3, p))
        assert not verify_endpoint(sparse, 3, p, (1, 1, p, 1, p+1))

    for p in range(1, 9):
        groups = [(1, p), (4, 2*p), (5, p)]
        xs = [x for x, d in groups for _ in range(d)]
        assert grouped_interval(groups, 5, p, 16)[:2] == radial_interval(xs, 5, p, 16)[:2]
    assert grouped_interval([(1, 2**61)], 1, 1, 64) == (16, 17, (1, 2))

    for bits in (0, 1, 64, 1024):
        for p in (2, 5, 10):
            groups = [(3, 4*p), (4, 2*p)]
            lo, hi, row = grouped_interval(groups, 4, p, bits)
            a, b, degree, k, n = grouped_endpoint(groups, 4, p)
            assert row == (k, n) and hi == lo+1
            assert b*lo**degree <= a << (bits*degree) < b*hi**degree

    for bits in (0, 8, 80):
        for p in range(1, 10):
            lo, hi, witness = grouped_witness([(2, 3*p), (3, 2*p)], 3, p, bits)
            k, n, lhs, rhs = witness
            xs = [2*hi]*(3*p)+[3*hi]*(2*p)
            e, h = symmetric(xs, n-k)
            assert lhs == sum((-1)**(p-k-j)*e[j]*h[n-k-j] for j in range(p-k+1))
            assert lhs > rhs == (3 << bits)**(n-k)*bound(p, k, n)

            assert lhs == grouped_hook([(2, 3*p), (3, 2*p)], n-p, p-k)*hi**(n-k)

    for a in range(1, 7):
        for r in range(6):
            groups = [(2, 3), (5, 4), (7, 2)]
            xs = [x for x, d in groups for _ in range(d)]
            e, h = symmetric(xs, a+r)
            assert grouped_hook(groups, a, r) == sum(
                (-1)**(r-j)*e[j]*h[a+r-j] for j in range(r+1))

    for p in range(1, 11):
        groups = [(2, 10**12), (3, 2*p)]
        result = grouped_witness(groups, 3, p, 128)
        assert verify_grouped_crossing(groups, 3, p, 128, result)
        assert verify_grouped_interval(groups, 3, p, 128, result)
        lo, hi, (k, n, lhs, rhs) = result
        for a, b in ((lhs+1, rhs), (lhs, rhs-1)):
            assert not verify_grouped_crossing(groups, 3, p, 128, (lo, hi, (k, n, a, b)))

    for p in range(1, 9):
        for d in range(3*p+1):
            groups = [(1, d), (2, d//2), (3, p)]
            result = grouped_witness(groups, 3, p, 12)
            assert verify_grouped_interval(groups, 3, p, 12, result)
            assert verify_grouped_interval(groups, 3, p, 12, (4096, 4096, None)) == (
                result[2] is None)

    for p in range(1, 13):
        for d in (0, 1, p, 4*p, 10**12):
            groups = [(1, d), (2, p), (3, d//2)]
            result = grouped_endpoint(groups, 3, p)
            assert verify_grouped_endpoint(groups, 3, p, result)
            a, b, power, k, n = result
            assert not verify_grouped_endpoint(groups, 3, p, (a, b+1, power, k, n))

    for p in range(1, 10):
        for d in (0, p, 10**12):
            groups = [(1, p), (2, d)]
            endpoint = grouped_endpoint(groups, 3, p)
            brackets = [(i, grouped_interval(groups, 3, p, i)) for i in (0, 8, 64, 512)]
            assert verify_refinement(groups, 3, p, endpoint, brackets)
            bits, (lo, hi, row) = brackets[-1]
            assert not verify_refinement(groups, 3, p, endpoint, [(bits, (lo+1, hi+1, row))])

            levels = [512, 1, 64, 0, 64]
            exact, batch = grouped_refinements(groups, 3, p, levels)
            assert exact == endpoint and verify_refinement(groups, 3, p, exact, batch)
            assert batch == [(i, grouped_interval(groups, 3, p, i)) for i in levels]

    for p in range(1, 10):
        groups = [(1, p), (3, 10*p)]
        endpoint = grouped_endpoint(groups, 3, p)
        for unit in (1, 7, 100, 10**50):
            lo, hi, (k, n, lhs, rhs) = grid_witness(endpoint, unit)
            hook = grouped_hook(groups, n-p, p-k)
            assert hook*lo**(n-k) <= rhs < lhs == hook*hi**(n-k)
            assert rhs == (3*unit)**(n-k)*bound(p, k, n)

    units = [11, 7, 11, 1000, 997, 999, 1024]
    for p in range(1, 11):
        for d in range(3*p+1):
            endpoint = grouped_endpoint([(2, d), (3, p)], 3, p)
            assert mixed_grids(endpoint, units) == [grid_witness(endpoint, u) for u in units]

            assert grid_floors(endpoint, units) == [r[0] for r in mixed_grids(endpoint, units)]
    assert grid_floors((1, 4, 2, 1, 3), [1, 2, 3, 4, 5]) == [0, 1, 1, 2, 2]

    units = list(range(1, 102)) + [99, 6, 3]
    for endpoint in [(1, 3, 1, 1, 2), (1, 9, 2, 1, 3), (1, 1, 1, None, None)] + [
            grouped_endpoint([(1, p), (3, 7*p)], 3, p) for p in range(1, 16)]:
        assert separated_floors(endpoint, units) == grid_floors(endpoint, units)

    for units in ([6, 12, 24, 24], [12, 18, 24, 24], [7], [7, 7], [30, 45, 75]):
        for a in range(1, 60):
            endpoint = (a, 60, 1, 1, 2)
            assert separated_floors(endpoint, units) == [a*u//60 for u in units]

    from math import lcm
    for units in ([6, 10, 15], [12, 18, 24, 24], [7], [8, 9, 12, 18, 24]):
        assert separation_scale(units) == max(lcm(u, v) for u in units for v in units)
        for p in range(1, 9):
            endpoint = grouped_endpoint([(2, p), (3, 5*p)], 3, p)
            assert separated_floors(endpoint, units) == grid_floors(endpoint, units)

    # Test the change of floor at a perfect power, including
    # degrees reduced to an odd exponent by repeated square roots.
    unit = 2**127 + 1
    center = 3*unit//5
    for d in (3, 5, 11, 12, 20, 44):
        for offset in (-1, 0, 1):
            endpoint = (center**d + offset, unit**d, d, 1, d+1)
            lo, hi, _ = grid_witness(endpoint, unit)
            assert lo == center - (offset < 0) and hi == lo + 1

    for invalid in (0, -2, 1.5):
        try:
            grid_witness((1, 1, invalid, 1, 2), 3)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid root degree accepted")

    from fractions import Fraction
    for units in combinations_with_replacement(range(1, 14), 3):
        points = sorted({Fraction(i, u) for u in units for i in range(u+1)})
        left, right = closest_grid_pair(units)
        assert Fraction(*right)-Fraction(*left) == min(
            y-x for x, y in zip(points, points[1:]))
