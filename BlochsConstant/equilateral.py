"""Rational derivative dual around equilateral triples."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

# Radius in hundredths, two complex contractions in millionths,
# and the nonnegative multiplier in units of 10^-11.
DATA = (
    (80, 999999, 0, -999134, -41580, 81108738),
    (80, 955335, 295519, -801142, 598471, 388208993),
    (80, 900446, 434965, -504845, 863208, 199953996),
    (80, 621609, 783326, 267498, 963557, 519438937),
    (75, 219006, 975722, 621609, 783326, 432711350),
    (80, 219006, 975722, 621609, 783326, 198693179),
    (70, -227201, 973846, 877581, 479425, 1615870873),
    (80, -628172, 778072, 995003, 99833, 13848673),
    (55, -830052, 557683, 995003, 99833, 13045616170),
    (55, -904071, 427379, 995003, 99833, 591951507),
)
R = Q(59, 100)


REFINED = (
    (8100000, 9792773, 2025235, -8799828, 4750053, 3529788657),
    (8100000, 8265568, 5628531, -2483780, 9686631, 3636611193),
    (8100000, 5566604, 8307400, 3309809, 9436373, 3218046149),
    (7677785, 1625439, 9867012, 7329938, 6802351, 7197218805),
    (6774173, -4091320, 9124751, 9488894, 3156084, 15724762135),
    (6774180, -4091285, 9124767, 9488889, 3156100, 8083665659),
    (4388096, -9999999, -1, 9999999, 0, 227411228472),
)


def dual(terms=24, *, cauchy_radius=Q(39, 40), parseval_target=None, data=DATA, parseval_radius=Q(97, 100), scales=(100, 10**6, 10**11), certificate_grid=None):
    radial, unit, prices = scales
    assert terms >= 2
    s = cauchy_radius if parseval_target is None else parseval_radius
    assert R < s < 1
    # Retain both signed corrections before summing geometric tails.
    # Combine three full rounds of residue projections before taking absolute values.
    stop = terms + (14 if parseval_target is None else 2)
    residual = [R**(3*j+1)/(3*j+1) for j in range(stop)]
    q = (R/s)**3
    integral = R*q**stop/(3*stop+1)
    tail = integral/(1-q)
    rows = {q: (integral, q)}
    # Triangle inequality in l², retaining the phase of each row.
    grid = 1 << 192

    def norm_units(square):
        assert square >= 0
        n = isqrt((square.numerator*grid**2)//square.denominator)
        return n + (n*n*square.denominator < square.numerator*grid**2)

    norm_sum = norm_units(integral**2/(1-q*q)) if parseval_target is not None else 0
    if parseval_target is not None:
        # For long certificates isolate eight terms of each finest class.
        widths = (2, 4, 8) if stop >= 342 else (2,)
        split_norms = {m: [norm_units((integral*q**j)**2/(1-q**(2*m)))
                           for j in range(m)] for m in widths}

        if stop >= 342:
            width = widths[-1]
            prefix = 8*width
            heads = [R*q**(stop+j)/(3*(stop+j)+1) for j in range(prefix)]
            # Freeze each suffix denominator at its own first index.
            rests = [norm_units((R*q**(stop+prefix+j)/(3*(stop+prefix+j)+1))**2
                                /(1-q**(2*width)))
                     for j in range(width)]

    def real_energy(re, im, X, Y):
        A, B = 1-X*X+Y*Y, 2*X*Y
        oscillating = ((re*re-im*im)*A-2*re*im*B)/(A*A+B*B)
        radial_sum = (re*re+im*im)/(1-X*X-Y*Y)
        return (radial_sum+oscillating)/2

    base = R
    for radius, a, b, c, d, multiplier in data:
        r, weight = Q(radius, radial), Q(multiplier, prices)
        assert max(a*a+b*b, c*c+d*d) <= unit**2 and 0 < r < s and weight >= 0
        x, y = Q(a, unit)*r**3, Q(b, unit)*r**3
        u, v = Q(c, unit), Q(d, unit)
        base -= weight*(1/(1-r*r)-u)
        for j in range(1, stop):
            u, v = u*x-v*y, u*y+v*x
            residual[j] += weight*u
        q = (r/s)**3
        # sqrt(t) <= (1+t)/2 for both squared contraction norms.
        phase = Q(unit**2+a*a+b*b, 2*unit**2)
        amplitude = Q(unit**2+c*c+d*d, 2*unit**2)
        # Subtract a certified part of the AM-GM error:
        # (1+t)/2 - sqrt(t) = (1-t)^2/(2*(1+sqrt(t))^2) >= (1-t)^2/8.
        phase -= (1-phase)**2/2
        amplitude -= (1-amplitude)**2/2
        ratio = q*phase
        first = weight*amplitude*ratio**stop
        # For z_k = z_0 w^k, bound |Re z_k| by
        # (M_k + (Re z_k)^2/M_k)/2, M_k = first*ratio^k/weight.
        # Sum the squares using 2(Re z)^2 = |z|^2 + Re(z^2).
        if parseval_target is not None and first:
            # Sum Re(z w^k)^2 via the two geometric series for
            # |z|² |w|^(2k) and Re(z² w^(2k)).
            re, im = (u*x-v*y)/s**(3*stop), (u*y+v*x)/s**(3*stop)
            X, Y = x/s**3, y/s**3
            norm_sum += norm_units(weight**2*real_energy(re, im, X, Y))
            # Repeated squaring gives the stride for each dyadic split.
            A, B = X, Y
            for m, norms in split_norms.items():
                A, B = A*A-B*B, 2*A*B
                rj, ij = re, im
                for j in range(m):
                    norms[j] += norm_units(weight**2*real_energy(rj, ij, A, B))
                    if stop >= 342 and m == width:
                        # Sum signed real heads before squaring. Apply
                        # the triangle inequality only to the suffix.
                        a0, b0 = rj, ij
                        for offset in range(j, prefix, width):
                            heads[offset] += weight*a0
                            a0, b0 = a0*A-b0*B, a0*B+b0*A
                        suffix = real_energy(a0, b0, A, B)
                        rests[j] += norm_units(weight**2*suffix)
                    if j+1 < m:
                        rj, ij = rj*X-ij*Y, rj*Y+ij*X
        if parseval_target is None and first:
            re, im = (u*x-v*y)/s**(3*stop), (u*y+v*x)/s**(3*stop)
            X, Y = x/s**3, y/s**3
            def bound(re, im, X, Y, ratio, first):
                A, B = 1-(X*X-Y*Y)/ratio, 2*X*Y/ratio
                oscillating = ((re*re-im*im)*A-2*re*im*B)/(A*A+B*B)
                radial_sum = (re*re+im*im)/(1-(X*X+Y*Y)/ratio)
                linear = first/(2*(1-ratio))
                reciprocal = weight**2*(radial_sum+oscillating)/(4*first)
                # Weighted Cauchy gives the infimum over all positive
                # scales, including zero real energy. Round upward exactly.
                product = 4*linear*reciprocal
                grid = 1 << 160
                root = isqrt(product.numerator*grid**2//product.denominator)
                if root**2*product.denominator < product.numerator*grid**2:
                    root += 1
                return min(Q(root, grid), linear+reciprocal)
            # Optimize each residue class separately, keeping the
            # parent bound if upward rounding erases the improvement.
            def split(a, b, x, y, rate, mass, depth):
                whole = bound(a, b, x, y, rate, mass)
                if not depth:
                    return whole
                stride = (x*x-y*y, 2*x*y, rate**2)
                even = split(a, b, *stride, mass, depth-1)
                odd = split(a*x-b*y, a*y+b*x, *stride, mass*rate, depth-1)
                return min(whole, even+odd)
            tail += split(re, im, X, Y, ratio, first, 2)
        mass, rate = rows.get(q, (0, 0))
        rows[q] = mass + first, max(rate, ratio)
    if parseval_target is not None:
        margin = base-parseval_target
        squared = sum(residual[j]**2/s**(6*j) for j in range(1, stop))
        # The geometric tail is a symmetric quadratic form. Round
        # each nonnegative entry up on one common dyadic grid to
        # avoid accumulating unrelated geometric denominators.
        entries = list(rows.values())
        tail_units = 0
        for i, (c, u) in enumerate(entries):
            for j, (d, v) in enumerate(entries[:i+1]):
                term = c*d/(1-u*v)
                units = -((-term.numerator*grid)//term.denominator)
                tail_units += units if i == j else 2*units
        # Each residue class can keep its parent bound independently
        # when the two rounded child bounds give a larger square sum.
        bounds = [n*n for n in split_norms[widths[-1]]]
        if stop >= 342:
            for j in range(width):
                square = sum(head**2 for head in heads[j::width])*grid**2
                units = -((-square.numerator)//square.denominator)
                bounds[j] = min(bounds[j], units + rests[j]**2)
        for m in reversed(widths[:-1]):
            bounds = [min(n*n, bounds[j]+bounds[j+m])
                      for j, n in enumerate(split_norms[m])]
        split_energy = Q(sum(bounds), grid**2)
        squared += min(Q(tail_units, grid), Q(norm_sum, grid)**2, split_energy)
        penalty = ((1-s*s)**-2-1)*squared
        assert margin > 0 and margin**2 > penalty
        if certificate_grid is not None:
            # Largest grid point strictly below base - sqrt(penalty).
            # Use the denominator of the scaled base to put both
            # quantities on the same lattice before taking the floor.
            assert isinstance(certificate_grid, int) and certificate_grid > 0
            scaled = base*certificate_grid
            n, d = scaled.numerator, scaled.denominator
            radicand = penalty*(d*certificate_grid)**2
            root = isqrt(radicand.numerator//radicand.denominator)
            best = Q((n-root-1)//d, certificate_grid)
            assert base > best and (base-best)**2 > penalty
            nxt = best + Q(1, certificate_grid)
            assert nxt >= base or (base-nxt)**2 <= penalty
            return best
        return parseval_target
    error = sum(abs(residual[j])/s**(3*j) for j in range(1, stop))
    return base-(error+tail)/(1-s*s)


def motion():
    s = Q(21, 25)
    q = (R/s)**2
    # M_j differs from its equilateral value by at most b[j]*|e1|.
    b = [0, 0, 1]
    for j in range(3, 40):
        b.append(b[j-3]+2)
    series = sum(q**j*Q(x*x, (j+1)**2) for j, x in enumerate(b))
    series += Q(4, 9)*q**40/(1-q)
    return R**2*((1-s*s)**-2-1)*series


if __name__ == "__main__":
    print(float(dual()), float(motion()))
    assert dual() > Q(464028, 10**6) > dual(cauchy_radius=Q(24, 25))
    assert motion() < Q(551, 1000)**2
    assert Q(4633, 10000)-Q(551, 1000)*Q(26, 1000) > Q(22428203, 50000000)

def majorants(radius, floor=0):
    # Majorize the two perturbation terms separately by residue class.
    b = [0, 0, 1]
    def moment(j):
        return 1 if j % 3 == 0 else min(1, radius*b[j])
    for j in range(3, 40):
        if floor and j == 4:
            b.append(1-floor**2+radius)
        elif floor and j == 5:
            b.append((2+radius)*(1-floor**2))
        else:
            b.append(b[j-3]+moment(j-1)+moment(j-2))
    return b


def local_motion(radius, s):
    b = majorants(radius)
    q = (R/s)**2
    series = sum(q**j*Q(x*x, (j+1)**2) for j, x in enumerate(b))
    series += Q(4, 9)*q**40/(1-q)
    return R**2*((1-s*s)**-2-1)*series


if __name__ == "__main__":
    r = Q(44, 1000)
    assert local_motion(r, Q(81, 100)) < Q(33, 100)**2
    assert dual()-r*Q(33, 100) > Q(22428203, 50000000)

def residue_moments(d, size):
    """Log-weighted moments of (1-x³)^k, independent of the radius."""
    integral = harmonic = Q(1, d)
    moments = [integral*harmonic]
    for k in range(1, 2*size+1):
        integral *= Q(3*k, d+3*k)
        harmonic += Q(1, d+3*k)
        moments.append(integral*harmonic)
    return tuple(moments)


@lru_cache(maxsize=256)
def residue_fraction(d, size):
    """Jacobi coefficients for u times the log-weighted measure."""
    mu = residue_moments(d, size)
    prev, poly, norm = [], [Q(1)], None
    rows = []
    for k in range(size):
        # Monicity and orthogonality reduce <P,P> to <P,u^k>.
        h = sum(c*mu[k+i+1] for i, c in enumerate(poly))
        assert h > 0
        # u^k = P_k - [u^(k-1)]P_k * P_(k-1) + lower terms.
        alpha = sum(c*mu[k+i+2] for i, c in enumerate(poly))/h
        if k:
            alpha += poly[-2]
        beta = h/norm if k else Q(0)
        rows.append((alpha, beta))
        nxt = [Q(0)] + poly
        for i, c in enumerate(poly):
            nxt[i] -= alpha*c
        for i, c in enumerate(prev):
            nxt[i] -= beta*c
        prev, poly, norm = poly, nxt, h
    return mu[0], mu[1], tuple(rows)


def residue_interval(d, odds, size=10):
    """Enclose the integral of 1/(1+odds*u) for u=1-x^3."""
    assert odds >= 0 and size > 0
    mass, first, rows = residue_fraction(d, size+3)
    # Galerkin approximation p to 1/(1+t*u) in measure u dmu.
    # Backward elimination gives both the inverse corner and
    # determinant D of the compressed multiplication by 1+t*u.
    tail, det = 0, 1
    for alpha, beta in reversed(rows[:size]):
        pivot = 1+odds*alpha-tail
        assert pivot > 0
        det *= pivot
        tail = odds**2*beta/pivot
    base = mass-odds*first/pivot

    # The residual 1-(1+t*u)p is orthogonal to degrees < n.
    # It equals (-t)^n P_n/D by evaluation at -1/t and the
    # monic Jacobi determinant recurrence (zero residual at t=0).
    # Squaring it and dividing by 1+t*u integrates to the error
    # by orthogonality. Its normalized square has mean alpha_n.
    norm = first
    for _, beta in rows[1:size+1]:
        norm *= beta
    error = odds*norm*(odds**size/det)**2
    mean, beta = rows[size]
    # (u-mean)P_n = P_(n+1) + beta_n P_(n-1). Orthogonality
    # gives variance beta_(n+1)+beta_n under the squared residual.
    variance = beta + rows[size+1][1]
    # The next Jacobi diagonal under the squared residual is
    # E[u*(u-mean)^2]/variance. The cross term vanishes because
    # multiplication by u cannot connect degrees n-1 and n+1.
    mixed = beta*rows[size-1][0] + rows[size+1][1]*rows[size+1][0]
    assert 0 < variance < mean*(1-mean)
    # Squared norm of u*(u-mean)P_n divided by the norm squared
    # of P_n. Its five Jacobi components give E[u²*(u-mean)²].
    prev, down = rows[size-1]
    nxt, up = rows[size+1]
    fourth = (variance**2 + beta*(prev**2+down)
              + up*(nxt**2+rows[size+2][1]))

    def weighted_lower(a, b, c, e):
        # Moments of w against 1,v,v²,u*v² with v=u-mean.
        # Maximize E[w*(2p-(1+t*u)*p²)] for p linear in v.
        # Completing the square bounds E[w/(1+t*u)] below.
        aa = a+odds*(mean*a+b)
        ab = b+odds*(mean*b+c)
        bb = c+odds*e
        determinant = aa*bb-ab**2
        assert determinant > 0
        return (bb*a*a-2*ab*a*b+aa*b*b)/determinant

    # For f=1/(1+t*u), use f=1-t*u*f and (1+t)f=1+t*(1-u)*f.
    upper = 1-odds*weighted_lower(mean, variance, mixed, fourth)
    lower = (1+odds*weighted_lower(1-mean, -variance, variance-mixed,
                                   mixed-fourth))/(1+odds)
    assert lower <= upper
    return base-error*upper, base-error*lower


def residue_upper(d, odds, size=10):
    return residue_interval(d, odds, size)[1]


def angular_energy(inner, radius, q, factor, joint=False, order=24, tail_terms=1):
    assert order >= 2 and tail_terms >= 1
    # Each key (a,b) represents z^a conjugate(z)^b after rotation.
    from collections import defaultdict
    moments = [{(0, 0): 1}, {}, {(0, 1): -1}]
    for j in range(3, order+1):
        row = defaultdict(int, moments[j-3])
        for (a, b), c in moments[j-1].items():
            row[a+1, b] += c
        for (a, b), c in moments[j-2].items():
            row[a, b+1] -= c
        moments.append({k: v for k, v in row.items() if v})
    energies = [defaultdict(int), defaultdict(int)]
    for j in range(2, order+1):
        row = moments[j]
        if j % 3 == 0:
            # Clear the fitted constant's denominator before squaring.
            # Every cross term then stays integral until bands are merged.
            scale = factor.denominator
            row = {key: scale*c for key, c in row.items()}
            row[0, 0] -= factor.numerator
        weight = R**2*q**j/(j+1)**2
        # Conjugate cross terms contribute to the same cosine band.
        # Collect coefficients before applying the rational weight.
        if j % 3 == 0:
            weight /= scale**2
        terms = list(row.items())
        bands = defaultdict(int)
        for i, ((a, b), c) in enumerate(terms):
            bands[2*(a+b), 0] += c*c
            for (u, v), d in terms[:i]:
                bands[a+b+u+v, abs(a-b-u+v)] += 2*c*d
        for key, coefficient in bands.items():
            energies[j % 3 != 0][key] += weight*coefficient

    # Each moment has total degree at most its index. All angular
    # bands of the squared moments share the same radial powers.
    def radial_powers(r):
        values = [Q(1)]
        for _ in range(2*order):
            values.append(values[-1]*r)
        return values

    inside, outside = radial_powers(inner), radial_powers(radius)

    def upper(poly):
        bands = defaultdict(int)
        for (power, freq), c in poly.items():
            bands[freq] += c*inside[power]
        return (bands[0]+sum(abs(x) for k, x in bands.items() if k)
                +sum(abs(c)*(outside[p]-inside[p]) for (p, k), c in poly.items()
                     if k or c > 0))
    def interpolated(poly):
        def endpoint(powers):
            bands = defaultdict(int)
            for (power, freq), c in poly.items():
                bands[freq] += c*powers[power]
            # 1-cos(n*t) <= n^2 (1-cos(t)). When the first harmonic
            # pays for every negative band, angle zero is a maximizer.
            if all(k % 3 == 0 for k in bands):
                # A shift by pi/3 reverses odd harmonics of 3*theta.
                # Choose the origin making the leading coefficient positive.
                if bands[3] < 0:
                    for k in bands:
                        if k % 6 == 3:
                            bands[k] = -bands[k]
                # A unit of negative amplitude costs n² units of the
                # leading band to certify at zero. Spend on low n first,
                # bounding any unpaid remainder by absolute value.
                residual = dict(bands)
                budget = bands[3]
                bound = sum(bands.values())
                for k in sorted(k for k, x in bands.items() if k and x < 0):
                    cost = (k//3)**2
                    paid = min(-bands[k], Q(budget, cost))
                    residual[k] += paid
                    budget -= cost*paid
                    bound += 2*(-bands[k]-paid)
                # For any pair k,2k maximize a*x+b*(2*x²-1) on
                # [-1,1] with x=cos(k theta). Disjoint pairs can be
                # bounded independently. Each doubling chain is a path,
                # so choose a maximum saving by the matching recurrence.
                def pair_saving(bands):
                    saved = 0
                    for root in bands:
                        if not root or (root % 2 == 0 and root//2 in bands):
                            continue
                        k = root
                        prev = best = 0
                        while 2*k in bands:
                            a, b = abs(bands[k]), bands[2*k]
                            peak = a+b
                            if b < 0 and a <= -4*b:
                                peak = -b - a*a/(4*b)
                            saving = a+abs(b)-peak
                            prev, best = best, max(best, prev+saving)
                            k *= 2
                        saved += best
                    return saved
                separate = (bands[0]+sum(abs(c) for k,c in bands.items() if k)
                            - pair_saving(bands))
                # Combine cancellation by the first harmonic with a
                # matching on the unpaid amplitudes. The paid polynomial
                # peaks at zero, independently of the residual angles.
                residual[3] = budget
                bound = min(bound, separate, bound - pair_saving(residual))
                # Each positive harmonic k can pay for negative multiples
                # mk at cost m² by the same cosine inequality. Allocate
                # cheapest ratios first, then match the unused amplitudes.
                remainder = dict(bands)
                trial = bands[0]+sum(abs(c) for k,c in bands.items() if k)
                for m, k in sorted((j//k, k) for k, a in bands.items() if k and a > 0
                                   for j, b in bands.items() if j and b < 0 and j % k == 0):
                    paid = min(-remainder[m*k], Q(remainder[k], m*m))
                    remainder[k] -= m*m*paid
                    remainder[m*k] += paid
                    trial -= 2*paid
                return min(bound, trial - pair_saving(remainder))
            return bands[0]+sum(abs(x) for k, x in bands.items() if k)
        # Bound -F'' at each degree before maximizing over radius.
        # The constant and oscillatory bands share the same radial
        # power, so their cancellation holds throughout the interval.
        curvature = defaultdict(int)
        for (p, k), c in poly.items():
            if p >= 2:
                curvature[p] += abs(c) if k else -c
        # Horner interval evaluation keeps cancellation across degrees.
        # A negative suffix upper bound is multiplied by the smaller
        # radius because both endpoints are nonnegative.
        def curvature_upper(left, right):
            value = 0
            for p in range(max(curvature, default=1), 1, -1):
                value = (right if value > 0 else left)*value + curvature[p]*p*(p-1)
            return value

        # Restrict each Horner multiplication to one half of the
        # interval. Both halves share the same endpoint interpolation.
        mid = (inner+radius)*Q(1, 2)
        # Integrate the two curvature bounds separately. At the
        # midpoint, the Green kernel has equal mass on both halves.
        # A negative bound on -F'' certifies strict convexity.
        # Retain its sign in the midpoint Green integral. Each
        # convex segment still takes its maximum at an endpoint.
        left = curvature_upper(inner, mid)
        right = curvature_upper(mid, radius)
        a, b = endpoint(inside), endpoint(outside)
        half_bend = Q(1, 8)*(radius-inner)**2
        center = (a+b)/2 + (left+right)*half_bend/2
        # A direct angular bound at the midpoint can improve both
        # interpolation segments when the curvature estimate is loose.
        if center > min(a, b):
            center = min(center, endpoint(radial_powers(mid)))

        def segment(x, y, bend):
            low, high = sorted((x, y))
            slope = bend - (high-low)
            return high if slope <= 0 else high + slope**2/(4*bend)

        def refine(lo, hi, x, y, curvature, bend, depth):
            # Stop when the interpolating parabola peaks at an endpoint.
            if bend*curvature <= abs(x-y):
                return max(x, y)
            if depth == 0:
                return segment(x, y, bend*curvature)
            middle = (lo+hi)*Q(1, 2)
            bend /= 4
            first = curvature_upper(lo, middle)
            last = curvature_upper(middle, hi)
            z = min(endpoint(radial_powers(middle)), (x+y)/2 + (first+last)*bend/2)
            # Once the larger child bound is known, the other branch
            # needs no subdivision if its parabola is already below it.
            children = [(lo, middle, x, z, first), (middle, hi, z, y, last)]
            best = max(x, y)
            for child in sorted(children, key=lambda c: segment(c[2], c[3], c[4]*bend),
                                reverse=True):
                if segment(child[2], child[3], child[4]*bend) > best:
                    best = max(best, refine(*child, bend, depth-1))
            return best

        return max(refine(inner, mid, a, center, left, half_bend, 3),
                   refine(mid, radius, center, b, right, half_bend, 3))
    # Within each residue class successive majorants decrease by at
    # least the geometric factor q^3. Charge only the relevant classes.
    tails = [0, 0]
    for j in range(order+1, order+4):
        # Sum the initial residue terms exactly, then bound the remainder.
        amplitude = 1 if j % 3 else 1 + abs(factor)
        ratio = q**3
        # a_k = (d+3k)^(-2) is the moment of x^(3k) against
        # x^(d-1)*(-log x) dx on [0,1]. The geometric sum has kernel
        # 1/((1-ratio)*(1+odds*(1-x^3))). Every even truncation
        # of 1-y+y²-... bounds 1/(1+y) above for all y >= 0.
        d = j+1+3*tail_terms
        odds = ratio/(1-ratio)
        # I_k = integral x^(d-1)*(1-x³)^k dx satisfies
        # I_0=1/d and I_k/I_(k-1)=3k/(d+3k) by parts.
        # Differentiate in d to obtain the log-weighted moments
        # without forming alternating binomial sums.
        best = residue_upper(d, odds)
        series = best/(1-ratio)
        for k in reversed(range(tail_terms)):
            series = Q(1, (j+1+3*k)**2) + ratio*series
        tails[j % 3 != 0] += amplitude**2*R**2*q**j*series
    if joint:
        for key, c in energies[1].items():
            energies[0][key] += c
        return interpolated(energies[0])+sum(tails)
    return tuple(min(upper(poly), interpolated(poly))+tail
                 for poly, tail in zip(energies, tails, strict=True))


def split_motion(radius, s=Q(3, 4), *, coupled=False, lower=Q(4633, 10000), inner=None, sixth=False):
    q = (R/s)**2
    energy = (1-s*s)**-2-1
    b = majorants(radius, inner if sixth else 0)
    factor = 1
    if inner is not None:
        assert coupled and 0 <= inner <= radius < 1
        if sixth:
            assert radius < Q(1, 2)
            factor = 1-4*inner**2
            b[3] = 3*radius
            offset = b[6]-2*radius**2-3*radius**3
            assert offset >= 0
            for j in range(6, 40, 3):
                b[j] -= offset
        else:
            factor = 1-inner**2
            for j in range(3, 40, 3):
                b[j] -= radius
    tail = R**2*q**40/(1-q)
    a = sum(R**2*q**j/(j+1)**2 for j in range(3, 40, 3))+tail/41**2
    def error(multiples):
        return sum(R**2*q**j*b[j]**2/(j+1)**2 for j in range(2, 40)
                   if (j % 3 == 0) == multiples)+4*tail/9
    x = R-lower
    left = energy-x*x/a
    off = radius**2*error(False)
    if sixth and inner is not None:
        # Fourth and fifth moments have opposite cosine terms.
        h = 1-radius**2
        off -= 4*inner**3*min(R**2*q**4*h/25, 2*R**2*q**5*h*h/36)
        assert off > 0
    assert left > 0 and off*x*x < factor**2*a*a*left
    same = radius**2*error(True)
    if coupled:
        used = x*x/a
        assert same*left <= off*used
        return used*same, left*off
    return energy*same, left*off


if __name__ == "__main__":
    same, other = split_motion(Q(7, 100))
    assert same < Q(141, 100000)**2
    assert other < Q(1254, 100000)**2
    assert Q(4633, 10000)-Q(1395, 100000) > Q(22428203, 50000000)

if __name__ == "__main__":
    same, other = split_motion(Q(73, 1000), Q(19, 25))
    assert same < Q(1459, 10**6)**2
    assert other < Q(13067, 10**6)**2
    assert Q(463300-1459-13067, 10**6) > Q(22428203, 50000000)


if __name__ == "__main__":
    same, other = split_motion(Q(3, 40), Q(19, 25), coupled=True)
    assert same < Q(1270, 10**6)**2
    assert other < Q(13433, 10**6)**2
    assert Q(463300-1270-13433, 10**6) > Q(22428203, 50000000)

    lower = Q(46398, 100000)
    assert dual() > lower
    same, other = split_motion(Q(775, 10000), Q(381, 500), coupled=True, lower=lower)
    assert same < Q(1338, 10**6)**2
    assert other < Q(14057, 10**6)**2
    assert lower-Q(15395, 10**6) > Q(22428203, 50000000)

    lower = dual(30, parseval_target=Q(4642, 10000))
    same, other = split_motion(Q(78, 1000), Q(381, 500), coupled=True, lower=lower)
    assert same < Q(1353, 10**6)**2
    assert other < Q(14200, 10**6)**2
    assert lower-Q(15553, 10**6) > Q(22428203, 50000000)

    inner = Q(78, 1000)
    same, other = split_motion(Q(835, 10000), Q(381, 500), coupled=True,
                               lower=lower, inner=inner)
    assert same < Q(1100, 10**6)**2
    assert other < Q(15228, 10**6)**2
    assert lower+inner**2*(R-lower)-Q(16328, 10**6) > Q(22428203, 50000000)

    inner = Q(835, 10000)
    same, other = split_motion(Q(88, 1000), Q(764, 1000), coupled=True,
                               lower=lower, inner=inner, sixth=True)
    assert same < Q(2899, 10**6)**2
    assert other < Q(16086, 10**6)**2
    assert lower+4*inner**2*(R-lower)-Q(18985, 10**6) > Q(22428203, 50000000)

    inner = Q(88, 1000)
    same, other = split_motion(Q(9, 100), Q(759, 1000), coupled=True,
                               lower=lower, inner=inner, sixth=True)
    assert same < Q(3039, 10**6)**2
    assert other < Q(16435, 10**6)**2
    assert lower+4*inner**2*(R-lower)-Q(19474, 10**6) > Q(22428203, 50000000)

    inner = Q(9, 100)
    same, other = split_motion(Q(91, 1000), Q(759, 1000), coupled=True,
                               lower=lower, inner=inner, sixth=True)
    assert same < Q(3106, 10**6)**2
    assert other < Q(16570, 10**6)**2
    assert lower+4*inner**2*(R-lower)-Q(19676, 10**6) > Q(22428203, 50000000)

    inner = Q(91, 1000)
    same, other = split_motion(Q(92, 1000), Q(759, 1000), coupled=True,
                               lower=lower, inner=inner, sixth=True)
    assert same < Q(3175, 10**6)**2
    assert other < Q(16550, 10**6)**2
    assert lower+4*inner**2*(R-lower)-Q(19725, 10**6) > Q(22428203, 50000000)

    inner = Q(92, 1000)
    same, other = split_motion(Q(927, 10000), Q(758, 1000), coupled=True,
                               lower=lower, inner=inner, sixth=True)
    assert same < Q(32242, 10**7)**2
    assert other < Q(16668, 10**6)**2
    assert lower+4*inner**2*(R-lower)-Q(198922, 10**7) > Q(22428203, 50000000)


def angular_check(u, r, s, factor):
    q = (R/s)**2
    energy = (1-s*s)**-2-1
    a = sum(R**2*q**j/(j+1)**2 for j in range(3, 40, 3))
    a += R**2*q**40/(41**2*(1-q))
    x = R-Q(4642, 10000)
    t = x*x/a
    same, off = angular_energy(u, r, q, factor)
    assert 0 < factor <= 1 and 0 < t < energy
    assert off*t < factor**2*a*(energy-t)
    assert same*(energy-t) <= off*t
    margin = R-factor*x-Q(22428203, 50000000)
    first, second = same*t, off*(energy-t)
    rest = margin**2-first-second
    return margin > 0 and rest > 0 and rest**2 > 4*first*second


if __name__ == "__main__":
    u = Q(927, 10000)
    assert angular_check(u, Q(94, 1000), Q(758, 1000), 1-4*u*u)
    for i in (940, 942, 944):
        u = Q(i, 10000)
        assert angular_check(u, u+Q(2, 10000), Q(758, 1000), 1-4*u*u)

    for i, j in ((946, 950), (950, 952), (952, 954), (954, 956)):
        u = Q(i, 10000)
        assert angular_check(u, Q(j, 10000), Q(758, 1000), 1-8*u*u)

    for i, j in ((956, 959), (959, 961), (961, 962)):
        assert angular_check(Q(i, 10000), Q(j, 10000), Q(379, 500), Q(19, 25))


def joint_check(u, r, s, factor, lower=Q(4642, 10000), *, order=24, tail_terms=1):
    assert 0 <= u <= r < 1 and R < s < 1 and 0 <= factor <= 1
    margin = R-factor*(R-lower)-Q(22428203, 50000000)
    error = angular_energy(u, r, (R/s)**2, factor, joint=True, order=order, tail_terms=tail_terms)
    return margin > 0 and margin**2 > ((1-s*s)**-2-1)*error


if __name__ == "__main__":
    assert joint_check(Q(962, 10000), Q(964, 10000), Q(752, 1000), Q(71, 100))


if __name__ == "__main__":
    prices = (194803038, 101897797, 387524537, 546421483, 39026452,
              362528407, 1835331002, 0, 12850184223, 764809222)
    data = tuple((*row[:-1], w) for row, w in zip(DATA, prices, strict=True))
    lower = dual(38, parseval_target=Q(464328, 10**6), data=data)
    assert joint_check(Q(964, 10000), Q(971, 10000), Q(752, 1000), Q(71, 100), lower)

    weights = (3518399798, 3641963584, 3206985349, 7217693204,
               0, 23746836180, 227545335958)
    six = tuple((*row[:-1], w) for row, w in zip(REFINED, weights, strict=True) if w)
    lower = dual(64, parseval_target=Q(468744, 10**6), data=six,
                 parseval_radius=Q(95, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(11767, 100000), Q(3, 4), Q(68, 100), lower)

    shifted = (
        (8200000, 9799298, 1993423, -8886110, 4586615, 3219534246),
        (8200000, 8317688, 5551221, -2845504, 9586610, 3236563543),
        (8196313, 5745388, 8184772, 2889278, 9573508, 2764918531),
        (7735897, 1965753, 9804886, 7061135, 7080985, 6962102712),
        (6831446, -3825403, 9239387, 9434298, 3315721, 23430014634),
        (4397841, -9999999, -17, 9999999, -71, 229133284752),
    )
    lower = dual(64, parseval_target=Q(469318, 10**6), data=shifted,
                 parseval_radius=Q(95, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(1202, 10000), Q(3, 4), Q(68, 100), lower)

    expanded = (
        (8690672, 9876028, 1569730, -9406776, 3393015, 1518055113),
        (8583430, 8841584, 4671870, -5147255, 8573549, 1931444011),
        (8329526, 6548257, 7557798, 1132391, 9935677, 3182341141),
        (7833003, 2575153, 9662741, 6505734, 7594432, 7154941104),
        (6895896, -3520891, 9359664, 9361167, 3516893, 23755276355),
        (4412771, -9999999, -2, 9999999, -31, 231960119964),
    )
    lower = dual(82, parseval_target=Q(470393, 10**6), data=expanded,
                 parseval_radius=Q(95, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(1248, 10000), Q(3, 4), Q(68, 100), lower)

    seven = (
        (8744781, 9921618, 1249587, -9624944, 2713012, 1151194599),
        (8520768, 7878324, 6158896, -2103117, 9776343, 1882783398),
        (8240289, 5502390, 8350071, 3013524, 9535127, 3220015893),
        (7740965, 1715648, 9851727, 7153526, 6987635, 7362699427),
        (6827200, -3990287, 9169383, 9453706, 3259972, 23818474658),
        (4409470, -9999999, 341, 9999999, -151, 229094770759),
        (8675569, 9275271, 3737557, -6808152, 7324551, 1351592084),
    )
    lower = dual(100, parseval_target=Q(470483, 10**6), data=seven,
                 parseval_radius=Q(96, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(12526, 100000), Q(3, 4), Q(68, 100), lower)

    adjusted = (
        (8738607, 9924514, 1226380, -9636411, 2671995, 1133922578),
        (8523012, 7941111, 6077725, -2277361, 9737228, 1853116218),
        (8248940, 5603622, 8282476, 2850443, 9585142, 3161644198),
        (7757539, 1853685, 9826690, 7056841, 7085265, 7199950772),
        (6847635, -3870755, 9220479, 9430901, 3325369, 23639614804),
        (4411521, -9999999, -226, 9999999, 70, 229895479342),
        (8672539, 9301041, 3672957, -6911597, 7227019, 1329964410),
    )
    lower = dual(100, parseval_target=Q(470491, 10**6), data=adjusted,
                 parseval_radius=Q(95, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(1253, 10000), Q(3, 4), Q(675, 1000), lower)

    nine = (
        (8731387, 9926285, 1211963, -9645567, 2638753, 1128453050),
        (8522076, 7989754, 6013635, -2409638, 9705340, 1820234954),
        (8258002, 5721797, 8201281, 2660555, 9639576, 3041354722),
        (7793140, 2136333, 9769138, 6852522, 7283058, 6618967588),
        (6933747, -3402397, 9403386, 9335335, 3584898, 22096360537),
        (4418445, -9999999, 881, 9999999, 161, 233860592679),
        (8667000, 9316978, 3632342, -6974411, 7166420, 1319555968),
        (8780181, -8296537, 5582783, 9538626, -3002432, 82988461),
        (9200000, -9790960, 2033981, -3376048, -9412878, 10947139),
    )
    lower = dual(170, parseval_target=Q(470575, 10**6), data=nine,
                 parseval_radius=Q(95, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(1257, 10000), Q(3, 4), Q(675, 1000), lower)

    twelve = (
        (8728023, 9926291, 1211908, -9645844, 2637741, 1131932341),
        (8519750, 7992592, 6009863, -2414834, 9704048, 1818602810),
        (8257612, 5735354, 8191807, 2641015, 9644948, 3023296101),
        (7798100, 2181437, 9759166, 6819700, 7313800, 6519176891),
        (6947667, -3325491, 9430858, 9318814, 3627629, 21860667560),
        (4419560, -9999999, -173, 9999999, -38, 234547907483),
        (8663855, 9317145, 3631913, -6972646, 7168137, 1322259579),
        (8839129, -8028802, 5961403, 9728500, -2314360, 64824695),
        (9200000, -9761618, 2170435, -1896502, -9818516, 8783916),
        (9140281, -9158961, 4014152, 6456338, -7636470, 13614601),
        (9200000, -9999999, 13, -9999999, 0, 3231808),
        (9200000, -6708655, 7415790, 9397213, 3419410, 2915096),
    )
    lower = dual(170, parseval_target=Q(470586, 10**6), data=twelve,
                 parseval_radius=Q(95, 100), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(12576, 100000), Q(3, 4), Q(67, 100), lower)

    variable_circle = (
        (8748534, 9922530, 1242328, -9632714, 2685293, 1134657916),
        (8517970, 7881893, 6154327, -2103647, 9776229, 1874879263),
        (8244407, 5554880, 8315245, 2957155, 9552759, 3077892569),
        (7779530, 2018280, 9794209, 6934538, 7205010, 6514672899),
        (6945273, -3361769, 9417988, 9327490, 3605263, 21412627597),
        (4401138, -9999999, -388, 9999999, -52, 238274046911),
        (8674551, 9279014, 3728253, -6841103, 7293784, 1355938103),
        (8843482, -7972928, 6035925, 9735937, -2282875, 68384098),
        (9200000, -9768958, 2137155, -1882515, -9821208, 11498221),
        (9178584, -9146609, 4042217, 6436674, -7653052, 13614360),
        (9200000, -9999999, -658, -9999999, -494, 3637729),
        (9200000, -6614482, 7499907, 9401570, 3407411, 4406900),
    )
    lower = dual(104, parseval_target=Q(470613, 10**6), data=variable_circle,
                 parseval_radius=Q(97729, 100000), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(125876, 10**6), Q(3, 4), Q(67, 100), lower)

    outer = (
        (8741958, 9917954, 1278347, -9606774, 2776665, 1180029906),
        (8512630, 7828023, 6222704, -1953398, 9807355, 1885519070),
        (8238018, 5500655, 8351214, 3027221, 9530788, 3090900917),
        (7777278, 1980689, 9801880, 6970995, 7169742, 6489324705),
        (6945430, -3372301, 9414222, 9329354, 3600435, 21544982702),
        (4421544, -9999999, 0, 9999999, 0, 234329908823),
        (8670000, 9247109, 3806700, -6692269, 7430580, 1377142303),
        (8851450, -7950013, 6066076, 9770256, -2131214, 74451247),
        (9400000, -9814400, 1917688, -3836652, -9234722, 5645367),
        (9232332, -9236085, 3833368, 5320129, -8467361, 14307353),
        (9400000, -9999999, 445, -9999999, -1982, 2847464),
        (9400000, -6206771, 7840662, 8160541, 5779753, 2128862),
    )
    lower = dual(150, parseval_target=Q(470625, 10**6), data=outer,
                 parseval_radius=Q(979596, 10**6), scales=(10**7, 10**7, 10**12))
    assert joint_check(Q(0), Q(125934, 10**6), Q(3, 4), Q(67, 100), lower, order=30)

    fine = (
        (87418749, 991797352482, 127820231608, -960685646912, 277638411997, 11799848178),
        (85126182, 782857425392, 622201134286, -195482351866, 980707219362, 18851677174),
        (82381187, 550198617073, 835033820734, 302520092525, 953143007957, 30896428308),
        (77776517, 198363191142, 980128585645, 696891034979, 717177025124, 64841884397),
        (69463743, -336734794232, 941599531835, 932829729274, 360317493582, 215290469781),
        (44216452, -999999999999, -20000, 999999999999, -10000, 2343537689135),
        (86699381, 924728658485, 380626993492, -669291938605, 742999529553, 13770294348),
        (88479571, -787957474439, 615729663468, 981989458629, -188935711660, 750304406),
        (94048968, -973612206776, 228208831588, -201179352714, -979554423215, 54358624),
        (92240377, -916276457595, 400546443320, 588093596715, -808792879235, 146665960),
        (94767597, -997243017374, 74204880548, -893776490961, -448512635500, 34489445),
        (94759732, -606219678383, 795297240998, 738812548043, 673910987336, 13356044),
    )
    lower = dual(140, parseval_target=Q(47062635096282538, 10**17), data=fine,
                 parseval_radius=Q(9795885, 10000000), scales=(10**8, 10**12, 10**13))
    # Keep the previous target for the historical endpoint comparisons.
    refined = lower
    lower = Q(47062635096250, 10**14)
    assert refined > lower
    assert joint_check(Q(0), Q(125942741319, 10**12), Q(750469, 10**6), Q(669615, 10**6), lower, order=40)
    assert not joint_check(Q(0), Q(125942741320, 10**12), Q(750469, 10**6), Q(669615, 10**6), lower, order=40)
    assert joint_check(Q(0), Q(125942741317, 10**12), Q(750469, 10**6), Q(669615, 10**6), lower, order=40, tail_terms=8)
    assert joint_check(Q(0), Q(125942741601, 10**12), Q(750469, 10**6), Q(669615, 10**6), lower, order=60)
    assert not joint_check(Q(0), Q(125942741602, 10**12), Q(750469, 10**6), Q(669615, 10**6), lower, order=60)
    assert joint_check(Q(0), Q(125942741602, 10**12), Q(75046858, 10**8), Q(66961488, 10**8), lower, order=60)
    assert not joint_check(Q(0), Q(125942741603, 10**12), Q(75046858, 10**8), Q(66961488, 10**8), lower, order=60)
    assert joint_check(Q(0), Q(125942741603, 10**12), Q(75046858, 10**8), Q(66961488, 10**8), refined, order=60)
    assert not joint_check(Q(0), Q(125942741604, 10**12), Q(75046858, 10**8), Q(66961488, 10**8), refined, order=60)

    def normalize_pair(a, b):
        """Round each coordinate of the unit direction toward zero."""
        norm_sq = a*a + b*b
        assert norm_sq > 0
        return tuple((-1 if x < 0 else 1)*isqrt(x*x*10**32//norm_sq)
                     for x in (a, b))

    normalized = tuple((r, *normalize_pair(a, b), *normalize_pair(c, d), w)
                       for r, a, b, c, d, w in fine)
    improved = dual(140, parseval_target=Q(47062635096332950, 10**17), data=normalized,
                    parseval_radius=Q(97958926, 10**8), scales=(10**8, 10**16, 10**13))
    assert joint_check(Q(0), Q(125942741605, 10**12), Q(75046858, 10**8), Q(66961488, 10**8), improved, order=60)
    assert not joint_check(Q(0), Q(125942741606, 10**12), Q(75046858, 10**8), Q(66961488, 10**8), improved, order=60)

    # Four outer samples selected by the directional derivative of
    # the truncated dual. Refit all sixteen prices simultaneously.
    expanded = (
        (87418749, 9917973524, 1278202316, -9606856469, 2776384119, 11799813140),
        (85126182, 7828574253, 6222011342, -1954823518, 9807072193, 18847518023),
        (82381187, 5501986170, 8350338207, 3025200925, 9531430079, 30916055258),
        (77776517, 1983631911, 9801285856, 6968910349, 7171770251, 64793725397),
        (69463743, -3367347942, 9415995318, 9328297292, 3603174935, 215338315562),
        (44216452, -9999999999, -200, 9999999999, -100, 2343491735276),
        (86699381, 9247286584, 3806269934, -6692919386, 7429995295, 13772313590),
        (88479571, -7879574744, 6157296634, 9819894586, -1889357116, 749816759),
        (94048968, -9736122067, 2282088315, -2011793527, -9795544232, 54583405),
        (92240377, -9162764575, 4005464433, 5880935967, -8087928792, 146743287),
        (94767597, -9972430173, 742048805, -8937764909, -4485126355, 34660922),
        (94759732, -6062196783, 7952972409, 7388125480, 6739109873, 12868902),
        (96899999, -1818765774, 9833213668, 9901580689, -1399535585, 1353581),
        (96899999, -4827618036, 8757517005, -4100464582, 9120646369, 876476),
        (96899999, 3113243357, 9503037187, 6972692685, 7168092961, 876826),
        (96899999, -974861366, 9952368829, 8414210004, 5403801439, 767799),
    )
    expanded_bound = dual(220, parseval_target=Q(47062763382250, 10**14), data=expanded,
                          parseval_radius=Q(97958961, 10**8), scales=(10**8, 10**10, 10**13))
    assert joint_check(Q(0), Q(125948, 10**6), Q(75046858, 10**8), Q(66961488, 10**8),
                       expanded_bound, order=60)

    outer_samples = (
        (96900000, 10000000000, 0, -10000000000, 0),
        (96900000, 9635782789, 2674264390, -7909892976, 6118299854),
        (96900000, 8486542135, 5289480369, -3135641962, 9495670038),
        (96900000, 6389887497, 7692160799, 2695551814, 9629849449),
        (96900000, -2773520360, 9607683633, 5041843761, -8635960368),
        (96900000, 2461814314, 9692237630, 9835887544, 1804249486),
        (96900000, 3701213216, 9289834267, 1862006926, 9825117312),
        (96900000, -3835433910, 9235228568, -9099517461, -4147141420),
        (96900000, -6810725890, 7322159029, 9943262534, 1063734072),
        (96900000, -5313647110, 8471431660, 1328033094, 9911424120),
        (96900000, -2329664508, 9724847725, 7614383381, -6482373463),
        (96900000, -10000000000, 0, -10000000000, 0),
        (96900000, -9885816655, 1506860660, -5935876613, -8047693385),
        (96900000, -406658086, 9991728038, 4793868964, 8776036710),
        (96900000, 5978760869, 8015885382, 7461130123, 6658193244),
        (96900000, 6746734970, 7381163000, -2176307407, 9760311781),
    )
    refit = (
        11793824837, 18838742001, 30924467758, 64762930567, 215402506894, 2343454050963,
        13772064279, 745757074, 54518887, 149143675, 33760880, 12739728,
        1035807, 792313, 938393, 978993, 1001761, 1852445,
        1751154, 886683, 729278, 695956, 686691, 677718,
        431475, 477354, 526837, 356301, 505038, 296903,
        390153, 388493,
    )
    samples = tuple(row[:-1] for row in expanded) + outer_samples
    extended = tuple((*row, w) for row, w in zip(samples, refit, strict=True))
    extended_bound = dual(220, parseval_target=Q(47062985, 10**8), data=extended,
                          parseval_radius=Q(97958961, 10**8), scales=(10**8, 10**10, 10**13))
    assert joint_check(Q(0), Q(125957, 10**6), Q(75046858, 10**8), Q(66961488, 10**8),
                       extended_bound, order=60)

    # Jointly rotate both contractions in the twenty outer rows.
    rotations = (
        (-1714366414, 9851951471, 9954514878, -952698028),
        (-4812975338, 8765572907, -4506604143, 8926954637),
        (3054262365, 9522157392, 7134375131, 7007188558),
        (-1023257308, 9947509461, 8648781057, 5019819341),
        (10000000000, 0, -10000000000, 0),
        (9634480492, 2678952341, -8059163188, 5920294646),
        (8485295573, 5291479852, -3559628611, 9345001024),
        (6422853220, 7664656320, 2259626041, 9741359769),
        (-2790710325, 9602704612, 4648252684, -8854024338),
        (2401778169, 9707289097, 9887340763, 1496827522),
        (3694316150, 9292579199, 1755358956, 9844730312),
        (-3825289984, 9239434859, -8903747369, -4552283249),
        (-6794127371, 7337563168, 9966610026, 816507551),
        (-5281997071, 8491201737, 880825116, 9961131818),
        (-2309575000, 9729638396, 7898283484, -6133279547),
        (-10000000000, 0, -10000000000, 0),
        (-9884011809, 1518654192, -5914332046, -8063539944),
        (-446132322, 9990043340, 4935100166, 8697401126),
        (6038951860, 7970637391, 7154059419, 6987090512),
        (6678206049, 7443222686, -1735038457, 9848331917),
    )
    rotated_prices = (
        11793585604, 18835057429, 30929546353, 64744679131, 215424323876, 2343456544043,
        13771718466, 743010304, 54797485, 150477102, 35108406, 13419562,
        1210914, 998952, 1139906, 979229, 1298084, 2466143,
        2480031, 910121, 1030860, 1029186, 1196663, 967004,
        604545, 511875, 742537, 121945, 221166, 743040,
        806767, 662823,
    )
    rotated = samples[:12] + tuple((row[0], *pair) for row, pair in
                                  zip(samples[12:], rotations, strict=True))
    rotated_data = tuple((*row, w) for row, w in zip(rotated, rotated_prices, strict=True))
    rotated_bound = dual(220, parseval_target=Q(4706309479, 10**10), data=rotated_data,
                         parseval_radius=Q(98599930, 10**8), scales=(10**8, 10**10, 10**13))
    assert joint_check(Q(0), Q(125962, 10**6), Q(75046858, 10**8), Q(66961488, 10**8),
                       rotated_bound, order=60)

    # Vary the twenty outer radii independently at the fitted angles.
    radial_grid = (
        96187940, 97088587, 96155837, 96352713, 96994138, 96966438,
        96787119, 96874645, 97149669, 97041440, 97043994, 97385996,
        96525710, 96802335, 96833191, 95066095, 95000000, 97160930,
        97248827, 97223587,
    )
    radial_prices = (
        11795070460, 18836220047, 30931965288, 64735030462, 215426266527, 2343453443971,
        13769843079, 742436670, 52218958, 151845957, 28235212, 13446267,
        2343690, 918831, 2631487, 1311064, 1205558, 2394434,
        2661943, 692594, 808988, 617924, 738317, 705615,
        823566, 613397, 546335, 3766720, 4874125, 474919,
        777910, 722400,
    )
    radial_rows = rotated[:12] + tuple((r, *pair) for r, pair in
                                       zip(radial_grid, rotations, strict=True))
    radial_data = tuple((*row, w) for row, w in zip(radial_rows, radial_prices, strict=True))
    radial_bound = dual(220, parseval_target=Q(4706312832, 10**10), data=radial_data,
                        parseval_radius=Q(98622331, 10**8), scales=(10**8, 10**10, 10**13))
    assert joint_check(Q(0), Q(125963, 10**6), Q(75046858, 10**8), Q(66961488, 10**8),
                       radial_bound, order=60)

    # Joint fit of radii and both directions for the outer samples.
    joint_outer = (
        (96129531, -1672010086, 9859228279, 9978612336, -653678693),
        (97245235, -4738880308, 8805851089, -4772344793, 8787759963),
        (96165648, 3071011451, 9516768814, 6920980777, 7218034710),
        (96352676, -1005164000, 9949354015, 8795461389, 4758136078),
        (96986617, 10000000000, 0, -10000000000, 0),
        (96948788, 9634212606, 2679915566, -8119888086, 5836730031),
        (96760921, 8485993020, 5290361278, -3548566502, 9349207227),
        (96936100, 6398026874, 7685392124, 2550806244, 9669197872),
        (97176679, -2831528722, 9590747890, 4380580238, -8989466990),
        (97261152, 2305732781, 9730549642, 9927789883, 1199578268),
        (97255755, 3772615343, 9261067620, 1459271493, 9892953386),
        (97413978, -3811558150, 9245108137, -8874896371, -4608276726),
        (95834035, -6707987684, 7416394084, 9937633835, 1115093603),
        (96808341, -5278252348, 8493530016, 766432347, 9970585813),
        (96790961, -2292052115, 9733781233, 8078700311, -5893606814),
        (95062502, -10000000000, 0, -10000000000, 0),
        (94837493, -9899540663, 1413893440, -6153540710, -7882508275),
        (97321439, -368754567, 9993198690, 4671996640, 8841518387),
        (97504153, 5949218843, 8037835228, 7360421608, 6769356966),
        (97572038, 6773029150, 7357042620, -2029663390, 9791857153),
    )
    joint_prices = (
        11795507594, 18836181180, 30933486766, 64729668383, 215428501334, 2343458041289,
        13768918899, 742512409, 52141519, 152119619, 25443897, 12212427,
        2368271, 728589, 3147738, 1420010, 1222379, 2464747,
        2760612, 1416578, 769728, 456879, 539821, 659644,
        1720621, 970485, 769288, 4638971, 6905354, 350003,
        447520, 356950,
    )
    joint_data = tuple((*row, w) for row, w in
                       zip(samples[:12] + joint_outer, joint_prices, strict=True))
    joint_bound = dual(220, parseval_target=Q(4706313626, 10**10), data=joint_data,
                       parseval_radius=Q(98626491, 10**8), scales=(10**8, 10**10, 10**13))
    assert joint_check(Q(0), Q(125964, 10**6), Q(75046858, 10**8), Q(66961488, 10**8),
                       joint_bound, order=60)

    # Twelve further positive-price samples at radius .979.
    shell = (
        (97900000, -8533062905, 5214099869, 9490968761, -3149843165),
        (97900000, 8098464755, 5866418720, 5578129311, 8299667064),
        (97900000, 8804849108, 4740741733, -9344416670, 3561162323),
        (97900000, 9450976457, 3267880657, -858620226, 9963070375),
        (97900000, 9774834630, 2110120362, -9794408306, -2017316514),
        (97900000, 9981727994, 604240215, -6461846686, 7631810886),
        (97900000, -9485181758, 3167227020, 3264712521, -9452071315),
        (97900000, 4410292280, 8974927408, -8824247814, 4704535101),
        (97900000, 1568717007, 9876189900, 4442063545, -8959245027),
        (97900000, 5468731685, 8372154665, 9511121320, -3088457741),
        (97900000, 320914069, 9994849381, -5637575902, 8259403001),
        (97900000, 7118664333, 7023148731, -8767048027, 4810287816),
    )
    shell_prices = (
        11795100228, 18834873856, 30935662848, 64726338655, 215434920043, 2343455299350,
        13769071011, 741239722, 51245827, 151916234, 24084617, 11864081,
        2338892, 795324, 3207765, 1501810, 1102142, 2195127,
        2508997, 1499524, 819596, 477908, 535954, 730622,
        2209016, 1098141, 827004, 5232885, 8407812, 361102,
        422851, 334603, 220449, 225849, 227831, 237160,
        238580, 232836, 173156, 133564, 112516, 135812,
        102225, 124077,
    )
    shell_data = tuple((*row, w) for row, w in
                       zip(samples[:12] + joint_outer + shell, shell_prices, strict=True))
    shell_bound = dual(220, parseval_target=Q(47063192227671939, 10**17), data=shell_data,
                       parseval_radius=Q(98626491, 10**8), scales=(10**8, 10**10, 10**13))
    def shell_check(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**12), Q(75046858, 10**8),
                           Q(66961488, 10**8), shell_bound, order=60)

    assert shell_check(125966789560)
    assert not shell_check(125966789561)

    # Optimize the Parseval radius again with the 44 prices fixed.
    fixed_price_bound = dual(280, parseval_target=Q(470631947, 10**9), data=shell_data,
                             parseval_radius=Q(98691368, 10**8), scales=(10**8, 10**10, 10**13))
    assert joint_check(Q(0), Q(12596689, 10**8), Q(75046858, 10**8), Q(66961488, 10**8),
                       fixed_price_bound, order=60)

    # Refit all prices at each trial radius with 281 retained indices.
    refitted_prices = (
        117948407477, 188342195114, 309364274116, 647235714412, 2154395122682, 23434565795220,
        137688211933, 7403541007, 512283900, 1519316988, 242671974, 117539134,
        23863920, 8358480, 32901763, 15382912, 11466641, 22726179,
        25918343, 15691913, 8594191, 5213436, 5720567, 7921569,
        24414179, 11553542, 8388469, 51682379, 84485758, 3983291,
        4488039, 3542574, 3033438, 2772020, 2737943, 2809567,
        2808509, 2697953, 2159974, 1720967, 1511238, 1725116,
        1352772, 1560825,
    )
    refitted_data = tuple((*row[:-1], w) for row, w in
                          zip(shell_data, refitted_prices, strict=True))
    refitted_bound = dual(280, parseval_target=Q(470632002, 10**9), data=refitted_data,
                          parseval_radius=Q(98856333, 10**8), scales=(10**8, 10**10, 10**14))
    def refitted_check(endpoint, order):
        return joint_check(Q(0), Q(endpoint, 10**10), Q(75046858, 10**8),
                           Q(66961488, 10**8), refitted_bound, order=order)

    for order in (60, 90):
        assert refitted_check(1259671336, order)
        assert not refitted_check(1259671337, order)

    # Fit a parabola to the squared margin at F and F ± 10^-5.
    # The exact check is independent of the interpolation model.
    assert joint_check(Q(0), Q(125967134, 10**9), Q(75046858, 10**8),
                       Q(66958402, 10**8), refitted_bound, order=60)

    # Keep the same prices and move the first omitted index to 342.
    longer_bound = dual(340, certificate_grid=10**18, parseval_target=Q(47063200260520, 10**14), data=refitted_data,
                        parseval_radius=Q(98856333, 10**8), scales=(10**8, 10**10, 10**14))

    def longer_check(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**13), Q(75046745, 10**8),
                           Q(66958409, 10**8), Q(47063200260, 10**11), order=60, tail_terms=8)

    assert longer_check(1259671365000)
    assert longer_check(1259671367213)
    assert not longer_check(1259671367214)

    assert longer_bound >= Q(470632002605378321, 10**18)
    print("Parseval grid numerator at scale 10^18", longer_bound*10**18)
    assert joint_check(Q(0), Q(12596713674, 10**11), Q(75046745, 10**8),
                       Q(66958409, 10**8), longer_bound, order=60, tail_terms=8)

    # Adjacent grid points for these fixed prices and contractions.
    def fitted_margin(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**14), Q(75046745, 10**8),
                           Q(66958409, 10**8), longer_bound, order=60, tail_terms=8)

    assert fitted_margin(12596713674459)
    assert not fitted_margin(12596713674460)

    # Refine the endpoint using only the certified lower bound,
    # so this comparison is independent of additional dual precision.
    def certified_margin(endpoint, order=60):
        return joint_check(Q(0), Q(endpoint, 10**16), Q(75046745, 10**8),
                           Q(66958409, 10**8), Q(470632002605378321, 10**18),
                           order=order, tail_terms=8)

    assert certified_margin(1259671367445978)
    assert not certified_margin(1259671367445979)

    # Six extra angular orders gain 84 grid steps at the same prices.
    assert certified_margin(1259671367446062, 66)
    assert not certified_margin(1259671367446063, 66)

    # Refine the radius and contraction on the billionth grid.
    # The dual prices and certified lower bound remain unchanged.
    def refined_margin(endpoint, grid=10**16, order=72, radius=Q(750467454, 10**9)):
        return joint_check(Q(0), Q(endpoint, grid), radius,
                           Q(669584086, 10**9), Q(470632002605378321, 10**18),
                           order=order, tail_terms=8)

    assert refined_margin(1259671367446067)
    assert not refined_margin(1259671367446068)

    assert refined_margin(12596713674460673, 10**17)
    assert not refined_margin(12596713674460674, 10**17)

    # Six more angular orders cross the previous failing endpoint.
    assert refined_margin(125967136744606752, 10**18, 78)
    assert not refined_margin(125967136744606753, 10**18, 78)

    assert refined_margin(1259671367446067540, 10**19, 84)
    assert not refined_margin(1259671367446067541, 10**19, 84)

    # Decrease the radius by 10^-10, keeping the contraction fixed.
    adjusted_radius = Q(7504674539, 10**10)
    assert refined_margin(1259671367446067541, 10**19, 84, adjusted_radius)
    assert not refined_margin(1259671367446067542, 10**19, 84, adjusted_radius)

    assert refined_margin(12596713674460675415, 10**20, 90, adjusted_radius)
    assert not refined_margin(12596713674460675416, 10**20, 90, adjusted_radius)

    # Move the first omitted index to 534 with the same prices.
    # dual(532, certificate_grid=10**26, parseval_target=Q(4706320026053826362548,10**22),
    #      data=refitted_data, parseval_radius=Q(98856333,10**8),
    #      scales=(10**8,10**10,10**14)) returns this bound.
    deeper_bound = Q(47063200260538263713538739, 10**26)
    assert deeper_bound > Q(4706320026053826362548, 10**22)

    def deeper_check(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=102, tail_terms=16)

    assert deeper_check(12596713674462538370000)
    assert not deeper_check(12596713674462538380000)

    # Locate the transition on the 10^20 grid between those endpoints.
    def deeper_refined(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**20), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=102, tail_terms=16)

    assert deeper_refined(12596713674462538373)
    assert not deeper_refined(12596713674462538374)

    def deeper_finer(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**21), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=102, tail_terms=16)

    assert deeper_finer(125967136744625383739)
    assert not deeper_finer(125967136744625383740)

    # Adjacent endpoints on the 10^22 and 10^23 grids.
    def deeper_grid(endpoint, grid):
        return joint_check(Q(0), Q(endpoint, grid), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=102, tail_terms=16)

    assert deeper_grid(1259671367446253837397, 10**22)
    assert not deeper_grid(1259671367446253837398, 10**22)
    assert deeper_grid(12596713674462538373976, 10**23)
    assert not deeper_grid(12596713674462538373977, 10**23)

    # Six more angular orders cross the next 10^23 grid point.
    def deeper_order(endpoint, grid):
        return joint_check(Q(0), Q(endpoint, grid), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=108, tail_terms=16)

    assert deeper_order(12596713674462538373977, 10**23)
    assert not deeper_order(12596713674462538373978, 10**23)

    # Resolve the transition on the 10^24 grid between those endpoints.
    def deeper_quad(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=108, tail_terms=16)

    assert deeper_quad(125967136744625383739773)
    assert not deeper_quad(125967136744625383739774)

    # Six more angular orders cross that 10^24 endpoint.
    def deeper_quad114(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_bound,
                           order=114, tail_terms=16)

    assert deeper_quad114(125967136744625383739774)
    assert not deeper_quad114(125967136744625383739775)

    # Four deeper dual terms at the same certificate grid strengthen L.
    deeper_544_bound = Q(47063200260538263716452225, 10**26)
    assert deeper_544_bound > deeper_bound

    def deeper_544(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_544_bound,
                           order=108, tail_terms=16)

    assert deeper_544(125967136744625383865500)
    assert not deeper_544(125967136744625383865550)

    # Further truncation through 552 terms strengthens L again.
    deeper_552_bound = Q(47063200260538263717363565, 10**26)
    assert deeper_552_bound > deeper_544_bound

    def deeper_552(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_552_bound,
                           order=108, tail_terms=16)

    assert deeper_552(125967136744625383904500)
    assert not deeper_552(125967136744625383905500)

    # Four more dual terms raise the lower bound again.
    deeper_556_bound = Q(47063200260538263717808245, 10**26)
    assert deeper_556_bound > deeper_552_bound

    def deeper_556(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_556_bound,
                           order=108, tail_terms=16)

    assert deeper_556(125967136744625383923500)
    assert not deeper_556(125967136744625383925500)

    # The 560-term dual gives the strongest certified lower bound here.
    deeper_560_bound = Q(47063200260538263718047458, 10**26)
    assert deeper_560_bound > deeper_556_bound

    def deeper_560(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=108, tail_terms=16)

    assert deeper_560(125967136744625383934000)
    assert not deeper_560(125967136744625383934500)

    # Six more angular orders improve the passing 10^24 endpoint.
    def deeper_560_114(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**24), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=114, tail_terms=16)

    assert deeper_560_114(125967136744625383934350)
    assert not deeper_560_114(125967136744625383934400)

    # Resolve the order-114 transition on the 10^25 grid.
    def deeper_560_114_fine(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**25), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=114, tail_terms=16)

    assert deeper_560_114_fine(1259671367446253839343822)
    assert not deeper_560_114_fine(1259671367446253839343823)

    # Adjacent endpoints on the 10^26 grid.
    def deeper_560_114_finer(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**26), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=114, tail_terms=16)

    assert deeper_560_114_finer(12596713674462538393438220)
    assert not deeper_560_114_finer(12596713674462538393438221)

    # Adjacent endpoints on the 10^27 grid.
    def deeper_560_114_finest(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**27), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=114, tail_terms=16)

    assert deeper_560_114_finest(125967136744625383934382206)
    assert not deeper_560_114_finest(125967136744625383934382207)

    # Adjacent endpoints on the 10^28 grid.
    def deeper_560_114_grid28(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**28), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=114, tail_terms=16)

    assert deeper_560_114_grid28(1259671367446253839343822065)
    assert not deeper_560_114_grid28(1259671367446253839343822066)

    # Adjacent endpoints on the 10^29 grid.
    def deeper_560_114_grid29(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**29), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_560_bound,
                           order=114, tail_terms=16)

    assert deeper_560_114_grid29(12596713674462538393438220655)
    assert not deeper_560_114_grid29(12596713674462538393438220656)

    # The 561-term dual gives a stronger lower bound at the same grid.
    deeper_561_bound = Q(47063200260538263718079333, 10**26)
    assert deeper_561_bound > deeper_560_bound

    def deeper_561(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_561_bound,
                           order=114, tail_terms=16)

    assert deeper_561(12596713674462538393575)
    assert not deeper_561(12596713674462538393576)

    def deeper_561_fine(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**25), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_561_bound,
                           order=114, tail_terms=16)

    assert deeper_561_fine(1259671367446253839357580)
    assert not deeper_561_fine(1259671367446253839357581)

    def deeper_561_finer(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**26), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_561_bound,
                           order=114, tail_terms=16)

    assert deeper_561_finer(12596713674462538393575801)
    assert not deeper_561_finer(12596713674462538393575802)

    # Two extra dual terms raise the lower bound again.
    deeper_562_bound = Q(47063200260538263718132052, 10**26)
    assert deeper_562_bound > deeper_561_bound

    def deeper_562(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_562_bound,
                           order=114, tail_terms=16)

    assert deeper_562(12596713674462538393803)
    assert not deeper_562(12596713674462538393804)

    def deeper_562_fine(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**25), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_562_bound,
                           order=114, tail_terms=16)

    assert deeper_562_fine(1259671367446253839380335)
    assert not deeper_562_fine(1259671367446253839380336)

    # The 563-term dual strengthens the same certificate.
    deeper_563_bound = Q(47063200260538263718181510, 10**26)
    assert deeper_563_bound > deeper_562_bound

    def deeper_563(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_563_bound,
                           order=114, tail_terms=16)

    assert deeper_563(12596713674462538394016)
    assert not deeper_563(12596713674462538394017)

    deeper_564_bound = Q(47063200260538263718254657, 10**26)
    assert deeper_564_bound > deeper_563_bound

    def deeper_564(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_564_bound,
                           order=114, tail_terms=16)

    assert deeper_564(12596713674462538394332)
    assert not deeper_564(12596713674462538394333)

    deeper_565_bound = Q(47063200260538263718343086, 10**26)
    assert deeper_565_bound > deeper_564_bound

    def deeper_565(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_565_bound,
                           order=114, tail_terms=16)

    assert deeper_565(12596713674462538394714)
    assert not deeper_565(12596713674462538394715)

    deeper_566_bound = Q(47063200260538263718400095, 10**26)
    assert deeper_566_bound > deeper_565_bound

    def deeper_566(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_566_bound,
                           order=114, tail_terms=16)

    assert deeper_566(12596713674462538394960)
    assert not deeper_566(12596713674462538394961)

    deeper_567_bound = Q(47063200260538263718439645, 10**26)
    assert deeper_567_bound > deeper_566_bound

    def deeper_567(endpoint):
        return joint_check(Q(0), Q(endpoint, 10**23), Q(750467453900486, 10**15),
                           Q(669584086001629, 10**15), deeper_567_bound,
                           order=114, tail_terms=16)

    assert deeper_567(12596713674462538395131)
    assert not deeper_567(12596713674462538395132)

    deeper_568_bound = Q(47063200260538263718472896, 10**26)
    assert deeper_568_bound > deeper_567_bound
