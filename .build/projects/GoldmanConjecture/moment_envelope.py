"""Exact feasible interval for the Goodman squared-index moment determinant."""

from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import comb, isqrt, prod


def _pool_blocks(policies):
    from heapq import merge

    def blocks(i, policy):
        for (d, v, x), (e, w, y) in pairwise(policy):
            yield Q(w-v)/(e-d), i, e-d, Q(y-x)/(e-d)

    streams = (blocks(i, p) for i, p in enumerate(policies))
    return merge(*streams, key=lambda row: row[:2])


def pool_bands(policies, total):
    """Minimize summed convex band losses at fixed total length.

    Input nonempty exact (length, loss, start) policies from _band_policy.
    Return cost, supporting price and nested (length, start) choices.
    """
    policies = tuple(policies)
    left = Q(total)
    if not policies or not 0 <= left <= len(policies):
        raise ValueError("need nonempty policies and feasible total length")
    loss = sum(p[0][1] for p in policies)
    lengths = [Q(0)]*len(policies)
    starts = [p[0][2] for p in policies]
    for price, i, width, drift in _pool_blocks(policies):
        take = min(left, width)
        loss += price*take
        lengths[i] += take
        starts[i] += drift*take
        left -= take
        if not left:
            return loss, price, tuple(zip(lengths, starts))
    raise ValueError("incomplete policies")


def pool_band_ranges(policies, total):
    """Return pool_bands output plus sharp optimal length intervals.

    As in pool_bands, assume convex policies spanning [0, 1].
    A vector in the intervals is optimal iff its entries sum to total.
    """
    policies = tuple(policies)
    total = Q(total)
    loss, price, bands = pool_bands(policies, total)

    def contacts(policy):
        # The minimizers of V(d) - price*d form a closed interval.
        best = policy[0][1]
        lo = hi = Q(0)
        for d, v, _ in policy:
            reduced = v - price*d
            if reduced < best:
                best, lo = reduced, d
            if reduced == best:
                hi = d
        return lo, hi

    bounds = tuple(map(contacts, policies))
    spare = sum(hi for _, hi in bounds) - total
    residual = total - sum(lo for lo, _ in bounds)
    ranges = tuple((max(lo, hi-spare), min(hi, lo+residual))
                   for lo, hi in bounds)
    return loss, price, bands, ranges


def pool_group_profile(policies, total, group):
    """Knots (group length, minimum total loss) for a set of band indices.

    Assumes the same exact convex unit policies as pool_bands.
    """
    from heapq import merge

    policies, total, group = tuple(policies), Q(total), frozenset(group)
    if not policies or not 0 <= total <= len(policies) or not group <= set(range(len(policies))):
        raise ValueError("invalid pool, total or group")
    left = [p for i, p in enumerate(policies) if i in group]
    right = [p for i, p in enumerate(policies) if i not in group]
    lo, hi = max(0, total-len(right)), min(total, len(left))

    def edges(pool, reflected):
        x = total if reflected else Q(0)
        rows = []
        for price, _, width, _ in _pool_blocks(pool):
            y = x-width if reflected else x+width
            if min(x, y) < hi and lo < max(x, y):
                rows.append((max(lo, min(x, y)), -price if reflected else price))
            x = y
        if reflected:
            rows.reverse()
        return rows

    cost = (pool_bands(left, lo)[0] if left else 0) + (
        pool_bands(right, total-lo)[0] if right else 0)
    knots = [(lo, cost)]
    if lo == hi:
        return tuple(knots)
    a, b = edges(left, False), edges(right, True)
    # Both lists begin at lo. Apply simultaneous changes before integrating.
    changes = ([(x, s-t) for (_, t), (x, s) in pairwise(rows)] for rows in (a, b))
    slope = a[0][1]+b[0][1]
    for x, delta in merge(*changes):
        y, v = knots[-1]
        if delta and x != y:
            knots.append((x, v+slope*(x-y)))
        slope += delta
    y, v = knots[-1]
    knots.append((hi, v+slope*(hi-y)))
    return tuple(knots)


def pool_group_reserve(profile, width):
    """Least budget and all starts supporting a whole interval of given width."""
    width = Q(width)
    a, b = profile[0][0], profile[-1][0]
    if not 0 <= width <= b-a:
        raise ValueError("width outside profile domain")
    # At budget B each left/right constraint is intercept + rate*B.
    left, right = [(a, 0)], [(b, 0)]
    budget = min(v for _, v in profile)
    for (x, v), (y, w) in pairwise(profile):
        if v != w:
            rate = Q(y-x)/(w-v)
            (left if rate < 0 else right).append((x-v*rate, rate))
    for x, u in left:
        for y, z in right:
            if z > u:
                budget = max(budget, (x+width-y)/(z-u))
    lo, hi = pool_group_budget(profile, budget)
    return budget, (lo, hi-width)


def pool_group_budget(profile, budget):
    """Sharp closed sublevel interval of a group profile, or None."""
    budget = Q(budget)
    if min(v for _, v in profile) > budget:
        return None
    lo, hi = profile[0][0], profile[-1][0]
    for (x, v), (y, w) in pairwise(profile):
        if v != w:
            root = x+(budget-v)*(y-x)/(w-v)
            if v > w:
                lo = max(lo, root)
            else:
                hi = min(hi, root)
    return lo, hi


def moments(weights):
    return tuple(sum(w * j**(2*r) for j, w in enumerate(weights, 1))
                 for r in range(3))


def envelope(p, mass, first):
    """Return (determinant, attaining weights) for the minimum and maximum."""
    if p < 1 or mass < 0 or not mass <= first <= p*p*mass:
        raise ValueError("infeasible moments")
    if not mass or p == 1:
        point = (0, (mass,) + (0,) * (p-1))
        return point, point

    def chord(i, j):
        a, b = i*i, j*j
        w = [0] * p
        w[i-1] = Q(b*mass-first, b-a)
        w[j-1] = Q(first-a*mass, b-a)
        return (first-a*mass)*(b*mass-first), tuple(w)

    k = min(p-1, isqrt(first // mass))
    return chord(k, k+1), chord(1, p)


def third(weights):
    return sum(w*j**6 for j, w in enumerate(weights, 1))


def cubic_envelope(p, m, s, t):
    """Sharp third moments on the square grid for fixed moments m,s,t."""
    (lo, left), (hi, _) = envelope(p, m, s)
    if (not m and t) or not lo <= m*t-s*s <= hi:
        raise ValueError("infeasible second moment")
    if p <= 2 or not m:
        point = third(left), left
        return point, point

    def fan(endpoint, sign):
        # Tilt by sign*(x-e), removing the endpoint from the grid.
        e = endpoint**2
        u, v = sign*(s-e*m), sign*(t-e*s)
        w = [0]*p
        if u:
            k = min(p-1 if sign == 1 else p-2, isqrt(v // u))
            a, b = k*k, (k+1)**2
            w[k-1] = Q(b*u-v, (b-a)*sign*(a-e))
            w[k] = Q(v-a*u, (b-a)*sign*(b-e))
        w[endpoint-1] = m-sum(w)
        return third(w), tuple(w)

    return fan(1, 1), fan(p, -1)


def fourth(weights):
    return sum(w*j**8 for j, w in enumerate(weights, 1))


def quartic_envelope(p, m, s, t, r):
    """Sharp fourth moments and sparse witnesses for prescribed moments 0..3."""
    (lo, left), (hi, _) = cubic_envelope(p, m, s, t)
    if not lo <= r <= hi:
        raise ValueError("infeasible third moment")
    if p <= 3 or not m:
        point = fourth(left), left
        return point, point

    def recover(candidates):
        for indices in candidates:
            nodes = [i*i for i in indices]
            w = [0]*p
            for i, x in zip(indices, nodes):
                # Integrate the Lagrange basis polynomial at x.
                a, b, c = (y for y in nodes if y != x)
                numerator = r-(a+b+c)*t+(a*b+a*c+b*c)*s-a*b*c*m
                w[i-1] = Q(numerator, (x-a)*(x-b)*(x-c))
                if w[i-1] < 0:
                    break
            else:
                return fourth(w), tuple(w)
        raise AssertionError("no supporting quartic for feasible moments")

    lower = ((i, i+1, j, j+1) for i in range(1, p-2)
             for j in range(i+2, p))
    upper = ((1, i, i+1, p) for i in range(2, p-1))
    return recover(lower), recover(upper)


def resolvent(weights, pole):
    """Sum w/(pole-x) on the square grid, for a rational pole above it."""
    if pole <= len(weights)**2:
        raise ValueError("pole must exceed the grid maximum")
    return sum(Q(w, pole-j*j) for j, w in enumerate(weights, 1))


def resolvent_envelope(p, m, s, t, r, pole, tilt=None):
    """Sharp bounds with witnesses in the original, untilted coordinates.

    Optional tilt multiplies each summand by tilt-x without normalization.
    """
    if tilt is not None and tilt <= p*p:
        raise ValueError("tilt must exceed the grid maximum")
    endpoints = quartic_envelope(p, m, s, t, r)
    if tilt is not None and tilt < pole:
        endpoints = reversed(endpoints)

    def evaluate(w):
        value = resolvent(w, pole)
        return value if tilt is None else m + (tilt-pole)*value

    return tuple((evaluate(w), w) for _, w in endpoints)


def power(weights, degree):
    return sum(w*j**(2*degree) for j, w in enumerate(weights, 1))


def monic_product(nodes):
    """Ascending coefficients of the product of x-a over nodes a."""
    poly = [1]
    for a in nodes:
        poly = [u-a*v for u, v in zip([0]+poly, poly+[0])]
    return poly


def recover_weights(nodes, data):
    """Signed square inversion by the shifts in Lean's recover, without recursion."""
    nodes, row = tuple(map(Q, nodes)), tuple(map(Q, data))
    if len(nodes) != len(row) or len(set(nodes)) != len(nodes):
        raise ValueError("require one moment per distinct node")
    masses = []
    for a in nodes:
        masses.append(row[0])
        row = tuple(y-a*x for x, y in zip(row, row[1:]))
    weights = [Q(0)]*len(nodes)
    for i in reversed(range(len(nodes))):
        mass = masses[i]
        for j in range(i+1, len(nodes)):
            weights[j] /= nodes[j]-nodes[i]
            mass -= weights[j]
        weights[i] = mass
    return tuple(weights)


def missing_interval(nodes, data):
    """Replace one None by t. Return (interval, separator coefficients).

    Exactly one result is None. Each finite endpoint is (t, weights).
    A None endpoint denotes infinity. Coefficients are in ascending order.
    """
    nodes = tuple(map(Q, nodes))
    data = tuple(None if v is None else Q(v) for v in data)
    p, size = len(nodes), len(data)
    if not p or size < p or data.count(None) != 1:
        raise ValueError("expected a nonempty grid and at least p slots with one hole")
    j = data.index(None)
    row = data[:j]+(Q(0),)+data[j+1:]
    poly = monic_product(nodes)

    def solve(t):
        return recover_weights(nodes, (row[:j]+(t,)+row[j+1:])[:p])

    def certificate(i):
        if i >= p:
            n, flip = divmod(i-p, 2)
            return (0,)*n + tuple(-c if flip else c for c in poly) + (0,)*(size-p-n-1)
        roots = nodes[:i]+nodes[i+1:]
        scale = prod(nodes[i]-x for x in roots)
        return tuple(Q(c)/scale for c in monic_product(roots)) + (0,)*(size-p)

    base = solve(0)
    slope = tuple(b-a for a, b in zip(base, solve(1)))

    def constraints():
        yield from zip(base, slope)
        # Both signs of x^n times the grid polynomial vanish on the grid.
        for n in range(size-p):
            a = sum(c*row[n+k] for k, c in enumerate(poly))
            b = poly[j-n] if n <= j <= n+p else Q(0)
            yield a, b
            yield -a, -b

    lower = upper = None
    for i, (a, b) in enumerate(constraints()):
        if not b:
            if a < 0:
                return None, certificate(i)
            continue
        bound = (-a/b, i, b)
        if b > 0:
            lower = bound if lower is None else max(lower, bound)
        else:
            upper = bound if upper is None else min(upper, bound)
    if lower and upper and lower[0] > upper[0]:
        # Positive multipliers cancel the unknown coefficient.
        _, i, bi = lower
        _, h, bh = upper
        return None, tuple(c/bi-d/bh for c, d in zip(certificate(i), certificate(h)))

    def endpoint(bound):
        if bound is None:
            return None
        t = bound[0]
        return t, tuple(a+t*b for a, b in zip(base, slope))

    return (endpoint(lower), endpoint(upper)), None


def two_missing_interval(nodes, data):
    """Project onto the first hole. Finite endpoints are (s, t, weights).

    Return (interval, None) or (None, separating polynomial). A None
    endpoint means unbounded in that direction.
    """
    interval, proof = certify_two_missing(nodes, data)
    return interval, proof if interval is None else None


def certify_two_missing(nodes, data):
    data = tuple(data)
    if data.count(None) != 2:
        raise ValueError("need two holes")
    return certify_missing_grid(nodes, data)


def certify_missing_grid(nodes, data, target=None, *, payoff=None):
    """Project onto one missing moment (default first), with exact proofs.

    With payoff, append its expectation as the target (unnormalized).
    Finite endpoints list the missing values in index order, then weights.
    Infinite ends carry unit rays, plus a zero-target witness for a full line. Failure carries a separating polynomial.
    """
    nodes = tuple(map(Q, nodes))
    data = tuple(None if v is None else Q(v) for v in data)
    p, size = len(nodes), len(data)
    if payoff is not None:
        payoff = tuple(map(Q, payoff))
        if target is not None or len(payoff) != len(nodes) or size < len(nodes):
            raise ValueError("payoff needs one value per node, p slots and no target")
        target = size
        data += (None,)
        size += 1
    holes = [k for k, v in enumerate(data) if v is None]
    if not p or len(set(nodes)) != p or size < p or not holes:
        raise ValueError("need distinct nonempty grid, at least p slots and a hole")
    i = holes[0] if target is None else target
    if i not in holes:
        raise ValueError("target must be missing")

    def scale(poly, factor):
        return tuple(c*factor for c in poly)

    def add(left, right):
        return tuple(a+b for a, b in zip(left, right))

    grid = monic_product(nodes)
    equations = [(Q(0),)*n + tuple(grid) + (Q(0),)*(size-p-n-1)
                 for n in range(size-p-int(payoff is not None))]
    tests = []
    for k, x in enumerate(nodes):
        roots = nodes[:k]+nodes[k+1:]
        h = tuple(monic_product(roots)) + (Q(0),)*(size-p)
        tests.append(scale(h, Q(1)/prod(x-y for y in roots)))

    if payoff is not None:
        # Replace the last recurrence by y = sum f(x_j) L_j(m).
        relation = [Q(0)]*size
        relation[-1] = Q(1)
        for value, basis in zip(payoff, tests):
            relation = add(relation, scale(basis, -value))
        equations.append(relation)

    def cancel(h, pivot, j):
        return add(h, scale(pivot, -h[j]))

    history = []
    for j in reversed(holes):
        if j == i:
            continue
        pivot = next((h for h in equations if h[j]), None)
        if pivot is not None:
            equations.remove(pivot)
            pivot = scale(pivot, Q(1)/pivot[j])
            history.append((j, pivot, (), ()))
            equations = [cancel(h, pivot, j) for h in equations]
            tests = [cancel(h, pivot, j) for h in tests]
            continue
        lower, upper, flat = [], [], []
        for h in tests:
            if h[j]:
                (lower if h[j] > 0 else upper).append(scale(h, Q(1)/abs(h[j])))
            else:
                flat.append(h)
        history.append((j, None, lower, upper))
        flat.extend(add(a, b) for a, b in product(lower, upper))
        tests = list(dict.fromkeys(flat))

    for h in equations:
        tests.extend((h, scale(h, -1)))
    lo = hi = None
    for h in tests:
        value = sum(c*v for c, v in zip(h, data) if v is not None)
        if not h[i]:
            if value < 0:
                return None, h
            continue
        bound = -value/h[i]
        if h[i] > 0 and (lo is None or bound > lo[0]):
            lo = bound, scale(h, Q(1)/h[i])
        if h[i] < 0 and (hi is None or bound < hi[0]):
            hi = bound, scale(h, -Q(1)/h[i])
    if lo and hi and lo[0] > hi[0]:
        return None, add(lo[1], hi[1])

    def lift(bound, direction):
        # Homogenize the observations to lift a recession direction.
        row = [v or Q(0) for v in data] if bound else [Q(0)]*size
        row[i] = bound[0] if bound else Q(direction)

        def pair(h):
            return sum(c*v for c, v in zip(h, row))

        for j, pivot, lower, upper in reversed(history):
            # Unassigned slots are zero, so pair gives the constant term.
            if pivot is not None:
                row[j] = -pair(pivot)
            elif lower:
                row[j] = max(-pair(h) for h in lower)
            elif upper:
                row[j] = min(pair(h) for h in upper)
        weights = recover_weights(nodes, row[:p])
        endpoint = tuple(row[k] for k in holes) + (weights,)
        return (endpoint, bound[1]) if bound else (None, weights)

    left, lower = lift(lo, -1)
    right, upper = lift(hi, 1)
    if lo is None and hi is None:
        # Two rays alone cannot prove feasibility of the observed record.
        anchor, _ = lift((Q(0), None), 0)
        return (None, None), (lower, upper, anchor[-1])
    return (left, right), (lower, upper)


def check_two_missing(nodes, data, result):
    data = tuple(data)
    return data.count(None) == 2 and check_missing_grid(nodes, data, result)


def check_missing_grid(nodes, data, result, target=None, *, payoff=None):
    """Check exact projection by direct evaluation, without elimination."""
    nodes = tuple(map(Q, nodes))
    data = tuple(None if v is None else Q(v) for v in data)
    size = len(data)
    if payoff is not None:
        payoff = tuple(map(Q, payoff))
        if target is not None or len(payoff) != len(nodes) or size < len(nodes):
            raise ValueError("payoff needs one value per node, p slots and no target")
        target = size
        data += (None,)
        size += 1
    holes = [k for k, v in enumerate(data) if v is None]
    if not nodes or len(set(nodes)) != len(nodes) or size < len(nodes) or not holes:
        return False
    i = holes[0] if target is None else target
    if i not in holes:
        return False
    interval, proof = result

    # Evaluate the original columns directly, independent of interpolation.
    columns = [tuple(x**k for x in nodes) for k in range(size - int(payoff is not None))]
    if payoff is not None:
        columns.append(payoff)

    def polynomial(h, slope):
        return (len(h) == size and h[i] == slope and
                all(h[k] == 0 for k in holes if k != i) and
                all(sum(c*v for c, v in zip(h, col)) >= 0 for col in zip(*columns)))

    def realizes(ws, row):
        return (len(ws) == len(nodes) and min(ws) >= 0 and
                all(y is None or sum(w*v for w, v in zip(ws, columns[k])) == y
                    for k, y in enumerate(row)))

    if interval is None:
        proof = tuple(map(Q, proof))
        return polynomial(proof, 0) and sum(c*(v or 0) for c, v in zip(proof, data)) < 0
    if len(interval) != 2:
        return False
    if all(e is None for e in interval):
        row = list(data)
        row[i] = 0
        if len(proof) != 3 or not realizes(tuple(map(Q, proof[2])), row):
            return False
        proof = proof[:2]
    if len(proof) != 2:
        return False
    for slope, endpoint, h in zip((1, -1), interval, proof):
        h = tuple(map(Q, h))
        if endpoint is None:
            row = [None if v is None else 0 for v in data]
            row[i] = -slope
            if not realizes(h, row):
                return False
        else:
            *values, ws = endpoint
            if len(values) != len(holes) or None in values:
                return False
            row = list(data)
            for k, value in zip(holes, values):
                row[k] = Q(value)
            if not realizes(tuple(map(Q, ws)), row) or not polynomial(h, slope):
                return False
            if sum(c*v for c, v in zip(h, row)) != 0:
                return False
    return True


def verify_missing_grid():
    nodes = tuple(map(Q, (1, 4, 9, 16)))
    powers = [tuple(x**k for x in nodes) for k in range(6)]
    count = 0
    for d in range(1, len(nodes)+1):
        for known in combinations(range(len(powers)), d):
            matrix = [powers[k] for k in known]
            for weights in [(1, 0, 2, 3), (2, -3, 0, 1)]:
                rhs = [sum(w*v for w, v in zip(weights, row)) for row in matrix]
                vertices = basic_witnesses(len(nodes), matrix, rhs)
                data = [None]*len(powers)
                for k, value in zip(known, rhs):
                    data[k] = value
                holes = [k for k, v in enumerate(data) if v is None]
                for index, target in enumerate(holes):
                    result = certify_missing_grid(nodes, data, target)
                    assert check_missing_grid(nodes, data, result, target)
                    interval, _ = result
                    assert (interval is None) == (not vertices)
                    if vertices:
                        values = [sum(w*v for w, v in zip(ws, powers[target]))
                                  for ws in vertices]
                        assert tuple(e[index] for e in interval) == (min(values), max(values))
                    count += 1

    nodes = (-1, 0, 1)
    for data in [(None,)*5, (None, 0, None, None, None),
                 (None, 2, None, None, None), (None, None, -1, None, None)]:
        for target, v in enumerate(data):
            if v is not None:
                continue
            result = certify_missing_grid(nodes, data, target)
            assert check_missing_grid(nodes, data, result, target)
            if all(y is None for y in data) and target % 2:
                interval, rays = result
                assert interval == (None, None)
                assert not check_missing_grid(nodes, data, (interval, (rays[1], rays[0], rays[2])), target)
            count += 1
    nodes, data = (-2, -1, 1, 2), (None, 2, None, None)
    result = certify_missing_grid(nodes, data, 3)
    assert check_missing_grid(nodes, data, result, 3)
    interval, (left, right, anchor) = result
    assert interval == (None, None)
    bad = (left, right, (0,)*4)
    assert not check_missing_grid(nodes, data, (interval, bad), 3)
    print("General grid projections checked", count+1)


def verify_two_missing():
    count = rejected = 0
    for nodes in [(0,), (-1, 1), (0, 1, 4), (-2, Q(1, 2), 3, 5)]:
        p = len(nodes)
        for size in range(max(p, 2), p+3):
            for weights in product((0, 1), repeat=p):
                row = [sum(w*x**k for x, w in zip(nodes, weights)) for k in range(size)]
                for i, j in combinations(range(size), 2):
                    for bad in range(size):
                        data = row.copy()
                        data[bad] += 1
                        data[i] = data[j] = None
                        count += 1
                        result = certify_two_missing(nodes, data)
                        assert check_two_missing(nodes, data, result)
                        interval, cert = two_missing_interval(nodes, data)
                        assert interval == result[0]
                        if cert is not None:
                            rejected += 1
                            assert interval is None and bad not in (i, j)
                            assert len(cert) == size and cert[i] == cert[j] == 0
                            assert sum(c*(y or 0) for c, y in zip(cert, data)) < 0
                            for x in nodes:
                                assert sum(c*x**k for k, c in enumerate(cert)) >= 0
                            continue
                        for direction, endpoint in zip((-1, 1), interval):
                            if endpoint is None:
                                continue
                            s, t, ws = endpoint
                            assert len(ws) == p and min(ws) >= 0
                            for k, y in enumerate(data):
                                target = s if k == i else t if k == j else y
                                assert sum(w*x**k for x, w in zip(nodes, ws)) == target
                            if bad in (i, j):
                                assert direction*(s-row[i]) >= 0
                            outside = data.copy()
                            outside[i] = s + direction*Q(1, 1000)
                            assert missing_interval(nodes, outside)[0] is None
    nodes, data = (-1, 1), (None, None)
    ends, (lower, ray) = certify_two_missing(nodes, data)
    assert ends[1] is None and check_two_missing(nodes, data, (ends, (lower, ray)))
    assert not check_two_missing(nodes, data, (ends, (lower, (0, 0))))
    assert not check_two_missing(nodes, data, (ends, ((1, 1), ray)))
    # A feasible interior point cannot certify a sharp endpoint.
    nodes, data = (-1, 0, 1), (1, None, None)
    ends, proofs = certify_two_missing(nodes, data)
    interior = (0, 0, (0, 1, 0))
    assert not check_two_missing(nodes, data, ((interior, ends[1]), proofs))
    assert not check_two_missing(nodes, data, (None, (-1, 0, 0)))
    assert two_missing_interval((-1, 0, 1), (1, None, None))[0] == (
        (-1, 1, (1, 0, 0)), (1, 1, (0, 0, 1)))
    print(f"{count} two-hole cases verified including {rejected} rejections")



def power_witnesses(p, data):
    """Return simultaneous lower/upper witnesses given moments 0 through d-1.

    Enumerate signed facets for small grids. Each result pairs the root
    indices with the weights, including zeros at unused grid points.
    """
    data = tuple(map(Q, data))
    d = len(data)
    if not 1 <= d <= p:
        raise ValueError("require 1 <= moment count <= grid size")
    found = {}
    for indices in combinations(range(1, p+1), d):
        # Crossing each simple root reverses the sign on unselected nodes.
        signs = {(-1)**sum(i > j for i in indices)
                 for j in range(1, p+1) if j not in indices}
        if len(signs) > 1 or (signs and signs <= found.keys()):
            continue
        poly = monic_product(i*i for i in indices)
        weights = [Q(0)]*p
        for i in indices:
            # Synthetic division by x-i^2 and Horner evaluation at i^2.
            quotient = [1]
            for c in reversed(poly[1:-1]):
                quotient.append(c+i*i*quotient[-1])
            denom = 0
            for c in quotient:
                denom = denom*i*i+c
            weights[i-1] = sum(c*m for c, m in zip(reversed(quotient), data))/denom
            if weights[i-1] < 0:
                break
        else:
            for sign in signs or {1, -1}:
                found[sign] = indices, tuple(weights)
            if len(found) == 2:
                return found[1], found[-1]
    raise ValueError("infeasible moment data")


def check_separator(p, data, certificate):
    """Check (sign, roots) for sign * product(a-x), independently of the solver."""
    return check_grid_separator(tuple(j*j for j in range(1, p+1)), data, certificate)


def check_grid_separator(nodes, data, certificate):
    """Check a separating polynomial on an arbitrary finite rational grid."""
    nodes = tuple(map(Q, nodes))
    sign, roots = certificate
    if not nodes or sign not in (-1, 1) or len(roots) >= len(data):
        return False
    roots = tuple(map(Q, roots))
    if any(sign*prod(a-x for a in roots) < 0 for x in nodes):
        return False
    # Each zero root contributes -x, shifting the moment window.
    shift = roots.count(0)
    sign *= (-1)**shift
    row = list(map(Q, data[shift:len(roots)+1]))
    roots = tuple(a for a in roots if a)
    for a in roots:
        row = [a*x-y for x, y in zip(row, row[1:])]
    return sign*row[0] < 0


def separate_moments(p, data):
    """Return a separator of minimum degree, or None for feasible data."""
    return certify_moments(p, data)[0]


def check_moment_result(p, data, result):
    """Verify feasibility or minimum separating degree without facet search."""
    certificate, weights = result
    if p < 1 or not data or len(weights) != p:
        return False
    weights = tuple(map(Q, weights))
    if min(weights) < 0:
        return False
    length = len(data)
    if certificate is not None:
        if not check_separator(p, data, certificate):
            return False
        length = len(certificate[1])
    return all(power(weights, k) == Q(data[k]) for k in range(length))


def certify_full_grid(nodes, data):
    """Return (separator or None, signed prefix weights) for L >= p.

    The separator need not have minimum degree if a weight is negative.
    """
    nodes, data = tuple(map(Q, nodes)), tuple(map(Q, data))
    p = len(nodes)
    if not p or len(data) < p:
        raise ValueError("require a nonempty grid and at least one moment per node")
    weights = recover_weights(nodes, data[:p])
    for i, w in enumerate(weights):
        if w < 0:
            # Isolate this coordinate by a positive multiple of its cardinal polynomial.
            roots = nodes[:i]+nodes[i+1:]
            sign = 1 if prod(a-nodes[i] for a in roots) > 0 else -1
            return (sign, roots), weights
    poly = monic_product(nodes)
    for d in range(p, len(data)):
        residual = sum(c*m for c, m in zip(poly, data[d-p:d+1]))
        if residual:
            sign = (-1)**d * (-1 if residual > 0 else 1)
            return (sign, nodes + (0,)*(d-p)), weights
    return None, weights


def certify_moments(p, data):
    """Pair the separator with weights realizing the longest feasible prefix."""
    data = tuple(map(Q, data))
    if p < 1 or not data:
        raise ValueError("require a nonempty grid and mass")
    if data[0] < 0:
        return (1, ()), (Q(0),)*p
    if len(data) >= p:
        nodes = tuple(i*i for i in range(1, p+1))
        result = certify_full_grid(nodes, data)
        # A negative coordinate may admit a lower-degree separator.
        if min(result[1]) >= 0:
            return result

    witness = (data[0],) + (Q(0),)*(p-1)
    for d in range(1, min(p, len(data))):
        pair = power_witnesses(p, data[:d])
        for side, (indices, w) in zip((1, -1), pair):
            if side*(data[d]-power(w, d)) < 0:
                roots = tuple(i*i for i in indices) + (0,)*(d-len(indices))
                return (side*(-1)**d, roots), w
        if d == len(data)-1:
            (_, left), (_, right) = pair
            lo, hi = power(left, d), power(right, d)
            t = (data[d]-lo)/(hi-lo) if hi > lo else Q(0)
            witness = tuple(x+t*(y-x) for x, y in zip(left, right))
    return None, witness


def adjusted(weights, poles):
    """Multiply masses by the full adjustment polynomial."""
    poles = tuple(poles)
    return tuple(w*prod(n-j*j for n in poles)
                 for j, w in enumerate(weights, 1))


def chain_envelopes(p, data, poles, next_pole):
    """Sharp next ratio gap and tilted reciprocal at next_pole.

    Require exactly two more moments than adjustments. Both intervals
    retain attaining weights in the original coordinates.
    """
    poles = tuple(map(Q, poles))
    next_pole = Q(next_pole)
    data = tuple(map(Q, data))
    if len(data) != len(poles)+2 or data[0] <= 0:
        raise ValueError("require positive mass and two extra moments")
    if min((*poles, next_pole)) <= p*p:
        raise ValueError("all poles must exceed the grid maximum")
    pair = power_witnesses(p, data)
    # Evaluate the weight polynomial on the prescribed moments.
    row = data
    for n in poles:
        row = tuple(n*a-b for a, b in zip(row, row[1:]))
    a, b = row
    denominator = a*(next_pole*a-b)
    gaps, sums = [], []
    for _, w in pair:
        v = adjusted(w, poles)
        gaps.append(((a*power(v, 2)-b*b)/denominator, w))
        sums.append((resolvent(v, next_pole), w))
    if len(poles) % 2:
        gaps.reverse()
    if prod(n-next_pole for n in poles) < 0:
        sums.reverse()
    return tuple(gaps), tuple(sums)


def chain_slice(p, data, poles, next_pole, *, gap=None, reciprocal=None):
    """Fix exactly one chain observable and bound the other with witnesses."""
    if (gap is None) == (reciprocal is None):
        raise ValueError("fix exactly one observable")
    data, poles = tuple(map(Q, data)), tuple(map(Q, poles))
    h = Q(next_pole)
    gaps, sums = chain_envelopes(p, data, poles, h)
    fixed, free = (gaps, sums) if gap is not None else (sums, gaps)
    value = Q(gap if gap is not None else reciprocal)
    (low, anchor), (high, _) = fixed
    if not low <= value <= high:
        raise ValueError("infeasible slice")
    if low == high:
        return free
    # At a marginal extremum the original distribution is unique.
    if value in (low, high):
        w = fixed[int(value == high)][1]
        point = next(point for point in free if point[1] == w)
        return point, point

    d = len(data)
    a, b, _ = moments(adjusted(anchor, poles))
    scale = prod(n-h for n in poles)
    if gap is not None:
        fd = power(anchor, d) + (-1)**len(poles)*(h*a-b)*(value-low)
        pair = power_witnesses(p, (*data, fd))
        if scale < 0:
            pair = reversed(pair)
        return tuple((resolvent(adjusted(w, poles), h), w) for _, w in pair)

    # A nonconstant tilted reciprocal guarantees scale != 0.
    lifted = [resolvent(anchor, h) + (value-low)/scale]
    for moment in data:
        lifted.append(h*lifted[-1]-moment)
    pair = power_witnesses(p, lifted)
    if len(poles) % 2 == 0:
        pair = reversed(pair)
    result = []
    for _, u in pair:
        w = adjusted(u, (h,))
        c = power(adjusted(w, poles), 2)
        result.append(((a*c-b*b)/(a*(h*a-b)), w))
    return tuple(result)


def verify_chain(w, data, pair):
    p = len(w)
    d = len(data)
    h = Q(2*p*p+5, 2)
    poles = tuple(p*p+1+i % 4 for i in range(d-2))
    gaps, sums = chain_envelopes(p, data, poles, h)
    left, right = (v for _, v in pair)
    a, b, _ = moments(adjusted(w, poles))
    assert (gaps[1][0]-gaps[0][0])*(h*a-b) == power(right, d)-power(left, d)
    scale = prod(n-h for n in poles)
    assert sums[1][0]-sums[0][0] == abs(scale)*(resolvent(right, h)-resolvent(left, h))
    for v in (w, left, right):
        t = adjusted(v, poles)
        assert moments(t)[:2] == (a, b)
        u, s, _ = moments(adjusted(t, (h,)))
        for interval, value in ((gaps, b/a-s/u), (sums, resolvent(t, h))):
            assert interval[0][0] <= value <= interval[1][0]
            for bound, witness in interval:
                assert (value == bound) == (v == witness)
    if poles:
        cancelled = (h, *poles[1:])
        _, flat = chain_envelopes(p, data, cancelled, h)
        assert flat[0][0] == flat[1][0] == sum(adjusted(w, poles[1:]))


def prefix_envelope(p, data, constraints):
    """Bound the next ordinary power with successive reciprocal masses.

    Each (pole, mass) specifies the total after dividing the previous
    weights by pole-x. Repeating a pole prescribes higher inverse powers.
    """
    lifted = list(map(Q, data))
    d = len(lifted)
    if not 1 <= d <= p:
        raise ValueError("require 1 <= moment count <= grid size")
    poles = []
    for pole, mass in constraints:
        h = Q(pole)
        if h <= p*p:
            raise ValueError("pole must exceed the grid")
        poles.append(h)
        row = [Q(mass)]
        for value in lifted:
            row.append(h*row[-1]-value)
        lifted = row
    pair = power_witnesses(p, lifted[:p])
    if len(poles) % 2:
        pair = reversed(pair)
    answers = []
    for _, u in pair:
        if any(power(u, k) != lifted[k] for k in range(p, len(lifted))):
            raise ValueError("inconsistent excess constraints")
        w = adjusted(u, poles)
        answers.append((power(w, d), w))
    return tuple(answers)


def prefix_resolvents(p, data, constraints, queries):
    """Sharp reciprocal intervals, reusing one pair of original witnesses.

    Each query (H, k) asks for sum w/(H-x)^k. With m occurrences of H
    in the observations, orders 1 through m+1 are supported.
    """
    constraints = tuple(constraints)
    poles = tuple(Q(h) for h, _ in constraints)
    pair = prefix_envelope(p, data, constraints)
    intervals = []
    for pole, order in queries:
        h = Q(pole)
        if h <= p*p or not isinstance(order, int) or not 1 <= order <= poles.count(h)+1:
            raise ValueError("require exterior right pole and order <= multiplicity + 1")
        # Remove k-1 matching factors. The remaining polynomial at h
        # determines the orientation relative to the ordinary moment.
        remaining = list(poles)
        for _ in range(order-1):
            remaining.remove(h)
        factor = (-1)**len(poles) * prod(a-h for a in remaining)
        def evaluate(w):
            return sum(v/(h-j*j)**order for j, v in enumerate(w, 1))

        intervals.append(tuple((evaluate(w), w) for _, w in
                               (pair if factor >= 0 else reversed(pair))))
    return tuple(intervals)


def condition_prefix(p, data, constraints, observations):
    """Append raw (H, order, value) measurements as reciprocal prefixes.

    Orders at each pole must be consecutive, counting prior prefix factors.
    Already determined orders are checked without adding redundant rows.
    """
    data = tuple(data)
    rows = [(Q(a), Q(z)) for a, z in constraints]
    pair = prefix_envelope(p, data, rows)
    for pole, order, value in observations:
        h, target = Q(pole), Q(value)
        poles = [a for a, _ in rows]
        m = poles.count(h)
        if h <= p*p or type(order) is not int or not 1 <= order <= m+1:
            raise ValueError("require right exterior pole and no missing lower orders")
        w = pair[0][1]
        actual = sum(v/(h-j*j)**order for j, v in enumerate(w, 1))
        if order <= m:
            if target != actual:
                raise ValueError("inconsistent fixed reciprocal")
            continue
        slope = prod(a-h for a in poles if a != h)
        baseline = sum(v/((h-j*j)*prod(a-j*j for a in poles))
                       for j, v in enumerate(w, 1))
        rows.append((h, baseline+(target-actual)/slope))
        pair = prefix_envelope(p, data, rows)
    return tuple(rows)


def basic_witnesses(p, matrix, data):
    """Independent exact vertex oracle for full row rank systems."""
    d = len(data)
    vertices = []
    for support in combinations(range(p), d):
        rows = [[row[j] for j in support]+[rhs] for row, rhs in zip(matrix, data)]
        singular = False
        for i in range(d):
            k = next((k for k in range(i, d) if rows[k][i]), None)
            if k is None:
                singular = True
                break
            rows[i], rows[k] = rows[k], rows[i]
            pivot = [Q(v)/rows[i][i] for v in rows[i]]
            for k, row in enumerate(rows):
                if k != i:
                    rows[k] = [v-row[i]*u for v, u in zip(row, pivot)]
            rows[i] = pivot
        if singular:
            continue
        w = [Q(0)]*p
        for j, row in zip(support, rows):
            w[j] = row[-1]
        if min(w) >= 0:
            vertices.append(w)
    return vertices


def verify_separation():
    # Multiplying by x preserves separation here but loses minimality.
    sample = (1, 2, 4, 8)
    cubic = (-1, (1, 4, 0))
    assert check_separator(3, sample, cubic)
    quadratic, weights = certify_moments(3, sample)
    assert len(quadratic[1]) == 2
    assert not check_moment_result(3, sample, (cubic, weights))
    count = 0
    for p in range(1, 6):
        matrix = [[Q(j**(2*k)) for j in range(1, p+1)] for k in range(p+2)]
        for d in range(1, p+3):
            for raw in product((-1, 0, 1, 4), repeat=min(d, p)):
                data = raw + (1,)*max(0, d-p)
                vertices = basic_witnesses(p, matrix, data[:p])
                feasible = any(all(power(w, k) == data[k] for k in range(p, d))
                               for w in vertices)
                result = certify_moments(p, data)
                assert check_moment_result(p, data, result)
                cert, witness = result
                if data[0] >= 0:
                    wrong = (witness[0]+1,) + witness[1:]
                    assert not check_moment_result(p, data, (cert, wrong))
                assert (cert is None) == feasible
                if cert:
                    assert check_separator(p, data, cert)
                    sign, roots = cert
                    assert not check_separator(p, data, (-sign, roots))
                    assert separate_moments(p, data[:len(roots)]) is None if roots else True
                count += 1
        w = tuple(Q(j, 7) for j in range(1, p+1))
        data = tuple(power(w, k) for k in range(p+3))
        assert certify_moments(p, data) == (None, w)
        for length in range(1, len(data)+1):
            prefix = data[:length]
            assert check_moment_result(p, prefix, certify_moments(p, prefix))
        for delta in (-1, 1):
            bad = data[:-1] + (data[-1]+delta,)
            cert = separate_moments(p, bad)
            assert len(cert[1]) == p+2 and check_separator(p, bad, cert)
    print(f"{count} moment feasibility cases checked by elimination")


def verify_recovery():
    count = 0
    for p in range(7):
        nodes = tuple(Q(3-i*i, i+1) for i in range(p))
        for weights in product((-1, 0, Q(2, 3)), repeat=p):
            data = tuple(sum(w*x**k for w, x in zip(weights, nodes))
                         for k in range(p))
            assert recover_weights(nodes, data) == weights
            if p and min(weights) >= 0:
                grid = tuple(i*i for i in range(1, p+1))
                moments_in = tuple(power(weights, k) for k in range(p))
                (_, reference), _ = power_witnesses(p, moments_in)
                assert recover_weights(grid, moments_in) == reference
            count += 1
    for nodes, data in [((1, 1), (1, 2)), ((1,), ())]:
        try:
            recover_weights(nodes, data)
        except ValueError:
            continue
        raise AssertionError("invalid square system accepted")
    print(f"{count} signed inversions verified")


def verify_missing():
    count = 0
    for p in range(1, 6):
        nodes = (Q(0), Q(-1), Q(1), Q(3, 2), Q(-2))[:p]

        def observe(weights, k):
            return sum(w*x**k for w, x in zip(weights, nodes))

        for weights in product((-1, 0, 1), repeat=p):
            row = tuple(observe(weights, k) for k in range(p))
            for j in range(p):
                count += 1
                interval, cert = missing_interval(nodes, row[:j]+(None,)+row[j+1:])
                if cert is not None:
                    assert interval is None and len(cert) == p and cert[j] == 0
                    assert all(sum(c*x**k for k, c in enumerate(cert)) >= 0
                               for x in nodes)
                    assert sum(c*v for c, v in zip(cert, row)) < 0
                    continue
                # Independently compute cardinal coefficients by interpolation.
                direction = []
                for i, x in enumerate(nodes):
                    roots = nodes[:i]+nodes[i+1:]
                    direction.append(Q(monic_product(roots)[j])/prod(x-y for y in roots))
                for sign, end in zip((-1, 1), interval):
                    if end is None:
                        assert all(sign*d >= 0 for d in direction)
                        continue
                    t, witness = end
                    assert min(witness) >= 0
                    assert all(observe(witness, k) == (t if k == j else row[k])
                               for k in range(p))
                    assert any(w == 0 and sign*d < 0 for w, d in zip(witness, direction))
    print(f"{count} missing moment intervals or separators verified")


def verify_extended_missing():
    """Check primal and dual witnesses independently of recurrence evaluation."""
    count = 0
    for nodes in [(0,), (-1, 1), (0, 1, 4), (-2, Q(1, 2), 3, 5)]:
        p = len(nodes)
        for weights in product((0, 1), repeat=p):
            for size in (p+1, 2*p+1):
                row = [sum(w*x**k for x, w in zip(nodes, weights)) for k in range(size)]
                for j, bad in product(range(size), repeat=2):
                    data = row.copy()
                    data[bad] += 1
                    data[j] = None
                    count += 1
                    interval, cert = missing_interval(nodes, data)
                    if cert is not None:
                        assert bad != j and interval is None
                        assert len(cert) == size and cert[j] == 0
                        assert sum(c*(y or 0) for c, y in zip(cert, data)) < 0
                        for x in nodes:
                            assert sum(c*x**k for k, c in enumerate(cert)) >= 0
                        continue
                    lo, hi = interval
                    assert lo is not None or hi is not None
                    for endpoint in interval:
                        if endpoint is None:
                            assert j == 0 and 0 in nodes and hi is None
                            continue
                        t, ws = endpoint
                        assert len(ws) == p and min(ws) >= 0
                        for k, y in enumerate(data):
                            assert sum(w*x**k for x, w in zip(nodes, ws)) == (
                                t if k == j else y)
                    if bad == j and 0 not in nodes and size > 2*p:
                        assert lo == hi == (row[j], weights)
    assert missing_interval((-1, 1), (1, None, 1))[0] == (
        (-1, (1, 0)), (1, (0, 1)))
    print(f"{count} extended missing moment cases verified")


def verify_full_grid():
    count = 0
    for p in range(1, 7):
        nodes = tuple(Q((-1)**j*j, j+1) for j in range(p))
        for weights in product((Q(-1, 5), 0, Q(2, 3)), repeat=p):
            data = tuple(sum(w*x**k for w, x in zip(weights, nodes))
                         for k in range(p+3))
            for delta in (-1, 0, 1):
                row = data[:-1]+(data[-1]+delta,)
                cert, recovered = certify_full_grid(nodes, row)
                assert recovered == weights
                assert (cert is None) == (min(weights) >= 0 and delta == 0)
                if cert:
                    sign, roots = cert
                    assert len(roots) == (p-1 if min(weights) < 0 else p+2)
                    assert check_grid_separator(nodes, row, cert)
                    assert not check_grid_separator(nodes, row, (-sign, roots))
                count += 1
    for nodes, data in [((), ()), ((1, 2), (1,)), ((0, 0), (0, 0))]:
        try:
            certify_full_grid(nodes, data)
        except ValueError:
            continue
        raise AssertionError("invalid full grid accepted")
    print(f"{count} arbitrary-grid feasibility certificates checked")


def verify_recurrence():
    # A facet search through all intermediate degrees is impractical here.
    for p in (1, 2, 17, 32):
        weights = tuple(Q(j % 3, j+1) for j in range(1, p+1))
        data = tuple(power(weights, k) for k in range(p+65))
        assert certify_moments(p, data) == (None, weights)
        for d in (p, p+1, p+64):
            for delta in (Q(-2, 7), Q(3, 11)):
                bad = data[:d] + (data[d]+delta,) + data[d+1:]
                result = certify_moments(p, bad)
                assert result[1] == weights and len(result[0][1]) == d
                assert check_moment_result(p, bad, result)
    print("Full-grid extensions and first failures checked through p = 32")


def verify_conditioning():
    count = 0
    for p in range(4, 9):
        grid = [j*j for j in range(1, p+1)]
        h = Q(2*p*p+1, 2)
        for source in (tuple(Q(j, 5) for j in grid),
                       tuple(Q(j % 2) for j in grid)):
            data = (power(source, 0), power(source, 1))
            matrix = [[Q(1)]*p, list(map(Q, grid))]
            rhs = list(data)
            observations = []
            for a, k in [(h+2, 1), (h, 1), (h+2, 2), (h+1, 1), (h, 2)]:
                line = [1/(a-x)**k for x in grid]
                target = sum(v*t for v, t in zip(source, line))
                observations.append((a, k, target))
                rows = condition_prefix(p, data, (), observations)
                assert condition_prefix(p, data, rows, observations) == rows
                matrix.append(line)
                rhs.append(target)
                vertices = basic_witnesses(p, matrix, rhs) if len(rhs) <= p else [source]
                queries = [(h+Q(1, 2), 1), (a, k+1)]
                for (b, r), interval in zip(queries, prefix_resolvents(
                        p, data, rows, queries), strict=True):
                    vals = [sum(v/(b-x)**r for v, x in zip(w, grid)) for w in vertices]
                    assert tuple(y for y, _ in interval) == (min(vals), max(vals))
                    for _, w in interval:
                        assert [sum(v*t for v, t in zip(w, row)) for row in matrix] == rhs
                    count += 1
            for bad in [(h, 2, target+1), (h, 4, target), (h, 3, -1)]:
                try:
                    condition_prefix(p, data, rows, [bad])
                except ValueError:
                    continue
                raise AssertionError(bad)
    print(f"{count} conditional reciprocal intervals verified")


def verify_prefixes():
    count = 0
    for p in range(3, 8):
        grid = range(1, p+1)
        h = Q(2*p*p+1, 2)
        for source in (tuple(Q(j, 3) for j in grid),
                       tuple(Q(j % 2) for j in grid)):
            for d in range(1, p):
                data = tuple(power(source, k) for k in range(d))
                matrix = [[Q(j**(2*k)) for j in grid] for k in range(d)]
                constraints = []
                row = [Q(1)]*p
                for r in range(1, p-d+2):
                    pole = h+(r-1)//2
                    row = [v/(pole-j*j) for j, v in zip(grid, row)]
                    matrix.append(row)
                    mass = sum(a*b for a, b in zip(source, row))
                    constraints.append((pole, mass))
                    bounds = prefix_envelope(p, data, constraints)
                    rhs = data+tuple(m for _, m in constraints)
                    if d+r <= p:
                        vertices = basic_witnesses(p, matrix, rhs)
                        values = [power(w, d) for w in vertices]
                        assert tuple(y for y, _ in bounds) == (min(values), max(values))
                    else:
                        assert all(w == source for _, w in bounds)
                        try:
                            prefix_envelope(p, data, constraints[:-1]+[(pole, mass+1)])
                        except ValueError:
                            pass
                        else:
                            raise AssertionError("accepted inconsistent mass")
                    queries = [(h-Q(1, 4), 1), (h+Q(1, 2), 1), (pole+1, 1)]
                    for a in sorted(set(b for b, _ in constraints)):
                        queries.extend((a, k) for k in range(
                            1, 2+sum(b == a for b, _ in constraints)))
                    intervals = prefix_resolvents(p, data, constraints, queries)
                    for (a, k), interval in zip(queries, intervals, strict=True):
                        def value(w):
                            return sum(v/(Q(a)-j*j)**k for j, v in enumerate(w, 1))

                        values = [value(w) for w in (vertices if d+r <= p else [source])]
                        assert tuple(y for y, _ in interval) == (min(values), max(values))
                        assert all(value(w) == y for y, w in interval)
                    for y, w in bounds:
                        assert min(w) >= 0 and power(w, d) == y
                        assert tuple(sum(a*b for a, b in zip(w, line))
                                     for line in matrix) == rhs
                    count += 1
    print(f"{count} exact reciprocal prefix systems verified")


def verify_slices():
    """Intersect the projected vertex hull with lines in both directions."""
    count = 0
    for p in range(2, 8):
        source = tuple(Q(j, 3) for j in range(1, p+1))
        h = Q(2*p*p+5, 2)
        for d in range(2, p+1):
            data = tuple(power(source, k) for k in range(d))
            matrix = [[Q(j**(2*k)) for j in range(1, p+1)] for k in range(d)]
            vertices = basic_witnesses(p, matrix, data)

            for poles in {(n,)*(d-2) for n in (h-1, h, h+1)}:
                def project(w):
                    v = adjusted(w, poles)
                    a, b, _ = moments(v)
                    u, s, _ = moments(adjusted(v, (h,)))
                    return b/a-s/u, resolvent(v, h)

                points = list(map(project, vertices))
                for axis, name in enumerate(("gap", "reciprocal")):
                    coords = [(pt[axis], pt[1-axis]) for pt in points]
                    lo, hi = min(coords)[0], max(coords)[0]
                    for target in {lo, hi, (lo+hi)/2, project(source)[axis]}:
                        cuts = [y for x, y in coords if x == target]
                        cuts.extend(y+(v-y)*(target-x)/(u-x)
                                    for x, y in coords for u, v in coords
                                    if x < target < u)
                        bounds = chain_slice(p, data, poles, h, **{name: target})
                        assert tuple(y for y, _ in bounds) == (min(cuts), max(cuts))
                        for y, w in bounds:
                            assert min(w) >= 0
                            assert tuple(power(w, k) for k in range(d)) == data
                            assert project(w)[axis] == target
                            assert project(w)[1-axis] == y
                        count += 1
                    for target in (lo-1, hi+1):
                        try:
                            chain_slice(p, data, poles, h, **{name: target})
                        except ValueError:
                            continue
                        raise AssertionError("accepted infeasible slice")
    print(f"{count} joint slices verified by vertex enumeration")


def verify_powers():
    count = 0
    for p in range(1, 8):
        for raw in product(range(2), repeat=p):
            w = tuple(Q(j*v, 3) for j, v in enumerate(raw, 1))
            data = tuple(power(w, k) for k in range(p+1))
            for d in range(1, p+1):
                pair = power_witnesses(p, data[:d])
                if d >= 2 and data[0]:
                    verify_chain(w, data[:d], pair)
                if d in (3, 4):
                    solver = cubic_envelope if d == 3 else quartic_envelope
                    assert tuple(v for _, v in pair) == tuple(
                        v for _, v in solver(p, *data[:d]))
                for sign, (indices, v) in zip((1, -1), pair):
                    assert all(power(v, k) == data[k] for k in range(d))
                    # Independently expand the complete homogeneous series.
                    residuals = [Q(0)]*7
                    for j, mass in enumerate(w, 1):
                        if not mass or j in indices:
                            continue
                        h = [1]+[0]*6
                        for i in (*indices, j):
                            for k in range(1, len(h)):
                                h[k] += i*i*h[k-1]
                        for i in indices:
                            mass *= j*j-i*i
                        for k, coeff in enumerate(h):
                            residuals[k] += mass*coeff
                    for k, error in enumerate(residuals, d):
                        assert power(w, k)-power(v, k) == error
                        assert sign*error >= 0 and (error == 0) == (w == v)
                count += 1
    for data in [(-1,), (1, 0), (1, 2, 4), (2, 5, 17, 66)]:
        try:
            power_witnesses(6, data)
        except ValueError:
            continue
        raise AssertionError(data)
    print(f"{count} exact power envelopes verified")


def verify():
    for r in (64, 66):
        try:
            quartic_envelope(5, 2, 5, 17, r)
        except ValueError:
            continue
        raise AssertionError(r)
    for args in [(3, 0, 0, 1), (3, 1, 2, 5), (3, 1, 2, 12)]:
        try:
            cubic_envelope(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    count = 0
    for p in range(1, 8):
        for raw in product(range(3), repeat=p):
            weights = tuple(Q(v*j**2, 7) for j, v in enumerate(raw, 1))
            m, s, t = moments(weights)
            (lo, left), (hi, right) = envelope(p, m, s)
            det = m*t-s*s
            n = p+1
            adjusted = [w*(n*n-j*j) for j, w in enumerate(weights, 1)]
            u, v, _ = moments(adjusted)
            assert lo <= det == s*u-m*v <= hi
            assert (det == lo) == (weights == left)
            assert (det == hi) == (weights == right)
            for d, witness in ((lo, left), (hi, right)):
                x, y, z = moments(witness)
                assert min(witness) >= 0 and (x, y, x*z-y*y) == (m, s, d)
            fraction = Q(det-lo, hi-lo) if hi > lo else Q(0)
            mix = [(1-fraction)*a + fraction*b for a, b in zip(left, right)]
            assert moments(mix) == (m, s, t)
            (low, lower), (high, upper) = cubic_envelope(p, m, s, t)
            r = third(weights)
            assert low <= r <= high
            for bound, witness in ((low, lower), (high, upper)):
                assert min(witness) >= 0 and sum(map(bool, witness)) <= 3
                assert moments(witness) == (m, s, t)
                assert (bound == r) == (weights == witness)
                tilted = [w*(n*n-j*j) for j, w in enumerate(witness, 1)]
                assert moments(tilted) == (u, v, n*n*t-bound)
            minimum, maximum = quartic_envelope(p, m, s, t, r)
            f = fourth(weights)
            assert minimum[0] <= f <= maximum[0]
            N, P = n*n, (n+1)**2
            for bound, witness in (minimum, maximum):
                assert min(witness) >= 0 and sum(map(bool, witness)) <= 4
                assert moments(witness) == (m, s, t) and third(witness) == r
                assert fourth(witness) == bound
                assert (bound == f) == (weights == witness)
                twice = [w*(N-j*j)*(P-j*j) for j, w in enumerate(witness, 1)]
                assert moments(twice) == (N*P*m-(N+P)*s+t,
                                          N*P*s-(N+P)*t+r,
                                          N*P*t-(N+P)*r+bound)
            # A nonintegral pole puts the two tilts on opposite sides.
            pole = Q(N+P, 2)
            value = resolvent(weights, pole)
            for tilt in (None, N, pole, P):
                low, high = resolvent_envelope(p, m, s, t, r, pole, tilt)
                def direct(w):
                    if tilt is None:
                        return resolvent(w, pole)
                    return resolvent([v*(tilt-j*j) for j, v in enumerate(w, 1)], pole)

                actual = value if tilt is None else direct(weights)
                assert low[0] <= actual <= high[0]
                for bound, witness in (low, high):
                    assert direct(witness) == bound
                    if tilt != pole:
                        assert (bound == actual) == (weights == witness)
                    else:
                        assert bound == m
            if m and p >= 3:
                k = min(p-1, isqrt(s // m))
                a, b = k*k, (k+1)**2
                costs = [(j*j-a)*(j*j-b) for j in range(1, p+1)]
                delta = min(cost for cost in costs if cost)
                outside = sum(w for w, cost in zip(weights, costs) if cost)
                excess = det-lo
                assert excess == m*sum(w*c for w, c in zip(weights, costs))
                assert excess >= m*delta*outside
                assert (excess == m*delta*outside) == all(
                    not w or c <= delta for w, c in zip(weights, costs))
            count += 1
    print(f"{count} exact moment triples verified")


def verify_payoffs():
    grid, data = (1, 4, 9, 16), (1, 6, 54, None)
    result = certify_missing_grid(grid, data, payoff=(0, 0, 1, 1))
    assert check_missing_grid(grid, data, result, payoff=(0, 0, 1, 1))
    assert not check_missing_grid(grid, data, result, payoff=(0, 1, 1, 1))
    assert result[0] == (
        (678, Q(1, 5), (0, Q(4, 5), Q(2, 35), Q(1, 7))),
        (534, Q(3, 5), (Q(2, 5), 0, Q(4, 7), Q(1, 35))))

    for p in range(2, 7):
        nodes = tuple(Q(j*j) for j in range(1, p+1))
        for mask in range(1, 1 << p):
            degrees = [k for k in range(p) if mask >> k & 1]
            matrix = [[x**k for x in nodes] for k in degrees]
            rhs = [sum(row) for row in matrix]
            data = [sum(x**k for x in nodes) if k in degrees else None
                    for k in range(p)]
            vertices = basic_witnesses(p, matrix, rhs)
            for f in (tuple(int(x >= 9) for x in nodes),
                      tuple(Q((-1)**j, j+1) for j in range(p))):
                result = certify_missing_grid(nodes, data, payoff=f)
                assert check_missing_grid(nodes, data, result, payoff=f)
                values = [sum(w*v for w, v in zip(ws, f)) for ws in vertices]
                assert tuple(e[-2] for e in result[0]) == (min(values), max(values))

    for data, f, expected in (
            ((None, 0), (-1, 2), (0, None)),
            ((None, None), (-1, 2), (None, None)),
            ((1, 0, 1), (3, 5), (4, 4)),
            ((1, 0, 2), (3, 5), None)):
        result = certify_missing_grid((-1, 1), data, payoff=f)
        assert check_missing_grid((-1, 1), data, result, payoff=f)
        ends = result[0]
        assert (ends and tuple(e and e[-2] for e in ends)) == expected



def payoff_stability(nodes, data, payoff, result, *, upper=False):
    """Return (L1 constant, saturating competitor or None) for a finite end.

    Requires the first d powers, including mass, for d dual contacts.
    A missing competitor leaves sharpness undecided unless C = 0.
    """
    nodes, payoff = tuple(map(Q, nodes)), tuple(map(Q, payoff))
    data = tuple(None if v is None else Q(v) for v in data)
    if not check_missing_grid(nodes, data, result, payoff=payoff):
        raise ValueError("invalid payoff certificate")
    ends, proof = result
    side = int(upper)
    if ends is None or ends[side] is None:
        raise ValueError("need an attained endpoint")
    h = tuple(map(Q, proof[side]))
    slack = [h[-1]*f + sum(c*x**k for k, c in enumerate(h[:-1]))
             for x, f in zip(nodes, payoff)]
    contacts = [i for i, s in enumerate(slack) if not s]
    d = len(contacts)
    if None in data[:d]:
        raise ValueError("need the first d moments for d contacts")
    support = tuple(nodes[i] for i in contacts)
    optimum = tuple(map(Q, ends[side][-1]))
    best, witness = Q(0), None
    for j, s in enumerate(slack):
        if not s:
            continue
        # Unit injection at j, compensated on the contacts.
        coeff = recover_weights(support, (nodes[j]**k for k in range(d)))
        ratio = (1 + sum(map(abs, coeff))) / s
        if ratio < best:
            continue
        if ratio > best:
            best, witness = ratio, None
        direction = [Q(0)]*len(nodes)
        direction[j] = Q(1)
        for i, c in zip(contacts, coeff):
            direction[i] = -c
        if any(v is not None and sum(t*x**k for t, x in zip(direction, nodes))
               for k, v in enumerate(data) if k >= d):
            continue
        step = min((-w/t for w, t in zip(optimum, direction) if t < 0),
                   default=Q(1))
        if step:
            witness = tuple(w + step*t for w, t in zip(optimum, direction))
    return best, witness


def moment_circuits(nodes, powers):
    """Yield one orientation of each minimal dependent set of columns."""
    matrix = [[Q(x)**k for x in nodes] for k in powers]
    n = len(nodes)
    for size in range(1, min(n, len(matrix)+1)+1):
        for cols in combinations(range(n), size):
            # A circuit has independent initial columns, and the last
            # column depends on all of them. Solve with last entry -1.
            rows = [[row[j] for j in cols] for row in matrix]
            for i in range(size-1):
                pivot = next((k for k in range(i, len(rows)) if rows[k][i]), None)
                if pivot is None:
                    break
                rows[i], rows[pivot] = rows[pivot], rows[i]
                basis = rows[i] = [v/rows[i][i] for v in rows[i]]
                for k, row in enumerate(rows):
                    if k != i and row[i]:
                        rows[k] = [v-row[i]*b for v, b in zip(row, basis)]
            else:
                if any(row[-1] for row in rows[size-1:]):
                    continue
                coeff = [row[-1] for row in rows[:size-1]] + [Q(-1)]
                if all(coeff):
                    direction = [Q(0)]*n
                    for j, c in zip(cols, coeff):
                        direction[j] = c
                    yield tuple(direction)


def _prefix_circuit(matrix, active, n):
    """Track column operations up to the first dependence on active."""
    basis = []
    for j in active:
        col = [row[j] for row in matrix]
        coeff = [Q(0)]*n
        coeff[j] = Q(-1)
        for pivot, b, c in basis:
            t = col[pivot]
            if t:
                col = [v-t*w for v, w in zip(col, b)]
                coeff = [v-t*w for v, w in zip(coeff, c)]
        pivot = next((i for i, v in enumerate(col) if v), None)
        if pivot is None:
            return tuple(coeff)
        t = col[pivot]
        basis.append((pivot, [v/t for v in col], [v/t for v in coeff]))
    return None


def _conformal_circuit(matrix, residual):
    y = residual
    while True:
        active = [i for i, v in enumerate(y) if v]
        d = _prefix_circuit(matrix, active, len(y))
        assert d is not None
        if all(d[i] for i in active):
            # Nullity one. Normalize with last coefficient of magnitude one.
            scale = abs(y[active[-1]])
            return tuple(v/scale for v in y)
        # Move to a boundary while retaining every coordinate missed by d.
        ratios = [y[i]/d[i] for i in active if d[i]]
        t = min((r for r in ratios if r > 0), default=max(ratios))
        y = tuple(v-t*w for v, w in zip(y, d))


def conformal_decomposition(nodes, powers, delta):
    """Return positive (scale, circuit) pairs summing without cancellation."""
    nodes, powers = tuple(map(Q, nodes)), tuple(powers)
    residual = tuple(map(Q, delta))
    if len(nodes) != len(residual) or any(
            sum(v*x**k for x, v in zip(nodes, residual)) for k in powers):
        raise ValueError("expected a displacement preserving every observed row")
    pieces = []
    if not any(residual):
        return pieces
    matrix = [[x**k for x in nodes] for k in powers]
    while any(residual):
        c = _conformal_circuit(matrix, residual)
        step = min(v/a for v, a in zip(residual, c) if a)
        pieces.append((step, c))
        residual = tuple(v-step*a for v, a in zip(residual, c))
    return pieces


def verify_decomposition():
    nodes = (-2, -1, 0, 1, 2)
    for powers in ((), (0,), (1,), (0, 1), (0, 2), (2, 4), (0, 1, 2)):
        circuits = set(moment_circuits(nodes, powers))
        for delta in product(range(-2, 3), repeat=len(nodes)):
            if any(sum(v*x**k for x, v in zip(nodes, delta)) for k in powers):
                continue
            pieces = conformal_decomposition(nodes, powers, delta)
            assert len(pieces) <= sum(bool(v) for v in delta)
            for t, c in pieces:
                assert t > 0 and any(c)
                assert c in circuits or tuple(-v for v in c) in circuits
                assert all(sum(v*x**k for x, v in zip(nodes, c)) == 0 for k in powers)
            for i, v in enumerate(delta):
                assert sum(t*c[i] for t, c in pieces) == v
                assert sum(t*abs(c[i]) for t, c in pieces) == abs(v)
    # Order-23 finite difference on a grid of rank ten.
    grid = range(24)
    delta = [(-1)**i * comb(23, i) for i in grid]
    pieces = conformal_decomposition(grid, range(10), delta)
    assert len(pieces) <= 14
    for t, c in pieces:
        assert t > 0 and sum(bool(v) for v in c) == 11
        assert all(sum(c[i]*i**k for i in grid) == 0 for k in range(10))
    for i in grid:
        assert sum(t*c[i] for t, c in pieces) == delta[i]
        assert sum(t*abs(c[i]) for t, c in pieces) == abs(delta[i])
    for bad in ((1,), (1, 0, 0, 0, 0)):
        try:
            conformal_decomposition(nodes, (0,), bad)
        except ValueError:
            continue
        raise AssertionError("accepted invalid displacement")


def tangent_generators(nodes, powers, u):
    """Generate feasible kernel rays at nonnegative u, or one flat line.

    A line suffices to disprove uniqueness at any optimizer. Otherwise
    enumerate positive circuits after quotienting by occupied columns.
    """
    n = len(nodes)
    matrix = [[Q(x)**k for x in nodes] for k in powers]
    occupied = tuple(i for i, w in enumerate(u) if w)
    free = tuple(i for i, w in enumerate(u) if not w)
    line = _prefix_circuit(matrix, occupied, n)
    if line is not None:
        yield line
        return
    for size in range(1, min(len(free), len(matrix)-len(occupied)+1)+1):
        for extra in combinations(free, size):
            d = _prefix_circuit(matrix, occupied + extra, n)
            # Last coefficient is -1 unless dependence occurred earlier.
            if d is not None and all(d[i] < 0 for i in extra):
                yield tuple(-v for v in d)


def sharp_payoff_stability(nodes, data, payoff, result, *, upper=False):
    """Least L1 constant relative to the certified optimizer and a witness.

    None as constant denotes a distinct optimizer (returned as witness).
    A singleton feasible set returns (0, None). Exponential in grid size.
    """
    return _sharp_response(nodes, data, payoff, result, upper, None)


def _response(modes, direction):
    if modes is None:
        return direction
    return tuple(sum(a*b for a, b in zip(row, direction)) for row in modes)


def _balanced_support(response, balance):
    """Support value and maximizing unit error for a hyperplane slice."""
    ratios = sorted((v/a, abs(a)) for v, a in zip(response, balance) if a)
    total = sum(w for _, w in ratios)
    cumulative = center = Q(0)
    for center, weight in ratios:
        cumulative += weight
        if 2*cumulative >= total:
            break
    residual = tuple(v-center*a for v, a in zip(response, balance))
    signs = [(v > 0)-(v < 0) for v in residual]
    debt = -sum(a*t for a, t in zip(balance, signs))
    free = sum(abs(a) for a, v in zip(balance, residual) if not v)
    assert abs(debt) <= free
    if free:
        for i, a in enumerate(balance):
            if not residual[i]:
                signs[i] = debt/free*((a > 0)-(a < 0))
    return sum(map(abs, residual)), tuple(signs)


def _reduce_balances(rows, columns):
    """Return independent equations with identity on the pivot columns."""
    rows = list(rows)
    rank = 0
    for j in columns:
        k = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        pivot = tuple(x/rows[rank][j] for x in rows[rank])
        for i, row in enumerate(rows):
            if i != rank and row[j]:
                rows[i] = tuple(x-row[j]*y for x, y in zip(row, pivot))
        rows[rank] = pivot
        rank += 1
    return rows[:rank]


def _section_support(response, rows, bounds=None):
    """Exact box support for independent balance rows, with primal witness."""
    if bounds is None and not rows:
        return sum(map(abs, response)), tuple((v > 0)-(v < 0) for v in response)
    if bounds is None and len(rows) == 1:
        return _balanced_support(response, rows[0])
    if bounds is None:
        bounds = ((-1, 1),)*len(response)
    indices = range(len(response))
    for basis in combinations(indices, len(rows)):
        reduced = _reduce_balances(rows, basis)
        if len(reduced) != len(rows):
            continue
        t = [Q(0)]*len(response)
        value = Q(0)
        for j in indices:
            if j in basis:
                continue
            v = response[j]-sum(response[i]*row[j]
                                for i, row in zip(basis, reduced))
            residual = v
            if not v:
                # First nonzero coefficient after adding epsilon^(i+1).
                v = next((-row[j] for i, row in zip(basis, reduced)
                          if i < j and row[j]), Q(1))
            t[j] = bounds[j][int(v > 0)]
            value += residual*t[j]
        for i, row in zip(basis, reduced):
            t[i] = -sum(x*y for x, y in zip(row, t))
        if all(lo <= x <= hi for x, (lo, hi) in zip(t, bounds)):
            return value, tuple(t)
    raise AssertionError("no primal-dual basis")


def _sharp_response(nodes, data, payoff, result, upper, modes, rows=(), bounds=None):
    """Maximize response norm per unit loss, ignoring invisible directions."""
    nodes, payoff = tuple(map(Q, nodes)), tuple(map(Q, payoff))
    data = tuple(None if v is None else Q(v) for v in data)
    if not check_missing_grid(nodes, data, result, payoff=payoff):
        raise ValueError("invalid payoff certificate")
    ends = result[0]
    if ends is None or ends[int(upper)] is None:
        raise ValueError("need an attained endpoint")
    u = tuple(map(Q, ends[int(upper)][-1]))
    powers = [k for k, v in enumerate(data) if v is not None]
    best, witness = Q(0), None
    for direction in tangent_generators(nodes, powers, u):
        step = min((-w/v for w, v in zip(u, direction) if v < 0),
                   default=Q(1))
        assert step > 0
        cost = sum(v*f for v, f in zip(direction, payoff))
        if upper:
            cost = -cost
        assert cost >= 0
        response = _response(modes, direction)
        length = _section_support(response, rows, bounds)[0]
        if length > best*cost:
            witness = tuple(w+step*v for w, v in zip(u, direction))
            if not cost:
                return None, witness
            best = length/cost
    return best, witness


def payoff_radius(nodes, data, payoff, result, *, upper=False):
    """Return (sup norm radius, additive payoff error, tying competitor).

    Radius None means the feasible point is unique, even for arbitrary payoffs.
    """
    C, w = sharp_payoff_stability(nodes, data, payoff, result, upper=upper)
    if C == 0:
        return None, None, None
    u = result[0][int(upper)][-1]
    r = Q(0) if C is None else 1/C
    scale = r if upper else -r
    return r, tuple(scale*((a > b)-(a < b)) for a, b in zip(w, u)), w


def mode_radius(nodes, data, payoff, result, modes, *, upper=False, balance=None,
                balances=(), bounds=None, bands=()):
    """Sharp coefficient radius, boundary coefficients and tying competitor.

    Optional bounds give unit (lo, hi) intervals containing zero,
    scaled by the radius. Defaults to [-1, 1] in each coordinate.
    Each row in balances and the optional balance must annihilate e.
    Each (row, lo, hi) in bands requires r*lo <= row.e <= r*hi.
    Row j adds e[j]*modes[j] to the payoff. None triples mean every
    coefficient vector preserves optimality, possibly with persistent ties.
    """
    nodes = tuple(nodes)
    modes, rows, bounds, n = _mode_section(
        nodes, modes, upper, balance, balances, bounds, bands)
    C, w = _sharp_response(nodes, data, payoff, result, upper, modes, rows, bounds)
    if C == 0:
        return None, None, None
    u = result[0][int(upper)][-1]
    response = _response(modes, tuple(a-b for a, b in zip(w, u)))
    r = Q(0) if C is None else 1/C
    scale = r if upper else -r
    _, signs = _section_support(response, rows, bounds)
    return r, tuple(scale*t for t in signs[:n]), w


def _mode_section(nodes, modes, upper, balance, balances, bounds, bands):
    modes = tuple(tuple(map(Q, row)) for row in modes)
    if any(len(row) != len(nodes) for row in modes):
        raise ValueError("each mode must have one entry per node")
    rows = [tuple(map(Q, row)) for row in balances]
    if balance is not None:
        rows.append(tuple(map(Q, balance)))
    if any(len(row) != len(modes) for row in rows):
        raise ValueError("need one balance coefficient per mode")
    n = len(modes)
    bands = tuple((tuple(map(Q, row)), Q(lo), Q(hi)) for row, lo, hi in bands)
    if bands:
        # Append one zero-payoff mode per measurement, fixed by a balance.
        k = len(bands)
        rows = [row + (Q(0),)*k for row in rows]
        for i, (row, lo, hi) in enumerate(bands):
            if len(row) != n or not lo <= 0 <= hi:
                raise ValueError("need a band per measurement containing zero and a row of mode width")
            rows.append(row + tuple(Q(-1 if i == j else 0) for j in range(k)))
        modes += ((Q(0),)*len(nodes),)*k
        bounds = ((-1, 1),)*n if bounds is None else tuple(bounds)
        bounds += tuple((lo, hi) for _, lo, hi in bands)
    rows = _reduce_balances(rows, range(len(modes)))
    if bounds is not None:
        bounds = tuple((Q(lo), Q(hi)) for lo, hi in bounds)
        if len(bounds) != len(modes) or any(not lo <= 0 <= hi for lo, hi in bounds):
            raise ValueError("need one interval containing zero per mode")
        # For a minimum maximize the response to the negative error.
        if not upper:
            bounds = tuple((-hi, -lo) for lo, hi in bounds)
    return modes, rows, bounds, n


def regret_curve(nodes, data, payoff, result, modes, *, upper=False, balance=None,
                 balances=(), bounds=None, bands=()):
    """Worst loss of the certified optimizer under mode_radius perturbations.

    Requires fixed mass. Each (start, slope, cost, unit_error, competitor)
    gives loss slope*r-cost attained at r*unit_error until the next start.
    """
    nodes, payoff = tuple(map(Q, nodes)), tuple(map(Q, payoff))
    data = tuple(None if x is None else Q(x) for x in data)
    if not data or data[0] is None:
        raise ValueError("regret curve requires prescribed mass")
    if not check_missing_grid(nodes, data, result, payoff=payoff) or result[0] is None:
        raise ValueError("need a feasible payoff certificate")
    u = result[0][int(upper)][-1]
    modes, rows, bounds, n = _mode_section(
        nodes, modes, upper, balance, balances, bounds, bands)
    # Consistency follows from the certificate, even with dependent moments.
    system = _reduce_balances([tuple(x**k for x in nodes)+(v,)
                               for k, v in enumerate(data) if v is not None],
                              range(len(nodes)))
    vertices = basic_witnesses(len(nodes), [row[:-1] for row in system],
                               [row[-1] for row in system])
    sign = 1 if upper else -1
    lines = {}
    for w in vertices:
        direction = tuple(a-b for a, b in zip(w, u))
        cost = -sign*sum(x*y for x, y in zip(payoff, direction))
        slope, t = _section_support(_response(modes, direction), rows, bounds)
        if slope not in lines or cost < lines[slope][0]:
            lines[slope] = cost, tuple(sign*x for x in t[:n]), tuple(w)

    hull = []
    for slope, (cost, error, w) in sorted(lines.items()):
        while hull:
            start, prev, old_cost, _, _ = hull[-1]
            crossing = Q(cost-old_cost, slope-prev)
            if crossing > start:
                break
            hull.pop()
        hull.append((crossing if hull else Q(0), slope, cost, error, w))
    return hull


def verify_regret():
    # At each unit corner independently reoptimize the perturbed payoff.
    nodes = (-2, -1, 0, 1, 2)
    modes = ((1, -2, 0, 2, -1), (2, 1, 0, 1, 2))
    sections = [
        ({}, list(product((-1, 1), repeat=2))),
        (dict(balance=(1, -2)), [(-1, Q(-1, 2)), (1, Q(1, 2))]),
        (dict(bounds=((-2, 1), (0, 2)), bands=[((1, 1), 0, 1)]),
         [(-2, 2), (-1, 2), (0, 0), (1, 0)])]
    for data in ((1, None, None, None, None), (1, 0, None, None, None), (1, None, 2, None, 6)):
        for f in ((0, 0, 1, 0, 0), (3, 1, -2, 4, 6)):
            cert = certify_missing_grid(nodes, data, payoff=f)
            for upper in (False, True):
                u = cert[0][upper][-1]
                for options, corners in sections:
                    curve = regret_curve(nodes, data, f, cert, modes, upper=upper, **options)
                    radius = mode_radius(nodes, data, f, cert, modes, upper=upper, **options)[0]
                    assert next((a for a, s, *_ in curve if s), None) == radius
                    for i, (a, s, c, e, w) in enumerate(curve):
                        b = curve[i+1][0] if i+1 < len(curve) else a+10
                        assert a < b and min(w) >= 0
                        assert all(v is None or sum(t*x**k for t, x in zip(w, nodes)) == v
                                   for k, v in enumerate(data))
                        for r in (a, (a+b)/2, b):
                            def loss(t, competitor=None):
                                g = tuple(y+r*(t[0]*x+t[1]*z)
                                          for y, x, z in zip(f, *modes))
                                if competitor is None:
                                    competitor = certify_missing_grid(
                                        nodes, data, payoff=g)[0][upper][-1]
                                return (1 if upper else -1)*sum(
                                    (x-y)*z for x, y, z in zip(competitor, u, g))
                            assert loss(e, w) == s*r-c == max(map(loss, corners))

    grid, data, f = (1, 4, 9), (1, None, None), (0, 1, 7)
    cert = certify_missing_grid(grid, data, payoff=f)
    curve = regret_curve(grid, data, f, cert, [(0, 2, 5)])
    assert [line[:3] for line in curve] == [(0, 0, 0), (Q(1, 2), 2, 1), (2, 5, 7)]


def _slice_vertices(balance):
    if not any(balance):
        yield from product((-1, 1), repeat=len(balance))
        return
    for i, a in enumerate(balance):
        if a:
            for corner in product((-1, 1), repeat=len(balance)-1):
                c = list(corner)
                c.insert(i, 0)
                c[i] = -Q(sum(x*y for x, y in zip(c, balance)), a)
                if abs(c[i]) <= 1:
                    yield tuple(c)


def verify_bands():
    # Intersect boundary lines directly in the original coefficient plane.
    nodes, data, payoff = (1, 4), (1, None), (0, 5)
    result = certify_missing_grid(nodes, data, payoff=payoff)
    bounds = ((-2, 1), (-1, 3))
    box = (((1, 0), -2, 1), ((0, 1), -1, 3))
    for bands in (
            (((1, 1), -1, 2), ((2, -1), 0, 1)),
            (((1, -1), 0, 0), ((2, -2), 0, 0)),
            (((1, 1), 0, 0), ((1, -1), 0, 0)),
            (((2, 3), -1, 0), ((0, 0), 0, 1))):
        constraints = box + bands
        lines = [(a, b, z) for (a, b), lo, hi in constraints for z in (lo, hi)]
        vertices = set()
        for (a, b, u), (c, d, v) in combinations(lines, 2):
            det = a*d-b*c
            if det:
                x, y = Q(u*d-b*v, det), Q(a*v-u*c, det)
                if all(lo <= i*x+j*y <= hi for (i, j), lo, hi in constraints):
                    vertices.add((x, y))
        for i, j in product(range(-2, 3), repeat=2):
            loss = max(-i*x-j*y for x, y in vertices)
            for upper in (False, True):
                r, e, w = mode_radius(nodes, data, payoff, result, ((0, i), (0, j)),
                                      upper=upper, bounds=bounds, bands=bands)
                if not loss:
                    assert (r, e, w) == (None, None, None)
                else:
                    assert r == 5/loss and tuple(z/r for z in e) in vertices
                    assert 5+i*e[0]+j*e[1] == 0
                    assert w == ((1, 0) if upper else (0, 1))


def verify_intervals():
    # Independent enumeration in slacks t-lo and hi-t.
    for bounds in (((-2, 1), (0, 3), (-1, 0), (-1, 2)),
                   ((0, 0), (0, 1), (0, 2), (-2, 0))):
        lo, hi = zip(*bounds)
        for rows in ((), ((1, 1, 1, 0),), ((2, 1, 0, 1), (0, 1, 3, -1))):
            matrix = [tuple(int(j % 4 == i) for j in range(8)) for i in range(4)]
            matrix.extend(row+(0,)*4 for row in rows)
            rhs = [b-a for a, b in bounds]
            rhs.extend(-sum(a*b for a, b in zip(row, lo)) for row in rows)
            verts = [tuple(a+b for a, b in zip(lo, w))
                     for w in basic_witnesses(8, matrix, rhs)]
            reduced = _reduce_balances([tuple(map(Q, row)) for row in rows], range(4))
            for v in product(range(-2, 3), repeat=4):
                value, t = _section_support(v, reduced, bounds)
                assert t in verts
                assert value == sum(a*b for a, b in zip(v, t))
                assert value == max(sum(a*b for a, b in zip(v, w)) for w in verts)

    nodes, data, payoff = (1, 4, 9), (1, None, None), (0, 6, 10)
    result = certify_missing_grid(nodes, data, payoff=payoff)
    modes = ((0, 2, 0), (0, 0, 1))
    for upper, radius, error, competitor in (
            (False, 3, (-3, -3), (0, 1, 0)),
            (True, 2, (4, 4), (0, 1, 0))):
        assert mode_radius(nodes, data, payoff, result, modes, upper=upper,
                           balance=(1, -1), bounds=((-1, 3), (-2, 2))) == (
                               radius, error, competitor)
    assert mode_radius(nodes, data, payoff, result, modes,
                       bounds=((0, 1), (0, 1))) == (None, None, None)


def verify_sections():
    # Enumerate vertices independently with nonnegative variables 1+t, 1-t.
    for matrix in (((2, 1, 0, 1), (0, 1, 3, -1)),
                   ((1, 1, 0, 0), (0, 0, 1, 1)),
                   ((1, 2, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0))):
        system = [tuple(int(j % 4 == i) for j in range(8)) for i in range(4)]
        system.extend(row+(0,)*4 for row in matrix)
        vertices = basic_witnesses(8, system, [2]*4+list(map(sum, matrix)))
        rows = [tuple(map(Q, row)) for row in matrix]
        for f in product(range(-2, 3), repeat=4):
            value, t = _section_support(f, rows)
            assert max(map(abs, t)) <= 1 and not any(_response(matrix, t))
            assert value == sum(x*y for x, y in zip(f, t))
            assert value == max(sum(x*(y-1) for x, y in zip(f, w))
                                for w in vertices)

    nodes, data, f = (1, 4), (1, None), (0, 5)
    cert = certify_missing_grid(nodes, data, payoff=f)
    modes = ((0, 0), (0, 0), (0, 3))
    rows = ((2, 0, 1), (0, 3, -1), (2, 3, 0))
    for upper in (False, True):
        r, e, w = mode_radius(nodes, data, f, cert, modes, upper=upper,
                              balance=rows[0], balances=rows[1:])
        assert r == Q(5, 3) and e == (r/2, -r/3, -r)
        assert w == (int(upper), int(not upper))
        assert mode_radius(nodes, data, f, cert, modes, upper=upper,
                           balances=rows+((0, 0, 1),)) == (None, None, None)


def verify_modes():
    nodes = (-2, -1, 0, 1, 2)
    identity = tuple(tuple(int(i == j) for j in nodes) for i in nodes)
    modes = ((1, -2, 0, 2, -1), (2, 1, 0, 1, 2))
    for powers in ((0,), (0, 1), (0, 2), (0, 1, 3)):
        rows = tuple(tuple(Q(x)**k for x in nodes) for k in powers)
        rhs = tuple(sum(row)/5 for row in rows)
        vertices = basic_witnesses(5, rows, rhs)
        data = tuple(rhs[powers.index(k)] if k in powers else None for k in range(5))
        for f in ((0, 0, 1, 0, 0), (3, 1, -2, 4, 6)):
            result = certify_missing_grid(nodes, data, payoff=f)
            for upper in (False, True):
                def radius(B):
                    return mode_radius(nodes, data, f, result, B, upper=upper)

                assert radius(identity) == payoff_radius(nodes, data, f, result, upper=upper)
                assert radius(rows) == radius(()) == (None, None, None)
                u = result[0][upper][-1]
                r, e, w = radius(modes)
                assert radius(modes + rows)[0] == r

                def loss(v, coeff):
                    g = [a + sum(t*row[i] for t, row in zip(coeff, modes))
                         for i, a in enumerate(f)]
                    return (-1 if upper else 1)*sum(
                        (a-b)*c for a, b, c in zip(v, u, g))

                # Independent oracle enumerates all vertices and box corners.
                corners = list(product((-1, 1), repeat=len(modes)))
                limits = []
                for v in vertices:
                    base = loss(v, ())
                    drop = base - min(loss(v, c) for c in corners)
                    if drop:
                        limits.append(base/drop)
                assert r == min(limits, default=None)
                if r is not None:
                    assert max(map(abs, e)) == r and loss(w, e) == 0
                    assert min(loss(w, tuple((r+1)*a for a in c)) for c in corners) < 0

                # A slice vertex fixes all but at most one coordinate.
                for balance in ((1, 1), (2, -3), (0, 1), (0, 0)):
                    section = list(_slice_vertices(balance))
                    limits = []
                    for v in vertices:
                        base = loss(v, ())
                        drop = base - min(loss(v, c) for c in section)
                        if drop:
                            limits.append(base/drop)
                    r, e, w = mode_radius(nodes, data, f, result, modes,
                                          upper=upper, balance=balance)
                    assert r == min(limits, default=None)
                    if r is not None:
                        assert max(map(abs, e)) == r and loss(w, e) == 0
                        assert sum(a*t for a, t in zip(balance, e)) == 0

    for a in product((-2, 0, 1), repeat=3):
        section = list(_slice_vertices(a))
        for v in product(range(-2, 3), repeat=3):
            value, t = _balanced_support(v, tuple(map(Q, a)))
            assert max(map(abs, t)) <= 1
            assert sum(x*y for x, y in zip(a, t)) == 0
            assert sum(x*y for x, y in zip(v, t)) == value
            assert value == max(sum(x*y for x, y in zip(v, c)) for c in section)

    # A tied face invisible to the mode still has a finite positive radius.
    grid, data, f = (1, 2, 3), (1, None, None), (0, 0, 3)
    result = certify_missing_grid(grid, data, payoff=f)
    assert mode_radius(grid, data, f, result, [(1, 1, -1)])[0] == Q(3, 2)
    assert mode_radius(grid, data, f, result, [(1, -1, 0)])[0] == 0
    grid, data, f = (0, 1), (None, 1), (3, 0)
    result = certify_missing_grid(grid, data, payoff=f)
    assert mode_radius(grid, data, f, result, [(2, 1)])[0] == Q(3, 2)


def verify_tangent_generators():
    nodes = (-2, -1, 0, 1, 2)
    for powers in ((), (2,), (0, 2), (1, 3), (0, 1, 3), (0, 2, 4, 6)):
        circuits = list(moment_circuits(nodes, powers))
        for u in product((0, 1), repeat=len(nodes)):
            rays = list(tangent_generators(nodes, powers, u))
            lines = [c for c in circuits if all(w or not v for w, v in zip(u, c))]
            if lines:
                assert len(rays) == 1 and rays[0] in lines
                continue
            feasible = [d for c in circuits for d in (c, tuple(-v for v in c))
                        if all(w or v >= 0 for w, v in zip(u, d))]

            def normalize(d):
                return tuple(v/sum(map(abs, d)) for v in d)

            # Extreme rays have minimal support on the empty coordinates.
            def entering(d):
                return {i for i, v in enumerate(d) if v and not u[i]}

            feasible = [d for d in feasible if not any(
                entering(c) < entering(d) for c in feasible)]
            assert len(rays) == len(feasible)
            assert set(map(normalize, rays)) == set(map(normalize, feasible))

    # Full basis on a grid too large for exhaustive circuit enumeration.
    rays = list(tangent_generators(range(24), range(12), [1]*12 + [0]*12))
    assert len(rays) == 12
    for j, d in enumerate(rays, 12):
        assert d[j] == 1 and sum(d[12:]) == 1
        assert all(sum(v*i**k for i, v in enumerate(d)) == 0 for k in range(12))


def verify_sharp_stability():
    nodes = tuple(map(Q, (1, 4, 9, 16, 25)))
    for d in range(1, 5):
        matrix = [[x**k for x in nodes] for k in range(d)]
        for i in (0, 2):
            observed = tuple((row[i]+row[4])/2 for row in matrix)
            vertices = basic_witnesses(5, matrix, observed)
            data = observed + (None,)*(5-d)
            for f in ((1, -2, 3, 0, 1), (0, 0, 0, 1, 1)):
                result = certify_missing_grid(nodes, data, payoff=f)
                for upper in (False, True):
                    u = result[0][upper][-1]

                    def ratio(w):
                        diff = [a-b for a, b in zip(w, u)]
                        gap = abs(sum(v*y for v, y in zip(diff, f)))
                        return sum(map(abs, diff))/gap if gap else None

                    ratios = [ratio(w) for w in vertices if tuple(w) != tuple(u)]
                    expected = None if None in ratios else max(ratios, default=0)
                    C, w = sharp_payoff_stability(nodes, data, f, result, upper=upper)
                    assert C == expected
                    r, e, tie = payoff_radius(nodes, data, f, result, upper=upper)
                    assert tie == w
                    if C == 0:
                        assert r is None and e is None
                    else:
                        assert max(map(abs, e)) == r == (0 if C is None else 1/C)
                        def loss(v, scale):
                            return (-1 if upper else 1)*sum(
                                (a-b)*(y+scale*z) for a, b, y, z in zip(v, u, f, e))
                        assert loss(w, 1) == 0
                        assert all(loss(v, 1) >= 0 for v in vertices)
                        if r:
                            assert loss(w, 2) < 0
                    if C != 0:
                        assert min(w) >= 0 and tuple(u) != w and ratio(w) == C
                        assert all(sum(a*b for a, b in zip(row, w)) == v
                                   for row, v in zip(matrix, observed))
    # Singular even-power columns, and a one-sided unbounded feasible ray.
    for grid, data, f, expected in (
            ((-1, 1), (1, None, 1), (0, 1), 2),
            ((0, 1), (None, 1), (3, 0), Q(1, 3)),
            ((0, 1), (None, 1), (0, 1), None)):
        result = certify_missing_grid(grid, data, payoff=f)
        assert sharp_payoff_stability(grid, data, f, result)[0] == expected


def verify_stability():
    nodes = (1, 4, 9, 16)
    data = (1, 6, 54, None)
    f = (0, 0, 1, 1)
    result = certify_missing_grid(nodes, data, payoff=f)
    for upper in (False, True):
        C, w = payoff_stability(nodes, data, f, result, upper=upper)
        opt = result[0][upper][-1]
        assert min(w) >= 0 and w != opt
        assert all(sum(t*x**k for t, x in zip(w, nodes)) == v
                   for k, v in enumerate(data[:3]))
        gap = sum((t-u)*y for t, u, y in zip(w, opt, f))
        assert (-gap if upper else gap) > 0
        assert sum(abs(t-u) for t, u in zip(w, opt)) == C*abs(gap)
        assert C == Q(32, 7)
    fixed = (1, 2)
    result = certify_missing_grid((1, 3), fixed, payoff=(2, 4))
    assert payoff_stability((1, 3), fixed, (2, 4), result) == (0, None)



if __name__ == "__main__":
    verify_regret()
    verify_bands()
    verify_intervals()
    verify_sections()
    verify_modes()
    verify_tangent_generators()
    verify_decomposition()
    verify_sharp_stability()
    verify_stability()
    verify()
    verify_powers()
    verify_slices()
    verify_prefixes()
    verify_conditioning()
    verify_separation()
    verify_recovery()
    verify_full_grid()
    verify_missing()
    verify_extended_missing()
    verify_missing_grid()
    verify_two_missing()
    verify_recurrence()
    verify_payoffs()
