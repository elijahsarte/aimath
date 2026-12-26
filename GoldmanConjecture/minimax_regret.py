"""Exact minimax regret on a fixed-mass moment fiber, for small grids."""

from bisect import bisect_left
from fractions import Fraction as Q
from heapq import merge
from itertools import chain, combinations, combinations_with_replacement, product

from moment_envelope import (
    _mode_section, _reduce_balances, _response, _section_support,
    basic_witnesses, certify_missing_grid, check_missing_grid, pool_band_ranges,
    pool_group_budget, pool_group_profile, pool_group_reserve, regret_curve,
)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def interval_simplex(intervals):
    """Maximize rewards on the unit simplex under independent intervals.

    Return minimax regret, center, attack probabilities and thresholds t,c.
    Attack i raises only coordinate i to its upper endpoint.
    """
    pairs = [(Q(a), Q(b)) for a, b in intervals]
    if not pairs or any(a > b for a, b in pairs):
        raise ValueError("need nonempty ordered intervals")
    a, b = zip(*pairs)
    best = max(range(len(a)), key=a.__getitem__)
    floor = a[best]
    order = sorted((i for i in range(len(a)) if b[i] > floor),
                   key=b.__getitem__, reverse=True)
    x, q = [Q(0)]*len(a), [Q(0)]*len(a)
    # Descend from the largest upper endpoint. Track required mass
    # and dual capacity at the smallest possible dual threshold.
    t, c = (b[order[0]] if order else floor), floor
    mass = capacity = rate = Q(0)
    included = 0
    for j, i in enumerate(order):
        width = b[i]-a[i]
        if capacity + (floor-a[i])/width >= 1:
            q[i] = 1-capacity
            break
        capacity += (floor-a[i])/width
        included += 1
        rate += 1/width
        next_t = b[order[j+1]] if j+1 < len(order) else floor
        if mass + (t-next_t)*rate >= 1:
            t -= (1-mass)/rate
            c += (1-capacity)/rate
            break
        mass += (t-next_t)*rate
        t = next_t
    else:
        # The floor was reached with spare mass. The best node is fixed.
        q[best] = 1-capacity
    for i in order[:included]:
        x[i] = (b[i]-t)/(b[i]-a[i])
        q[i] = (c-a[i])/(b[i]-a[i])
    x[best] += 1-sum(x)
    return t-dot(a, x), tuple(x), tuple(q), t, c


def interval_centers(intervals):
    """Return value, optimal threshold interval and all extreme centers.

    Every minimax decision is a convex combination of the returned centers.
    """
    pairs = [(Q(a), Q(b)) for a, b in intervals]
    if not pairs or any(a > b for a, b in pairs):
        raise ValueError("need nonempty ordered intervals")
    floor = max(a for a, _ in pairs)
    events = {floor: []}
    for a, b in pairs:
        if b > floor:
            events.setdefault(b, []).append(a)

    # Between events the mass and cost of the mandatory allocations
    # both grow linearly as the threshold descends.
    t = max(events)
    mass = rate = cost = penalty = Q(0)
    samples = []
    for level in sorted(events, reverse=True):
        step = t-level
        if rate:
            step = min(step, (1-mass)/rate)
        t -= step
        mass += rate*step
        cost += penalty*step
        samples.append((t-floor+cost, t))
        if mass == 1:
            break
        for a in events[level]:
            rate += 1/(level-a)
            penalty += (floor-a)/(level-a)

    value, lo = min(samples)
    hi = max(t for z, t in samples if z == value)
    vertices = []
    for t in sorted(t for z, t in samples if z == value):
        base = [((b-t)/(b-a) if b > t else Q(0)) for a, b in pairs]
        spare = 1-sum(base)
        if not spare:
            vertices.append(tuple(base))
            continue
        for i, (a, _) in enumerate(pairs):
            if a == floor:
                # At an interior knot a vertex needs a bending coordinate
                # that stays at its mandatory mass (receives no surplus).
                if lo < t < hi and len(events[t]) == 1 and pairs[i][1] == t:
                    continue
                x = base.copy()
                x[i] += spare
                vertices.append(tuple(x))
    return value, (lo, hi), tuple(vertices)


def _attack_face(intervals):
    pairs = [(Q(a), Q(b)) for a, b in intervals]
    value, x, _, t, _ = interval_simplex(pairs)
    a, b = zip(*pairs)
    floor = max(a)
    width = [h-l for l, h in pairs]
    forced, free, fixed = [], [], False
    for i, w in enumerate(width):
        tight = b[i]-w*x[i] == t
        if x[i] and (not tight or not w):
            # Complementarity fixes c = a[i] = floor.
            fixed = True
        if tight:
            if x[i] and w:
                forced.append(i)
            else:
                free.append(i)

    return value, a, width, forced, free, fixed


def interval_attack_slice(intervals, threshold=None):
    """Return value, full threshold range and one attack at threshold (default low)."""
    value, a, width, forced, free, fixed = _attack_face(intervals)
    span, q = _slice(a, width, forced, free, fixed, threshold)
    return value, span, q


def _slice(a, width, forced, free, fixed, threshold):
    floor = max(a)

    def crossing(indices):
        # Threshold where these capacities alone sum to one.
        rate = sum(1/width[i] for i in indices)
        return floor + (1-sum((floor-a[i])/width[i] for i in indices))/rate

    high = floor if fixed else crossing(forced)
    low = (floor if any(not width[i] for i in free)
           else max(floor, crossing(forced+free)))
    c = low if threshold is None else Q(threshold)
    if not low <= c <= high:
        raise ValueError("threshold outside the optimal attack range")
    q = [Q(0)]*len(a)
    for i in forced:
        q[i] = (c-a[i])/width[i]
    spare = 1-sum(q)
    for i in free:
        q[i] = min(spare, (c-a[i])/width[i]) if width[i] else spare
        spare -= q[i]
    assert spare == 0
    return (low, high), tuple(q)


def best_attack(intervals, scores):
    """Maximize scores.q among optimal rivals. Return score, threshold and q."""
    _, a, width, forced, free, fixed = _attack_face(intervals)
    s = tuple(map(Q, scores))
    if len(s) != len(a):
        raise ValueError("one score per interval required")
    floor = max(a)
    free.sort(key=s.__getitem__, reverse=True)
    c = floor
    if not fixed:
        # At a prefix crossing, filled mass and score are affine in c-A.
        mass = rate = reward = slope = Q(0)
        best = None
        for j, i in enumerate(forced + free, 1):
            if not width[i]:
                break  # This free coordinate absorbs all spare mass.
            r = 1/width[i]
            u = (floor-a[i])*r
            mass += u
            rate += r
            reward += s[i]*u
            slope += s[i]*r
            if j < len(forced):
                continue
            if mass > 1:
                break
            rise = (1-mass)/rate
            best = max(best or (), (reward+slope*rise, floor+rise))
        if best is None:
            raise ArithmeticError("infeasible forced capacities")
        c = best[1]

    def fill(level):
        q = [Q(0)]*len(a)
        for i in forced:
            q[i] = (level-a[i])/width[i]
        spare = 1-sum(q)
        for i in free:
            q[i] = min(spare, (level-a[i])/width[i]) if width[i] else spare
            spare -= q[i]
        if spare:
            return None
        return dot(s, q), level, tuple(q)

    result = fill(c)
    assert result is not None
    boundary = fill(floor) if c != floor else None
    return max(result, boundary) if boundary else result


def attack_price(intervals, scores, result):
    """Certify a proposed (score, threshold, attack), returning its price.

    Raise ValueError on failure. No vertex enumeration or prefix crossings.
    """
    _, a, w, forced, free, fixed = _attack_face(intervals)
    reward, c, attack = result
    s, q = tuple(map(Q, scores)), tuple(map(Q, attack))
    c, floor = Q(c), max(a)
    if (len(q) != len(a) or len(s) != len(a) or min(q) < 0 or
            sum(q) != 1 or dot(s, q) != reward or c < floor or
            (fixed and c != floor)):
        raise ValueError("invalid attack totals or threshold")
    active = set(forced + free)
    slack = [c-l-r*p for l, r, p in zip(a, w, q)]
    if (min(slack) < 0 or any(slack[i] for i in forced) or
            any(p and i not in active for i, p in enumerate(q))):
        raise ValueError("outside the optimal attack face")

    # Every unsaturated free coordinate imposes a lower bound on price.
    price = max((s[i] for i in free if not w[i] or slack[i]), default=min(s))
    if not fixed:
        rate = sum(1/w[i] for i in forced)
        weighted = sum(s[i]/w[i] for i in forced)
        for i in sorted(free, key=s.__getitem__, reverse=True):
            if s[i]*rate <= weighted or not w[i]:
                break
            rate += 1/w[i]
            weighted += s[i]/w[i]
        price = max(price, weighted/rate)
    if any(q[i] and s[i] < price for i in free):
        raise ValueError("positive mass below price")
    slope = sum((s[i]-price)/w[i] for i in forced)
    slope += sum((s[i]-price)/w[i] for i in free if s[i] > price)
    if not fixed and (slope > 0 or (c > floor and slope)):
        raise ValueError("invalid supporting slope")
    return price


def _maximizing_face(intervals, scores):
    intervals, s = tuple(intervals), tuple(map(Q, scores))
    result = best_attack(intervals, s)
    price = attack_price(intervals, s, result)
    _, a, width, forced, free, fixed = _attack_face(intervals)
    # Tightness promotes strict winners to forced caps and removes losers.
    forced.extend(i for i in free if s[i] > price)
    ties = [i for i in free if s[i] == price]
    slope = sum((s[i]-price)/width[i] for i in forced)
    return result[0], (a, width, forced, ties, fixed or slope < 0)


def maximizing_attack_slice(intervals, scores, threshold=None):
    """Return maximum score, all maximizing levels and one witness at a level."""
    reward, face = _maximizing_face(intervals, scores)
    span, q = _slice(*face, threshold)
    return reward, span, q


def attack_group_range(intervals, scores, group):
    """Return minimum and maximum (mass, level, attack) for a set of indices."""
    _, face = _maximizing_face(intervals, scores)
    a, width, forced, ties, fixed = face
    selected = set(group)
    universe = set(range(len(a)))
    if not selected <= universe:
        raise ValueError("unknown attack index")
    (low, high), _ = _slice(*face, None)

    def peak(indices):
        first = [i for i in ties if i in indices]
        last = [i for i in ties if i not in indices]
        # The ceilings cross when forced and preferred slots hold unit mass.
        pool = forced + first
        level = low
        if all(width[i] for i in pool):
            rate = sum(1/width[i] for i in pool)
            if rate:
                deficit = 1-sum((low-a[i])/width[i] for i in pool)
                level = min(high, max(low, low+deficit/rate))
        _, q = _slice(a, width, forced, first+last, fixed, level)
        return sum((q[i] for i in selected), Q(0)), level, q

    return peak(universe-selected), peak(selected)


def _partition_bounds(intervals, scores, labels, totals):
    _, face = _maximizing_face(intervals, scores)
    a, width, forced, ties, _ = face

    if (len(labels) != len(a) or any(type(i) is not int or not 0 <= i < len(totals)
                                    for i in labels)):
        raise ValueError("invalid partition")
    (low, high), _ = _slice(*face, None)
    floor = max(a)
    base = [Q(0)]*len(totals)
    rate = base.copy()
    for i in forced:
        g = labels[i]
        base[g] += (floor-a[i])/width[i]
        rate[g] += 1/width[i]
    lower = list(zip(base, rate))
    for i in ties:
        g = labels[i]
        if width[i]:
            base[g] += (floor-a[i])/width[i]
            rate[g] += 1/width[i]
        else:
            base[g] += 1
    return face, low, high, lower, list(zip(base, rate))


def _upper_hull(lines):
    """Return (activation time, intercept, slope) with None for minus infinity."""
    best = {}
    for a, b in lines:
        best[b] = max(a, best.get(b, a))
    hull = []
    for b, a in sorted(best.items()):
        while hull:
            start, c, d = hull[-1]
            t = (c-a)/(b-d)
            if start is None or start < t:
                break
            hull.pop()
        hull.append((t if hull else None, a, b))
    return hull


def _active_slacks(lows, highs):
    """Global necessary cuts, one per cell of the two envelopes."""
    for a, b, c, d in _active_pairs(lows, highs):
        yield c-a, d-b


def _active_pairs(lows, highs):
    """Keep both lines so the inverse sweep can recover supporting rows."""
    lower = _upper_hull(lows)
    negative = _upper_hull((-a, -b) for a, b in highs)
    _, a, b = lower[0]
    _, c, d = negative[0]
    yield a, b, -c, -d
    for _, side, u, v in merge(((t, 0, u, v) for t, u, v in lower[1:]),
                               ((t, 1, u, v) for t, u, v in negative[1:])):
        if side:
            c, d = u, v
        else:
            a, b = u, v
        yield a, b, -c, -d


def _clip_unit(slacks):
    left, right = Q(0), Q(1)
    for a, b in slacks:
        if b > 0:
            left = max(left, -a/b)
        elif b < 0:
            right = min(right, -a/b)
        elif a < 0:
            return None
    return (left, right) if left <= right else None


def attack_quota_segment(intervals, scores, labels, start, end):
    """Closed parameter interval for attainable (1-t)*start+t*end, or None."""
    return _clip_unit(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_margin(intervals, scores, labels, start, end):
    """Max common additive cut slack, full maximizing span and tight cuts.

    A negative value certifies infeasibility. Each certificate entry (a,b)
    represents a+b*t. The margin depends on the chosen cut normalization.
    """
    return _peak_margin(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_frontier(intervals, scores, labels, start, end):
    """Knots (width, best worst-case margin) for every window width in [0,1].

    Interpolate linearly. The window may slide along the quota path, and
    the attack witnessing feasibility may vary with the path parameter.
    """
    return _window_frontier(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_windows(intervals, scores, labels, start, end):
    """Return nested optimal (width, margin, start) knots and segment proofs.

    Interpolate both margin and start linearly. Each proof lists the
    common tight rows (a,b,c,k) for k*margin <= a+b*start+c*width.
    """
    return _window_policy(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_start_ranges(intervals, scores, labels, start, end):
    """Interpolate (width, margin, earliest start, latest start) componentwise."""
    return _start_ranges(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_anchor(intervals, scores, labels, start, end):
    """Minimize worst margin loss for windows starting at (1-width)*anchor.

    Return loss, closed optimal anchor interval and one or two binding
    (width, adaptive margin, cut intercept, cut slope) rows.
    """
    return _anchor_loss(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_anchor_budget(intervals, scores, labels, start, end, budget):
    """Closed span of anchors with worst margin loss at most budget, or None."""
    cuts = _quota_cuts(intervals, scores, labels, start, end)
    return _anchor_budget(cuts, budget)


def _anchor_budget(cuts, budget):
    """Intersect one sharp bound per cut without solving the minimax problem."""
    budget = Q(budget)
    if budget < 0:
        return None
    cuts = tuple((Q(a), Q(b)) for a, b in cuts)
    # Full width has zero loss. Negate the decreasing extrapolations
    # to search for the first edge where normalized demand stops rising.
    knots = _window_frontier(cuts)[:-1]
    keys = [(v-w)*(1-h)/(k-h)-v
            for (h, v), (k, w) in zip(knots, knots[1:])]
    left, right = Q(0), Q(1)
    for a, b in cuts:
        if not b:  # Adaptive margin already respects constant ceilings.
            continue
        c = a + min(0, b) + budget
        h, v = knots[bisect_left(keys, -c)]
        demand = (v-c)/((1-h)*abs(b))
        if b > 0:
            left = max(left, demand)
        else:
            right = min(right, 1-demand)
        if left > right:
            return None
    return left, right


def attack_quota_tracking(intervals, scores, labels, start, end):
    """Track the nested policy returned by attack_quota_windows.

    Return the minimum maximum start error, all minimizing anchors as
    a closed interval, and a certified upper bound on margin loss.
    """
    return _tracking_bound(_quota_cuts(intervals, scores, labels, start, end))


def _tracking_bound(cuts):
    cuts = tuple(cuts)
    policy, _ = _window_policy(cuts)
    error, span = _track_starts(policy)
    return error, span, error * max(abs(b) for _, b in cuts)


def _track_starts(policy):
    # Both signed errors are affine between consecutive policy knots.
    excess, span, _ = _peak_margin(
        (sign*x, sign*(h-1)) for h, _, x in policy for sign in (-1, 1))
    return -excess, span


def attack_quota_anchor_band(intervals, scores, labels, start, end, length):
    """Minimize worst loss over a freely placed anchor band of given length.

    Return loss, interval of optimal left endpoints, and binding knot/cut
    witnesses (h,v,a,b) evaluated at the worse end of the band.
    """
    return _anchor_loss(_quota_cuts(intervals, scores, labels, start, end), length)


def attack_quota_band_frontier(intervals, scores, labels, start, end):
    """All (band length, minimum loss) vertices, including lengths 0 and 1."""
    return _band_frontier(_quota_cuts(intervals, scores, labels, start, end))


def attack_quota_band_policy(intervals, scores, labels, start, end):
    """Nested optimal bands as (length, loss, left endpoint) vertices.

    Linearly interpolate consecutive triples to implement any length.
    """
    return _band_policy(_quota_cuts(intervals, scores, labels, start, end))


def _band_frontier(cuts):
    return tuple((d, v) for d, v, _ in _band_policy(cuts))


def _band_policy(cuts):
    cuts = tuple((Q(a), Q(b)) for a, b in cuts)
    lows = {(Q(0), Q(0))}
    highs = {(Q(1), Q(0))}
    floor = Q(0)
    for h, v in _window_frontier(cuts):
        for a, b in cuts:
            demand = v-a-min(0, b)*h
            slope = b*(1-h)
            if slope:
                walls = lows if slope > 0 else highs
                walls.add((demand/slope, -1/slope))
            else:
                floor = max(floor, demand)

    # Width is the minimum of affine slacks in the budget. Only pairs
    # active together are needed, including at coincident switches.
    bounds = [(floor, Q(0))]
    for c, m in _active_slacks(lows, highs):
        if m:
            bounds.append((-c/m, 1/m))
        else:
            assert c == 1  # both domain walls
    hull = _upper_hull(bounds)
    vertices = [(Q(0), max(a for a, _ in bounds))]
    vertices.extend((d, a+b*d) for d, a, b in hull[1:] if 0 < d < 1)
    vertices.append((Q(1), max(a+b for a, b in bounds)))
    # Loss is nondecreasing, so recover all leftmost starts in one pass.
    lower = _upper_hull(lows)
    policy = []
    i = 0
    for d, v in vertices:
        while i+1 < len(lower) and lower[i+1][0] <= v:
            i += 1
        _, a, b = lower[i]
        policy.append((d, v, a+b*v))
    return tuple(policy)


def check_band_policy(cuts, policy):
    """Certify nested optimality directly from knot rows, without inversion."""
    cuts = tuple((Q(a), Q(b)) for a, b in cuts)
    policy = tuple((Q(d), Q(v), Q(x)) for d, v, x in policy)
    if not cuts or not policy or policy[0][0] != 0 or policy[-1][0] != 1:
        return False
    knots = _window_frontier(cuts)
    previous = None
    for d, v, x in policy:
        if v < 0 or x < 0 or x+d > 1:
            return False
        tight = {-1: set(), 0: set(), 1: set()}
        if x == 0:
            tight[1].add(None)
        if x+d == 1:
            tight[-1].add(None)
        if v == 0:
            tight[0].add(None)
        for h, margin in knots:
            for a, b in cuts:
                endpoint = (1-h)*x if b >= 0 else (1-h)*(x+d)+h
                slack = v+a+b*endpoint-margin
                if slack < 0:
                    return False
                if not slack:
                    sign = 0 if h == 1 or not b else (1 if b > 0 else -1)
                    tight[sign].add((h, a, b))
        if previous is not None:
            e, y, active = previous
            if not (e < d and x <= y and y+e <= x+d):
                return False
            # Shared tight rows remain tight throughout the segment.
            if not (tight[0] & active[0] or
                    (tight[1] & active[1] and tight[-1] & active[-1])):
                return False
        previous = d, x, tight
    return True


def _anchor_loss(cuts, length=0):
    """Locate both optimal endpoints by searching implicit knot switches."""
    length = Q(length)
    if not 0 <= length <= 1:
        raise ValueError("anchor length must lie in [0,1]")
    limit = 1-length
    cuts = tuple((Q(a), Q(b)) for a, b in cuts)
    knots = _window_frontier(cuts)
    drops = [(v-w)/(k-h) for (h, v), (k, w) in zip(knots, knots[1:])]
    rows = {}

    def line(a, b, i):
        h, v = knots[i]
        return a + min(0, b)*(h+length*(1-h)) - v, b*(1-h)

    def locate(right):
        # Each interval contains knot indices in increasing activation time.
        n = len(drops)
        ranges = [[a, b, 0, n if b else 0] for a, b in cuts]

        def index(b, j):
            return j if b >= 0 else n-j

        def switch(b, j):
            t = (min(0, b) + drops[j if b > 0 else n-1-j])/b
            return t if b > 0 else t-length

        while True:
            mids = [(switch(b, (l+r)//2), r-l)
                    for _, b, l, r in ranges if l < r]
            if not mids:
                break
            balance = sum(weight for _, weight in mids)
            for t, weight in sorted(mids):
                balance -= 2*weight
                if balance <= 0:
                    break

            # Evaluate the one-sided derivative. At a switch use the
            # later knot on the right and the earlier knot on the left.
            def active(b, l, r, after):
                while l < r:
                    j = (l+r)//2
                    s = switch(b, j)
                    if s < t or (after and s == t):
                        l = j+1
                    else:
                        r = j
                return l

            if 0 < t < limit:
                values = []
                for a, b, l, r in ranges:
                    i = index(b, active(b, l, r, right))
                    p, m = line(a, b, i)
                    values.append((p+m*t, m if right else -m))
                slope = min(values)[1]
                forward = slope >= 0 if right else slope < 0
            else:
                forward = t <= 0
            for row in ranges:
                _, b, l, r = row
                row[2 if forward else 3] = active(b, l, r, forward)

        for a, b, j, _ in ranges:
            i = index(b, j)
            p, m = line(a, b, i)
            # Only the final hull uses a unit coordinate. This also
            # handles length one, where all scaled slopes vanish.
            rows[p, m*limit] = (*knots[i], a, b)

    locate(False)
    locate(True)
    excess, span, proof = _peak_margin(rows)
    return -excess, tuple(limit*x for x in span), tuple(rows[line] for line in proof)


def check_anchor_span(cuts, loss, span):
    """Check a claimed optimum and its exact extent without solving for it."""
    cuts = tuple((Q(a), Q(b)) for a, b in cuts)
    l, r = map(Q, span)
    y = -Q(loss)
    if not cuts or not 0 <= l <= r <= 1 or y > 0:
        return False
    knots = _window_frontier(cuts)

    def tight_slopes(t):
        slopes = []
        for a, b in cuts:
            def value(i):
                h, v = knots[i]
                return a + b*((1-h)*t + (h if b < 0 else 0)) - v

            # Direct comparisons avoid computing any switch coordinates.
            # Keep both ends of a tie block for the extreme slopes.
            for last in (False, True):
                lo, hi = 0, len(knots)-1
                while lo < hi:
                    mid = (lo+hi)//2
                    u, v = value(mid), value(mid+1)
                    if u > v or (last and u == v):
                        lo = mid+1
                    else:
                        hi = mid
                z = value(lo)
                if z < y:
                    return []
                if z == y:
                    slopes.append(b*(1-knots[lo][0]))
        return slopes

    left = tight_slopes(l)
    right = left if l == r else tight_slopes(r)
    if not left or not right:
        return False
    if (l > 0 and max(left) <= 0) or (r < 1 and min(right) >= 0):
        return False
    return l == r or 0 in left


def _anchor_loss_reference(cuts):
    """Full Cartesian product oracle for regression checks."""
    cuts = tuple(cuts)
    rows = {}
    for h, v in _window_frontier(cuts):
        for a, b in cuts:
            # Signed excess at the worse endpoint, affine in the anchor.
            rows[a + min(0, b)*h - v, b*(1-h)] = (h, v, a, b)
    excess, span, proof = _peak_margin(rows)
    return -excess, span, tuple(rows[line] for line in proof)


def _start_ranges(cuts):
    knots, _ = _window_policy(cuts)
    peak = knots[0][1]
    span = max(h for h, v, x in knots if v == peak)
    return tuple((h, v, x, x + (span-h if v == peak else 0)) for h, v, x in knots)


def _window_policy(cuts):
    # A decreasing segment pins the start by its positive row (possibly
    # the left wall). Extend this start backwards across a flat prefix.
    knots, proofs = _window_sweep(cuts)
    starts = [Q(0)] * len(knots)
    for i in reversed(range(len(proofs))):
        if len(proofs[i]) == 1:
            starts[i] = starts[i+1]
        else:
            a, b, _, k = proofs[i][0]
            for j in (i, i+1):
                starts[j] = (k*knots[j][1]-a)/b
    return tuple((*knot, x) for knot, x in zip(knots, starts)), proofs


def _window_frontier(cuts):
    return _window_sweep(cuts)[0]


def _window_sweep(cuts):
    # Map inverse lines back to their original rows, including domain walls.
    lows = {(Q(0), Q(0)): (0, 1, 0, 0)}
    highs = {(Q(1), Q(0)): (1, -1, -1, 0)}
    ceilings = {}
    for a, b in cuts:
        a, b = Q(a), Q(b)
        row = (a, b, min(0, b), 1)
        if b:
            (lows if b > 0 else highs)[-a/b, 1/b] = row
        else:
            ceilings[a, b] = (row,)
    for a, b, c, d in _active_pairs(lows, highs):
        if d < b:
            # h <= c-a + (d-b)*v. Equal ceilings need only one proof.
            ceilings[(c-a)/(b-d), -1/(b-d)] = (lows[a, b], highs[c, d])
    hull = _upper_hull((-a, -b) for a, b in ceilings)
    knots, proofs = [], []
    for h, a, b in hull:
        if h is None or h <= 0:
            knots = [(Q(0), -a)]
            proofs = [ceilings[-a, -b]]
        elif h < 1:
            knots.append((h, -a-b*h))
            proofs.append(ceilings[-a, -b])
        else:
            break
    knots.append((Q(1), min(a+b for a, b in ceilings)))
    return tuple(knots), tuple(proofs)


def _peak_margin(cuts):
    cuts = list(cuts)
    # Negation gives the minimum envelope in decreasing slope order.
    hull = _upper_hull((-a, -b) for a, b in cuts)
    first = min(cuts, key=lambda line: (line[0], line[1]))
    last = min(cuts, key=lambda line: (sum(line), -line[1]))
    if first[1] <= 0:
        t, cert = Q(0), (first,)
    elif last[1] >= 0:
        t, cert = Q(1), (last,)
    else:
        i = next(i for i, (_, _, d) in enumerate(hull) if d >= 0)
        t, c, d = hull[i]
        _, e, f = hull[i-1]
        cert = ((-e, -f), (-c, -d)) if d else ((-c, -d),)
    value = min(a+b*t for a, b in cuts)
    span = _clip_unit((a-value, b) for a, b in cuts)
    return value, span, cert


def _quota_cuts(intervals, scores, labels, start, end):
    labels = tuple(labels)
    start, end = tuple(map(Q, start)), tuple(map(Q, end))
    if len(start) != len(end) or any(sum(y) != 1 or min(y) < 0 for y in (start, end)):
        raise ValueError("expected two probability vectors of equal length")
    face, low, high, lower, upper = _partition_bounds(intervals, scores, labels, start)
    floor = max(face[0])
    # Each pair (a,b) denotes a+b*t in shifted level coordinates.
    lows, highs = [(low-floor, Q(0))], [(high-floor, Q(0))]
    tests = []
    for x, y, (f, r), (h, u) in zip(start, end, lower, upper):
        if r:
            highs.append(((x-f)/r, (y-x)/r))
        else:
            tests.append((x-f, y-x))
        if u:
            lows.append(((x-h)/u, (y-x)/u))
        else:
            tests.append((h-x, x-y))

    return chain(tests, _active_slacks(lows, highs))


def attack_partition_slice(intervals, scores, labels, totals, threshold=None):
    """Return the maximizing level interval and an attack with given group masses.

    labels[i] indexes totals. Choose the lowest level unless threshold is given.
    """
    labels, totals = tuple(labels), tuple(map(Q, totals))
    if sum(totals) != 1 or min(totals) < 0:
        raise ValueError("expected nonnegative masses summing to one")
    face, low, high, lower, upper = _partition_bounds(intervals, scores, labels, totals)
    a, width, forced, ties, _ = face
    floor = max(a)
    for y, (f, r) in zip(totals, lower):
        if r:
            high = min(high, floor+(y-f)/r)
        elif y < f:
            raise ValueError("forced mass exceeds quota")
    for y, (f, r) in zip(totals, upper):
        if r:
            low = max(low, floor+(y-f)/r)
        elif y > f:
            raise ValueError("insufficient group capacity")
    c = low if threshold is None else Q(threshold)
    if not low <= c <= high:
        raise ValueError("no common level for these quotas and threshold")
    spare = list(totals)
    q = [Q(0)]*len(a)
    for i in forced:
        q[i] = (c-a[i])/width[i]
        spare[labels[i]] -= q[i]
    for i in ties:
        g = labels[i]
        q[i] = min(spare[g], (c-a[i])/width[i]) if width[i] else spare[g]
        spare[g] -= q[i]
    assert not any(spare)
    return (low, high), tuple(q)


def attack_geometry(intervals, scores):
    """Return affine dimension, relative-interior level and maximizing attack."""
    _, face = _maximizing_face(intervals, scores)
    a, width, forced, ties, _ = face
    (low, high), _ = _slice(*face, None)
    c = (low+high)/2
    q = [Q(0)]*len(a)
    for i in forced:
        q[i] = (c-a[i])/width[i]
    spare = 1-sum(q)
    # Unit mass gives an implicit cap even for unbounded slots.
    caps = {i: (c-a[i])/width[i] if width[i] else Q(1) for i in ties}
    total = sum(caps.values())
    dimension = int(low < high)
    if spare:
        for i, cap in caps.items():
            q[i] = spare*cap/total
        if spare < total:
            dimension += sum(cap > 0 for cap in caps.values())-1
    return dimension, c, tuple(q)


def interval_attacks(intervals):
    """Return value, dual threshold range and extreme optimal rival mixtures."""
    value, a, width, forced, free, fixed = _attack_face(intervals)
    floor = max(a)
    vertices = {}
    # A free coordinate is either zero or at capacity, except for
    # one possible residual coordinate on the bottom slice.
    bounded = [i for i in free if width[i]]
    for size in range(len(bounded)+1):
        for subset in combinations(bounded, size):
            full = forced + list(subset)
            q = [Q(0)]*len(a)
            for i in full:
                q[i] = (floor-a[i])/width[i]
            spare = 1-sum(q)
            if spare < 0:
                continue
            if not spare:
                vertices[tuple(q)] = floor
                continue
            for i in free:
                if i not in subset and a[i]+width[i]*spare <= floor:
                    q[i] = spare
                    vertices[tuple(q)] = floor
                    q[i] = Q(0)
            if full and not fixed:
                step = spare/sum(1/width[i] for i in full)
                for i in full:
                    q[i] += step/width[i]
                vertices[tuple(q)] = floor+step
    return value, (min(vertices.values()), max(vertices.values())), tuple(vertices)


def equalizer(rows):
    """Probabilities equalizing the selected payoffs, or None if singular."""
    k = len(rows)
    system = [tuple(x-y for x, y in zip(row, rows[0])) + (Q(0),)
              for row in rows[1:]]
    system.append((Q(1),)*(k+1))
    reduced = _reduce_balances(system, range(k))
    if len(reduced) == k and all(row[-1] >= 0 for row in reduced):
        return tuple(row[-1] for row in reduced)


def interaction_rank(matrix):
    """Rank after removing all row and column offsets."""
    base = matrix[0]
    rows = [tuple(Q(x-y) - (row[0]-base[0])
                  for x, y in zip(row[1:], base[1:], strict=True))
            for row in matrix[1:]]
    return len(_reduce_balances(rows, range(len(base)-1)))


def collision_bound(modes, dual, *, upper=False):
    """Pair diameter and regret cap for an optimal attack mixture."""
    sign = 1 if upper else -1
    diameter = Q(0)
    for (_, e, v), (_, f, w) in combinations(dual, 2):
        response = _response(modes, tuple(x-y for x, y in zip(v, w, strict=True)))
        delta = tuple(x-y for x, y in zip(e, f, strict=True))
        diameter = max(diameter, sign*dot(delta, response))
    return diameter, diameter*(1-sum(q*q for q, _, _ in dual))/2


def diameter_deficit(payoff, modes, value, dual, *, upper=False):
    """Split the doubled regret deficit for a certified optimal dual."""
    if not dual or any(q <= 0 for q, _, _ in dual) or sum(
            q for q, _, _ in dual) != 1:
        raise ValueError("need a normalized positive attack support")
    sign = 1 if upper else -1
    diameter, _ = collision_bound(modes, dual, upper=upper)
    uniform = Q(1, len(dual))
    variance = diameter * sum((q-uniform)**2 for q, _, _ in dual)
    responses = [_response(modes, v) for _, _, v in dual]

    def loss(i, j):
        _, error, rival = dual[j]
        delta = tuple(x-y for x, y in zip(rival, dual[i][2], strict=True))
        return sign*(dot(payoff, delta) + dot(error, responses[j])
                     - dot(error, responses[i]))

    pairs = excess = Q(0)
    for i, (p, _, _) in enumerate(dual):
        slack = sum(q*loss(i, j) for j, (q, _, _) in enumerate(dual)) - value
        if slack < 0:
            raise ValueError("dual lower bound fails at an attack rival")
        excess += 2*p*slack
        for j in range(i):
            pairs += 2*p*dual[j][0]*(diameter-loss(i, j)-loss(j, i))
    return variance, pairs, excess


def saddle(matrix, mode_count):
    """Rows maximize, columns minimize. Allow zero basic probabilities."""
    m, n = len(matrix), len(matrix[0])
    limit = min(m, n, mode_count+1, interaction_rank(matrix)+1)
    for k in range(1, limit+1):
        for ii in combinations(range(m), k):
            for jj in combinations(range(n), k):
                block = [tuple(matrix[i][j] for j in jj) for i in ii]
                p = equalizer(block)
                if p is None:
                    continue
                value = dot(block[0], p)
                if any(dot((row[j] for j in jj), p) > value for row in matrix):
                    continue
                q = equalizer(list(zip(*block)))
                if q is not None and all(dot(q, (matrix[i][j] for i in ii)) >= value
                                         for j in range(n)):
                    return value, tuple(zip(jj, p)), tuple(zip(ii, q))
    raise AssertionError("no optimal basis")


def minimax_regret(nodes, data, payoff, result, modes, radius, *, upper=False,
                   balance=None, balances=(), bounds=None, bands=()):
    """Return value, feasible center and (probability, actual error, rival) triples."""
    nodes, payoff = tuple(map(Q, nodes)), tuple(map(Q, payoff))
    data = tuple(None if x is None else Q(x) for x in data)
    r = Q(radius)
    if r < 0 or not data or data[0] is None:
        raise ValueError("need nonnegative radius and fixed mass")
    if not check_missing_grid(nodes, data, result, payoff=payoff) or result[0] is None:
        raise ValueError("need a feasible payoff certificate")
    modes, rows, bounds, n = _mode_section(
        nodes, modes, upper, balance, balances, bounds, bands)
    system = _reduce_balances([tuple(x**k for x in nodes)+(v,)
                               for k, v in enumerate(data) if v is not None],
                              range(len(nodes)))
    vertices = sorted(set(map(tuple, basic_witnesses(
        len(nodes), [row[:-1] for row in system], [row[-1] for row in system]))))
    sign = 1 if upper else -1
    scenarios, matrix = [], []
    center = vertices[0]
    value = Q(-1)
    while True:
        # Separate the proposed center without enumerating the error polytope.
        def attack(v):
            d = tuple(x-y for x, y in zip(v, center))
            support, t = _section_support(_response(modes, d), rows, bounds)
            return sign*dot(payoff, d) + r*support, tuple(sign*r*x for x in t[:n]), v

        worst, error, rival = max(map(attack, vertices))
        if worst <= value:
            return value, center, tuple((q, *scenarios[i]) for i, q in dual if q)
        scenarios.append((error, rival))
        f = tuple(a + sum(e*row[j] for e, row in zip(error, modes))
                  for j, a in enumerate(payoff))
        matrix.append(tuple(sign*(dot(f, rival)-dot(f, v)) for v in vertices))
        value, primal, dual = saddle(matrix, n)
        center = tuple(sum(p*vertices[j][i] for j, p in primal) for i in range(len(nodes)))


def _corner_centers(table, value):
    """Intersect the optimal cap with all simplex and corner constraints."""
    n = len(table[0])
    planes = [row+(value,) for row in table]
    planes.extend(tuple(Q(i == j) for j in range(n))+(Q(0),) for i in range(n))
    vertices = set()
    for active in combinations(planes, n-1):
        rows = _reduce_balances([(Q(1),)*(n+1), *active], range(n))
        if len(rows) == n:
            x = tuple(row[-1] for row in rows)
            if min(x) >= 0 and max(dot(row, x) for row in table) <= value:
                vertices.add(x)
    return vertices


def _check_attacks(intervals, z, independent):
    value, span, vertices = interval_attacks(intervals)
    a, b = zip(*intervals)
    levels = []
    for q in vertices:
        assert min(q) >= 0 and sum(q) == 1
        c = max(l+(h-l)*p for (l, h), p in zip(intervals, q))
        assert dot(b, q)-c == z == value
        levels.append(c)
    assert span == (min(levels), max(levels))
    scores = tuple((-1)**i*(i+1) for i in range(len(a)))
    for direction in (scores, tuple(-s for s in scores), (0,)*len(a),
                      tuple(i % 2 for i in range(len(a)))):
        score, level, attack = best_attack(intervals, direction)
        attack_price(intervals, direction, (score, level, attack))
        assert score == dot(direction, attack) == max(dot(direction, v) for v in vertices)
        assert attack in vertices and level == dot(b, attack)-z
        optimal = [c for c, v in zip(levels, vertices) if dot(direction, v) == score]
        lo, hi = min(optimal), max(optimal)
        dim, mid, interior = attack_geometry(intervals, direction)
        attack_price(intervals, direction, (score, mid, interior))
        winners = [v for v in vertices if dot(direction, v) == score]
        if independent:
            for size in range(len(a)+1):
                for group in combinations(range(len(a)), size):
                    masses = [sum(v[i] for i in group) for v in winners]
                    bounds = attack_group_range(intervals, direction, group)
                    for (mass, c, q), expected in zip(bounds, (min(masses), max(masses))):
                        assert mass == expected == sum(q[i] for i in group)
                        attack_price(intervals, direction, (score, c, q))
        rows = [tuple(x-y for x, y in zip(v, interior)) for v in winners]
        assert dim == len(_reduce_balances(rows, range(len(a))))
        assert mid == (lo+hi)/2
        # An active inequality at an interior point binds at every vertex.
        for i, (l, h) in enumerate(intervals):
            if not interior[i]:
                assert all(not v[i] for v in winners)
            if l+(h-l)*interior[i] == mid:
                assert all(l+(h-l)*v[i] == dot(b, v)-z for v in winners)
        for c in {lo, hi, (lo+hi)/2}:
            reward, projected, witness = maximizing_attack_slice(intervals, direction, c)
            assert (reward, projected) == (score, (lo, hi))
            attack_price(intervals, direction, (reward, c, witness))
        for v in vertices:
            candidate = dot(direction, v)
            try:
                attack_price(intervals, direction, (candidate, dot(b, v)-z, v))
            except ValueError:
                assert candidate < score
            else:
                assert candidate == score
    for c in {span[0], span[1], sum(span)/2}:
        cost, projected, q = interval_attack_slice(intervals, c)
        assert (cost, projected) == (z, span)
        assert min(q) >= 0 and sum(q) == 1 and dot(b, q)-c == z
        assert max(l+(h-l)*p for (l, h), p in zip(intervals, q)) == c
    if independent:
        # Negate and transpose the rival game to reuse the cap oracle.
        table = [tuple(Q(l if j != i else h)-k for j, k in enumerate(b))
                 for i, (l, h) in enumerate(intervals)]
        assert set(vertices) == _corner_centers(table, -z)


def anchor_pair_cap(cuts):
    """Sharp two-cut upper bound on anchor loss, using only wall heights."""
    return _pair_cap(cuts, None)


def anchor_peak_cap(cuts):
    """Bound anchor loss using the common pointwise peak and wall heights."""
    cuts = tuple((Q(a), Q(m)) for a, m in cuts)
    if not cuts:
        raise ValueError("expected at least one cut")
    return _pair_cap(cuts, _peak_margin(cuts)[0])


def anchor_peak_witness(cuts):
    """Return two (start, end, height) windows certifying a tight positive cap.

    None means the cap is zero or strictly exceeds the optimal anchor loss.
    """
    cuts = tuple((Q(a), Q(m)) for a, m in cuts)
    if not cuts:
        raise ValueError("expected at least one cut")
    peak = _peak_margin(cuts)[0]
    cap = _pair_cap(cuts, peak)
    if not cap:
        return None
    for (a, A), (c, B), reflected in _wall_pairs(cuts):
        if not a < c < peak or (c-a)*(peak-c) != cap*(1+B/A)*(peak-a):
            continue
        windows = (((c-a)/A, Q(1), c),
                   ((peak-a)/A, 1-(peak-c)/B, peak))
        if reflected:
            windows = tuple((1-y, 1-x, h) for x, y, h in windows)
        if all(d + min(m*x, m*y) >= h for x, y, h in windows for d, m in cuts):
            return windows
    return None


def _wall_pairs(cuts):
    rising, falling = [], []
    for a, m in cuts:
        if m > 0:
            rising.append((a, m))
        elif m < 0:
            falling.append((a+m, -m))
    for left, right in product(rising, falling):
        yield (*sorted((left, right)), right < left)


def _pair_cap(cuts, peak):
    cap = Q(0)
    for (a, A), (c, B), _ in _wall_pairs(cuts):
        q, b = Q(c-a, A), Q(B, A)
        if peak is not None:
            if a < c < peak:
                cap = max(cap, (c-a)*(peak-c)/((1+b)*(peak-a)))
        elif 0 < q < 1:
            cap = max(cap, A*b*q*(1-q)/((1+b)*(b+q)))
    return cap


def _verify_anchor_search():
    # Tangents to a concave parabola expose many distinct frontier knots.
    for n in (4, 9, 32, 65):
        for center in (Q(1, 2), Q(2, 7), Q(7, 8)):
            rows = tuple((x*x, 2*(center-x)) for x in (Q(i, n) for i in range(n+1)))
            for family in (rows, rows + ((center**2/2, 0),)):
                loss, span, _ = _anchor_loss(family)
                assert (loss, span) == _anchor_loss_reference(family)[:2]
                _check_anchor_budget(family, _window_frontier(family), loss, span)
                assert check_anchor_span(family, loss, span)
                assert not check_anchor_span(family, loss+Q(1, 1000), span)
                assert not check_anchor_span(family, loss-Q(1, 1000), span)
                for fake in ((0, 1), (span[0],)*2, (span[1],)*2):
                    assert check_anchor_span(family, loss, fake) == (fake == span)


def _verify_offset_cap():
    for A, B, j in product((1, 2, 5), (1, 3, 5), range(-7, 8)):
        c = Q(j, 3)
        pair = ((Q(2), A), (2+c+B, -B))
        for rows in (pair, tuple((a+m, -m) for a, m in pair)):
            assert _anchor_loss(rows)[0] == anchor_pair_cap(rows)
            for extra in ((Q(5, 2), 0), (Q(1), 3), (Q(4), -2)):
                family = rows + (extra,)
                loss = _anchor_loss(family)[0]
                assert loss <= anchor_peak_cap(family) <= anchor_pair_cap(family)
                if not extra[1]:
                    assert loss == anchor_peak_cap(family)

    # Exhaust triples including duplicate walls, redundant rows and tied caps.
    grid = tuple(product(range(-1, 2), range(-2, 3)))
    for rows in combinations_with_replacement(grid, 3):
        cap = anchor_peak_cap(rows)
        loss, span, _ = _anchor_loss(rows)
        assert (loss, span) == _anchor_loss_reference(rows)[:2]
        witness = anchor_peak_witness(rows)
        assert (witness is not None) == (0 < cap == loss)
        if witness:
            assert all(0 <= x <= y <= 1 for x, y, _ in witness)
            assert all(min(a+min(m*x, m*y) for a, m in rows) == h
                       for x, y, h in witness)

    # Every interior contact length, in either orientation.
    for A, B, j, k in product((1, 3), (1, 4), range(1, 6), range(1, 8)):
        q, R = Q(j, 6), Q(k, 8)
        if R <= q:
            continue
        C = (A*q+B*R)/(A+B)
        rows = ((0, A), (A*q+B, -B), (A*C, 0))
        for family in (rows, tuple((a+m, -m) for a, m in rows)):
            expected = A*q*(C-q)/((1+Q(B, A))*C)
            assert _anchor_loss(family)[0] == anchor_peak_cap(family) == expected
            assert expected < anchor_pair_cap(family)
            assert anchor_peak_witness(family) is not None


def _check_pair_bound(cuts, knots, loss):
    # Reflect the domain when the falling row has less unused length.
    # Each row is (unused length, absolute slope, deficit at its wall).
    rising, falling = [], []
    for h, v in knots:
        for a, b in cuts:
            if b:
                (rising if b > 0 else falling).append(
                    (1-h, abs(b), v-a-min(0, b)))
    assert loss <= anchor_peak_cap(cuts) <= anchor_pair_cap(cuts)
    worst = Q(0)
    for left, right in product(rising, falling):
        (s, A, u), (r, B, v) = sorted((left, right))
        if not s:
            continue
        b = Q(B, A)
        obstruction = (b*r*u+s*(v-B*r))/(b*r+s)
        cap = A*b*s*(r-s)/((1+b)*(b*r+s))
        assert obstruction <= cap
        # Compare the cap to A*r*k^2/(1+b) without rounding k.
        # k = sqrt(b*(1+b))-b, so isolate the radical before squaring.
        residual = b+2*b*b-(1+b)*cap/(A*r)
        assert residual > 0 and residual**2 >= 4*b**3*(1+b)
        q = Q(s, r)
        assert (residual**2 == 4*b**3*(1+b)) == (q*q+2*b*q == b)
        # g^5 = (5 sqrt(5)-11)/2. Compare without rounding.
        assert (2*cap+11*A)**2 <= 125*A*A
        worst = max(worst, obstruction)
    assert worst == loss


def _verify_fixed_slopes():
    # Parametrize the positive root to make all certificates rational.
    for k in (Q(1, 10), Q(1, 3), Q(2, 5), Q(49, 100)):
        b = k*k/(1-2*k)
        for scale in (Q(1), Q(7, 3)):
            peak = scale*k*k/(1+b)
            for q in (k/2, k, (1+k)/2):
                gap = scale*b*(q-k)**2/((1+b)*(b+q))
                expected = peak-gap
                t = 1-expected/(scale*q)
                cuts = ((Q(-2), scale), (scale*(q+b)-2, -scale*b))
                reflected = tuple((a+m, -m) for a, m in cuts)
                for rows, anchor in ((cuts, t), (reflected, 1-t)):
                    loss, span, _ = _anchor_loss(rows)
                    assert loss == expected and span == (anchor, anchor)
                    assert (loss == peak) == (q == k)
                    _check_pair_bound(rows, _window_frontier(rows), loss)


def _verify_sharp_anchor():
    # At unused length q the rising cut reaches the other wall.
    # At length one the two cuts cross strictly inside the domain.
    z = Q(1, 2)
    previous = 0
    for _ in range(12):
        q = z*z
        expected = q*(1-z)/(1+z)
        t = 1-expected/q
        cuts = ((0, 1), (q+z, -z))
        for rows, anchor in ((cuts, t), (((1, -1), (q, z)), 1-t)):
            loss, span, _ = _anchor_loss(rows)
            assert previous < loss == expected and span == (anchor, anchor)
            _check_pair_bound(rows, _window_frontier(rows), loss)
        previous, z = expected, 1/(1+z)


def _verify_pool_ranges():
    # Half-unit edges and quarter-unit totals give quarter-grid vertices
    # of every box sliced by the total. Enumerate independently of prices.
    grid = [Q(j, 4) for j in range(5)]
    curves = []
    for a, b in combinations_with_replacement(range(3), 2):
        values = [a*min(d, Q(1, 2)) + b*max(0, d-Q(1, 2)) for d in grid]
        curves.append(([(grid[j], values[j], 0) for j in (0, 2, 4)], values))
    for triple in combinations_with_replacement(curves, 3):
        policies, values = zip(*triple)
        groups = [[] for _ in range(13)]
        for js in product(range(5), repeat=3):
            cost = sum(v[j] for v, j in zip(values, js))
            groups[sum(js)].append((cost, tuple(grid[j] for j in js)))
        for j, rows in enumerate(groups):
            loss, _, bands, ranges = pool_band_ranges(policies, Q(j, 4))
            assert loss == min(rows)[0]
            opt = [ds for cost, ds in rows if cost == loss]
            assert tuple(d for d, _ in bands) in opt
            assert ranges == tuple((min(col), max(col)) for col in zip(*opt))
            for i in range(3):
                profile = pool_group_profile(policies, Q(j, 4), {0, 1, 2}-{i})
                projected = {}
                for cost, ds in rows:
                    x = Q(j, 4)-ds[i]
                    projected[x] = min(cost, projected.get(x, cost))
                assert all(projected[x] == v for x, v in profile)
                for (x, v), (y, w) in zip(profile, profile[1:]):
                    assert x < y
                    for t, c in projected.items():
                        if x <= t <= y:
                            assert (c-v)*(y-x) == (w-v)*(t-x)
                # Endpoint costs are affine within each quarter cell.
                for step in range(len(projected)):
                    width = Q(step, 4)
                    budget, (lo, hi) = pool_group_reserve(profile, width)
                    pairs = [(v, projected[x+width]) for x, v in sorted(projected.items())
                             if x+width in projected]
                    costs = [max(pair) for pair in pairs]
                    for (a, b), (c, d) in zip(pairs, pairs[1:]):
                        if (a-b)*(c-d) < 0:
                            costs.append(a+(c-a)*(b-a)/(c-a-d+b))
                    assert budget == min(costs) and lo <= hi
                    assert pool_group_budget(profile, budget) == (lo, hi+width)
                assert pool_group_budget(profile, loss-1) is None
                for budget in (loss, loss+Q(1, 7), loss+4):
                    # Intersect every chord with the budget independently.
                    feasible = [x for x, v in projected.items() if v <= budget]
                    for x, v in projected.items():
                        for y, w in projected.items():
                            if v < budget < w:
                                feasible.append(x+(y-x)*(budget-v)/(w-v))
                    assert pool_group_budget(profile, budget) == (min(feasible), max(feasible))
            for cost, ds in rows:
                assert (cost == loss) == all(
                    lo <= d <= hi for d, (lo, hi) in zip(ds, ranges))


def _verify_band_frontier():
    _verify_pool_ranges()
    cuts = [(1, 9), (4, -8), (2, -5)]
    assert _band_frontier(cuts) == (
        (0, Q(18, 91)), (Q(9, 56), Q(9, 14)), (Q(5, 14), Q(10, 7)),
        (Q(2, 3), Q(125, 42)), (1, Q(79, 14)))
    policy = _band_policy(cuts)
    policies = [policy, policy, _band_policy([(2, 0)])]
    previous = None
    for j in range(85):
        total = Q(j, 28)
        loss, price, bands, ranges = pool_band_ranges(policies, total)
        assert ranges[0] == ranges[1]
        assert all(lo <= d <= hi for (d, _), (lo, hi) in zip(bands, ranges))
        assert sum(d for d, _ in bands) == total
        assert loss == price*total + sum(
            min(v-price*d for d, v, _ in p) for p in policies)
        if previous:
            assert all(x <= y and y+e <= x+d
                       for (d, x), (e, y) in zip(bands, previous))
        previous = bands

    # Deleting a genuine corner leaves feasible but suboptimal chords.
    for i in range(1, len(policy)-1):
        assert not check_band_policy(cuts, policy[:i]+policy[i+1:])
    assert not check_band_policy(cuts, [(0, 0, 0), (1, 0, 0)])
    for rows in (cuts, [(2, 0)], [(0, 1)], [(0, 1), (1, -1)]):
        _check_anchor_budget(rows, _window_frontier(rows), *_anchor_loss(rows)[:2])


def _check_anchor_budget(cuts, knots, loss, span):
    assert _anchor_budget(cuts, loss) == span
    policy = _band_policy(cuts)
    assert check_band_policy(cuts, policy)
    curve = _band_frontier(cuts)
    assert curve[0] == (0, loss) and curve[-1][0] == 1
    previous = -1
    for (d, v), (e, w) in zip(curve, curve[1:]):
        assert d < e and v <= w and previous < (w-v)/(e-d)
        previous = (w-v)/(e-d)
        assert _anchor_loss(cuts, e)[0] == w
        assert _anchor_loss(cuts, (d+e)/2)[0] == (v+w)/2
    for d in (span[1]-span[0], Q(2, 5), Q(1)):
        value, starts, proof = _anchor_loss(cuts, d)
        l, r = _anchor_budget(cuts, value)
        assert starts == (l, r-d)
        assert (value == loss) == (d <= span[1]-span[0])
        # Independent full product, testing both band endpoints.
        rows = [(a+b*((1-h)*x+min_h)-v, b*(1-h)*(1-d))
                for h, v in knots for a, b in cuts
                for x in (0, d) for min_h in (0, h)]
        y, interval, _ = _peak_margin(rows)
        assert (value, starts) == (-y, tuple((1-d)*x for x in interval))
        for h, v, a, b in proof:
            x = (1-h)*l if b >= 0 else (1-h)*(l+d)+h
            assert v-a-b*x == value
    assert _anchor_budget(cuts, loss-Q(1, 1000)) is None
    for budget in (loss+Q(1, 1000), loss+1):
        expected = _clip_unit(
            (a+b*offset+budget-v, b*(1-h))
            for h, v in knots for a, b in cuts for offset in (0, h))
        assert _anchor_budget(cuts, budget) == expected
        assert expected[0] <= span[0] <= span[1] <= expected[1]


def _check_anchor(cuts, knots):
    loss, span, proof = _anchor_loss(cuts)
    _check_anchor_budget(cuts, knots, loss, span)
    assert check_anchor_span(cuts, loss, span)
    assert (loss, span) == _anchor_loss_reference(cuts)[:2]
    error, anchors, bound = _tracking_bound(cuts)
    policy, _ = _window_policy(cuts)
    rows = [(1-h, x) for h, _, x in policy if h < 1]
    # Independent pairwise intersection formula, including singleton cases.
    assert error == max(abs(s*x-r*y)/(r+s) for r, x in rows for s, y in rows)
    assert anchors == (max([Q(0)] + [(x-error)/r for r, x in rows]),
                       min([Q(1)] + [(x+error)/r for r, x in rows]))
    assert 0 <= error <= 1 and (1-error)**2 >= 4*error
    _check_pair_bound(cuts, knots, loss)
    assert loss <= bound
    for t in anchors:
        for h, v in knots:
            assert all(v-bound <= a+b*((1-h)*t+offset)
                       for a, b in cuts for offset in (0, h))
    assert loss >= 0 and 0 <= span[0] <= span[1] <= 1
    # Independently enumerate intersections of actual endpoint losses.
    lines = set()
    for h, v in knots:
        for a, b in cuts:
            for offset in (0, h):
                lines.add((v-a-b*offset, -b*(1-h)))
    points = {Q(0), Q(1)}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d:
            t = (c-a)/(b-d)
            if 0 <= t <= 1:
                points.add(t)
    values = {t: max(a+b*t for a, b in lines) for t in points}
    assert min(values.values()) == loss
    best = [t for t in points if values[t] == loss]
    assert (min(best), max(best)) == span
    assert 1 <= len(proof) <= 2
    for h, v, a, b in proof:
        assert (h, v) in knots and (a, b) in cuts
        for t in span:
            x = (1-h)*t
            assert v-min(a+b*x, a+b*(x+h)) == loss
    slopes = [b*(1-h) for h, v, a, b in proof]
    assert span[0] == 0 or max(slopes) >= 0
    assert span[1] == 1 or min(slopes) <= 0


def _check_margin(cuts):
    # Independent oracle: every end of a maximizing plateau is a
    # domain endpoint or a crossing of two original lines.
    value, span, cert = _peak_margin(cuts)
    knots = _window_frontier(cuts)
    _check_anchor(cuts, knots)
    policy, proofs = _window_policy(cuts)
    assert tuple((h, v) for h, v, x in policy) == knots
    ranges = _start_ranges(cuts)
    for left, right in zip(ranges, ranges[1:]):
        for h, v, x, y in (left, tuple((a+b)/2 for a, b in zip(left, right)), right):
            assert x == max([Q(0)] + [(v-a)/b for a, b in cuts if b > 0])
            assert y == min([1-h] + [(v-a)/b-h for a, b in cuts if b < 0])
            assert x <= y
    for h, v, x in policy:
        assert 0 <= x <= x+h <= 1
        assert all(v <= a+b*t for a, b in cuts for t in (x, x+h))
    for left, right, proof in zip(policy[:-1], policy[1:], proofs, strict=True):
        l, u, x = left
        r, v, y = right
        assert y <= x and x+l <= y+r
        for a, b, c, k in proof:
            assert ((a, b, c, k) in ((0, 1, 0, 0), (1, -1, -1, 0))
                    or (k == 1 and (a, b) in cuts and c == min(0, b)))
        weights = (1,) if len(proof) == 1 else (-proof[1][1], proof[0][1])
        assert min(weights) > 0
        A, B, C, K = (dot(weights, col) for col in zip(*proof))
        assert B == 0 and K > 0
        assert K*u == A+C*l and K*v == A+C*r
    assert knots[0] == (0, value) and knots[-1][0] == 1
    assert max(h for h, v in knots if v == value) == span[1]-span[0]
    previous = None
    for (l, u), (r, v) in zip(knots, knots[1:]):
        assert l < r and u >= v
        slope = (v-u)/(r-l)
        assert previous is None or slope < previous
        previous = slope
        # Rescale the window start to [0,1] and minimize each line
        # at its worse endpoint. Concavity makes three probes sufficient.
        for h in (l, (l+r)/2, r):
            shifted = [(a+min(0, b)*h, b*(1-h)) for a, b in cuts]
            assert _peak_margin(shifted)[0] == u+slope*(h-l)
    points = {Q(0), Q(1)}
    for (a, b), (c, d) in combinations(cuts, 2):
        if b != d:
            t = (c-a)/(b-d)
            if 0 <= t <= 1:
                points.add(t)
    heights = {t: min(a+b*t for a, b in cuts) for t in points}
    assert value == max(heights.values())
    best = [t for t in points if heights[t] == value]
    assert span == (min(best), max(best))
    assert all(line in cuts for line in cert)
    if len(cert) == 1:
        a, b = cert[0]
        assert max(a, a+b) == value
    else:
        (a, b), (c, d) = cert
        assert b > 0 > d and b*c-d*a == (b-d)*value
    assert (value >= 0) == (_clip_unit(cuts) is not None)


def verify_partition():
    # Include single walls, constant plateaus, ties and duplicate cuts.
    lines = [(Q(a), Q(b)) for a in (-1, 0, 1) for b in (-2, 0, 2)]
    for size in range(1, 4):
        for subset in combinations(lines, size):
            _check_margin(subset + subset[:1])
    # Compare the full minimum slack function, even for infeasible systems.
    lines = list(product(map(Q, (-1, 0, 1)), repeat=2))
    for size in range(1, 6):
        for family in combinations(lines, size):
            _check_margin(family)
    for lows, highs in product(combinations(lines, 3), repeat=2):
        cuts = list(_active_slacks(lows, highs))
        pairs = [(c-a, d-b) for a, b in lows for c, d in highs]
        assert len(cuts) <= len(lows)+len(highs)-1
        assert _clip_unit(cuts) == _clip_unit(pairs)
        for t in (0, Q(1, 2), 1):
            assert min(a+b*t for a, b in cuts) == min(a+b*t for a, b in pairs)

    case = [(0, 6)]*2 + [(1, 3)]*3
    scores = [0]*5
    quotas = (Q(1, 2), Q(2, 5), Q(1, 10))
    labels = (0, 0, 1, 2, 2)
    for g, y in enumerate(quotas):
        lower, upper = attack_group_range(case, scores, [i for i in range(5)
                                                        if labels[i] == g])
        assert lower[0] <= y <= upper[0]
    try:
        attack_partition_slice(case, scores, labels, quotas)
    except ValueError:
        pass
    else:
        raise AssertionError("incompatible levels accepted")

    direction = [0, 0, 1, Q(3, 5), -1]
    target = (Q(5, 9), Q(1, 3), Q(1, 9))
    span, q = attack_partition_slice(case, direction, labels, target)
    assert span == (Q(5, 3), Q(5, 3))
    assert q == (Q(5, 18), Q(5, 18), Q(1, 3), Q(1, 9), 0)
    attack_price(case, direction, (Q(2, 5), span[0], q))

    half = Q(1, 2)
    start, end = (half, 0, half), (half, half, 0)
    assert attack_quota_segment(case, scores, labels, start, end) == (0, half)
    assert attack_quota_segment(case, scores, labels, end, start) == (half, 1)
    assert attack_quota_segment(case, scores, labels, quotas, end) is None
    # Each of the two tight cuts admits parameters, but their ranges are disjoint.
    x, y = (Q(2, 5), 0, Q(3, 5)), (Q(2, 5), half, Q(1, 10))
    assert attack_quota_margin(case, scores, labels, x, y) == (
        -Q(1, 5), (Q(2, 5), Q(2, 5)), ((-Q(2, 5), half), (Q(1, 5), -1)))
    policy, proofs = attack_quota_windows(case, scores, labels, x, y)
    assert attack_quota_anchor(case, scores, labels, x, y)[:2] == (
        Q(4, 45), (Q(2, 9), Q(2, 9)))
    assert attack_quota_anchor_budget(case, scores, labels, x, y, Q(1, 10)) == (
        Q(1, 5), Q(1, 4))
    assert policy == ((0, -Q(1, 5), Q(2, 5)), (Q(3, 5), -Q(2, 5), 0),
                      (1, -Q(4, 5), 0))
    assert proofs[1][0] == (0, 1, 0, 0)
    for x, y in ((quotas, end), (start, end), (end, start), (start, start)):
        cuts = list(_quota_cuts(case, scores, labels, x, y))
        _check_margin(cuts)
        value, span, _ = attack_quota_margin(case, scores, labels, x, y)
        assert (value >= 0) == (x != quotas)
        if value >= 0:
            for t in span:
                attack_partition_slice(case, scores, labels,
                                       [a+t*(b-a) for a, b in zip(x, y)])
    assert attack_quota_segment(case, direction, labels, target, end) == (0, 0)
    assert attack_quota_segment(case, direction, labels, target, target) == (0, 1)

    # A vertical section of the projected hull ends on vertex-pair segments.
    for intervals in (case, [(2, 2)]*4, [(0, 6)]*2 + [(1, 3)]*2):
        z, _, vertices = interval_attacks(intervals)
        b = tuple(h for _, h in intervals)
        n = len(b)
        for bits in product(range(2), repeat=n):
            points = [(dot(bits, v), dot(b, v)-z) for v in vertices]
            masses = {x for x, _ in points}
            assert attack_quota_segment(intervals, [0]*n, bits, (1, 0), (0, 1)) == (
                min(masses), max(masses))
            for y in masses | {(min(masses)+max(masses))/2}:
                levels = [c for x, c in points if x == y]
                levels.extend(c+(d-c)*(y-x)/(w-x) for x, c in points
                              for w, d in points if x < y < w)
                for level in (min(levels), max(levels)):
                    span, q = attack_partition_slice(intervals, [0]*n, bits,
                                                     (1-y, y), level)
                    assert span == (min(levels), max(levels))
                    assert dot(bits, q) == y
                    attack_price(intervals, [0]*n, (0, level, q))


def verify_flat_optimum():
    case = [(0, 6)]*2 + [(1, 3)]*3
    scores = [0, 0, 1, Q(3, 5), -1]
    for c in (Q(3, 2), Q(5, 3), Q(9, 5)):
        reward, span, q = maximizing_attack_slice(case, scores, c)
        assert (reward, span) == (Q(2, 5), (Q(3, 2), Q(9, 5)))
        assert q == (c/6, c/6, (c-1)/2, (9-5*c)/6, 0)
    for c in (Q(7, 5), Q(2)):
        interval_attack_slice(case, c)  # Feasible before imposing the score.
        try:
            maximizing_attack_slice(case, scores, c)
        except ValueError:
            continue
        raise AssertionError("accepted a nonmaximizing threshold")


def verify_intervals():
    verify_partition()
    verify_flat_optimum()
    large = [(0, 6)]*2 + [(1, 3)]*100
    scores = [0, 0]+[1]*50+[-1]*50
    result = best_attack(large, scores)
    score, level, _ = result
    assert attack_price(large, scores, result) == Q(75, 76)
    assert level == 1+Q(4, 152) and score == 25*(level-1)
    richer = [(a, b) for b in range(4) for a in range(b+1)]
    for case in combinations_with_replacement(richer, 4):
        value, _, centers = interval_centers(case)
        _check_attacks(case, value, True)
        _, (_, high), _ = interval_attacks(case)
        if high > max(a for a, _ in case):
            assert len(centers) == 1
    print("715 four-interval dual faces verified by active constraints")
    for case in [[(0, 6), (1, 4), (2, 4), (2, 2)],
                 [(0, 5), (0, 5), (1, 3), (1, 3), (1, 3)],
                 [(0, 6), (0, 6), (1, 3), (1, 3)]]:
        _check_attacks(case, interval_simplex(case)[0], True)
    bent = [(0, 6), (0, 6), (3, 4), (3, 3)]
    z, span, centers = interval_centers(bent)
    table = [tuple(Q(max(f)-v) for v in f) for f in set(product(*bent))]
    assert z == 3 and span == (Q(15, 4), 6)
    assert set(centers) == _corner_centers(table, z)
    triangle = [(0, 4), (0, 4), (2, 2), (2, 2)]
    z, span, centers = interval_centers(triangle)
    assert z == 2 and span == (2, 4)
    assert set(centers) == {(Q(1, 2), Q(1, 2), 0, 0),
                            (0, 0, 1, 0), (0, 0, 0, 1)}
    choices = [(a, b) for a in range(-1, 2) for b in range(a, 2)]
    count = 0
    for n in range(1, 6):
        for intervals in product(choices, repeat=n):
            z, x, q, t, c = interval_simplex(intervals)
            _check_attacks(intervals, z, n <= 3)
            a, b = zip(*intervals)
            assert min(x+q) >= 0 and sum(x) == sum(q) == 1
            assert t == max(h-(h-l)*p for (l, h), p in zip(intervals, x))
            assert c == max(l+(h-l)*p for (l, h), p in zip(intervals, q))
            assert z == t-dot(a, x) == dot(b, q)-c
            value, (lo, hi), centers = interval_centers(intervals)
            assert value == z and lo <= t <= hi
            thresholds = set()
            for y in centers:
                assert min(y) >= 0 and sum(y) == 1
                cap = max(h-(h-l)*p for (l, h), p in zip(intervals, y))
                assert cap-dot(a, y) == z
                thresholds.add(cap)
            assert thresholds == {lo, hi}
            if n <= 3:
                # Independent full corner game, including dominated attacks.
                table = [tuple(Q(max(f)-v) for v in f)
                         for f in sorted(set(product(*intervals)))]
                assert saddle(table, n)[0] == z
                assert set(centers) == _corner_centers(table, z)
            count += 1
    print(f"{count} interval simplex certificates verified")


def verify():
    _verify_band_frontier()
    _verify_anchor_search()
    _verify_offset_cap()
    _verify_fixed_slopes()
    _verify_sharp_anchor()
    # Nested starts min(1-h,q). Approach sqrt(2)-1 rationally.
    q = Q(1, 2)
    previous = 0
    for _ in range(12):
        policy = ((Q(0), 0, q), (1-q, 0, q), (Q(1), 0, Q(0)))
        error, span = _track_starts(policy)
        assert previous < error == q*(1-q)/(1+q)
        assert span == (q+error, q+error)
        previous, q = error, 1/(2+q)
    verify_intervals()
    nodes = (-1, 0, 1)
    modes = ((1, 0, -1), (0, 2, 1))
    sections = [
        ({}, list(product((-1, 1), repeat=2))),
        (dict(balance=(1, -2)), [(-1, Q(-1, 2)), (1, Q(1, 2))]),
        (dict(bounds=((-2, 1), (0, 2)), bands=[((1, 1), 0, 1)]),
         [(-2, 2), (-1, 2), (0, 0), (1, 0)])]
    for data, vertices in [
            ((1, None, None), [(1, 0, 0), (0, 1, 0), (0, 0, 1)]),
            ((1, 0, None), [(Q(1, 2), 0, Q(1, 2)), (0, 1, 0)]),
            ((0, 0, 0), [(0, 0, 0)])]:
        for f, upper, (options, corners) in product(
                [(0, 0, 0), (2, 1, -1)], (False, True), sections):
            cert = certify_missing_grid(nodes, data, payoff=f)
            curve = regret_curve(nodes, data, f, cert, modes, upper=upper, **options)
            for r in (0, Q(1, 3), 3):
                value, u, dual = minimax_regret(
                    nodes, data, f, cert, modes, r, upper=upper, **options)
                assert min(u) >= 0 and all(
                    b is None or dot(u, [x**k for x in nodes]) == b
                    for k, b in enumerate(data))
                assert 0 <= value <= max(s*r-c for _, s, c, *_ in curve)

                def loss(w, e, v):
                    g = [a+e[0]*b+e[1]*c for a, b, c in zip(f, *modes)]
                    return (1 if upper else -1)*(dot(g, v)-dot(g, w))

                errors = [(r*a, r*b) for a, b in corners]
                assert max(loss(u, e, v) for e in errors for v in vertices) == value
                assert sum(q for q, _, _ in dual) == 1
                diameter, cap = collision_bound(modes, dual, upper=upper)
                terms = diameter_deficit(f, modes, value, dual, upper=upper)
                assert min(terms) >= 0
                assert sum(terms) == diameter*(1-Q(1, len(dual))) - 2*value
                assert value <= cap <= diameter*Q(len(dual)-1, 2*len(dual))
                table = [[loss(w, e, v) for w in vertices] for _, e, v in dual]
                assert len(dual) <= interaction_rank(table)+1
                for q, e, v in dual:
                    assert q > 0 and v in vertices and loss(u, e, v) == value
                    a, b = e
                    if "balance" in options:
                        assert a == 2*b and abs(a) <= r
                    elif "bands" in options:
                        assert -2*r <= a <= r and 0 <= b <= 2*r and 0 <= a+b <= r
                    else:
                        assert max(map(abs, e)) <= r
                assert min(sum(q*loss(w, e, v) for q, e, v in dual)
                           for w in vertices) == value
    f = (0, 0, 0)
    data = (1, None, None)
    cert = certify_missing_grid(nodes, data, payoff=f)
    identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    value, u, dual = minimax_regret(nodes, data, f, cert, identity, 1)
    assert value == Q(4, 3) and u == (Q(1, 3),)*3 and len(dual) == 3
    assert collision_bound(identity, dual) == (4, value)
    assert interaction_rank([[1, 4, 2], [3, 6, 4]]) == 0
    for size in range(2, 6):
        grid = tuple(range(size))
        zero = (0,)*size
        obs = (1,) + (None,)*(size-1)
        basis = tuple(tuple(int(i == j) for j in grid) for i in grid)
        cert = certify_missing_grid(grid, obs, payoff=zero)
        for upper in (False, True):
            value, center, dual = minimax_regret(
                grid, obs, zero, cert, basis, Q(3, 2), upper=upper)
            assert center == (Q(1, size),)*size and len(dual) == size
            assert value == 3*Q(size-1, size)
            assert collision_bound(basis, dual, upper=upper) == (6, value)
            assert diameter_deficit(zero, basis, value, dual, upper=upper) == (0, 0, 0)
    print("108 minimax certificates and sharp collision bounds through size 5 verified")


if __name__ == "__main__":
    verify()
