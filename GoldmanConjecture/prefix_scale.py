"""Uniform radial scale with any feasible prefix of normalized errors."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from conditional_scale import range_scale, uniform_scale
from moment_envelope import recover_weights, power_witnesses


def conditional(witness, prefix):
    indices, weights = witness
    roots = tuple(i*i for i in indices)
    p = len(weights)
    outside = tuple(i*i for i in range(1, p+1) if i not in indices)
    row = tuple(map(Q, prefix))
    k = len(row)
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(weights) < 0 or
            any(w and i not in indices for i, w in enumerate(weights, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1):
        raise ValueError("invalid witness or prefix")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()
    for a in roots:
        row = (row[0],)+tuple(y-a*x for x, y in zip(row, row[1:]))
    laws = []
    for nodes in combinations(outside, k):
        law = recover_weights(nodes, row)
        if min(law) >= 0:
            laws.append((nodes, law))
    if not laws:
        raise ValueError("infeasible error prefix")
    bounds = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        for nodes, law in laws:
            # The interpolation remainder is a scalar times prod(x-node)/(x-a).
            factor = Q(sign, derivative*prod(a-b for b in nodes))
            if any(factor*prod(x-b for b in nodes)/(x-a) > 0 for x in outside):
                continue
            load = sum(w*Q(sign, derivative*(x-a)) for x, w in zip(nodes, law))
            if load > 0:
                bounds.append((Q(weights[i-1])/load, i, tuple(zip(nodes, law))))
            break
        else:
            raise AssertionError("missing upper supporting facet")
    return min(bounds)


def _shift_prefix(roots, row):
    """Apply the finite-difference shifts for a tuple of root nodes."""
    row = tuple(map(Q, row))
    for a in roots:
        row = (row[0],) + tuple(y-a*x for x, y in zip(row, row[1:]))
    return row


def interval_conditional(witness, prefix, next_low, next_high):
    """Sharp common scale with a prefix fixed and the next error in an interval.

    The prefix contains normalized errors starting with one.  The next raw
    normalized error ranges over [next_low, next_high].  After filtering by
    the facet roots this fixes moments 0 through k-1 and puts moment k in
    an interval.  Return scale, limiting root, maximizing raw next error,
    its contact law and per-root maximizing envelope data.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p = len(v)
    outside = tuple(i*i for i in range(1, p+1) if i*i not in roots)
    row = tuple(map(Q, prefix))
    k = len(row)
    low, high = Q(next_low), Q(next_high)
    if (not roots or len(set(roots)) != len(roots) or
            any(not 1 <= i <= p for i in indices) or min(v) < 0 or
            any(w and i not in indices for i, w in enumerate(v, 1)) or
            not 1 <= k <= len(outside) or row[0] != 1 or low > high):
        raise ValueError("invalid witness, prefix or next-error interval")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()

    # The last filtered entry is affine in the next raw error with slope one.
    row0 = _shift_prefix(roots, row+(Q(0),))
    row1 = _shift_prefix(roots, row+(Q(1),))
    base = row0[-1]
    if row1[-1]-base != 1:
        raise AssertionError("next filtered moment did not shift by one")
    fixed = row0[:-1]
    lo, hi = low+base, high+base

    candidates = []

    def add(nodes, law, t):
        if min(law, default=0) >= 0:
            candidates.append((tuple(map(Q, nodes)), tuple(map(Q, law)), Q(t)))

    if k == len(outside):
        law = recover_weights(outside, fixed)
        t = sum(w*x**k for x, w in zip(outside, law))
        if min(law) >= 0 and lo <= t <= hi:
            add(outside, law, t)
    else:
        # Extreme points with the next-moment bound inactive have k nodes.
        for nodes in combinations(outside, k):
            law = recover_weights(nodes, fixed)
            t = sum(w*x**k for x, w in zip(nodes, law))
            if min(law) >= 0 and lo <= t <= hi:
                add(nodes, law, t)
        # Active next-moment bound leaves k+1 nodes and an affine family.
        for nodes in combinations(outside, k+1):
            w0 = recover_weights(nodes, fixed+(Q(0),))
            w1 = recover_weights(nodes, fixed+(Q(1),))
            left, right = lo, hi
            feasible = True
            for a, b in zip(w0, w1):
                slope = b-a
                if slope > 0:
                    left = max(left, -a/slope)
                elif slope < 0:
                    right = min(right, -a/slope)
                elif a < 0:
                    feasible = False
            if feasible and left <= right:
                for t in ({left, right}):
                    law = tuple(a+t*(b-a) for a, b in zip(w0, w1))
                    add(nodes, law, t)

    if not candidates:
        raise ValueError("no feasible next moment in the interval")

    envelopes = {}
    limits = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if b != a)
        cost = lambda x, a=a, derivative=derivative: Q(sign, (x-a)*derivative)
        best = None
        for nodes, law, t in candidates:
            load = sum(w*cost(x) for x, w in zip(nodes, law))
            if best is None or load > best[0]:
                best = load, t, tuple(zip(nodes, law))
        load, t, law = best
        envelopes[i] = load, t-base, law
        if load > 0:
            limits.append((v[i-1]/load, i, t-base, law))
    if not limits:
        raise ValueError("no positive load on the interval")
    limit, i, peak, law = min(limits)
    return limit, i, peak, law, envelopes


def verify_intervals():
    """Check the interval-prefix solver against exact point prefixes."""
    checked = interior_peaks = 0
    # One fixed moment (the total mass) must reproduce range_scale.
    interior = ((3, 4), (0, 0, 1, 1, 0, 0))
    limit, i, peak, law, envelopes = interval_conditional(interior, (1,), 26, 61)
    expected = range_scale(interior, 26, 61)
    assert (limit, i, peak) == (expected[0], expected[1], expected[2]+25)
    assert envelopes[3][0] == Q(1, 35) and envelopes[4][0] == Q(1, 63)
    assert law == ((4, Q(1)),)
    for p in range(4, 8):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = tuple(i*i for i in range(1, p+1) if i not in indices)
                if len(outside) < 3:
                    continue
                v = tuple(Q(i, 3) if i in indices else Q(0) for i in range(1, p+1))
                witness = indices, v
                # Uniform filtered law moments, inverted to raw error prefixes.
                profile = [Q(sum(x**j for x in outside), len(outside))
                           for j in range(3)]
                for a in roots:
                    for j in range(1, len(profile)):
                        profile[j] += a*profile[j-1]
                center = profile[2]
                low, high = center-Q(50), center+Q(50)
                limit, i, peak, law, envelopes = interval_conditional(
                    witness, tuple(profile[:2]), low, high)
                assert low <= peak <= high
                if low < peak < high:
                    interior_peaks += 1
                prefix = tuple(profile[:2])
                assert conditional(witness, prefix+(peak,))[0] == limit
                for point in (low, high, center, (low+high)/2):
                    try:
                        exact = conditional(witness, prefix+(point,))[0]
                    except ValueError:
                        continue
                    assert exact >= limit
                for point in (low, center, high):
                    try:
                        exact = conditional(witness, prefix+(point,))[0]
                    except ValueError:
                        continue
                    assert interval_conditional(witness, prefix, point, point)[0] == exact
                base = _shift_prefix(roots, prefix+(Q(0),))[-1]
                fixed = _shift_prefix(roots, prefix)
                for root, (load, raw, contact) in envelopes.items():
                    law_weights = tuple(w for _, w in contact)
                    nodes = tuple(Q(x) for x, _ in contact)
                    assert sum(law_weights) == 1
                    for n in range(2):
                        assert sum(w*x**n for x, w in zip(nodes, law_weights)) == fixed[n]
                    assert sum(w*x**2 for x, w in zip(nodes, law_weights)) == raw+base
                    assert low <= raw <= high
                checked += len(envelopes)
    # The whole prefix case must agree with the exact-prefix solver.
    witness = ((1,), (Q(1, 3), 0, 0, 0, 0))
    outside = (4, 9, 16, 25)
    profile = [Q(sum(x**j for x in outside), len(outside)) for j in range(6)]
    for j in range(1, 6):
        profile[j] += profile[j-1]
    prefix = tuple(profile[:4])
    exact = conditional(witness, prefix)[0]
    assert interval_conditional(witness, prefix, profile[4], profile[4])[0] == exact
    # Invalid inputs and an empty next-moment slice must be rejected.
    for args in ((interior, (1,), 61, 26), (interior, (1,), 0, 0),
                 (interior, (2,), 26, 61), (interior, (1, 2, 3, 4, 5), 1, 2)):
        try:
            interval_conditional(*args)
        except ValueError:
            pass
        else:
            raise AssertionError("bad interval prefix accepted")
    assert interior_peaks > 0
    print(f"{checked} interval-prefix envelopes verified with {interior_peaks} interior peaks")


if __name__ == "__main__":
    from error_rays import error_ray
    checked = 0
    for p in range(4, 9):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                witness = indices, tuple(i if i in indices else 0 for i in range(1, p+1))
                outside = [i*i for i in range(1, p+1) if i not in indices]
                profile = [Q(sum(x**j for x in outside), len(outside)) for j in range(p-d)]
                for i in indices:
                    for j in range(1, len(profile)):
                        profile[j] += i*i*profile[j-1]
                limits = [conditional(witness, profile[:k])[0] for k in range(1, p-d+1)]
                assert limits == sorted(limits)
                assert limits[1] == uniform_scale(witness, profile[1])[0]
                assert limits[-1] == error_ray(witness, profile)[0]
                checked += len(limits)
    print(checked, "prefix scales")
    verify_intervals()
