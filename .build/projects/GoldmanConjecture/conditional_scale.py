"""Sharp common error scale conditional on the next normalized error."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod

from error_rays import error_ray
from moment_envelope import power_witnesses


def upper_hull(points):
    """Return the vertices of the least concave majorant in abscissa order."""
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            a, u = hull[-2]
            b, v = hull[-1]
            if (v-u)*(x-b) > (y-v)*(b-a):
                break
            hull.pop()
        hull.append((x, y))
    return hull


def support_from_hull(hull, mean):
    """Return intercept, slope and contact law on a supplied upper hull."""
    for (a, u), (b, v) in zip(hull, hull[1:]):
        if a <= mean <= b:
            slope = Q(v-u, b-a)
            r = Q(mean-a, b-a)
            return u-a*slope, slope, ((a, 1-r), (b, r))
    # A singleton hull can only arise for one outside node.
    if len(hull) == 1 and hull[0][0] == mean:
        return hull[0][1], Q(0), ((mean, Q(1)),)
    raise ValueError("ratio outside the simplex or fewer than two outside nodes")


def upper_support(points, mean):
    """Return intercept, slope and contact law for sorted distinct abscissas."""
    return support_from_hull(upper_hull(points), mean)


def maximum_support(points, low, high):
    """Maximize the upper hull on [low, high].

    A concave piecewise-linear function attains its maximum at an
    endpoint or at a hull vertex inside the interval. Return the value,
    a maximizing mean, a supporting line and its contact law.
    """
    hull = upper_hull(points)
    if not hull or low > high or low < hull[0][0] or high > hull[-1][0]:
        raise ValueError("interval outside the outside-node range")
    means = [Q(low)] + [x for x, _ in hull if low < x < high] + [Q(high)]
    best = None
    for mean in means:
        b, s, law = support_from_hull(hull, mean)
        load = b+s*mean
        if best is None or load > best[0]:
            best = load, mean, b, s, law, hull
    return best


def uniform_scale(witness, ratio):
    """Return scale, limiting root index, outside law and root support lines.

    ratio = E_(d+1)/E_d. Include all simplex directions even at zero weights.
    Law keys are squared indices. Line keys are one-based indices.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    outside = tuple(i*i for i in range(1, len(v)+1) if i*i not in roots)
    if (not roots or len(outside) < 2 or len(outside)+len(roots) != len(v)
            or any(i <= 0 for i in indices) or min(v) < 0
            or any(w and i not in indices for i, w in enumerate(v, 1))):
        raise ValueError("invalid witness or insufficient outside nodes")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()
    mean = Q(ratio)-sum(roots)
    lines = {}
    candidates = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if a != b)
        points = [(x, Q(sign, (x-a)*derivative)) for x in outside]
        b, s, law = upper_support(points, mean)
        lines[i] = b, s
        load = b+s*mean
        if load > 0:
            candidates.append((v[i-1]/load, i, law))
    limit, i, law = min(candidates)
    return limit, i, law, lines


def range_scale(witness, ratio_low, ratio_high):
    """Sharp common scale for every next ratio in a closed interval.

    Return the sharp scale, its limiting root, the maximizing outside
    mean, a contact law and the per-root maximum-envelope data.  For
    each root the hull is the least concave majorant of its load points.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    outside = tuple(i*i for i in range(1, len(v)+1) if i*i not in roots)
    if (not roots or len(outside) < 2 or len(outside)+len(roots) != len(v)
            or any(i <= 0 for i in indices) or min(v) < 0
            or any(w and i not in indices for i, w in enumerate(v, 1))):
        raise ValueError("invalid witness or insufficient outside nodes")
    signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
    if len(signs) != 1:
        raise ValueError("not a signed facet")
    sign = signs.pop()
    low = Q(ratio_low)-sum(roots)
    high = Q(ratio_high)-sum(roots)
    if low > high:
        raise ValueError("reversed ratio interval")
    low = max(low, Q(outside[0]))
    high = min(high, Q(outside[-1]))
    if low > high:
        raise ValueError("ratio interval misses the feasible mean range")
    envelopes = {}
    candidates = []
    for i, a in zip(indices, roots):
        derivative = prod(a-b for b in roots if a != b)
        points = [(x, Q(sign, (x-a)*derivative)) for x in outside]
        load, mean, b, s, law, hull = maximum_support(points, low, high)
        envelopes[i] = load, mean, b, s, hull
        if load > 0:
            candidates.append((v[i-1]/load, i, mean, law))
    if not candidates:
        raise ValueError("no positive load on the interval")
    limit, i, mean, law = min(candidates)
    return limit, i, mean, law, envelopes


def verify_ranges():
    checked = 0
    for p in range(3, 8):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = tuple(i*i for i in range(1, p+1) if i not in indices)
                signs = {prod(1 if x > a else -1 for a in roots) for x in outside}
                if len(signs) != 1:
                    continue
                sign = signs.pop()
                v = tuple(Q(i, 3) if i in indices else Q(0) for i in range(1, p+1))
                witness = indices, v
                total = sum(roots)
                means = list(outside)
                spans = [(means[0], means[-1]), (means[0], means[1]),
                         (means[-2], means[-1])]
                spans += list(zip(means, means[1:]))
                spans += [(x, x) for x in means]
                if len(means) >= 4:
                    spans.append((means[1], means[-2]))
                for lo, hi in spans:
                    limit, i, peak, law, envelopes = range_scale(
                        witness, lo+total, hi+total)
                    exact, _, _, _ = uniform_scale(witness, peak+total)
                    assert limit == exact and peak == sum(x*w for x, w in law)
                    assert lo <= peak <= hi
                    assert uniform_scale(witness, lo+total)[0] >= limit
                    assert uniform_scale(witness, hi+total)[0] >= limit
                    # Check each envelope maximum, line majorant and contact.
                    for root, (load, mu, b, s, hull) in envelopes.items():
                        a = roots[indices.index(root)]
                        derivative = prod(a-z for z in roots if z != a)
                        for x, y in hull:
                            assert y <= b+s*x
                            if lo <= x <= hi:
                                assert y <= load
                        for edge in (lo, hi):
                            bb, ss, _ = support_from_hull(hull, edge)
                            assert bb+ss*edge <= load
                        for x in outside:
                            assert Q(sign, (x-a)*derivative) <= b+s*x
                        assert lo <= mu <= hi
                    load, mu, b, s, hull = envelopes[i]
                    assert b+s*peak == load
                    assert v[i-1] == limit*load
                    checked += 1
    # An interior hull vertex sets the interval scale strictly below both
    # endpoint scales, so testing endpoints alone is insufficient.
    interior = ((3, 4), (0, 0, 1, 1, 0, 0))
    limit, i, peak, law, envelopes = range_scale(interior, 26, 61)
    assert (limit, i, peak) == (Q(35), 3, Q(4))
    assert uniform_scale(interior, 26)[0] == 56
    assert uniform_scale(interior, 61)[0] == 140
    assert envelopes[3][0] == Q(1, 35) and envelopes[3][1] == 4
    assert envelopes[4][0] == Q(1, 63) and envelopes[4][1] == 25
    for low, high in ((61, 26), (1, 10)):
        try:
            range_scale(interior, low, high)
        except ValueError:
            pass
        else:
            raise AssertionError("bad interval accepted")
    print(f"{checked} interval conditional scales verified, plus interior peak")


def verify():
    checked = 0
    for p in range(3, 9):
        for d in range(1, p-1):
            for indices, _ in power_witnesses(p, (0,)*d):
                roots = tuple(i*i for i in indices)
                outside = [i*i for i in range(1, p+1) if i not in indices]
                # Independent directions from the original inverse moment solver.
                vertices = {}
                for x in outside:
                    e = [1]+[0]*(p-d-1)
                    for a in (*roots, x):
                        for k in range(1, len(e)):
                            e[k] += a*e[k-1]
                    vertices[x] = e
                for missing in (None, indices[0]):
                    v = tuple(Q(i, 3) if i in indices and i != missing else Q(0)
                              for i in range(1, p+1))
                    witness = indices, v
                    means = outside + [Q(a+b, 2) for a, b in zip(outside, outside[1:])]
                    for mu in means:
                        limit, i, law, lines = uniform_scale(witness, mu+sum(roots))

                        def solve(pair):
                            return error_ray(witness, [
                                sum(w*vertices[x][k] for x, w in pair)
                                for k in range(p-d)])

                        t, h = solve(law)
                        assert sum(x*w for x, w in law) == mu
                        assert t == limit and h[i-1] < 0 and v[i-1]+t*h[i-1] == 0
                        for x in outside:
                            _, direction = error_ray(witness, vertices[x])
                            for j, (b, s) in lines.items():
                                assert -direction[j-1] <= b+s*x
                        for a, b in combinations(outside, 2):
                            if a <= mu <= b:
                                r = Q(mu-a, b-a)
                                assert solve(((a, 1-r), (b, r)))[0] >= limit
                        checked += 1
    print(f"{checked} conditional scales verified")


if __name__ == "__main__":
    verify()
    verify_ranges()
