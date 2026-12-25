"""Sharp common error scale conditional on the next normalized error."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod

from error_rays import error_ray
from moment_envelope import power_witnesses


def upper_support(points, mean):
    """Return intercept, slope and contact law for sorted distinct abscissas."""
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            a, u = hull[-2]
            b, v = hull[-1]
            if (v-u)*(x-b) > (y-v)*(b-a):
                break
            hull.pop()
        hull.append((x, y))
    for (a, u), (b, v) in zip(hull, hull[1:]):
        if a <= mean <= b:
            slope = Q(v-u, b-a)
            r = Q(mean-a, b-a)
            return u-a*slope, slope, ((a, 1-r), (b, r))
    raise ValueError("ratio outside the simplex or fewer than two outside nodes")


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
