"""Uniform radial scale with any feasible prefix of normalized errors."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from conditional_scale import uniform_scale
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
