"""Exact radial extent of normalized power errors at a moment facet."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from moment_envelope import power, power_witnesses, recover_weights


def error_ray(witness, profile):
    """Return (maximum first error, signed direction) for a normalized profile.

    Use either entry from power_witnesses. Supply absolute errors in degrees
    d through p-1 divided by the degree-d error. Zero extent means only the
    origin is feasible. Invalid off-root laws raise ValueError.
    """
    indices, weights = witness
    v = tuple(map(Q, weights))
    roots = tuple(i*i for i in indices)
    p, d = len(v), len(roots)
    e = tuple(map(Q, profile))
    if not 0 < d < p or len(e) != p-d or e[0] != 1:
        raise ValueError("need p-d normalized errors starting with one")
    grid = tuple(i*i for i in range(1, p+1))
    outside = tuple(x for x in grid if x not in roots)
    if (len(outside) != p-d or min(v) < 0 or
            any(w and x in outside for x, w in zip(grid, v))):
        raise ValueError("need nonnegative weights supported on distinct grid roots")
    factors = tuple(prod(x-a for a in roots) for x in outside)
    if min(factors) < 0 < max(factors):
        raise ValueError("roots do not define a signed facet")

    # Lower errors vanish, so each shift preserves the stored row length.
    for a in roots:
        e = (e[0],) + tuple(y-a*x for x, y in zip(e, e[1:]))
    law = recover_weights(outside, e)
    if min(law) < 0:
        raise ValueError("profile lies outside the normalized error simplex")
    h = {x: mass/abs(q) for x, mass, q in zip(outside, law, factors)}
    cancel = tuple(-sum(m*x**k for x, m in h.items()) for k in range(d))
    h.update(zip(roots, recover_weights(roots, cancel)))
    direction = tuple(h[x] for x in grid)
    limit = min(-w/u for w, u in zip(v, direction) if u < 0)
    return limit, direction


def verify():
    checked = blocked = 0
    for p in range(2, 8):
        grid = tuple(i*i for i in range(1, p+1))
        for raw in product(range(2), repeat=p):
            w = tuple(Q(j*b, 3) for j, b in enumerate(raw, 1))
            data = tuple(power(w, k) for k in range(p))
            for d in range(1, p):
                pair = power_witnesses(p, data[:d])
                for sign, witness in zip((1, -1), pair):
                    _, v = witness
                    if w == v:
                        continue
                    errors = tuple(sign*(data[k]-power(v, k)) for k in range(d, p))
                    t = errors[0]
                    limit, h = error_ray(witness, (u/t for u in errors))
                    assert 0 < t <= limit
                    assert tuple(b+t*u for b, u in zip(v, h)) == w
                    expected = (Q(0),)*d + tuple(sign*u/t for u in errors)
                    assert h == recover_weights(grid, expected)
                    end = tuple(b+limit*u for b, u in zip(v, h))
                    assert min(end) >= 0
                    assert any(not b and u < 0 for b, u in zip(end, h))
                    assert min(b+u/97 for b, u in zip(end, h)) < 0
                    checked += 1

        # At zero mass all simplex vertices are blocked by a zero root.
        for d in range(1, p):
            for witness in power_witnesses(p, (0,)*d):
                roots, _ = witness
                for j in range(1, p+1):
                    if j in roots:
                        continue
                    profile = [1]+[0]*(p-d-1)
                    for i in (*roots, j):
                        for k in range(1, len(profile)):
                            profile[k] += i*i*profile[k-1]
                    assert error_ray(witness, profile)[0] == 0
                    blocked += 1

    witness = ((1, 2), (1, 1, 0, 0))
    assert error_ray(witness, (1, 14))[0] == 15
    assert error_ray(((1, 2), (1, 0, 0, 0)), (1, 14))[0] == 0
    for bad in ((1, 13), (1, 22), (0, 14), (1,)):
        try:
            error_ray(witness, bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print(f"{checked} reconstructed rays and {blocked} blocked vertices verified")


if __name__ == "__main__":
    verify()
