"""OpenAI Codex. Rational winding witnesses for the polygon valence formula."""

from fractions import Fraction as Q
from math import comb

from polynomial_winding import root_count


# Each row lists sin(j*pi/m)^2 as a + b*sqrt(2), starting at j=0.
THRESHOLDS = {
    2: ((0, 0),),
    3: ((0, 0), (Q(3, 4), 0)),
    4: ((0, 0), (Q(1, 2), 0)),
    6: ((0, 0), (Q(1, 4), 0), (Q(3, 4), 0)),
    8: ((0, 0), (Q(1, 2), -Q(1, 4)), (Q(1, 2), 0),
        (Q(1, 2), Q(1, 4))),
}


def below(threshold, bound):
    """Compare a rational quadratic surd to a rational bound."""
    a, b = threshold
    diff = bound - a
    if b == 0:
        return diff > 0
    if b > 0:
        return diff > 0 and diff**2 > 2 * b**2
    return diff >= 0 or diff**2 < 2 * b**2


def fiber_count(m, r, target, power=1):
    coeffs = [(0, 0)] * (m * power + 1)
    coeffs[0] = (1 - target, 0)
    for k in range(1, m + 1):
        coeffs[k * power] = (comb(m, k) * r**k, 0)
    return root_count(coeffs)


def witness(m, r):
    if r > 1:
        rho = min(Q(1, 2), (r - 1) / 2)
        target = rho**m
        assert fiber_count(m, r, target) == m
        return target, m

    k = sum(below(t, r**2) for t in THRESHOLDS[m])
    threshold = THRESHOLDS[m][k - 1]
    for exponent in range(1, 7):
        for numerator in range(1, 2**exponent, 2):
            rho = Q(numerator, 2**exponent)
            cosine_bound = (1 + rho**2 - r**2) / (2 * rho)
            if cosine_bound >= 0 and not below(threshold, 1 - cosine_bound**2):
                continue
            target = (-1)**(k - 1) * rho**m
            try:
                count = fiber_count(m, r, target)
            except ValueError as exc:
                if str(exc) != "target reached on the unit circle":
                    raise
                continue
            assert count == k, (m, r, target, count, k)
            return target, k
    raise AssertionError((m, r, k, "no rational witness"))


def check():
    radii = tuple(map(Q, ("1/4", "3/8", "7/16", "1/2", "5/8", "11/16",
                        "3/4", "13/16", "7/8", "15/16", "1", "9/8")))
    replay = {}
    for m in THRESHOLDS:
        replay[m] = [witness(m, r)[1] for r in radii]
        target, count = witness(m, Q(15, 16))
        assert fiber_count(m, Q(15, 16), target, 2) == 2 * count
    assert replay[6][radii.index(Q(1, 2))] == 1
    assert replay[6][radii.index(Q(5, 8))] == 2
    print(f"Verified {len(replay) * len(radii)} rational polygon witnesses")
    print(f"Verified {len(replay)} composed fibers with leading degree two")
    for m, counts in replay.items():
        print(m, counts)


if __name__ == "__main__":
    check()
