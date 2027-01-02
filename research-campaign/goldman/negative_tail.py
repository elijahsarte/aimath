"""OpenAI Codex. Exact critical fibers for rational negative tails."""

from fractions import Fraction as Q
from itertools import combinations
from math import gcd

from cayley_valence import sturm
from polynomial_winding import root_count


def divide_boundary_factor(coeffs, g):
    """Divide by x**g - 1 and verify that the remainder vanishes."""
    remainder = list(coeffs)
    quotient = [Q(0)] * (len(coeffs) - g)
    for k in reversed(range(len(quotient))):
        quotient[k] = remainder[k + g]
        remainder[k + g] = Q(0)
        remainder[k] += quotient[k]
    assert not any(remainder), (coeffs, g, remainder)
    return quotient


def scaled_count(coeffs, radius):
    if len(coeffs) == 1:
        assert coeffs[0]
        return 0
    return root_count([(a * radius**k, 0) for k, a in enumerate(coeffs)])


def check_profile(p, support, weights):
    tail = [Q(p * w, j * sum(weights)) for j, w in zip(support, weights)]
    d = 1 - sum(tail)
    assert d > 0 and sum(j * b for j, b in zip(support, tail)) == p
    h = gcd(*(j - p for j in support))
    g = gcd(p, *support)
    assert g == gcd(p, h)

    critical = [Q(0)] * (support[-1] + 1)
    critical[0] = -d
    critical[p] = Q(1)
    for j, b in zip(support, tail):
        critical[j] = -b
    residual = divide_boundary_factor(divide_boundary_factor(critical, g), g)
    assert scaled_count(residual, Q(1)) == p - g

    smaller_target = [critical[0] + d / 64, *critical[1:]]
    assert scaled_count(smaller_target, Q(1)) == p

    # Isolate the p+g critical-cluster roots from exterior residual roots.
    for exponent in range(4, 32):
        radius = 1 + Q(1, 2**exponent)
        if scaled_count(residual, radius) == p - g:
            break
    else:
        raise AssertionError((p, support, weights, "no isolating radius"))

    # A constant last Sturm term certifies that the perturbed fiber is square-free.
    for exponent in range(8, 48, 4):
        fiber = [critical[0] + d / 2**exponent, *critical[1:]]
        if len(sturm(fiber)[-1]) == 1 and scaled_count(fiber, radius) == p + g:
            return g, h // g
    raise AssertionError((p, support, weights, "no square-free excess fiber"))


def check():
    profiles = 0
    excesses = set()
    critical_value_counts = set()
    for p in range(1, 7):
        for support in combinations(range(p + 1, 13), 2):
            for weights in ((1, 1), (1, 3), (3, 1)):
                g, value_count = check_profile(p, support, weights)
                excesses.add(g)
                critical_value_counts.add(value_count)
                profiles += 1
        for support in combinations(range(p + 1, min(p + 6, 13)), 3):
            g, value_count = check_profile(p, support, (1, 2, 3))
            excesses.add(g)
            critical_value_counts.add(value_count)
            profiles += 1
    assert excesses == {1, 2, 3, 4}
    assert critical_value_counts == {1, 2, 3, 4, 5}
    print(f"Verified {profiles} exact rational critical and perturbed fibers.")
    print("Excess multiplicities", sorted(excesses))
    print("Numbers of distinct critical values", sorted(critical_value_counts))


if __name__ == "__main__":
    check()
