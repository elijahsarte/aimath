"""OpenAI Codex. Exact checks of power-to-exponential coefficient convergence."""

from fractions import Fraction as Q
from functools import reduce
from math import comb, factorial

from mobius_complex_quartic import coefficient, powers, scale
from polynomial_grid import add, mul


def gaussian_norm_bound(value):
    return abs(value[0]) + abs(value[1])


def check_limit():
    cases = (
        ((Q(1), Q(2)), (Q(0), Q(0))),
        ((Q(-4, 3), Q(1, 2)), (Q(2, 3), Q(1, 3))),
        ((Q(2, 5), Q(-3, 4)), (Q(1, 2), Q(0))),
        ((Q(7, 5), Q(-4, 5)), (Q(-3, 5), Q(1, 5))),
    )
    checked = 0
    for c, b in cases:
        c_powers, b_powers = powers(c, 12), powers(b, 12)
        for m in (12, 24, 49, 100):
            a = add(scale(c, Q(1, m)), scale(b, -1))
            for n in range(1, 13):
                actual = coefficient(m, n, a, b)
                direct_terms = []
                limit_terms = []
                error_bound = Q(0)
                for j in range(1, n + 1):
                    factor = scale(mul(c_powers[j], b_powers[n - j]), comb(n - 1, j - 1))
                    power_factor = Q(comb(m, j), m**j)
                    limit_factor = Q(1, factorial(j))
                    factor_error = Q(j*(j - 1), 2*m*factorial(j))
                    assert 0 <= limit_factor - power_factor <= factor_error
                    direct_terms.append(scale(factor, power_factor))
                    limit_terms.append(scale(factor, limit_factor))
                    error_bound += gaussian_norm_bound(factor) * factor_error
                assert actual == reduce(add, direct_terms)
                limit = reduce(add, limit_terms)
                assert gaussian_norm_bound(add(actual, scale(limit, -1))) <= error_bound
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"Verified {check_limit()} exact power-to-exponential coefficient comparisons")
