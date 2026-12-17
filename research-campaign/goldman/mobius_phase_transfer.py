"""OpenAI Codex. Exact composition and Goodman phase-weight checks."""

from fractions import Fraction as Q
from math import comb

from mobius_complex_quartic import coefficient, powers, scale
from mobius_polygon import coeff
from polynomial_grid import add, mul


def check_composition():
    directions = ((Q(1), Q(0)), (Q(-1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(-5, 13), Q(12, 13)))
    count = 0
    for m in (2, 3, 5, 8, 12, 20):
        for b in (Q(0), Q(1, 4), Q(3, 5), Q(4, 5), Q(1)):
            for u in (Q(1, 7), Q(2, 7), Q(3, 4)):
                for direction in directions:
                    a = add(scale(direction, u), (-b, Q(0)))
                    conjugate = direction[0], -direction[1]
                    linear = scale(add((Q(1), Q(0)), scale(conjugate, -1)), b)
                    base = [coefficient(m, n, a, (b, Q(0))) for n in range(1, 10)]
                    unit_powers = powers(conjugate, len(base))
                    linear_powers = powers(linear, len(base))
                    for n in range(1, len(base) + 1):
                        total = (Q(0), Q(0))
                        for k in range(1, n + 1):
                            factor = mul(unit_powers[k], linear_powers[n - k])
                            total = add(total, scale(mul(factor, base[k - 1]), comb(n - 1, k - 1)))
                        assert total == (coeff(m, n, u - b, b), Q(0))
                        count += 1
    return count


def check_weights():
    count = 0
    for p in range(2, 41):
        for n in (p + 1, p + 2, p + 5, 2*p + 1, 5*p):
            beta = n*n - p*p
            threshold = Q(2*beta, n*n - (p - 1)**2)
            for k in range(1, p):
                s = p - k
                weight = Q(k, p) * comb(2*p, s) * Q(beta, n*n-k*k)
                binomial = comb(p - 1, k - 1)
                comparison = Q(comb(2*p, s), comb(p, s)) * Q(beta, n*n-k*k)
                assert weight == binomial * comparison
                assert threshold**s <= comparison
                if s == 1:
                    assert threshold == comparison
                count += 1
            if n == p + 1:
                assert threshold == 1 + Q(1, 2*p)
    return count


if __name__ == "__main__":
    print(f"Verified {check_composition()} exact phase composition coefficient identities")
    print(f"Verified {check_weights()} exact phase weight comparisons")
