"""OpenAI Codex. Exact checks of rational tail bounds for complex Möbius powers."""

from fractions import Fraction as Q
from functools import reduce
from math import comb

from mobius_complex_quartic import coefficient, powers, scale
from polynomial_grid import add, mul
from rational_denominator_range import weights


def reciprocal_weight(m, power):
    return comb(m + power - 1, power) if power >= 0 else 0


def check_tail_bounds():
    checked = 0
    for p in range(2, 26):
        for m in range(p, 2*p):
            first_transfer, first_goodman = weights(p, m, 1, p + 1)
            first_ratio = first_goodman / first_transfer
            first_tail_bound = Q(sum(comb(m - 1, a) for a in range(p - 1, m)), comb(m - 1, p - 1))
            assert Q(m*(m + 1)*(m + 2), p*(m - 1)*(p + 2)) <= 4
            if 2**(2*p - m) >= Q(2*(p + 1)*(p + 2), 2*p + 1):
                assert first_ratio >= 4
            for t in range(1, 3*p + 1):
                transfer, goodman = weights(p, m, 1, p + t)
                assert transfer == Q(t, p + t - 1) * comb(m - 1, p - 1) * reciprocal_weight(m, t)
                remainder = sum(comb(m - 1, p + j - 1)*reciprocal_weight(m, t - j)
                                for j in range(1, m - p + 1))
                ratio = goodman / transfer
                assert Q(transfer + remainder, transfer) <= first_tail_bound
                assert Q(transfer + remainder, transfer) <= Q(m, p)*Q(m + t - 2, m - 1)
                assert ratio >= first_ratio * Q(p + 2, m + 2) * Q(m + t, m + 1)
                if first_ratio >= first_tail_bound or first_ratio >= 4:
                    assert transfer + remainder <= goodman
                checked += 1
    return checked


def check_numerator():
    profiles = ((Q(1), Q(0)), (Q(-3, 5), Q(4, 5)), (Q(2, 3), Q(-1, 3)), (Q(0), Q(0)))
    checked = 0
    for m in range(2, 11):
        for a in profiles:
            for b in profiles:
                a_powers, b_powers = powers(a, m), powers(b, m + 3)
                numerator = []
                c1_real, c1_imag = scale(add(a, b), m)
                for i in range(1, m + 1):
                    a_term = a_powers[i]
                    minus_b_term = scale(b_powers[i], -(-1)**i)
                    value = scale(add(a_term, minus_b_term), comb(m, i))
                    numerator.append(value)
                    assert value[0]**2 + value[1]**2 <= comb(m - 1, i - 1)**2 * (c1_real**2 + c1_imag**2)
                    checked += 1
                for n in (m, m + 1, m + 3):
                    value = reduce(add, (scale(mul(numerator[i - 1], b_powers[n - i]), reciprocal_weight(m, n - i))
                                         for i in range(1, m + 1)), (Q(0), Q(0)))
                    assert value == coefficient(m, n, a, b)
    return checked


if __name__ == "__main__":
    print(f"Verified {check_numerator()} Gaussian-rational numerator comparisons")
    print(f"Verified {check_tail_bounds()} exact rational tail comparisons")
