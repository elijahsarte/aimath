"""OpenAI Codex. Exact replay of the majorant gain for all large valences."""

from fractions import Fraction as Q
from math import comb, prod

from mobius_polygon import coeff


def phase_weight(p, s):
    beta = 2*p + 1
    return Q(comb(2*p, s)*beta, 2**s*comb(p, s)*(beta + s*(2*p - s)))


def check_phase_weights():
    small_count = 0
    for p in range(6, 12):
        for s in range(1, p):
            assert phase_weight(p, s) >= Q(3, p + 1)
            small_count += 1

    large_count = 0
    for p in range(12, 81):
        t = p - 12
        discriminant = (13*p + 1)**2 - 16*p*(p + 1)*(p - 2)
        assert discriminant == -311 - 2414*t - 391*t*t - 16*t**3 < 0
        for s in range(1, p):
            binomial_ratio = Q(comb(2*p, s), 2**s*comb(p, s))
            falling_ratio = prod(1 + Q(i, 2*(p - i)) for i in range(s))
            assert binomial_ratio == falling_ratio >= 1 + Q(s*(s - 1), 4*p)
            assert phase_weight(p, s) >= Q(1 + Q(s*(s - 1), 4*p), s + 1) >= Q(3, p + 1)
            large_count += 1
    return small_count, large_count


def check_majorant_gain():
    count = 0
    for p in (2, 5, 6, 7, 12, 17):
        for m in (2, p, p + 1, 2*p, 3*p, 8*p):
            for b in (Q(0), Q(1, 4), Q(3, 5), Q(1)):
                for u in (Q(1, 7), Q(1, 3), Q(4, 5), Q(1), Q(5, 4), Q(2)):
                    if m*u > 4*p:
                        continue
                    previous, central, following = (coeff(m, n, u - b, b) for n in (p - 1, p, p + 1))
                    assert central >= b * previous
                    assert (p + 1)*following == (m*u + (2*b - u)*p)*central + b*(u-b)*(p-1)*previous
                    assert (p + 1)*following <= 6*p*central
                    count += 1
    return count


if __name__ == "__main__":
    small, large = check_phase_weights()
    print(f"Verified {small} covering and {large} sample phase-weight comparisons")
    print(f"Verified {check_majorant_gain()} exact first-step gain comparisons")
