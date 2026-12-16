"""OpenAI Codex. Whole-interval certificate for large trivalent Möbius powers."""

from fractions import Fraction as Q
from math import isqrt

from mobius_complex_quartic import coefficient, norm_square, scale
from polynomial_grid import add, mul


def check_phase_interval():
    q, K = Q(2, 5), Q(66, 7)
    first, second = Q(10, 3), Q(64, 21)
    assert Q(16, 21) == second / 4
    assert 4 * Q(16, 21)**2 < first
    assert 3 * Q(22, 7) / 24 < q
    pending = [(Q(16, 21), Q(1), 0)]
    leaves, depth = 0, 0
    while pending:
        lo, hi, level = pending.pop()
        upper_w = K * (1 - lo*lo) / (1 - q*hi)
        upper_linear = (2*hi - second/2) * upper_w + second*hi - first
        upper_quadratic = 2*hi*hi + upper_w**2/3 - (second/2)*upper_w + second*hi - first
        if upper_w <= 2*lo or min(upper_linear, upper_quadratic) <= 0:
            leaves += 1
            depth = max(depth, level)
            continue
        assert level < 16, (lo, hi)
        middle = (lo + hi) / 2
        pending.append((lo, middle, level + 1))
        pending.append((middle, hi, level + 1))
    return leaves, depth


def check_fourth_row():
    tan_arg = Q(33, 49)
    assert tan_arg - tan_arg**3/6 + tan_arg**5/120 < Q(5, 6) * (1 - tan_arg*tan_arg/2)
    assert Q(66, 7) * 8 * 7 < 10 * (8**2 - Q(9, 8) * Q(22, 7)**2)
    bounds = [(Q(2, 9), Q(5, 108), Q(10), Q(4))]
    for m, threshold in zip(range(2, 7), (Q(0), Q(0), Q(1, 2), Q(2), Q(4))):
        alpha = Q(m - 2, 6 * (m - 1))
        kappa = Q((m - 2) * (m - 3), 24 * (m - 1)**2)
        bounds.append((Q(1, 2) - 2*alpha, alpha/2 - kappa, Q(2*(m - 1)), threshold))
    for a, d, cap, threshold in bounds:
        assert 1 + cap/2 <= 6
        assert a*cap*cap + d*cap**3 <= 14 + 14*threshold
        for s in (Q(0), threshold):
            w = 2 * (1 + s)
            assert a*w*w + d*w**3 <= 14 + 14*s

    checks = 0
    for m in (24, 25, 30, 40, 60, 100):
        x = Q(314159 * 3, 100000 * m)
        q_lower = x - x**3/6
        for b in (Q(0), Q(1, 2), Q(3, 4), Q(9, 10)):
            for i, j in ((2, 3), (-3, 4), (-4, 0), (6, 3), (9, 0)):
                c = (Q(i, m), Q(j, m))
                a = add(c, (-b, Q(0)))
                dis = norm_square(add((Q(1), Q(0)), scale(a, b)))
                if norm_square(a) > 1 or norm_square(c) > q_lower**2 * dis:
                    continue
                first, second, third, fourth = (coefficient(m, n, a, (b, Q(0))) for n in (1, 2, 3, 4))
                e = scale(c, m - 1)
                e2 = mul(e, e)
                alpha = Q(m - 2, 6 * (m - 1))
                kappa = Q((m - 2) * (m - 3), 24 * (m - 1)**2)
                residual = add(scale(e2, b * (2 * alpha - Q(1, 2))),
                               scale(mul(e2, e), kappa - alpha / 2))
                assert mul(first, fourth) == add(mul(second, third), mul(mul(first, first), residual))
                square = norm_square(fourth)
                terms = (196 * norm_square(first), 196 * norm_square(second), 36 * norm_square(third))
                # A rational lower approximation to each square root preserves the inequality.
                denominator = 10**6
                lower = sum(Q(isqrt(denominator**2 * v.numerator // v.denominator), denominator)
                            for v in terms)
                assert square <= lower**2
                checks += 1
    return checks


if __name__ == "__main__":
    intervals, max_depth = check_phase_interval()
    print(f"Verified the whole phase interval in {intervals} leaves at depth at most {max_depth}")
    print(f"Verified {check_fourth_row()} exact rational fourth-row checks")
