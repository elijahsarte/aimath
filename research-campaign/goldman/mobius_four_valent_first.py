"""OpenAI Codex. Exact checks for the fifth coefficient of four-valent powers."""

from fractions import Fraction as Q

from mobius_complex_quartic import coefficient, norm_square, scale
from mobius_trivalent_finite import square_root_lower
from polynomial_grid import add, mul


def check_constants():
    assert Q(88, 7) * 11 * 10 < 14 * (11**2 - 2 * Q(22, 7)**2)
    for m in (9, 10):
        t = Q(44, 7 * m)
        tan_numerator = t - t**3/6 + t**5/120
        assert 2 * (m - 1) * tan_numerator < 14 * (1 - t*t/2)
    assert Q(3, 40) * 14**2 < 27

    checks = [(Q(1, 4), Q(1, 14), Q(14), Q(5))]
    for m in range(2, 9):
        x = Q(1, m - 1)
        a = Q(3, 4) if m == 2 else Q(7, 40) + x/2 + 3*x*x/10
        d = Q(0) if m == 2 else Q(1, 20) + x/8 + x*x/20
        checks.append((a, d, Q(2 * (m - 1)), Q(0 if m <= 3 else 5)))
    for a, d, cap, threshold in checks:
        assert a*cap*cap + d*cap**3 <= 42 + 48*threshold
        for s in (Q(0), threshold):
            w = 2 * (1 + s)
            assert a*w*w + d*w**3 <= 42 + 48*s


def check_profile(m, a, b):
    first, second, third, fourth, fifth = (coefficient(m, n, a, (b, Q(0))) for n in range(1, 6))
    e = scale(add(a, (b, Q(0))), m - 1)
    e2 = mul(e, e)
    alpha = Q(m - 2, 6 * (m - 1))
    kappa = Q((m - 2) * (m - 3), 24 * (m - 1)**2)
    nu = Q((m - 2) * (m - 3) * (m - 4), 120 * (m - 1)**3)
    eta = Q(0) if m == 2 else Q(3 * (m - 3) * (m + 1), 40 * (m - 1)**2)
    assert kappa / 2 - nu == alpha * eta
    residual = add(scale(e2, b*b * (3*alpha - Q(3, 4) + eta)),
                   scale(mul(e2, e), b * (3*kappa - 3*alpha/2 + eta)))
    rhs = add(add(mul(second, fourth), scale(mul(mul(first, third), e2), -eta)),
              mul(mul(first, first), residual))
    assert mul(first, fifth) == rhs
    bounds = zip((42, 48, 27, 8), (first, second, third, fourth))
    lower = sum(weight * square_root_lower(norm_square(value)) for weight, value in bounds)
    assert norm_square(fifth) <= lower**2


def check():
    check_constants()
    count = 0
    for m in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 25, 40):
        x = Q(4 * 314159, 100000 * m)
        lower_sine = x - x**3/6 + x**5/120 - x**7/5040
        for b in (Q(0), Q(1, 3), Q(2, 3), Q(9, 10), Q(1)):
            for i, j in ((2, 0), (1, 2), (-1, 1), (-2, 1), (4, 1), (8, 3), (-10, 0)):
                c = (Q(i, m), Q(j, m))
                a = add(c, (-b, Q(0)))
                center_num = add((Q(1), Q(0)), scale(a, b))
                if norm_square(a) > 1:
                    continue
                if m > 8 and (b == 1 or norm_square(c) > lower_sine**2 * norm_square(center_num)):
                    continue
                check_profile(m, a, b)
                count += 1
    print(f"Verified {count} exact Gaussian-rational fifth-row profiles")


if __name__ == "__main__":
    check()
