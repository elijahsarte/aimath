"""OpenAI Codex. Exact replay for bivalent complex Möbius powers."""

from fractions import Fraction as Q
from math import comb

from mobius_complex_quartic import coefficient, norm_square, norm_sum_bound, scale
from mobius_polygon import coeff
from polynomial_grid import add


def check_constants():
    M = 10**6
    root5_low, root5_high = Q(2236067, M), Q(2236068, M)
    sin_high, cos_low, cos_high = Q(951057, M), Q(309016, M), Q(309017, M)
    root6_low = Q(2449489, M)
    x_low = Q(2 * 3141592, 5 * M)
    assert root5_low**2 < 5 < root5_high**2 and root6_low**2 < 6
    assert 16 * sin_high**2 > 10 + 2 * root5_high
    assert cos_low < (root5_low - 1) / 4 and cos_high >= (root5_high - 1) / 4
    assert x_low > sin_high * cos_high
    assert 4 * (sin_high - x_low * cos_low) < root6_low * (x_low - sin_high * cos_high)
    assert 5 * sin_high < 4 + root6_low * cos_low

    for b in (Q(0), Q(1)):
        for w in (Q(0), Q(44, 7)):
            assert b*b + b*w + w*w/6 <= 4 * b + 2 * w
    loss, height = Q(64, 35), Q(201, 1225)
    assert height == 1 - (loss / 2)**2
    assert 20 * height < loss**2
    assert Q(22, 7)**2 < 10
    assert loss**2 * (Q(1, 40) - Q(1, 441)) > height**2


def check_profile(m, a, b, u):
    c = add(a, (b, Q(0)))
    assert norm_square(c) == u*u
    first, second = (coefficient(m, n, a, (b, Q(0))) for n in (1, 2))
    assert norm_square(first) == (m * u)**2
    phase_bound = b + (m - 1) * u / 2 - Q(64, 35)
    if phase_bound > 0:
        assert norm_square(second) > phase_bound**2 * norm_square(first)

    majorant = [coeff(m, n, u - b, b) for n in range(22)]
    assert 0 < majorant[1] == m * u
    assert majorant[2] == majorant[1] * (b + (m - 1) * u / 2)
    for n in range(2, 21):
        recurrence = ((m*u + (2*b - u)*n) * majorant[n]
                      - b*(b - u)*(n - 1)*majorant[n - 1])
        assert recurrence == (n + 1) * majorant[n + 1]
        assert (n - 1) * majorant[n + 1] <= (n + 2) * majorant[n]
        assert majorant[n + 1] <= comb(n + 2, 3) * majorant[2]
        if n + 1 in (3, 6, 9, 15, 21):
            target = n + 1
            value = coefficient(m, target, a, (b, Q(0)))
            assert norm_square(value) <= majorant[target]**2
            assert norm_sum_bound(value, scale(first, Q(target * (target**2 - 4), 3)),
                                  scale(second, Q(target * (target**2 - 1), 6)))


def check():
    check_constants()
    count, signed_count = 0, 0
    directions = ((Q(1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(-3, 5), Q(4, 5)), (Q(-1), Q(0)))
    for m in (5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 45):
        x = Q(314159, 50000 * m)
        sine_lower = x - x**3 / 6
        for b in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(9, 10), Q(24, 25)):
            for factor in (Q(2), Q(7, 2), Q(5), Q(6)):
                u = factor * (1 - b*b) / m
                for unit in directions:
                    a = add(scale(unit, u), (-b, Q(0)))
                    den = add((Q(1), Q(0)), scale(a, b))
                    if norm_square(a) > 1 or u*u > sine_lower**2 * norm_square(den):
                        continue
                    check_profile(m, a, b, u)
                    count += 1
                    signed_count += u < b
    print(f"Verified {count} exact bivalent parameter profiles, including {signed_count} signed majorants")


if __name__ == "__main__":
    check()
