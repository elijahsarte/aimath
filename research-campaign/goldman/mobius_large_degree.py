"""OpenAI Codex. Exact recurrence replay for high Möbius powers."""

from fractions import Fraction as Q
from math import comb

from mobius_polygon import coeff


def verify_constants():
    assert 2 * Q(71, 100)**2 > 1
    assert Q(17, 12)**2 > 2
    assert Q(22, 35) < Q(63, 100)
    assert Q(11, 5)**2 < 5
    for delta, eta in ((Q(29, 100), Q(5, 3)), (Q(37, 100), Q(3, 2))):
        residual = Q(10, 3) - delta - eta
        assert residual > 0 and residual**2 < 4 * delta * eta


def verify_profile(m, p, a, b):
    M = m * (a + b)
    assert M < Q(10 * p, 3)
    assert 1 - b > (Q(37, 100) if p == 2 else Q(29, 100))
    baseline = coeff(m, p, a, b)
    current = baseline
    for n in range(p, p + 9):
        following = coeff(m, n + 1, a, b)
        weights = [comb(m, j) * a**j * comb(n - j + m - 1, m - 1) * b**(n - j)
                   for j in range(min(m, n) + 1)]
        recurrence = sum((a * (m - j) + b * (m + n - j)) * weight
                         for j, weight in enumerate(weights))
        index_moment = sum(j * (n + m - j) * weight for j, weight in enumerate(weights))
        assert (a + b) * index_moment == a * m * n * current
        assert recurrence == (n + 1) * following
        assert recurrence <= (M + b * n) * current
        assert (n + 1 - p) * following <= (n + p) * current
        assert following <= comb(n + p, 2 * p - 1) * baseline
        current = following


def check():
    verify_constants()
    profiles = 0
    for p in range(2, 9):
        lower = 5 if p == 2 else 4
        for m in (lower * p, lower * p + 1, 6 * p, 12 * p):
            x = Q(314159, 100000) * p / m
            sine_lower = x - x**3 / 6
            nodes = [Q(i * p, 10 * m) for i in (0, 4, 8, 12, 16)]
            for a in nodes:
                for b in nodes:
                    if 0 < (a + b) / (1 + a * b) <= sine_lower:
                        verify_profile(m, p, a, b)
                        profiles += 1
    print(f"Verified coefficient recurrence and nine rows on {profiles} rational profiles")


if __name__ == "__main__":
    check()
