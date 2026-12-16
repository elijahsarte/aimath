"""OpenAI Codex. Exact scalar replay for the all-degree Möbius bound."""

from fractions import Fraction as Q

from mobius_polygon import coeff


def level_bound(p, n):
    return Q((n + 1) * (n + p), n + 1 - p)


def check_level(p, n):
    L = level_bound(p, n)
    assert L > n
    if p == 1:
        assert L - n * n / L == 4 - Q(2 * n * n - 1, n * (n + 1)**2)
        assert L - n * n / L > Q(7, 2)
    else:
        v = n + 1 - p
        expanded = (Q(2, 3) * v * v * (v - 1)
                    + p * (2 * p - 1) * (2 * p - Q(4, 3)) * v
                    + p * p * (2 * p - 1)**2)
        assert v * v * (L * L - (4 * p - Q(2, 3)) * L - n * n) == expanded > 0
    return L


def check_scalar(p, n):
    L = check_level(p, n)
    d = (L - n) / (L + n)
    count = 0
    for root_k in (Q(1, 13), Q(1, 3), Q(1, 2), Q(3, 4)):
        k = root_k**2
        cap = 2 * L * (1 - root_k) / ((L * L - n * n) * (1 + root_k))
        for fraction in (Q(0), Q(1, 3), Q(3, 4), Q(1)):
            x = k + (1 - k) * fraction
            b = (1 - x) / (1 + x)
            low_y = k / x
            for y in (low_y, (1 + low_y) / 2):
                a = (1 - y) / (1 + y)
                value = b / (L - n * b) + a / (L + n * a)
                extremal = (1 + d) * (1 - k) / ((L + n) * (x + d * (1 + k) + d * d * k / x))
                assert value <= extremal <= cap
                if y == low_y:
                    assert value == extremal
                count += 1
    return count


def check_coefficients(p, m):
    x = Q(314159, 100000) * p / m
    sine_lower = x - x**3 / 6
    nodes = [Q(i * p, 10 * m) for i in (1, 6, 12, 16)]
    count = 0
    for a in nodes:
        for b in nodes:
            if (a + b) / (1 + a * b) > sine_lower:
                continue
            for n in (p, p + 1, 2 * p + 1, 5 * p):
                L = level_bound(p, n)
                assert (L - n * b) * (L + n * a) > m * L * (a + b)
                assert (n + 1 - p) * coeff(m, n + 1, a, b) <= (n + p) * coeff(m, n, a, b)
                count += 1
    return count


if __name__ == "__main__":
    scalar_count = 0
    coefficient_count = 0
    for p in range(1, 13):
        for n in (p, p + 1, 2 * p + 1, 5 * p, 10 * p * p):
            scalar_count += check_scalar(p, n)
        for m in sorted({2 * p + 1, 2 * p + 2, 3 * p + 1, 5 * p + 1}):
            coefficient_count += check_coefficients(p, m)
    print(f"Verified {scalar_count} exact rational scalar comparisons")
    print(f"Verified {coefficient_count} exact rational coefficient comparisons")
