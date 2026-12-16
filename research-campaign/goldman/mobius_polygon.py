"""OpenAI Codex. Exact winding and coefficient checks for Möbius powers."""

from fractions import Fraction as Q
from math import comb

from polygon_valence import THRESHOLDS, below, witness
from polynomial_winding import root_count


def target_and_count(m, a, b):
    if b < 1:
        center = (1 + a * b) / (1 - b**2)
        radius = (a + b) / (1 + a * b)
        target, count = witness(m, radius)
        return target * center**m, count

    offset = (1 - a) / 2
    if offset < 0:
        return min(Q(1, 2), -offset / 2)**m, m
    count = len(THRESHOLDS[m])
    threshold = THRESHOLDS[m][-1]
    rho = Q(2)
    while not below(threshold, 1 - (offset / rho)**2):
        rho *= 2
    return (-1)**(count - 1) * rho**m, count


def cleared_count(m, a, b, target, power):
    coeffs = [(0, 0)] * (m * power + 1)
    for j in range(m + 1):
        coeffs[j * power] = (comb(m, j) * (a**j - target * (-b)**j), 0)
    return root_count(coeffs)


def check_fibers():
    samples = ((Q(1, 4), Q(1, 2)), (Q(3, 5), Q(1, 4)), (Q(1, 2), Q(3, 4)),
               (Q(7, 4), Q(1, 2)), (Q(1, 4), Q(1)), (Q(1), Q(1)), (Q(3, 2), Q(1)))
    count = 0
    for m in THRESHOLDS:
        for a, b in samples:
            target, expected = target_and_count(m, a, b)
            assert target != 1, (m, a, b)
            for power in (1, 2):
                assert cleared_count(m, a, b, target, power) == power * expected
                count += 1
    return count


def coeff(m, n, a, b):
    return sum(comb(m, j) * comb(n - j + m - 1, m - 1) * a**j * b**(n - j)
               for j in range(min(m, n) + 1))


def check_ratios():
    nodes = tuple(map(Q, ("0", "1/7", "1/4", "1/2", "2/3", "5/6", "1")))
    count = 0
    for m in range(2, 11):
        rows = [[tuple(coeff(m, n, a, b) for n in range(14)) for b in nodes] for a in nodes]
        for p in range(1, 9):
            for n in range(p + 1, p + 6):
                for i, row in enumerate(rows):
                    for j, current in enumerate(row):
                        if i + 1 < len(rows):
                            next_a = rows[i + 1][j]
                            assert current[n] * next_a[p] <= next_a[n] * current[p]
                            count += 1
                        if j + 1 < len(row):
                            next_b = row[j + 1]
                            assert current[n] * next_b[p] <= next_b[n] * current[p]
                            count += 1
                        if m <= 2 * p:
                            assert current[n] <= comb(n + p - 1, 2 * p - 1) * current[p]
                            count += 1
    assert all(coeff(2, n, Q(1), Q(1)) == 4 * n for n in range(1, 21))
    return count


if __name__ == "__main__":
    print(f"Verified {check_fibers()} exact rational Möbius fibers")
    print(f"Verified {check_ratios()} exact coefficient comparisons")
