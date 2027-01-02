"""OpenAI Codex. Exact replay of the higher-valence Möbius majorant."""

from fractions import Fraction as Q
from math import comb

from mobius_complex_quartic import coefficient, norm_square, scale
from mobius_polygon import coeff
from polynomial_grid import add


def check_profile(p, m, a, b, u):
    coefficients = [coeff(m, n, u - b, b) for n in range(p + 10)]
    baseline = coefficients[p]
    for n in range(p, p + 9):
        current, following = coefficients[n], coefficients[n + 1]
        if u < b:
            recurrence = ((m*u + (2*b - u)*n) * current
                          - b*(b - u)*(n - 1)*coefficients[n - 1])
            assert recurrence == (n + 1) * following
        assert (n + 1 - p) * following <= (n + p) * current
        assert following <= comb(n + p, 2*p - 1) * baseline
        if n in (p, p + 3, p + 8):
            assert norm_square(coefficient(m, n, a, (b, Q(0)))) <= current**2


def check():
    assert Q(4, 1) ** 2 < Q(314159, 100000)**2 * Q(5, 3)
    count = 0
    signed = 0
    directions = ((Q(1), Q(0)), (Q(-1), Q(0)), (Q(3, 5), Q(4, 5)))
    for p in range(2, 9):
        for m in (p, 2*p - 1, 2*p, 2*p + 1, 3*p, 5*p):
            x = Q(314159 * p, 100000 * m)
            sine_lower = x - x**3/6 + x**5/120 - x**7/5040
            for b in (Q(0), Q(1, 3), Q(2, 3), Q(9, 10), Q(1)):
                for factor in (Q(1, 4), Q(1), Q(2), Q(3)):
                    u = factor * p / m
                    for direction in directions:
                        a = add(scale(direction, u), (-b, Q(0)))
                        if norm_square(a) > 1:
                            continue
                        if m > 2 * p:
                            den = add((Q(1), Q(0)), scale(a, b))
                            if b == 1 or u*u > sine_lower**2 * norm_square(den):
                                continue
                        check_profile(p, m, a, b, u)
                        count += 1
                        signed += u < b
    print(f"Verified {count} exact higher-valence profiles, including {signed} signed majorants")


def check_phase_loss_obstruction():
    p, m, a, b, u = 3, 30, -Q(41, 50), Q(7, 10), Q(3, 25)
    r = u / (1 + a * b)
    assert r == Q(20, 71) and Q(22, 7 * 15) < r and (1 + 4 * r)**2 < 5
    actual = [abs(coeff(m, n, a, b)) for n in range(1, 5)]
    assert actual == [Q(18, 5), Q(468, 125), Q(63, 6250), Q(168273, 156250)]
    loss = coeff(m, p, u - b, b) - actual[p - 1]
    assert loss == Q(10962, 625)

    def allowance(n):
        return sum(Q(k, p) * comb(2*p, p - k) * Q(n*n - p*p, n*n - k*k) * actual[k - 1]
                   for k in range(1, p))

    assert loss - allowance(4) == Q(252, 625)
    assert loss < allowance(5)
    assert actual[3] <= comb(6, 5) * (actual[2] + allowance(4))


if __name__ == "__main__":
    check()
    check_phase_loss_obstruction()
    print("Verified the exact trivalent obstruction to the first-row phase-loss criterion")
