"""OpenAI Codex. Exact checks of rational coefficient transfer by reciprocal poles."""

from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

from mobius_complex_quartic import scale
from polynomial_grid import add, homogeneous_extend, mul


ZERO = Q(0), Q(0)
ONE = Q(1), Q(0)


def hook_value(poles, row_length, leg_length):
    total = ZERO
    for row in combinations_with_replacement(range(len(poles)), row_length):
        for leg in combinations(range(row[0] + 1, len(poles)), leg_length):
            monomial = reduce(mul, (poles[i] for i in (*row, *leg)), ONE)
            total = add(total, monomial)
    return total


def check_transfer():
    poles_pool = (ZERO, ONE, (Q(-1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(-2, 3), Q(1, 3)))
    checked = 0
    for p in range(1, 7):
        for offset in range(len(poles_pool)):
            poles = tuple(poles_pool[(offset + i) % len(poles_pool)] for i in range(p))
            assert all(real**2 + imag**2 <= 1 for real, imag in poles)
            elementary = [ONE, *[ZERO] * p]
            homogeneous = [ONE, *[ZERO] * (p + 4)]
            for pole in poles:
                for j in range(p, 0, -1):
                    elementary[j] = add(elementary[j], mul(pole, elementary[j - 1]))
                homogeneous = homogeneous_extend(homogeneous, pole)
            numerator = [(Q(k, k + 1), Q((-1)**k, offset + 2)) for k in range(1, p + 1)]
            coefficients = [ZERO]
            for n in range(1, p + 5):
                coefficient = reduce(add, (mul(numerator[k - 1], homogeneous[n - k])
                                           for k in range(1, min(n, p) + 1)), ZERO)
                coefficients.append(coefficient)
            for n in range(p + 1, p + 5):
                transferred = ZERO
                for k in range(1, p + 1):
                    a, leg = n - p, p - k
                    weight = reduce(add, (scale(mul(elementary[j], homogeneous[n - k - j]), (-1)**j)
                                         for j in range(leg + 1)), ZERO)
                    assert weight == scale(hook_value(poles, a, leg), (-1)**leg)
                    count = comb(n - k - 1, leg) * comb(n - 1, k - 1)
                    assert hook_value((ONE,) * p, a, leg) == (count, 0)
                    assert weight[0]**2 + weight[1]**2 <= count**2
                    transferred = add(transferred, mul(weight, coefficients[k]))
                    checked += 1
                assert transferred == coefficients[n]
    return checked


def check_weights():
    checked = 0
    for p in range(1, 61):
        for n in (p + 1, p + 2, 2*p + 1, 4*p):
            for k in range(1, p + 1):
                count = comb(n - k - 1, p - k) * comb(n - 1, k - 1)
                goodman = Q(2*k*factorial(n + p), factorial(p + k)*factorial(p - k)
                            * factorial(n - p - 1)*(n*n - k*k))
                ratio = Q(2 * prod(n + j for j in range(p + 1) if j != k),
                          prod(k + i for i in range(1, p + 1)))
                assert goodman / count == ratio >= 2
                if n == p + 1 and k == p:
                    assert count == p and ratio == 2
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"Verified {check_transfer()} Gaussian-rational transfer entries")
    print(f"Verified {check_weights()} exact comparisons with Goodman weights")
