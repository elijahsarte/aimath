"""OpenAI Codex. Exact Schur–Cohn inertia checks for rational fibers."""

from fractions import Fraction as Q
from functools import reduce

from mobius_complex_quartic import scale
from polynomial_grid import add, mul


ZERO = Q(0), Q(0)
ONE = Q(1), Q(0)


def conjugate(z):
    return z[0], -z[1]


def gaussian_sum(values):
    return reduce(add, values, ZERO)


def kernel_matrix(coefficients):
    degree = len(coefficients) - 1
    return [[gaussian_sum(
        add(mul(coefficients[i-r], conjugate(coefficients[j-r])),
            scale(mul(conjugate(coefficients[degree-i+r]), coefficients[degree-j+r]), -1))
        for r in range(min(i, j) + 1))
        for j in range(degree)] for i in range(degree)]


def multiply_matrices(left, right):
    return [[gaussian_sum(mul(a, b) for a, b in zip(row, column))
             for column in zip(*right)] for row in left]


def negative_inertia(matrix):
    degree = len(matrix)
    matrix_power = matrix
    traces = [Q(0)]
    for k in range(1, degree + 1):
        trace = gaussian_sum(matrix_power[i][i] for i in range(degree))
        assert trace[1] == 0
        traces.append(trace[0])
        if k < degree:
            matrix_power = multiply_matrices(matrix_power, matrix)
    elementary = [Q(1)]
    for k in range(1, degree + 1):
        elementary.append(sum((-1)**(j-1)*elementary[k-j]*traces[j]
                              for j in range(1, k + 1)) / k)
    nonzero = [value for value in elementary if value]
    return sum(left*right < 0 for left, right in zip(nonzero, nonzero[1:]))


def polynomial_from_roots(roots):
    coefficients = [ONE]
    for root in roots:
        expanded = [ZERO] * (len(coefficients) + 1)
        for j, value in enumerate(coefficients):
            expanded[j] = add(expanded[j], scale(mul(root, value), -1))
            expanded[j + 1] = add(expanded[j + 1], value)
        coefficients = expanded
    return coefficients


def check_examples():
    roots = (ZERO, (Q(1, 4), Q(-2, 3)), (Q(-1, 3), Q(2, 3)),
             (Q(3, 2), Q(-1, 5)), (Q(-4, 3), Q(2, 3)), (Q(5, 3), Q(5, 4)))
    checked_polynomials = 0
    for degree in range(1, 8):
        for shift in range(len(roots)):
            chosen = tuple(roots[(shift + i*i) % len(roots)] for i in range(degree))
            assert all(mul(a, conjugate(b)) != ONE for a in chosen for b in chosen)
            expected = sum(real**2 + imag**2 < 1 for real, imag in chosen)
            assert negative_inertia(kernel_matrix(polynomial_from_roots(chosen))) == expected
            checked_polynomials += 1
    checked_fibers = 0
    for m in range(1, 6):
        for re in (Q(-2), Q(-1, 3), Q(1, 7), Q(1)):
            for im in (Q(-2, 3), Q(0), Q(3, 5)):
                target = re, im
                coefficients = [ZERO] * (2*m + 1)
                coefficients[0] = scale(target, -1)
                coefficients[m] = ONE
                coefficients[2*m] = target
                assert negative_inertia(kernel_matrix(coefficients)) == m
                checked_fibers += 1
    return checked_polynomials, checked_fibers


def check_coefficient_ends():
    checked = 0
    for p in range(1, 5):
        n = 2*p + 3
        for midpoint_coefficient in (Q(0), Q(10), Q(-1000, 3)):
            coefficients = [ZERO] * (n + 1)
            for j in range(1, p + 1):
                coefficients[j] = (Q(j, p + 1), Q(0))
                coefficients[n-j] = (Q(1, p + 1), Q(0))
            coefficients[p + 1] = (midpoint_coefficient, Q(0))
            end_sum = sum(abs(coefficients[j][0]) + abs(coefficients[n-j][0])
                          for j in range(1, p + 1))
            coefficients[n] = (end_sum + Q(1, 10), Q(0))
            matrix = kernel_matrix(coefficients)
            block = [row[:p + 1] for row in matrix[:p + 1]]
            assert negative_inertia(block) == p + 1
            checked += 1
    return checked


if __name__ == "__main__":
    polys, fibers = check_examples()
    print(f"Verified {polys} Gaussian-rational root-count checks and {fibers} regular fiber checks")
    print(f"Verified {check_coefficient_ends()} exact coefficient-end obstructions")
